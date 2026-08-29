#!/usr/bin/env python3
"""Cheapen `simp_all` calls, per site, keeping the strongest form only where needed.

`simp_all` re-simplifies the entire local context. In a proof with a large
context — strong-induction hypotheses, many `Read`/`Subtype` premises — that is
enormously more expensive than what the branch actually needs, which is usually
just to refute a constructor mismatch. Replacing it site by site with the
cheapest form that still closes the goal is the single biggest lever on this
repository's build time.

For each `simp_all` the script tries these in order and keeps the first that
type-checks:

    1. simp only [reduceCtorEq] at *    -- refutes constructor mismatches
    2. simp at *                        -- full simp set, no hypothesis pairing
    3. grind                            -- congruence closure and case analysis
    4. simp_all                         -- unchanged

Step 2 matters because `simp_all` differs from `simp at *` in more than cost: it
repeatedly re-simplifies hypotheses against each other until a fixed point, so a
branch that merely needs each hypothesis simplified once is served by `simp at *`
at a fraction of the price.

Step 3 catches the sites that genuinely need the whole context related, where the
two `simp` rungs fail outright. `grind` is stronger than `simp_all` and usually
much cheaper on those goals, but it is not cheaper than either `simp` rung, so it
sits below them rather than at the top of the ladder.

A `simp_all [lemmas]` carries its arguments down the whole ladder, becoming
`simp only [lemmas, reduceCtorEq] at *`, `simp [lemmas] at *` and
`grind [lemmas]`. Passing a definition to `grind` this way supplies its equations
locally, which is what a global `@[grind =]` would do without enlarging the
E-matching set for every other `grind` in the development.

Sites interact, so the script works by rewriting every candidate at once,
compiling, reverting exactly the sites the compiler blames, and repeating until
it converges. A file is restored untouched if any diagnostic cannot be
attributed to a rewritten line, so a failure never leaves the tree broken. It is
also restored if the rewrite fails to make the file measurably faster, since a
rung that type-checks is not necessarily an improvement.

Usage, from the repository root:

    python3 scripts/simp-opt.py BorrowCheck/BC/Proofs/Subtyping.lean [...]

Paths are relative to `lean/`. The script only edits proofs; it never changes a
statement. Always re-run `make check` afterwards: per-file type-checking does
not catch everything a full build does.
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import time

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lean")

# Cheapest first. A site only moves up a rung when the compiler blames it.
# Each entry is a template taking the site's own `simp_all` arguments.
LADDER = [
    lambda args: f"simp only [{args + ', ' if args else ''}reduceCtorEq] at *",
    lambda args: f"simp [{args}] at *" if args else "simp at *",
    lambda args: f"grind [{args}]" if args else "grind",
]

# The rewrite has to pay for itself; timings are noisy, so require a real gain.
MIN_GAIN = 0.3

# `simp_all`, with optional arguments, either as the whole tactic of a match arm
# or on a line of its own.
ARM = re.compile(r"^(\s*\|[^|]*=>\s*)simp_all(?:\s*\[([^\]]*)\])?$")
BARE = re.compile(r"^(\s*)simp_all(?:\s*\[([^\]]*)\])?$")


def check(rel: str) -> tuple[str, float]:
    t0 = time.time()
    r = subprocess.run(
        ["lake", "env", "lean", rel], cwd=ROOT, capture_output=True, text=True
    )
    return r.stdout + r.stderr, time.time() - t0


def sites(lines: list[str]) -> dict[int, tuple[str, str]]:
    """Line number (1-based) -> (prefix to keep, the site's `simp_all` arguments)."""
    found = {}
    for i, line in enumerate(lines):
        m = ARM.match(line) or BARE.match(line)
        if m:
            found[i + 1] = (m.group(1), (m.group(2) or "").strip())
    return found


def apply(lines: list[str], found: dict[int, tuple[str, str]], chosen: dict[int, str]) -> None:
    for ln, tactic in chosen.items():
        lines[ln - 1] = found[ln][0] + tactic


def claim(lines: list[str], found: dict[int, tuple[str, str]]) -> dict[int, int]:
    """Map every line a site may be blamed for to that site.

    Lean reports `unsolved goals` at the head of the enclosing tactic block, not
    at the tactic that failed to close the goal, so a site has to claim its whole
    block. Over-claiming is harmless: a rewrite is only ever accepted when the
    file compiles clean, so attribution decides which site moves up the ladder,
    never whether the result is correct.
    """
    owner = {}
    for ln in sorted(found):
        i = ln - 1
        indent = len(lines[i]) - len(lines[i].lstrip())
        owner[ln] = ln
        for j in range(i - 1, -1, -1):
            if j + 1 in found:
                break
            owner[j + 1] = ln
            if lines[j].strip() and len(lines[j]) - len(lines[j].lstrip()) < indent:
                break
    return owner


def tactic_at(found: dict[int, tuple[str, str]], ln: int, rung: int) -> str:
    args = found[ln][1]
    if rung < len(LADDER):
        return LADDER[rung](args)
    return f"simp_all [{args}]" if args else "simp_all"


def run(rel: str) -> None:
    path = os.path.join(ROOT, rel)
    original = open(path, encoding="utf-8").read()
    lines = original.split("\n")
    found = sites(lines)
    if not found:
        print(f"--  {rel}: no `simp_all`")
        return

    baseline_out, t_before = check(rel)
    if baseline_out.strip():
        print(f"--  {rel}: does not type-check before the rewrite; skipped")
        return

    # Start every site at the cheapest rung, then push failing sites up.
    rung = {ln: 0 for ln in found}
    chosen = {ln: tactic_at(found, ln, 0) for ln in found}
    owner = claim(lines, found)

    for _ in range(20):
        apply(lines, found, chosen)
        open(path, "w", encoding="utf-8").write("\n".join(lines))
        out, _ = check(rel)
        if not out.strip():
            break

        blamed, unattributable = set(), False
        for m in re.finditer(
            r"^" + re.escape(rel) + r":(\d+):\d+: (?:error|warning)", out, re.M
        ):
            ln = int(m.group(1))
            if ln in owner:
                blamed.add(owner[ln])
            else:
                unattributable = True
        if unattributable or not blamed:
            open(path, "w", encoding="utf-8").write(original)
            print(f"REVERTED {rel}: unattributable diagnostics")
            print("\n".join(out.strip().split("\n")[:3]))
            return

        for ln in blamed:
            rung[ln] += 1
            chosen[ln] = tactic_at(found, ln, rung[ln])
    else:
        open(path, "w", encoding="utf-8").write(original)
        print(f"REVERTED {rel}: did not converge")
        return

    _, t_after = check(rel)
    if t_after + MIN_GAIN > t_before:
        open(path, "w", encoding="utf-8").write(original)
        print(f"--  {rel}: no gain ({t_before:.1f}s -> {t_after:.1f}s); reverted")
        return

    tally = {}
    for ln in found:
        tally[chosen[ln]] = tally.get(chosen[ln], 0) + 1
    detail = ", ".join(f"{n}x `{t}`" for t, n in sorted(tally.items()))
    print(f"OK  {rel}: {t_before:.1f}s -> {t_after:.1f}s  ({detail})")


def main() -> int:
    if len(sys.argv) < 2:
        print(__doc__)
        return 2
    for rel in sys.argv[1:]:
        run(rel)
    return 0


if __name__ == "__main__":
    sys.exit(main())
