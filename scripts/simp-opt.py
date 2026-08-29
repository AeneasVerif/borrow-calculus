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
    3. simp_all                         -- unchanged

Step 2 matters because `simp_all` differs from `simp at *` in more than cost: it
repeatedly re-simplifies hypotheses against each other until a fixed point, so a
branch that merely needs each hypothesis simplified once is served by `simp at *`
at a fraction of the price.

Sites interact, so the script works by rewriting every candidate at once,
compiling, reverting exactly the sites the compiler blames, and repeating until
it converges. A file is restored untouched if any diagnostic cannot be
attributed to a rewritten line, so a failure never leaves the tree broken.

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
LADDER = ["simp only [reduceCtorEq] at *", "simp at *"]

# `simp_all` either as the whole tactic of a match arm, or on a line of its own.
ARM = re.compile(r"^(\s*\|[^|]*=>\s*)simp_all$")
BARE = re.compile(r"^(\s*)simp_all$")


def check(rel: str) -> tuple[str, float]:
    t0 = time.time()
    r = subprocess.run(
        ["lake", "env", "lean", rel], cwd=ROOT, capture_output=True, text=True
    )
    return r.stdout + r.stderr, time.time() - t0


def sites(lines: list[str]) -> dict[int, str]:
    """Line number (1-based) -> the indentation/prefix to keep."""
    found = {}
    for i, line in enumerate(lines):
        m = ARM.match(line) or BARE.match(line)
        if m:
            found[i + 1] = m.group(1)
    return found


def apply(lines: list[str], prefix: dict[int, str], chosen: dict[int, str]) -> None:
    for ln, tactic in chosen.items():
        lines[ln - 1] = prefix[ln] + tactic


def run(rel: str) -> None:
    path = os.path.join(ROOT, rel)
    original = open(path, encoding="utf-8").read()
    lines = original.split("\n")
    prefix = sites(lines)
    if not prefix:
        print(f"--  {rel}: no `simp_all`")
        return

    baseline_out, t_before = check(rel)
    if baseline_out.strip():
        print(f"--  {rel}: does not type-check before the rewrite; skipped")
        return

    # Start every site at the cheapest rung, then push failing sites up.
    rung = {ln: 0 for ln in prefix}
    chosen = {ln: LADDER[0] for ln in prefix}

    for _ in range(20):
        apply(lines, prefix, chosen)
        open(path, "w", encoding="utf-8").write("\n".join(lines))
        out, _ = check(rel)
        if not out.strip():
            break

        blamed, unattributable = set(), False
        for m in re.finditer(
            r"^" + re.escape(rel) + r":(\d+):\d+: (?:error|warning)", out, re.M
        ):
            ln = int(m.group(1))
            if ln in prefix:
                blamed.add(ln)
            else:
                unattributable = True
        if unattributable or not blamed:
            open(path, "w", encoding="utf-8").write(original)
            print(f"REVERTED {rel}: unattributable diagnostics")
            print("\n".join(out.strip().split("\n")[:3]))
            return

        for ln in blamed:
            rung[ln] += 1
            chosen[ln] = LADDER[rung[ln]] if rung[ln] < len(LADDER) else "simp_all"
    else:
        open(path, "w", encoding="utf-8").write(original)
        print(f"REVERTED {rel}: did not converge")
        return

    _, t_after = check(rel)
    tally = {}
    for ln in prefix:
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
