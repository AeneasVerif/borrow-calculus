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

A site is a *token*, not a line: most `simp_all` calls in this development sit
inside a term (`(by simp_all [Value.childAt])`, `(by simp_all; omega)`), often
several to a line, so a line-oriented rewriter simply cannot see them. A
trailing `; omega` is absorbed into the site, which lets the ladder try bare
`omega` first and `grind` — which does its own linear arithmetic — instead of
the pair:

    1. omega                            -- when simp was only normalising
    2. simp only [reduceCtorEq] at *; omega
    3. simp [lemmas] at *; omega
    4. grind [lemmas]
    5. simp_all [lemmas]; omega         -- unchanged

Sites interact, so the script works by rewriting every candidate at once,
compiling, reverting exactly the sites the compiler blames, and repeating until
it converges. A file is restored untouched if any diagnostic cannot be
attributed to a rewritten site, so a failure never leaves the tree broken. It is
also restored if the rewrite fails to make the file measurably faster, since a
rung that type-checks is not necessarily an improvement. "Measurably" means the
median of several runs improves by at least 5% or half a second, whichever is
larger: identical runs of the same file differ by a few percent, and a single
before/after pair is easily noise.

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

# The rewrite has to pay for itself. Per-file timings vary by several percent
# between identical runs, so a single measurement cannot tell a real gain from
# noise: compare medians of repeated runs and demand a margin that clears it.
TIMING_RUNS = 3
MIN_GAIN_ABS = 0.5
MIN_GAIN_REL = 0.05

# A `simp_all` token, with optional arguments and an optional trailing `; omega`.
SITE = re.compile(
    r"simp_all(?![A-Za-z0-9_'!])[ \t]*(\[[^\]]*\])?([ \t]*;[ \t]*omega(?![A-Za-z0-9_'!]))?"
)


def check(rel: str) -> tuple[str, float]:
    t0 = time.time()
    r = subprocess.run(
        ["lake", "env", "lean", rel], cwd=ROOT, capture_output=True, text=True
    )
    return r.stdout + r.stderr, time.time() - t0


def median_time(rel: str) -> float:
    """Median wall time of several identical checks, to see past run-to-run noise."""
    ts = sorted(check(rel)[1] for _ in range(TIMING_RUNS))
    return ts[len(ts) // 2]


def sites(text: str) -> list[dict]:
    """Every `simp_all` token, with its span, arguments and `; omega` suffix."""
    found = []
    for m in SITE.finditer(text):
        args = (m.group(1) or "").strip()
        if args.startswith("["):
            args = args[1:-1].strip()
        found.append({
            "start": m.start(),
            "end": m.end(),
            "args": args,
            "omega": m.group(2) is not None,
            "line": text.count("\n", 0, m.start()) + 1,
        })
    return found


def ladder(site: dict) -> tuple[list[str], str]:
    """The rungs to try for a site, cheapest first, and its unchanged form."""
    args = site["args"]
    simp_only = f"simp only [{args + ', ' if args else ''}reduceCtorEq] at *"
    simp_at = f"simp [{args}] at *" if args else "simp at *"
    grind = f"grind [{args}]" if args else "grind"
    original = f"simp_all [{args}]" if args else "simp_all"
    if site["omega"]:
        return (["omega", f"{simp_only}; omega", f"{simp_at}; omega", grind],
                f"{original}; omega")
    return ([simp_only, simp_at, grind], original)


def render(text: str, found: list[dict], chosen: dict[int, str]) -> str:
    """Rebuild the file from the original text, splicing in the chosen tactics.

    Every rung is a single line, so splicing never moves a site to another line
    and the line numbers computed once up front stay valid.
    """
    out, cursor = [], 0
    for i, site in enumerate(found):
        out.append(text[cursor:site["start"]])
        out.append(chosen[i])
        cursor = site["end"]
    out.append(text[cursor:])
    return "".join(out)


def claim(lines: list[str], found: list[dict]) -> dict[int, list[int]]:
    """Map every line a site may be blamed for to the sites responsible.

    Lean reports `unsolved goals` at the head of the enclosing block — which for
    a term-mode `(by …)` is the surrounding `theorem … := by`, often hundreds of
    lines above — not at the tactic that failed to close the goal. A site
    therefore claims every line from the start of its top-level declaration down
    to itself, and a diagnostic blames every site at or below it in that
    declaration.

    Over-claiming is harmless: a rewrite is only ever accepted when the file
    compiles clean, so attribution decides which sites move up the ladder, never
    whether the result is correct.
    """
    owner: dict[int, list[int]] = {}
    for i, site in enumerate(found):
        start = site["line"] - 1
        for j in range(start, -1, -1):
            owner.setdefault(j + 1, []).append(i)
            stripped = lines[j].strip()
            if stripped and not lines[j][0].isspace():
                break
    return owner


def run(rel: str) -> None:
    path = os.path.join(ROOT, rel)
    original = open(path, encoding="utf-8").read()
    found = sites(original)
    if not found:
        print(f"--  {rel}: no `simp_all`")
        return

    baseline_out, _ = check(rel)
    if baseline_out.strip():
        print(f"--  {rel}: does not type-check before the rewrite; skipped")
        return
    t_before = median_time(rel)

    ladders = [ladder(s) for s in found]
    owner = claim(original.split("\n"), found)

    # Start every site at the cheapest rung, then push failing sites up.
    rung = {i: 0 for i in range(len(found))}
    chosen = {i: ladders[i][0][0] for i in range(len(found))}

    for _ in range(24):
        open(path, "w", encoding="utf-8").write(render(original, found, chosen))
        out, _ = check(rel)
        if not out.strip():
            break

        blamed, unattributable = set(), False
        for m in re.finditer(
            r"^" + re.escape(rel) + r":(\d+):\d+: (?:error|warning)", out, re.M
        ):
            ln = int(m.group(1))
            if ln in owner:
                blamed.update(owner[ln])
            else:
                unattributable = True
        if unattributable or not blamed:
            open(path, "w", encoding="utf-8").write(original)
            print(f"REVERTED {rel}: unattributable diagnostics")
            print("\n".join(out.strip().split("\n")[:3]))
            return

        for i in blamed:
            rung[i] += 1
            rungs, top = ladders[i]
            chosen[i] = rungs[rung[i]] if rung[i] < len(rungs) else top
    else:
        open(path, "w", encoding="utf-8").write(original)
        print(f"REVERTED {rel}: did not converge")
        return

    t_after = median_time(rel)
    needed = max(MIN_GAIN_ABS, MIN_GAIN_REL * t_before)
    if t_before - t_after < needed:
        open(path, "w", encoding="utf-8").write(original)
        print(f"--  {rel}: no gain ({t_before:.1f}s -> {t_after:.1f}s, "
              f"needed {needed:.1f}s); reverted")
        return

    tally = {}
    for i in range(len(found)):
        tally[chosen[i]] = tally.get(chosen[i], 0) + 1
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
