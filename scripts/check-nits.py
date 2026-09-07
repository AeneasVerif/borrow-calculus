#!/usr/bin/env python3
"""Detect (and optionally fix) small hygiene problems across the repository.

This is deliberately broader than any single rule: it is the place to add a check
whenever a class of nit turns out to recur. Each check has a name, a severity and
an optional fixer.

  * ERROR checks fail the run (exit status 1). They cover things that are always
    wrong: development-process residue left in tracked files, forbidden proof
    constructs, and the reference describing the mechanization.
  * WARN checks are reported but do not fail. They cover style preferences that
    the tree does not yet satisfy everywhere.

Usage:

    python3 scripts/check-nits.py            # report
    python3 scripts/check-nits.py --fix      # apply the automatic fixes
    python3 scripts/check-nits.py --list     # list the checks and exit

A line may be exempted by appending a `nit-ok: <check>` comment, or permanently by
adding a `<path>:<check>` line to `scripts/check-nits-allow.txt`.
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ALLOW = os.path.join(ROOT, "scripts", "check-nits-allow.txt")

# Files we never inspect: generated output, drafts, and vendored dependencies.
EXCLUDE_PREFIXES = ("lean/.lake/", "doc/draft/", "lean/documents/")


def tracked_files() -> list[str]:
    """Every tracked file, so untracked scratch is never reported."""
    out = subprocess.run(
        ["git", "ls-files"], cwd=ROOT, capture_output=True, text=True, check=True
    ).stdout.split()
    return [f for f in out if not f.startswith(EXCLUDE_PREFIXES)]


def load_allow() -> set[str]:
    if not os.path.exists(ALLOW):
        return set()
    entries = set()
    with open(ALLOW, encoding="utf-8") as fh:
        for line in fh:
            line = line.split("#", 1)[0].strip()
            if line:
                entries.add(line)
    return entries


# ── Checks ────────────────────────────────────────────────────────────────────
#
# A check is a dict with:
#   name      identifier, used in the allow-list and in `nit-ok:` comments
#   severity  "error" or "warn"
#   suffixes  file extensions it applies to (None = all)
#   paths     optional path prefix restriction
#   line      predicate on a line, returning a message or None
#   fix       optional line rewriter used by --fix
#   whole     optional whole-file check, yielding (lineno, message)

DEV_HISTORY_ANYCASE = re.compile(
    r"\b(?:wave\s+\d+|wave\s+[A-D]\b|pre-wave|blocker witness)", re.IGNORECASE
)
# All-caps markers only: matching these case-insensitively would flag ordinary
# prose such as "already resolved paths".
DEV_HISTORY_MARKER = re.compile(r"\b(?:RESOLVED|KNOWN GAP|REVIEW FIX|SUPERSEDED)\b")
DATE = re.compile(r"\b20\d\d-\d\d-\d\d\b")
SORRY_ID = re.compile(r"(?<![A-Za-z0-9_])S[1-9](?![A-Za-z0-9_])")
SCRATCH_PATH = re.compile(r"\breports/|\blean/witness\b|\bwitness/[A-Z]")
MECHANIZATION = re.compile(r"mechani[sz]ation|mechani[sz]ed", re.IGNORECASE)
FORBIDDEN = re.compile(
    r"(?<![A-Za-z0-9_])native_decide(?![A-Za-z0-9_])"
    r"|^\s*axiom\s|@\[implemented_by"
)
SORRY = re.compile(r"(?<![A-Za-z0-9_])sorry(?![A-Za-z0-9_])")
COMMENT_LINE = re.compile(r"^[\s·.|)\[\]]*(--|/-|///)")

CHECKS = [
    {
        "name": "double-space",
        "severity": "error",
        "suffixes": (".lean", ".typ", ".py", ".md"),
        "line": lambda s: (
            "two spaces after a period; use one"  # nit-ok: double-space
            if re.search(r"\.  (?=[^ ])", s)  # nit-ok: double-space
            else None
        ),
        "fix": lambda s: re.sub(r"\.  (?=[^ ])", ". ", s),  # nit-ok: double-space
    },
    {
        "name": "trailing-whitespace",
        "severity": "error",
        "suffixes": None,
        "line": lambda s: "trailing whitespace" if s != s.rstrip() else None,
        "fix": lambda s: s.rstrip(),
    },
    {
        "name": "tab",
        "severity": "error",
        "suffixes": (".lean", ".typ", ".py"),
        "line": lambda s: "tab character" if "\t" in s else None,
        "fix": lambda s: s.expandtabs(2),
    },
    {
        "name": "scratch-reference",
        "severity": "error",
        "suffixes": (".lean", ".typ"),
        "line": lambda s: (
            "reference to a scratch directory that is not part of the repository"
            if SCRATCH_PATH.search(s)
            else None
        ),
    },
    {
        "name": "dev-history",
        "severity": "error",
        "suffixes": (".lean", ".typ"),
        "line": lambda s: (
            "development-process narration; describe the design, not how it was reached"
            if DEV_HISTORY_ANYCASE.search(s) or DEV_HISTORY_MARKER.search(s) or DATE.search(s)
            else None
        ),
    },
    {
        "name": "sorry-id",
        "severity": "error",
        "suffixes": (".lean",),
        "line": lambda s: (
            "reference to a `sorry` bookkeeping identifier"
            if s.lstrip().startswith(("--", "/-", "///")) and SORRY_ID.search(s)
            else None
        ),
    },
    {
        "name": "forbidden-construct",
        "severity": "error",
        "suffixes": (".lean",),
        "paths": ("lean/BorrowCheck/",),
        "line": lambda s: (
            "forbidden construct (axiom / native_decide / implemented_by)"
            if FORBIDDEN.search(s)
            else None
        ),
    },
    {
        "name": "mechanization-in-reference",
        "severity": "error",
        "suffixes": (".typ",),
        "paths": ("doc/",),
        "line": lambda s: (
            "the reference should not describe the mechanization; put the note in "
            "the Lean, phrased as a difference from the reference"
            if MECHANIZATION.search(s)
            else None
        ),
    },
    {
        "name": "long-line",
        "severity": "warn",
        "suffixes": (".lean",),
        "line": lambda s: f"line is {len(s)} columns" if len(s) > 120 else None,
    },
]


def sorry_findings(path: str, text: str) -> list[tuple[int, str, str, str]]:
    """Locate every `sorry` term and classify it as documented or not.

    A `sorry` is *documented* when the run of comment lines directly above it
    mentions `TODO(`. `.github/copilot-instructions.md` requires a documented
    `sorry` rather than a silently weakened statement, so a documented one is
    only a warning; an undocumented one stays an error. Occurrences inside a
    line comment, a docstring or a block comment are prose and are ignored.
    """
    if not path.startswith("lean/BorrowCheck/") or not path.endswith(".lean"):
        return []
    lines = text.split("\n")

    # Mark the lines that lie inside a `/- ... -/` (or `/-- ... -/`) block.
    in_block = [False] * len(lines)
    depth = 0
    for i, line in enumerate(lines):
        opens, closes = line.count("/-"), line.count("-/")
        in_block[i] = depth > 0 or (opens > 0 and closes < opens) or opens > 0
        depth += opens - closes
        depth = max(depth, 0)

    def is_comment(i: int) -> bool:
        return in_block[i] or COMMENT_LINE.match(lines[i]) is not None

    found = []
    for i, line in enumerate(lines):
        if is_comment(i) or not SORRY.search(line):
            continue
        j, documented = i - 1, False
        while j >= 0 and is_comment(j):
            if "TODO(" in lines[j]:
                documented = True
                break
            j -= 1
        if documented:
            found.append((i + 1, "documented-sorry", "warning",
                          "`sorry` left deliberately, with a TODO explaining it"))
        else:
            found.append((i + 1, "undocumented-sorry", "error",
                          "`sorry` without a preceding TODO(...) comment saying "
                          "what is missing and what would supply it"))
    return found


def whole_file_checks(path: str, text: str) -> list[tuple[int, str, str]]:
    """Checks that look at the file as a whole rather than line by line."""
    found = []
    if text and not text.endswith("\n"):
        found.append((len(text.split("\n")), "final-newline", "no newline at end of file"))
    return found


def applies(check: dict, path: str) -> bool:
    if check["suffixes"] is not None and not path.endswith(check["suffixes"]):
        return False
    if check.get("paths") and not path.startswith(check["paths"]):
        return False
    return True


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--fix", action="store_true", help="apply the automatic fixes")
    ap.add_argument("--list", action="store_true", help="list the checks and exit")
    args = ap.parse_args()

    if args.list:
        print("check-nits: available checks\n")
        for c in CHECKS:
            fixable = " (fixable)" if c.get("fix") else ""
            print(f"  {c['severity']:<5}  {c['name']}{fixable}")
        print(f"  error  final-newline (fixable)")
        print(f"  error  undocumented-sorry")
        print(f"  warn   documented-sorry")
        return 0

    allow = load_allow()
    errors: list[str] = []
    warnings: list[str] = []
    fixed = 0

    for path in tracked_files():
        full = os.path.join(ROOT, path)
        try:
            with open(full, encoding="utf-8") as fh:
                text = fh.read()
        except (UnicodeDecodeError, IsADirectoryError, FileNotFoundError):
            continue

        lines = text.split("\n")
        changed = False

        for i, line in enumerate(lines, start=1):
            for check in CHECKS:
                name = check["name"]
                if not applies(check, path):
                    continue
                if f"{path}:{name}" in allow or f"nit-ok: {name}" in line:
                    continue
                msg = check["line"](line)
                if msg is None:
                    continue
                if args.fix and check.get("fix"):
                    new = check["fix"](line)
                    if new != line:
                        lines[i - 1] = new
                        line = new
                        changed = True
                        fixed += 1
                        continue
                entry = f"{path}:{i}: [{name}] {msg}"
                (errors if check["severity"] == "error" else warnings).append(entry)

        for lineno, name, severity, msg in sorry_findings(path, text):
            if f"{path}:{name}" in allow:
                continue
            entry = f"{path}:{lineno}: [{name}] {msg}"
            (errors if severity == "error" else warnings).append(entry)

        for lineno, name, msg in whole_file_checks(path, text):
            if f"{path}:{name}" in allow:
                continue
            if args.fix:
                changed = True
                fixed += 1
                continue
            errors.append(f"{path}:{lineno}: [{name}] {msg}")

        if changed:
            out = "\n".join(lines)
            if not out.endswith("\n"):
                out += "\n"
            with open(full, "w", encoding="utf-8") as fh:
                fh.write(out)

    if args.fix:
        print(f"check-nits: fixed {fixed} occurrence(s)")
        return 0

    for w in warnings:
        print(f"warning: {w}")
    for e in errors:
        print(f"error: {e}")

    n_files = len(tracked_files())
    if errors:
        print(f"\ncheck-nits: {len(errors)} error(s), {len(warnings)} warning(s)")
        print("run `make lint-fix` for the automatically fixable ones")
        return 1
    print(f"check-nits: OK ({n_files} files, {len(warnings)} warning(s))")
    return 0


if __name__ == "__main__":
    sys.exit(main())
