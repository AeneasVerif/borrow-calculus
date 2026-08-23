#!/usr/bin/env python3
"""Phantom-citation audit  (RULE 71, citing-side form).

A *phantom citation* is a backticked declaration name that appears in Lean
comments/docstrings but corresponds to **no declaration anywhere**.  They arise
whenever a theorem is deleted, retracted, retired or renamed and the verdicts
that cite it are not swept.  They are worse than no citation at all, because a
name in backticks reads as machine-checked.

Author-side "grep for the name when you delete it" demonstrably fails: in this
repository four phantoms, by four different authors, survived in five files and
misdirected three lanes.  This checks from the **citing** side instead,
mechanically, and needs no build.

USAGE
    python3 scripts/phantom_citations.py [ROOT ...]

    # with an authoritative declaration set (recommended: removes every
    # Mathlib/core false positive)
    python3 scripts/phantom_citations.py --decls lean/phantom-audit-decls.txt

REGENERATING THE DECLARATION SET
    Create a scratch module importing an aggregator that is green, containing:

        open Lean in
        run_cmd do
          let env <- Lean.getEnv
          let mut out : Array String := #[]
          for (n, _) in env.constants.toList do
            if !n.isInternal then out := out.push n.toString
          IO.FS.writeFile "phantom-audit-decls.txt" (String.intercalate "\\n" out.toList)

    run it with `lake env lean <module>`, then delete the module.  Without it
    the script falls back to source-regex declarations plus an external-namespace
    allowlist: noisier, but zero setup.

WHAT IT CANNOT DECIDE
    Existence is mechanical; *meaning* is not.  A phantom has at least four
    failure modes and only the first is what a deletion sweep anticipates:
      deleted             - the declaration is simply gone
      retracted-as-false  - it was withdrawn because it is FALSE
      sign-flipped        - its replacement proves the OPPOSITE
      retired-still-true  - the evidence is gone, the conclusion may stand
    The last three require reading the replacement.  The script therefore
    reports context and flags citations that support a NEGATIVE / (U+26D4)
    verdict -- those stop work and are the ones to read first -- but it issues
    no verdict of its own.
"""

import argparse
import gzip
import json
import os
import re
import sys

DEFAULT_DECLS = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                             "external-decls.txt.gz")
MANIFEST = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                        os.pardir, "lean", "lake-manifest.json")

# Names that MUST resolve if the declaration set is intact.  If any of these
# reads as a phantom the set is broken or truncated, and every count the script
# would print is meaningless -- so it refuses to print them.  This is the
# belt-and-braces against the exact failure this tool exists to catch: a check
# that silently degrades is indistinguishable from one that passes.
CANARIES = ("le_refl", "le_trans", "mem_def", "not_lt", "add_comm")

DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+|scoped\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|inductive|structure|class|opaque|axiom)\s+"
    r"([A-Za-z_][A-Za-z0-9_.'?!\u2080-\u2089]*)"
)
CTOR = re.compile(r"^\s*\|\s*([a-zA-Z_][A-Za-z0-9_'?!\u2080-\u2089]*)")
FIELD = re.compile(r"^\s{2,}([a-z][A-Za-z0-9_'?!\u2080-\u2089]*)\s*:")
TICK = re.compile(r"`([A-Za-z_][A-Za-z0-9_.'?!\u2080-\u2089]*)`")

EXTERNAL = {
    "Nat", "Int", "List", "Array", "Option", "Bool", "Prod", "Sum", "Sigma",
    "PSigma", "PProd", "PLift", "ULift", "Subtype", "Quot", "Quotient", "Eq",
    "Ne", "Iff", "And", "Or", "Not", "Exists", "Classical", "Function", "Fin",
    "Set", "Finset", "Multiset", "String", "Char", "Std", "Lean", "Batteries",
    "Mathlib", "Decidable", "Membership", "Sublist", "Perm", "Nonempty",
}

NOISE = {
    "decreasing_by", "termination_by", "native_decide", "simp_all", "omega",
    "aesop", "norm_num", "linarith", "nlinarith", "split_ifs", "subst_vars",
    "rename_i", "by_cases", "all_goals", "any_goals", "set_option",
    "maxHeartbeats", "maxRecDepth", "run_cmd", "sorryAx", "exact?", "simp?",
    "apply?", "grind", "agrind", "field_simp", "unfold_let",
    "remove_invImage_assumptions", "decreasing_tactic", "lake_env", "lean_arm",
}

NEGATIVE_MARKERS = (
    "\u26d4", "FALSE", "refut", "does not", "do not", "cannot", "never",
    "not exist", "unsatisfiable", "vacuous", "declin", "impossible",
    "counterexample", "RETRACT", "RETIRE", "unprovable", "withdraw",
    "is false", "not hold", "no reader", "reads nothing",
)

# An *obituary* is a line that announces the name's own non-existence:
#   /-! ### RETIRED - `foo` ... -/      or   "`foo`, which is retired"
# That is correct usage, not a phantom, and must not be reported as one --
# otherwise the audit punishes exactly the discipline it is trying to enforce.
OBITUARY_MARKERS = (
    "RETIRED", "RETRACTED", "retired", "retracted", "PARKED", "parked",
    "superseded", "SUPERSEDED", "no longer exists", "DOES NOT EXIST",
    "does not exist", "deleted", "DELETED", "withdrawn", "is gone",
    "git`:", "`git`", "(git:", "CITATION CORRECTED", "was once believed",
)


def lean_files(roots):
    for root in roots:
        if os.path.isfile(root):
            yield root
            continue
        for dp, _, fs in os.walk(root):
            for f in sorted(fs):
                if f.endswith(".lean"):
                    yield os.path.join(dp, f)


def collect_declarations(roots):
    names = set()
    for path in lean_files(roots):
        with open(path, encoding="utf-8", errors="replace") as fh:
            for line in fh:
                for rx in (DECL, CTOR, FIELD):
                    m = rx.match(line)
                    if m:
                        full = m.group(1)
                        names.add(full)
                        names.add(full.split(".")[-1])
    return names


def comment_citations(path):
    """Backticked names occurring inside comments/docstrings only.

    Lean code uses backticks for name quotation, so scanning code too would
    produce spurious hits in metaprogramming files such as RustGen/ToRust.lean.
    """
    out = []
    depth = 0
    with open(path, encoding="utf-8", errors="replace") as fh:
        for lineno, line in enumerate(fh, 1):
            rest, text = line, ""
            while rest:
                if depth == 0:
                    i, j = rest.find("/-"), rest.find("--")
                    if j != -1 and (i == -1 or j < i):
                        text += rest[j:]
                        break
                    if i == -1:
                        break
                    depth += 1
                    rest = rest[i + 2:]
                else:
                    o, c = rest.find("/-"), rest.find("-/")
                    if c == -1:
                        text += rest
                        break
                    if o != -1 and o < c:
                        depth += 1
                        text += rest[:o + 2]
                        rest = rest[o + 2:]
                        continue
                    depth -= 1
                    text += rest[:c]
                    rest = rest[c + 2:]
            for nm in TICK.findall(text):
                out.append((lineno, nm, line.rstrip("\n")))
    # Attach a +/-2 line window: a verdict ("... is RETRACTED AND FALSE") often
    # spans lines, and judging obituary-vs-citation from a single line
    # misclassifies exactly the well-documented cases.
    src = open(path, encoding="utf-8", errors="replace").read().splitlines()
    return [(ln, nm, line, "\n".join(src[max(0, ln - 3):ln + 2])) for ln, nm, line in out]


def declaration_shaped(name):
    base = name.split(".")[-1]
    if not base or base in NOISE or name in NOISE:
        return False
    # A leading underscore is docstring shorthand for a shared prefix
    # (`composeHeader_isSome_of_...` abbreviated to `_isSome_of_...`), not a
    # citation.  Real declarations in this project never start with `_`.
    if base.startswith("_") or name.startswith("_"):
        return False
    if not base[0].islower():
        return False
    return "_" in base or base.endswith("?") or base.endswith("!")


def mathlib_rev():
    """The pinned Mathlib revision, so a moved pin invalidates the set."""
    try:
        with open(MANIFEST, encoding="utf-8") as fh:
            for pkg in json.load(fh).get("packages", []):
                if pkg.get("name") == "mathlib":
                    return pkg.get("rev", "?")
    except Exception:
        pass
    return "?"


def compact(raw_path, out_path):
    """Losslessly shrink a raw environment dump for committing.

    ⭐ **Why this cannot silently weaken the audit.**  Only base names matching
    `declaration_shaped` are kept -- and the query side applies the *identical*
    predicate before looking anything up, so a name that is dropped here is a
    name that is never queried.  The filter is therefore lossless *for this
    script* by construction, not by luck.  Do not relax one side without the
    other.
    """
    kept = set()
    with open(raw_path, encoding="utf-8", errors="replace") as fh:
        for line in fh:
            n = line.strip()
            if not n:
                continue
            base = n.split(".")[-1]
            if declaration_shaped(base):
                kept.add(base)
    body = "\n".join(sorted(kept))
    with gzip.open(out_path, "wt", encoding="utf-8") as fh:
        fh.write(f"# mathlib-rev: {mathlib_rev()}\n")
        fh.write(f"# names: {len(kept)}\n")
        fh.write(body + "\n")
    print(f"wrote {out_path}: {len(kept)} citation-shaped names "
          f"(mathlib-rev {mathlib_rev()})")


def load_decls(path):
    """Load the committed set.  Returns (names, recorded_rev)."""
    names, rev = set(), None
    opener = gzip.open if path.endswith(".gz") else open
    with opener(path, "rt", encoding="utf-8", errors="replace") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            if line.startswith("#"):
                if line.startswith("# mathlib-rev:"):
                    rev = line.split(":", 1)[1].strip()
                continue
            names.add(line)
    return names, rev


def die(msg):
    sys.stderr.write("\n".join([
        "",
        "=" * 72,
        "PHANTOM-CITATION AUDIT REFUSED TO RUN",
        "=" * 72,
        msg,
        "",
        "This check does not degrade silently: a run against a partial",
        "declaration set reports far MORE phantoms than a correct one, and the",
        "output is indistinguishable from a good run.  Fix the input, or pass",
        "--allow-degraded to acknowledge that the numbers are not comparable.",
        "",
    ]) + "\n")
    sys.exit(2)


def main():
    ap = argparse.ArgumentParser(add_help=True)
    ap.add_argument("roots", nargs="*", default=["lean/BorrowCheck"])
    ap.add_argument("--decls", default=DEFAULT_DECLS,
                    help="committed external declaration set (default: %(default)s)")
    ap.add_argument("--sources", default="lean/BorrowCheck")
    ap.add_argument("--quiet", action="store_true",
                    help="one line per phantom, no source context")
    ap.add_argument("--allow-degraded", action="store_true",
                    help="run without the external set; counts are NOT comparable")
    ap.add_argument("--compact", nargs=2, metavar=("RAW", "OUT"),
                    help="compact a raw environment dump into the committed set")
    args = ap.parse_args()

    if args.compact:
        compact(*args.compact)
        return 0

    known = collect_declarations([args.sources])
    authoritative = False

    if not os.path.exists(args.decls):
        if not args.allow_degraded:
            die(f"missing declaration set: {args.decls}\n"
                f"Regenerate it with:  make lean-citations-refresh")
        sys.stderr.write(f"WARNING: running DEGRADED (no {args.decls}); "
                         f"counts are not comparable.\n")
    else:
        external, rev = load_decls(args.decls)
        current = mathlib_rev()
        if rev and current != "?" and rev != current:
            if not args.allow_degraded:
                die(f"declaration set is STALE.\n"
                    f"  recorded mathlib-rev: {rev}\n"
                    f"  current  mathlib-rev: {current}\n"
                    f"Regenerate it with:  make lean-citations-refresh")
            sys.stderr.write("WARNING: stale declaration set.\n")
        known |= external
        missing = [c for c in CANARIES if c not in known]
        if missing and not args.allow_degraded:
            die(f"declaration set failed its self-test: {missing} not found.\n"
                f"The set is truncated or corrupt; every count would be inflated.\n"
                f"Regenerate it with:  make lean-citations-refresh")
        authoritative = True

    by_name = {}
    for path in lean_files(args.roots):
        for lineno, name, line, window in comment_citations(path):
            if not declaration_shaped(name):
                continue
            if name in known or name.split(".")[-1] in known:
                continue
            if not authoritative and name.split(".")[0] in EXTERNAL:
                continue
            obituary = any(m in window for m in OBITUARY_MARKERS)
            negative = (not obituary) and any(m in line for m in NEGATIVE_MARKERS)
            by_name.setdefault(name, []).append(
                (path, lineno, negative, obituary, line.strip()))

    # A name whose every mention is an obituary is correctly documented.
    live = {n: h for n, h in by_name.items() if any(not x[3] for x in h)}
    obit_only = len(by_name) - len(live)
    neg = [n for n, hits in live.items() if any(h[2] for h in hits)]
    src = ("authoritative: project sources + committed Mathlib/core set"
           if authoritative else "DEGRADED: source regex + allowlist only")
    print("# phantom-citation audit (RULE 71, citing-side)")
    print(f"# declaration set: {len(known)} names [{src}]")
    print(f"# distinct phantom names: {len(by_name)}  "
          f"({obit_only} are obituaries only -- correctly documented, not reported)")
    print(f"# LIVE phantoms: {len(live)}   "
          f"of which supporting a NEGATIVE/blocking verdict: {len(neg)}\n")
    for name in sorted(live, key=lambda n: (not any(h[2] for h in live[n]), n)):
        hits = [h for h in live[name] if not h[3]]
        flag = "NEG!" if any(h[2] for h in hits) else "    "
        print(f"{flag}  {name}   ({len(hits)} site(s))")
        if args.quiet:
            continue
        for path, lineno, _, _, line in hits:
            print(f"        {path}:{lineno}")
            print(f"          | {line[:140]}")
    return 1 if live else 0


if __name__ == "__main__":
    sys.exit(main())
