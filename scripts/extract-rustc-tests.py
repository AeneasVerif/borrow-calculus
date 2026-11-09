#!/usr/bin/env python3
"""Extract the borrow-checking tests of rustc into `lean/BorrowCheck/Tests/`.

The tests are the `.rs` files of `tests/ui/borrowck` and `tests/ui/nll` of
rust-lang/rust, at the commit of the toolchain of the pinned Charon
(`extractor/rust-toolchain.toml`). A test is *positive* when its annotations
mark it as accepted by the borrow-checker (`check-pass`, `build-pass`,
`run-pass`, or `build-fail`, `run-fail`, `run-crash`, failing after it) in one
of its revisions, whatever the borrow-checker of the revision (NLL, or Polonius legacy
or next with `-Zpolonius=legacy|next`); otherwise a UI test is expected to fail
(compiletest's default). As a check, rustc is run on the accepted revisions.
The positive tests are extracted with `bc-extract` into
`lean/BorrowCheck/Tests/<Path>/` (`Crate.lean`, `Proofs.lean`, `BorrowChecks.lean`;
`<Path>` follows the folders of rustc, e.g. `Nll/Polonius/Issue123`;
the borrow-checking proof is left to do, and `Proofs.lean` is never
overwritten; `BorrowChecks.lean` checks the axioms once the proofs are done),
and the report is printed and written
to `lean/BorrowCheck/Tests/extraction.md`.

Usage: python3 scripts/extract-rustc-tests.py [--jobs N] [--only SUBSTRING]
       [--reclassify] [--classify-only] [--report-only]

`--classify-only` prints the positive tests, without extracting nor writing
anything. When the crate of an extracted test changes, its proofs are reset to
the stub and the previous ones kept in `Proofs.lean.old`. `--report-only` extracts into a temporary directory and writes only
the report, printing the test folders a real run would add, update or remove.

Requires `make setup-charon extractor`.
"""

import argparse
import concurrent.futures
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXTRACTOR = ROOT / "extractor"
BC_EXTRACT = EXTRACTOR / "target" / "release" / "bc-extract"
RUST_DIR = EXTRACTOR / "rust"
CACHE = EXTRACTOR / "rustc-tests-cache.json"
TESTS = ROOT / "lean" / "BorrowCheck" / "Tests"
SUITES = ["tests/ui/borrowck", "tests/ui/nll"]
CHECKERS = ["nll", "polonius-legacy", "polonius-next"]
# the pass modes in which the borrow-checker accepts the test (`build-fail`,
# `run-fail`, `run-crash`: the test fails after the borrow-checker)
PASS = ("check-pass", "build-pass", "run-pass", "build-fail", "run-fail", "run-crash")
CACHE_VERSION = 2


def toolchain():
    text = (EXTRACTOR / "rust-toolchain.toml").read_text()
    return re.search(r'channel\s*=\s*"([^"]+)"', text).group(1)


def rustc_commit(tc):
    out = subprocess.run(["rustc", f"+{tc}", "-vV"], capture_output=True, text=True, check=True)
    return re.search(r"commit-hash: (\w+)", out.stdout).group(1)


def charon_pin():
    lines = (EXTRACTOR / "charon-pin").read_text().splitlines()
    return [l for l in lines if l and not l.startswith("#")][0].strip()


def checkout(commit):
    """A sparse checkout of the test suites of rust-lang/rust at `commit`."""
    if not (RUST_DIR / ".git").exists():
        RUST_DIR.mkdir(parents=True, exist_ok=True)
        run = lambda *a: subprocess.run(["git", *a], cwd=RUST_DIR, check=True)
        run("init", "-q")
        run("remote", "add", "origin", "https://github.com/rust-lang/rust.git")
        run("sparse-checkout", "set", *SUITES)
    head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=RUST_DIR, capture_output=True, text=True)
    if head.stdout.strip() != commit:
        subprocess.run(["git", "fetch", "-q", "--depth", "1", "--filter=blob:none", "origin", commit],
                       cwd=RUST_DIR, check=True)
        subprocess.run(["git", "checkout", "-q", "FETCH_HEAD"], cwd=RUST_DIR, check=True)


# ---------------------------------------------------------------------------
# Directives

DIRECTIVE = re.compile(r"^\s*//@\s*(?:\[([\w,\s-]+)\])?\s*([\w-]+)\s*(?::\s*(.*))?$")


def directives(path):
    """The `//@` directives: a list of (revisions or None, name, value)."""
    out = []
    for line in path.read_text(errors="replace").splitlines():
        m = DIRECTIVE.match(line)
        if m:
            revs = [r.strip() for r in m.group(1).split(",")] if m.group(1) else None
            out.append((revs, m.group(2), (m.group(3) or "").strip()))
    return out


def checker(flags):
    """The borrow-checker of a revision, from its flags."""
    m = re.search(r"-Z\s*polonius(?:=(\w+))?", " ".join(flags))
    if not m or m.group(1) == "off":
        return "nll"
    return "polonius-legacy" if m.group(1) == "legacy" else "polonius-next"


def test_config(path):
    ds = directives(path)
    revisions = []
    for revs, name, value in ds:
        if name == "revisions" and revs is None:
            revisions = value.split()
    configs = []
    for rev in revisions or [None]:
        flags, edition = [], None
        for revs, name, value in ds:
            if revs is not None and rev not in revs:
                continue
            if name == "compile-flags":
                flags += value.split()
            elif name == "edition":
                # a range `2015..2021` of editions: its lower bound
                edition = value.split("..")[0].strip()
        accepted = any(name in PASS and (revs is None or rev in revs) for revs, name, _ in ds)
        if rev is not None:
            flags += ["--cfg", rev]
        if edition:
            flags += [f"--edition={edition}"]
        configs.append({"revision": rev, "flags": flags, "checker": checker(flags),
                        "accepted": accepted})
    aux = any(name in ("aux-build", "aux-crate", "aux-bin", "proc-macro") for _, name, _ in ds)
    known_bug = any(name == "known-bug" for _, name, _ in ds)
    return configs, aux, known_bug


# ---------------------------------------------------------------------------
# Classification

TIMEOUT = 300


def rustc_accepts(tc, path, flags):
    """Whether this rustc accepts a revision: `True`, `False`, or `None` on a
    timeout."""
    with tempfile.TemporaryDirectory() as d:
        try:
            r = subprocess.run(
                ["rustc", f"+{tc}", "--emit=metadata", "--out-dir", d, "-Awarnings", str(path),
                 *flags],
                capture_output=True, text=True, cwd=path.parent, timeout=TIMEOUT)
        except subprocess.TimeoutExpired:
            return None
        return r.returncode == 0


def classify(tc, rel):
    """The revisions of a test, with their borrow-checker and whether they are
    marked accepted; rustc is run on the accepted ones (`rustc_ok`)."""
    path = RUST_DIR / rel
    configs, aux, known_bug = test_config(path)
    result = {"aux": aux, "known_bug": known_bug, "revisions": []}
    for c in configs:
        ok = rustc_accepts(tc, path, c["flags"]) if c["accepted"] and not aux else None
        result["revisions"].append({**c, "rustc_ok": ok})
    return result


# ---------------------------------------------------------------------------
# Extraction

def test_path(rel):
    """The folder of a test under `Tests/`, following the folders of rustc:
    `tests/ui/nll/polonius/issue-123.rs` ↦ `["Nll", "Polonius", "Issue123"]`
    (each part camel-cased into a Lean module name, `T_`-prefixed if it starts
    with a digit)."""
    camel = lambda s: "".join(w[:1].upper() + w[1:] for w in re.split(r"[^A-Za-z0-9]+", s) if w)
    parts = [camel(p) for p in Path(rel).with_suffix("").parts[2:]]
    return [p if p[:1].isalpha() else "T_" + p for p in parts]


def local_functions(crate_text):
    """The names of the functions with a body of a crate, in order."""
    body = crate_text[crate_text.index("\ncrate "):]
    return re.findall(r"^  fn ([^<(\s]+)", body, re.M)


def proofs_file(module, has_ext, funs):
    """The proofs to do: one theorem per function, assembled by `borrowChecks'`."""
    if has_ext:
        D, ext, h, app = "(decls ext)", "(ext : Externals) ", " h", " ext"
    else:
        D, ext, h, app = "decls", "", "", ""
    lemma = lambda f: "borrowChecks_" + f.strip("«»") + "'"
    hwf = "(h : ext.WellFormed) " if has_ext else ""
    hbc = "(h_wf : ext.WellFormed) (h : ext.BorrowChecks) " if has_ext else ""
    out = ["-- the proofs grow with the size of the crate",
           "set_option maxHeartbeats 4000000 in",
           f"theorem wellFormed' {ext}{hwf}: {D}.WellFormed := by",
           f"  bc_wf{h}", ""]
    for f in funs:
        out += ["set_option maxHeartbeats 4000000 in",
                f"theorem {lemma(f)} {ext}:",
                f"    ∀ hwf : Fn.{f}.WellFormed {D}, Fn.{f}.BorrowChecks {D} hwf := by",
                "  bc_function",
                f"  -- TODO(rustc-tests): prove that `{f.strip('«»')}` borrow-checks",
                "  sorry", ""]
    # the well-formedness of the declarations: `wellFormed'`
    using = ["wellFormed' ext h_wf" if has_ext else "wellFormed'"] + [lemma(f) + app for f in funs]
    using = " using " + ", ".join(using)
    sep = ":\n    " if has_ext else ": "
    out += [f"theorem borrowChecks' {ext}{hbc}{sep}{D}.BorrowChecks := by",
            f"  bc_borrow_checks{h}{using}"]
    body = "\n".join(out)
    # the names of the items under a path (`impl_Index_for_Test__index`)
    lint = ("-- names of Rust items joined with `__`\n"
            "set_option linter.style.nameCheck false\n\n"
            if any("__" in lemma(f) for f in funs) else "")
    return f"""import {module}.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace {module}

open BorrowCheck.BC.Tactics

{lint}{body}

end {module}
"""


def function_counts(crate, proofs):
    """The number of functions of an extracted crate (the external
    declarations, intrinsics and globals excluded), and the number of
    those proved (their theorem `borrowChecks_f'` has no `TODO`; all or none
    while the proof is a single theorem), from the texts of `Crate.lean` and
    `Proofs.lean`."""
    funs = local_functions(crate)
    if "theorem borrowChecks_" not in proofs:
        return len(funs), 0 if "TODO(rustc-tests)" in proofs else len(funs)
    blocks = re.split(r"(?=^(?:set_option [^\n]*\n)?theorem )", proofs, flags=re.M)
    proved = sum(1 for b in blocks if re.match(r"(?:set_option [^\n]*\n)?theorem borrowChecks_\S+'", b)
                 and "TODO(rustc-tests)" not in b)
    return len(funs), proved


def axioms_guard(module, thm):
    return f"""
/--
info: '{module}.{thm}' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms {thm}
"""


def borrow_checks_file(module, rel, has_ext, proved):
    if has_ext:
        thms = """theorem wellFormed (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed :=
  wellFormed' ext h

theorem borrowChecks (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks :=
  borrowChecks' ext h_wf h
"""
    else:
        thms = """theorem wellFormed : decls.WellFormed := wellFormed'

theorem borrowChecks : decls.BorrowChecks := borrowChecks'
"""
    guards = axioms_guard(module, "wellFormed") + axioms_guard(module, "borrowChecks") if proved else ""
    return f"""/-
  The crate of `Crate.lean`, extracted from the rustc test `{rel}`, is well
  formed and borrow-checks.
-/
import {module}.Proofs

namespace {module}

{thms}{guards}
end {module}
"""


def extract(rel, config, commit, report_only=False):
    """Extract a positive test with its first accepted revision: `(id, None,
    None, change)`, or `(None, error codes, number of functions, None)` when
    unsupported; `change` is `added`, `updated` or `unchanged` (the crate
    compared with the existing `Crate.lean`). With `report_only`, nothing is
    written."""
    parts = test_path(rel)
    tid = "/".join(parts)
    module = "BorrowCheck.Tests." + ".".join(parts)
    d = TESTS.joinpath(*parts)
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp) / "Crate.lean"
        r = subprocess.run(
            [str(BC_EXTRACT), str(RUST_DIR / rel), "--name", module, "--out", str(out),
             "--source-url", f"https://github.com/rust-lang/rust/blob/{commit}/{rel}",
             "--", *config["flags"]],
            capture_output=True, text=True, timeout=600)
        if r.returncode != 0:
            codes = sorted(set(re.findall(r"error\[(BCX-\d+ [\w-]+)\]", r.stderr)))
            n = re.search(r"^info: (\d+) functions", r.stderr, re.M)
            return None, codes or ["BCX-023 charon-error"], int(n.group(1)) if n else None, None
        text = out.read_text()
    old = d / "Crate.lean"
    change = "added" if not old.exists() else "unchanged" if old.read_text() == text else "updated"
    if report_only:
        return tid, None, None, (change, text)
    d.mkdir(parents=True, exist_ok=True)
    (d / "Crate.lean").write_text(text)
    has_ext = re.search(r"^\s*external ", text, re.M) is not None
    # the proofs of a changed crate are reset to the stub, the previous ones kept
    # aside (`Proofs.lean.old`, not a Lean module) as a starting point
    if change == "updated" and (d / "Proofs.lean").exists():
        (d / "Proofs.lean").rename(d / "Proofs.lean.old")
    if not (d / "Proofs.lean").exists():
        (d / "Proofs.lean").write_text(proofs_file(module, has_ext, local_functions(text)))
    proved = "TODO(rustc-tests)" not in (d / "Proofs.lean").read_text()
    (d / "BorrowChecks.lean").write_text(borrow_checks_file(module, rel, has_ext, proved))
    return tid, None, None, (change, text)


# ---------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=os.cpu_count())
    ap.add_argument("--only", default="")
    ap.add_argument("--reclassify", action="store_true")
    ap.add_argument("--classify-only", action="store_true")
    ap.add_argument("--report-only", action="store_true",
                    help="extract into a temporary directory: write only extraction.md, and "
                         "list the test folders a real run would add, update or remove")
    args = ap.parse_args()

    tc = toolchain()
    commit = rustc_commit(tc)
    checkout(commit)
    rels = sorted(str(p.relative_to(RUST_DIR)) for s in SUITES for p in (RUST_DIR / s).rglob("*.rs")
                  if "auxiliary" not in p.parts and args.only in str(p))

    cache = {} if args.reclassify or not CACHE.exists() else json.loads(CACHE.read_text())
    if cache.get("commit") != commit or cache.get("version") != CACHE_VERSION:
        cache = {"commit": commit, "version": CACHE_VERSION, "tests": {}}
    todo = [r for r in rels if r not in cache["tests"]]
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as ex:
        for i, (rel, res) in enumerate(zip(todo, ex.map(lambda r: classify(tc, r), todo))):
            cache["tests"][rel] = res
            if i % 50 == 49:
                CACHE.write_text(json.dumps(cache, indent=1))
    CACHE.write_text(json.dumps(cache, indent=1))

    if args.classify_only:
        for rel in rels:
            c = cache["tests"][rel]
            acc = [rv for rv in c["revisions"] if rv["accepted"]]
            if acc and not c["aux"]:
                ok = any(rv["rustc_ok"] for rv in acc)
                print(("positive " if ok else "positive, rejected by this rustc ") + rel)
        return

    rows = []
    def work(rel):
        c = cache["tests"][rel]
        acc = [rv for rv in c["revisions"] if rv["accepted"]]
        checkers = sorted({rv["checker"] for rv in acc}, key=CHECKERS.index)
        revs = [rv["revision"] for rv in c["revisions"] if rv["revision"]]
        if c["aux"]:
            return rel, revs, checkers, "auxiliary crates (not extracted)", None, c["known_bug"], None
        if not acc:
            return rel, revs, checkers, "marked rejected", None, c["known_bug"], None
        ok = [rv for rv in acc if rv["rustc_ok"]]
        if not ok:
            return rel, revs, checkers, "marked accepted, rejected by this rustc", None, c["known_bug"], None
        tid, codes, n_unsupported, change = extract(rel, ok[0], commit, args.report_only)
        funs = None
        if tid:
            d = TESTS.joinpath(*test_path(rel))
            module = "BorrowCheck.Tests." + ".".join(test_path(rel))
            crate = change[1]
            proofs = d / "Proofs.lean"
            proofs = proofs.read_text() if proofs.exists() else proofs_file(
                module, re.search(r"^\s*external ", crate, re.M) is not None, local_functions(crate))
            done = "TODO(rustc-tests)" not in proofs
            status = f"extracted (`{tid}`)" + (", proved" if done else "")
            funs = function_counts(crate, proofs)
            changes[change[0]].append((tid, done))
        else:
            status = "unsupported: " + ", ".join(codes)
            funs = (n_unsupported, 0) if n_unsupported is not None else None
        return rel, revs, checkers, status, codes, c["known_bug"], funs
    changes = {"added": [], "updated": [], "unchanged": []}
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as ex:
        rows = list(ex.map(work, rels))

    # the folders of the tests that are no longer extracted (if their proofs are
    # still the generated stub)
    extracted = {TESTS.joinpath(*test_path(r[0])) for r in rows if r[3].startswith("extracted")}
    removed, kept = [], []
    for crate in sorted(TESTS.rglob("Crate.lean")):
        d = crate.parent
        if d in extracted:
            continue
        proofs = d / "Proofs.lean"
        if proofs.exists() and "TODO(rustc-tests)" not in proofs.read_text():
            kept.append(d.relative_to(TESTS))
            if not args.report_only:
                print(f"warning: {d} is no longer extracted but has proofs: kept", file=sys.stderr)
            continue
        removed.append(d.relative_to(TESTS))
        if args.report_only:
            continue
        shutil.rmtree(d)
        while d.parent != TESTS and not any(d.parent.iterdir()):
            d = d.parent
            d.rmdir()

    report = render(rows, commit)
    (TESTS / "extraction.md").write_text(report)
    if not args.report_only:
        print(report)
        return
    # what a real run would change in the test folders
    print("## Changes of a real run (nothing was written but extraction.md)\n")
    for kind in ["added", "updated"]:
        print(f"{kind} ({len(changes[kind])}):")
        for tid, done in sorted(changes[kind]):
            note = " (its proofs, kept, were complete: to re-check)" if kind == "updated" and done else ""
            print(f"  {tid}{note}")
    print(f"unchanged: {len(changes['unchanged'])}")
    print(f"removed (no longer extracted, proofs incomplete) ({len(removed)}):")
    for d in removed:
        print(f"  {d}")
    print(f"no longer extracted but kept (complete proofs) ({len(kept)}):")
    for d in kept:
        print(f"  {d}")


def render(rows, commit):
    n = len(rows)
    rejected = sum(r[3] == "marked rejected" for r in rows)
    mismatch = sum(r[3].startswith("marked accepted") for r in rows)
    aux = sum(r[3].startswith("auxiliary") for r in rows)
    extracted = sum(r[3].startswith("extracted") for r in rows)
    proved = sum(r[3].endswith(", proved") for r in rows)
    unsupported = sum(r[3].startswith("unsupported") for r in rows)
    ext_rows = [r for r in rows if r[3].startswith("extracted")]
    uns_rows = [r for r in rows if r[3].startswith("unsupported")]
    n_funs = sum(r[6][0] for r in ext_rows)
    n_proved_funs = sum(r[6][1] for r in ext_rows)
    n_uns_funs = sum(r[6][0] for r in uns_rows if r[6])
    per_code = {}
    for r in rows:
        for c in r[4] or []:
            per_code[c] = per_code.get(c, 0) + 1
    lines = [
        "# Extraction of the rustc borrow-checking tests",
        "",
        f"Generated by `scripts/extract-rustc-tests.py`: the tests of `{'`, `'.join(SUITES)}` of",
        f"rust-lang/rust at `{commit}` (the toolchain of Charon `{charon_pin()[:9]}`). A test is",
        "positive when its annotations mark it as accepted by the borrow-checker of one of",
        "its revisions (`check-pass`, `build-pass`, `run-pass`, or `build-fail`, `run-fail`,",
        "`run-crash`, failing after it; the borrow-checker of a revision is NLL,",
        "or Polonius legacy or next with `-Zpolonius=legacy|next`). The positive tests are",
        "extracted with their first accepted revision that this rustc accepts.",
        "",
        "## Recap",
        "",
        "| Tests | Count |",
        "|---|---:|",
        f"| all | {n} |",
        f"| marked rejected | {rejected} |",
        f"| marked accepted, rejected by this rustc | {mismatch} |",
        f"| with auxiliary crates | {aux} |",
        f"| positive, extracted | {extracted} |",
        f"| positive, extracted and proved | {proved} |",
        f"| positive, not extracted | {unsupported} |",
        "",
        f"The extracted tests have {n_funs} functions (external declarations, intrinsics and",
        f"globals excluded), {n_proved_funs} of which are proved; the positive tests not",
        f"extracted have {n_uns_funs} (those Charon translates).",
        "",
        "Positive tests not extracted, per unsupported feature (a test counts once per",
        "feature):",
        "",
        "| Code | Feature | Tests |",
        "|---|---|---:|",
    ]
    for c, k in sorted(per_code.items(), key=lambda x: (-x[1], x[0])):
        code, name = c.split(" ", 1)
        lines.append(f"| {code} | {name} | {k} |")
    lines += ["", "## Tests", "",
              "| Test | Revisions | Marked accepted by | Extraction | Functions (proved) |",
              "|---|---|---|---|---:|"]
    for rel, revs, acc, status, _, kb, funs in rows:
        rel = rel.removeprefix("tests/ui/")
        kb = " (known bug)" if kb else ""
        nf = f"{funs[0]} ({funs[1]})" if funs else "—"
        lines.append(f"| `{rel}`{kb} | {', '.join(revs) or '—'} | {', '.join(acc) or '—'} | {status} | {nf} |")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    sys.exit(main())
