#!/usr/bin/env python3
"""Axiom auditor for the BorrowCheck Lean development.

⛔⛔ WHY THIS EXISTS
===================

The fleet's ad-hoc axiom audit had **two false-PASS defects**, both of which
report *clean* on a module that is not:

  (6) THE AXIOM LIST WRAPS.  Lake prints

          info: …: 'X' depends on axioms: [propext,
           sorryAx,
           Classical.choice,
           Quot.sound]

      so a scoped grep of the shape ``grep "Mod\\." | grep -c sorryAx``
      returns **0 even when sorryAx is present**, because ``sorryAx`` sits on a
      continuation line carrying neither the module nor the declaration name.

  (5) ``#print axioms`` IS EMITTED ONLY ON A REAL REBUILD.  On a cached replay
      lake prints no ``info:`` lines at all, so "0 audit lines" reads
      identically to "clean", to "unaudited", and to "I measured nothing".
      ⚠ ``touch`` does NOT help: lake hashes **content**, not mtime.

And a third, from the same family:

  (4) A name regex of the shape ``[A-Za-z0-9_?'.]+`` TRUNCATES at the first
      non-ASCII character.  If both sides of a coverage comparison truncate
      identically the set difference is empty and the check **passes while
      comparing stems instead of names**.  This file uses ``\\S+`` throughout.

HOW EACH IS ADDRESSED
=====================

(6) The parser matches the whole ``[...]`` block, joining continuation lines
    until the closing bracket, and never greps a name line.

(5) The probe module is **regenerated with a fresh nonce on every run**, so its
    content changes and lake must really rebuild it.  ⭐ ``#print axioms`` is
    evaluated in the *importing* module, so a fresh probe yields fresh output
    about declarations whose own modules are cached — which is what makes this
    safe to run while other lanes are building.  ⛔ It never deletes an
    ``.olean`` and never uses ``lake env lean`` (RULE 69).

(4) ``\\S+`` for every name.

⭐⭐ AND THE PART THAT MATTERS MOST: THIS SCRIPT REFUSES TO REPORT
================================================================

Every run silently includes a **known-positive control** — a declaration known
to carry ``sorryAx`` — and **exits non-zero without printing any verdict**
unless it detects the taint on it.  A checker that has never been shown to fire
is not evidence, so this one demonstrates it can fire *before* every answer it
gives.

USAGE
=====

    python3 axiom_audit.py MODULE [DECL ...]

With no DECL, every ``theorem``/``lemma``/``def`` name declared in the module's
source is audited, and the **three-way coverage** is reported:

    declared in the file  |  asked about  |  actually reported back

⭐ The third column is the one that catches (5).
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(ROOT)
LEAN = os.path.join(REPO, "lean")

# ⭐⭐ THE KNOWN POSITIVE — and the choice of WHICH tainted declaration is
# itself load-bearing.
#
# ⛔ The wrap is a property of the emitted LINE LENGTH, not of the axiom list.
# Measured live, in one run:
#
#   'BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
#   'BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited' depends on axioms: [propext,
#    sorryAx,
#    Classical.choice,
#    Quot.sound]
#
# ⇒ `ofFuel` is SHORT and does not wrap, so a name-line grep finds its taint and
# a lane validating against it concludes its checker works — while remaining
# blind to every LONG-named tainted declaration.  ⭐ **The control must exercise
# the defect it is chosen to catch**, so the primary control is the long one.
CONTROL_MODULE = "BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclineSpec"
CONTROL_DECL = "BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited"
# Kept as a SECOND positive: short, does not wrap. Its role is to show the
# checker is not merely wrap-specific.
CONTROL_DECL_SHORT = "BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel"

# ⭐ A known NEGATIVE, so a checker that answered "tainted" to everything would
# also be caught.  `propext` etc. are always present; `sorryAx` must not be.
CONTROL_CLEAN_DECL = "BorrowCheck.BC.GenChain.decl"
CONTROL_CLEAN_MODULE = "BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose"

PROBE_MODULE = "BorrowCheck.RustGen.AxiomProbe"
PROBE_PATH = os.path.join(LEAN, "BorrowCheck", "RustGen", "AxiomProbe.lean")

# ⛔ `\S+` — NOT a character class.  A class that omits non-ASCII truncates a
# name like `ceChain2_comp₁` to `ceChain2_comp`, and if both sides of a
# comparison truncate the same way the check passes while measuring stems.
DECL_RE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                     r"(?:theorem|lemma|def|abbrev|instance)\s+(\S+)")
# ⚠ A `private` declaration is NOT nameable from an importing module, so the
# probe cannot ask about it. That is a real limitation of this method and it is
# reported in its own bucket rather than counted as a coverage hole — counting
# it as a hole would be a false FAIL, and hiding it would be a false PASS.
PRIVATE_RE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?private\b")

# `info: …: 'NAME' depends on axioms: [` — the START of a block.  The list is
# then consumed across however many lines it takes to close.
AXIOM_START_RE = re.compile(r"'(\S+?)' depends on axioms: \[")
# ⚠ The OTHER form.  A declaration with no axiom dependencies prints a
# completely different sentence and NO brackets.  Missing it makes such a
# declaration look "asked but not reported", i.e. it manufactures a fake
# coverage hole — a false FAIL, but still a miscalibrated checker.
AXIOM_NONE_RE = re.compile(r"'(\S+?)' does not depend on any axioms")


WRAPPED: dict[str, bool] = {}


def parse_axiom_blocks(text: str) -> dict[str, list[str]]:
    """⭐ Match the whole ``[...]`` block, joining continuation lines.

    This is the fix for defect (6).  A name-line grep cannot see a ``sorryAx``
    that lake wrapped onto the next line.
    """
    out: dict[str, list[str]] = {}
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        mn = AXIOM_NONE_RE.search(lines[i])
        if mn:
            out[mn.group(1)] = []
            WRAPPED[mn.group(1)] = False
            i += 1
            continue
        m = AXIOM_START_RE.search(lines[i])
        if not m:
            i += 1
            continue
        name = m.group(1)
        # everything after the '[' on this line, then keep appending lines
        buf = lines[i][m.end():]
        wrapped = "]" not in buf
        WRAPPED[name] = wrapped
        while "]" not in buf and i + 1 < len(lines):
            i += 1
            buf += " " + lines[i]
        buf = buf.split("]", 1)[0]
        axioms = [a.strip() for a in buf.split(",") if a.strip()]
        out[name] = axioms
        i += 1
    return out


def declared_names(module: str) -> list[str]:
    path = os.path.join(LEAN, *module.split(".")) + ".lean"
    if not os.path.exists(path):
        sys.exit(f"no such module source: {path}")
    ns: list[str] = []
    names: list[str] = []
    private: list[str] = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            s = line.rstrip("\n")
            if s.startswith("namespace "):
                ns.append(s.split(None, 1)[1].strip())
            elif s.startswith("end ") and ns and s.split(None, 1)[1].strip() == ns[-1]:
                ns.pop()
            else:
                m = DECL_RE.match(s)
                if m and PRIVATE_RE.match(s):
                    nm = m.group(1)
                    private.append(".".join(ns + [nm]) if ns else nm)
                elif m:
                    nm = m.group(1)
                    if nm.startswith("_root_."):
                        names.append(nm[len("_root_."):])
                    else:
                        names.append(".".join(ns + [nm]) if ns else nm)
    return names, private


def write_probe(imports: list[str], decls: list[str]) -> None:
    """⭐ Fresh NONCE every run, so lake must really rebuild (defect 5).

    ⚠ `touch` would not work: lake hashes content.  This writes a genuinely
    different file each time.
    """
    nonce = f"{time.time_ns()}-{os.getpid()}"
    body: list[str] = []
    # ⛔ imports FIRST — Lean requires it, and a probe that does not build makes
    # the audit refuse (which is correct, but unhelpful).
    for m in sorted(set(imports)):
        body.append(f"import {m}")
    body += [
        "",
        "/-! # Axiom probe — GENERATED by `subtype-trans/axiom_audit.py`.",
        "",
        "⛔ Do not edit and do not import.  Rewritten with a fresh nonce on every",
        "audit run so that lake performs a REAL rebuild: `#print axioms` is emitted",
        "only on a real build, and a cached replay prints nothing at all — which",
        "reads identically to `clean`.  `touch` does not help; lake hashes content.",
        "",
        "⭐ `#print axioms` is evaluated in the IMPORTING module, so this fresh probe",
        "reports on declarations whose own modules are cached.  That is what makes",
        "the audit safe to run beside other lanes: it never deletes an `.olean` and",
        "never uses `lake env lean` (RULE 69).",
        "",
        f"nonce: {nonce}",
        "-/",
        "",
    ]
    for d in decls:
        body.append(f"#print axioms {d}")
    body.append("")
    os.makedirs(os.path.dirname(PROBE_PATH), exist_ok=True)
    with open(PROBE_PATH, "w", encoding="utf-8") as f:
        f.write("\n".join(body))


def run_probe() -> str:
    p = subprocess.run(
        ["lake", "build", PROBE_MODULE],
        cwd=LEAN, capture_output=True, text=True,
    )
    return p.stdout + p.stderr


def main() -> int:
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    module = sys.argv[1]
    declared, private = declared_names(module)
    asked = sys.argv[2:] or declared

    imports = [module, CONTROL_MODULE, CONTROL_CLEAN_MODULE]
    # ⭐ The controls go LAST so a truncated build still shows the target rows,
    # but they are always present.
    decls = list(asked) + [CONTROL_DECL, CONTROL_DECL_SHORT, CONTROL_CLEAN_DECL]
    write_probe(imports, decls)
    out = run_probe()
    blocks = parse_axiom_blocks(out)

    # ------------------------------------------------------------------
    # ⛔⛔ REFUSE unless the checker demonstrably fires.
    # ------------------------------------------------------------------
    ctl = blocks.get(CONTROL_DECL)
    if ctl is None:
        print("⛔⛔ AUDIT REFUSED — the known-positive control produced NO axiom "
              f"block at all.\n    control: {CONTROL_DECL}\n"
              "    This is defect (5): a cached replay emits nothing, which reads "
              "identically to `clean`.\n    Raw output follows.\n")
        print(out[-4000:])
        return 2
    if "sorryAx" not in ctl:
        print("⛔⛔ AUDIT REFUSED — the known-positive control came back CLEAN.\n"
              f"    control: {CONTROL_DECL}\n    axioms : {ctl}\n"
              "    The checker cannot see a `sorryAx` it is known to carry, so "
              "every clean result it\n    would report is worthless. This is "
              "defect (6) if the list wrapped.")
        return 2
    clean_ctl = blocks.get(CONTROL_CLEAN_DECL)
    if clean_ctl is not None and "sorryAx" in clean_ctl:
        print("⛔⛔ AUDIT REFUSED — the known-NEGATIVE control came back TAINTED.\n"
              f"    control: {CONTROL_CLEAN_DECL}\n    axioms : {clean_ctl}\n"
              "    The checker answers `tainted` to everything, so its positives "
              "mean nothing.")
        return 2

    # ⭐⭐ THE REQUIREMENT THAT MAKES THE VALIDATION NON-VACUOUS.
    # It is not enough that the control is tainted and detected: the control's
    # block must have ACTUALLY WRAPPED in THIS run, or the run did not exercise
    # defect (6) and "my checker works" is a claim about a case that never
    # arose. The wrap depends on line length, which depends on the emitting
    # path — so it must be checked per run, not assumed.
    if not WRAPPED.get(CONTROL_DECL, False):
        print("⛔⛔ AUDIT REFUSED — the positive control was detected, but its "
              "axiom block did NOT WRAP in this run.\n"
              f"    control: {CONTROL_DECL}\n"
              "    Defect (6) was therefore not exercised, and a name-line grep "
              "would have passed too.\n    This run cannot distinguish a sound "
              "checker from a broken one. Refusing to report.")
        return 2
    print(f"✅ checker validated: known-positive {CONTROL_DECL}")
    print(f"   reports {ctl}  ⭐ sorryAx SEEN")
    print("   ⭐ and its block WRAPPED in this run — defect (6) was EXERCISED, "
          "not assumed")
    short = blocks.get(CONTROL_DECL_SHORT)
    if short is not None:
        print(f"✅ second positive (short, does not wrap) {CONTROL_DECL_SHORT}")
        print(f"   reports {short}  wrapped={WRAPPED.get(CONTROL_DECL_SHORT)}")
    if clean_ctl is not None:
        print(f"✅ known-negative {CONTROL_CLEAN_DECL} reports {clean_ctl}  (no sorryAx)")
    print()

    # ------------------------------------------------------------------
    # Three-way coverage (defect 5's detector)
    # ------------------------------------------------------------------
    reported = {n for n in blocks
                if n not in (CONTROL_DECL, CONTROL_DECL_SHORT, CONTROL_CLEAN_DECL)}
    asked_set = set(asked)
    print(f"module            : {module}")
    print(f"declared in file  : {len(declared)} public + {len(private)} private")
    print(f"asked about       : {len(asked_set)}")
    print(f"REPORTED BACK     : {len(reported)}   ⭐ the column that catches a cached replay")
    missing = sorted(asked_set - reported)
    extra = sorted(reported - asked_set)
    if missing:
        print(f"⛔ asked but NOT reported ({len(missing)}): {missing[:20]}")
    if extra:
        print(f"⚠  reported but not asked ({len(extra)}) — other modules rebuilt "
              f"alongside; e.g. {extra[:6]}")
    if private:
        print(f"⚠  NOT AUDITABLE from an importing module ({len(private)} private "
              f"declarations): {private}")
        print("   ⛔ `#print axioms` cannot name a `private` declaration across a "
              "module boundary.\n   This is a real gap in the method, stated "
              "rather than silently dropped.")

    tainted = {n: a for n, a in blocks.items()
               if "sorryAx" in a
               and n not in (CONTROL_DECL, CONTROL_DECL_SHORT, CONTROL_CLEAN_DECL)}
    print()
    if tainted:
        print(f"⛔ {len(tainted)} declaration(s) depend on `sorryAx`:")
        for n, a in sorted(tainted.items()):
            print(f"     {n}: {a}")
    else:
        print("✅ no `sorryAx` among the reported declarations "
              "(and the checker is proven able to see one).")
    return 1 if (tainted or missing) else 0


if __name__ == "__main__":
    sys.exit(main())
