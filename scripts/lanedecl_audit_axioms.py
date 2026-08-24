#!/usr/bin/env python3
"""laneDecl axiom-audit checker.

Fixes the six catalogued instrument defects:

  (4) name extraction uses \\S+  -- a character class truncates at the first
      non-ASCII char and, if BOTH sides truncate identically, the coverage set
      difference is EMPTY and the check passes while comparing stems.
  (5) requires a FORCED REAL REBUILD -- `#print axioms` is emitted only on a real
      build; a cached replay prints nothing, and "0 emitted" then reads
      identically to "clean".  `touch` does NOT help: lake hashes content.
  (6) matches the WHOLE `[...]` axiom block, not the declaration-name line --
      lake WRAPS the axiom list, so `sorryAx` sits on a continuation line that
      contains neither the module nor the declaration name.

and reports the THREE-WAY coverage: declared / audited / actually-emitted.

Usage:  audit_axioms.py <build.log> <Module.lean> <NamespacePrefix> ...
"""
import re
import sys

# One record per `#print axioms` report.  DOTALL so the wrapped `[...]` block is
# captured in full; both output forms are matched.
FORM1 = re.compile(r"'([A-Za-z0-9_.?'!\u0080-\uffff]+)' depends on axioms: \[(.*?)\]", re.S)
FORM2 = re.compile(r"'([A-Za-z0-9_.?'!\u0080-\uffff]+)' does not depend on any axioms")

DECL = re.compile(r"^(?:noncomputable\s+)?(?:theorem|def|abbrev)\s+(\S+)")
PRINT = re.compile(r"^#print axioms\s+(\S+)")


def names_in_file(path):
    declared, audited = [], []
    for line in open(path, encoding="utf-8"):
        m = DECL.match(line)
        if m:
            declared.append(re.split(r"[:({\[]", m.group(1))[0])
        m = PRINT.match(line)
        if m:
            audited.append(m.group(1))
    return declared, audited


def reports(log_text):
    """name -> set of axioms (empty set == form 2, no axioms at all)."""
    out = {}
    for name, block in FORM1.findall(log_text):
        out[name] = {a.strip() for a in block.replace("\n", " ").split(",") if a.strip()}
    for name in FORM2.findall(log_text):
        out[name] = set()
    return out


def main():
    log = open(sys.argv[1], encoding="utf-8").read()
    rep = reports(log)

    # ---- (2) POSITIVE CONTROL: the checker must be able to FIRE. -------------
    # ⭐ MUST be the LONG name: lake wraps its axiom list, so this control
    # actually exercises defect (6).  `ComposeRec.ofFuel` is SHORT, prints on one
    # line, and PASSES on a broken checker -- it is a test that cannot fail.
    control = "BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited"
    if control not in rep:
        print(f"FATAL: positive control {control} not in the log at all.")
        print("       => either the build was a CACHED REPLAY (defect 5), or the")
        print("          control import was removed.  THIS AUDIT MEASURED NOTHING.")
        return 2
    if "sorryAx" not in rep[control]:
        print(f"FATAL: checker did NOT detect sorryAx in {control}, which is known")
        print("       to carry one.  THE CHECKER IS BROKEN (defect 6).")
        return 2
    # the control must actually have wrapped, or it is not exercising the defect
    m = re.search(r"'" + re.escape(control) + r"' depends on axioms: \[(.*?)\]", log, re.S)
    wrapped = "\n" in m.group(1) if m else False
    if not wrapped:
        print(f"WARNING: control {control} did NOT wrap in this log; the defect was")
        print("         not exercised.  Treat the result as UNVALIDATED.")
        return 2
    print(f"positive control  : {control}")
    print(f"                    WRAPPED across newlines: yes  <- defect (6) exercised")
    print(f"                    axioms = {sorted(rep[control])}")
    print("                    -> sorryAx DETECTED.  checker is proven to fire. OK\n")

    # ---- GLOBAL CENSUS: unscoped, so no scoping choice can hide anything. ----
    # ⭐ Point 7 says "scope by FILE PATH, never by declaration name".  This
    # checker does neither: FORM1 binds the name to its OWN `[...]` block in a
    # single DOTALL match, so a wrap cannot separate them.  The census below is
    # the belt-and-braces form -- every tainted declaration in the whole log.
    all_tainted = sorted(n for n, ax in rep.items() if "sorryAx" in ax)
    print(f"global sorryAx census ({len(all_tainted)} tainted decl(s) in the whole log):")
    for n in all_tainted:
        print(f"    {n}")
    print()

    rc = 0
    for spec in sys.argv[2:]:
        path, ns = spec.split("::")
        declared, audited_full = names_in_file(path)
        # scope to THIS module's namespace: a positive-control `#print axioms`
        # aimed at another namespace is not part of this module's coverage.
        # ⚠ `#print axioms Foo.bar` inside `namespace BorrowCheck.BC` names the
        # declaration RELATIVELY.  Accept a directive whose namespace part is a
        # SUFFIX of the module's full namespace; anything else (e.g. a
        # positive control aimed elsewhere) is out of this module's coverage.
        # ⚠ A declaration name may itself be DOTTED (`Gen.asMutBorrowBlkFF?`).
        # Taking the LAST component truncates it -- and if two columns truncate
        # the SAME way the set difference is empty and the check FALSELY PASSES.
        # Strip the namespace PREFIX instead; never split on the last dot.
        def strip_ns(n):
            parts = ns.split(".")
            for k in range(len(parts)):                 # try every ns suffix
                pre = ".".join(parts[k:])
                if n.startswith(pre + "."):
                    return n[len(pre) + 1:]
            return None
        audited = [x for x in (strip_ns(n) for n in audited_full) if x is not None]
        emitted = [n[len(ns) + 1:] for n in rep if n.startswith(ns + ".")]
        sd, sa, se = set(declared), set(audited), set(emitted)

        tainted = sorted(n for n in rep
                         if n.startswith(ns + ".") and "sorryAx" in rep[n])

        print(f"=== {ns} ===")
        print(f"  declared={len(sd)}  audited={len(sa)}  EMITTED={len(se)}")
        print(f"  declared \\ audited : {sorted(sd - sa) or '(empty)'}")
        print(f"  audited  \\ declared: {sorted(sa - sd) or '(empty)'}")
        print(f"  audited  \\ EMITTED : {sorted(sa - se) or '(empty)'}   <- catches defect (5)")
        print(f"  sorryAx-tainted    : {tainted or '(none)'}")
        if sd - sa or sa - sd or sa - se or tainted:
            rc = 1
        print()
    return rc


if __name__ == "__main__":
    sys.exit(main())
