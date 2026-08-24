#!/usr/bin/env python3
"""⭐ Demonstrates that the NAIVE name-line grep is blind and this parser is not.

Run after `axiom_audit.py`, which leaves a fresh probe in place.  Rebuilds it
once more (fresh nonce) and compares three counts on the SAME output:

  A. blocks that WRAP (start line has no `]`)
  B. `sorryAx` found by the fleet's name-line method
  C. `sorryAx` found by whole-block parsing

⛔ B < C is defect (6), demonstrated on live output rather than argued.
"""
import re, subprocess, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import axiom_audit as A

# ⭐ Ask about BOTH positives: the LONG one (wraps) and the SHORT one (does
# not). The pair is the demonstration — same file, same taint, opposite
# visibility to a name-line grep.
A.write_probe([A.CONTROL_MODULE, A.CONTROL_CLEAN_MODULE],
              [A.CONTROL_DECL, A.CONTROL_DECL_SHORT, A.CONTROL_CLEAN_DECL])
out = A.run_probe()
lines = out.splitlines()

starts = [l for l in lines if "depends on axioms: [" in l]
wrapped = [l for l in starts if "]" not in l.split("depends on axioms: [", 1)[1]]
print(f"A. axiom blocks that WRAP onto a continuation line : {len(wrapped)} of {len(starts)}")

# ⚠⚠ COMPARE NAMES, NOT LINES.  My first version of this file counted tainted
# *lines* for B and tainted *names* for C, and the two happened to agree (2 = 2)
# because `ofFuel` is emitted TWICE in a run.  ⭐ That is the fleet's artefact
# #1 — "18 printed LINES vs 40 declared NAMES" — reproduced inside the very
# self-test written to catch a different artefact.  A spurious agreement between
# two different units is exactly as misleading as a wrong number.
#
# B — the fleet's method: the set of NAMES whose own line carries `sorryAx`.
naive_names = set()
for l in starts:
    m = re.search(r"'(\S+?)' depends on axioms: \[", l)
    if m and "sorryAx" in l:
        naive_names.add(m.group(1))
naive = len(naive_names)
print(f"B. tainted NAMES seen by a NAME-LINE grep          : {naive}")

# C — whole-block parsing, same unit.
blocks = A.parse_axiom_blocks(out)
whole_names = {n for n, a in blocks.items() if "sorryAx" in a}
whole = len(whole_names)
print(f"C. tainted NAMES seen by WHOLE-BLOCK parsing       : {whole}")
if whole_names - naive_names:
    print(f"   ⛔ MISSED BY THE NAME-LINE METHOD: {sorted(whole_names - naive_names)}")
print()
blocks_now = A.parse_axiom_blocks(out)
print()
print("=== THE TWO POSITIVE CONTROLS, SIDE BY SIDE (same file, same taint) ===")
for d in (A.CONTROL_DECL, A.CONTROL_DECL_SHORT):
    b = blocks_now.get(d)
    w = A.WRAPPED.get(d)
    short = d.rsplit(".", 1)[-1]
    seen_by_naive = any(("'" + d + "'") in l and "sorryAx" in l for l in starts)
    print(f"  {short:<45} wrapped={str(w):<5} "
          f"name-line grep sees sorryAx: {seen_by_naive}")
print()
if whole > naive:
    print(f"⛔⛔ DEFECT (6) DEMONSTRATED ON LIVE OUTPUT: the name-line method "
          f"missed {whole - naive} tainted declaration(s) in this very run.")
elif len(wrapped) > 0:
    print(f"⚠ {len(wrapped)} blocks wrapped, but none of the wrapped tails carried "
          "`sorryAx` in THIS run.\n  The name-line method is still unsound: it is "
          "correct here only by luck of layout.")
else:
    print("⚠ no block wrapped in this run — the demonstration is inconclusive, "
          "NOT a clearance of the method.")

# ------------------------------------------------------------------
# ⭐ DETERMINISTIC demonstration on synthetic output.
#
# Whether a real block wraps depends on path length and terminal width, so a
# live run can be inconclusive by luck.  This case is not: it is exactly the
# shape lake emits when the list breaks, and it settles whether the PARSER is
# sound independently of today's layout.
# ------------------------------------------------------------------
SYNTH = """info: A/Very/Long/Path/To/A/Module.lean:1234:0: 'Some.Long.Namespace.theTheorem' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
info: Short.lean:1:0: 'Clean.thm' depends on axioms: [propext, Classical.choice]
info: Short.lean:2:0: 'Pure.thm' does not depend on any axioms
"""
naive_s = sum(1 for l in SYNTH.splitlines()
              if "depends on axioms: [" in l and "sorryAx" in l)
parsed = A.parse_axiom_blocks(SYNTH)
whole_s = sum(1 for a in parsed.values() if "sorryAx" in a)
print()
print("=== DETERMINISTIC CASE (synthetic, exactly lake's wrapped layout) ===")
print(f"  name-line grep finds sorryAx : {naive_s}")
print(f"  whole-block parser finds     : {whole_s}")
print(f"  parsed declarations          : {sorted(parsed)}")
assert naive_s == 0, "the synthetic case does not reproduce the blindness"
assert whole_s == 1, "the whole-block parser missed the wrapped sorryAx"
assert parsed["Pure.thm"] == [], "the `does not depend on any axioms` form is not parsed"
print("  ⭐ CONFIRMED: the name-line method returns 0 where the truth is 1;")
print("     the whole-block parser returns 1, and also handles the")
print("     `does not depend on any axioms` form that has no brackets at all.")
