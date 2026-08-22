#!/usr/bin/env python3
"""Mutation harness for tests/lean_facts.rs.

One targeted mutation per test. A test that its own mutation does not kill is
vacuous — it asserts something that cannot be false. That already happened once
in this file (the `emass` flip-transparency assertion used a `declSub` element,
whose mass is 0, so it held for a model that ignored `Elem::F` entirely).

Usage:  python3 mutants.py          # from subtype-trans
"""
import subprocess, sys, shutil, os

FACTS = "src/lean_facts.rs"
ELEM = "src/elem.rs"
DERIV = "src/deriv.rs"
SHAPES = "src/shapes.rs"

# (test name, file, old, new)
MUTANTS = [
    ("elem_mirrors_gen_constructors", FACTS, '("both", 4)]', ']'),
    ("val_mirrors_value_constructors", FACTS, '("cons", 5), ("bot", 1)]', '("consX", 5), ("bot", 1)]'),
    ("variance_is_ternary", FACTS,
     'pub const VARIANCE_CTORS: &[Ctor] = &[("covariant", 0), ("contravariant", 0), ("invariant", 0)];',
     'pub const VARIANCE_CTORS: &[Ctor] = &[("covariant", 0), ("contravariant", 0)];'),
    ("tag_inductives_match_their_judgements", FACTS,
     'pub const SUB_TAG_CTORS: &[Ctor] = &[("refl", 0)', 'pub const SUB_TAG_CTORS: &[Ctor] = &[("reflX", 0)'),
    ("every_gen_measure_is_flip_transparent", FACTS,
     '("flip", "Transparent", "g.mass")', '("flip", "Leaf", "g.mass")'),
    ("flip_transparent_set_is_exactly_the_known_sites", FACTS,
     '("Gen.roots", "Transparent")', '("Gen.roots", "Leaf")'),
    ("flipcount_is_the_only_wrapper_counter", FACTS,
     '("Gen.denote", "Rec1")', '("Gen.denote", "Accum")'),
    ("adt_views_read_through_flip_and_the_others_do_not", FACTS,
     '("Gen.asAdtField?", "Rec1")', '("Gen.asAdtField?", "Leaf")'),
    ("deriv_skel_carries_a_stamp_the_model_does_not", FACTS,
     'DERIV_SKEL_CTORS: &[Ctor] = &[("sub", 5)', 'DERIV_SKEL_CTORS: &[Ctor] = &[("sub", 4)'),
    ("declsub_clause_shapes", FACTS,
     '("declSub", "Zero", "0"),\n    ("flip", "Transparent", "g.mass")',
     '("declSub", "Leaf", "0"),\n    ("flip", "Transparent", "g.mass")'),
    ("chain_measures_accumulate", FACTS,
     '("cons", "Accum", "HAdd.hAdd g.mass c.mass")', '("cons", "Split", "HAdd.hAdd g.mass c.mass")'),
    ("model_arithmetic_matches_clause_shapes", ELEM,
     "            Elem::F(x) => self.emass(x),", "            Elem::F(_) => 0,"),
    ("compose_fuel_key_is_comp1_first", FACTS,
     'COMPOSE_FUEL_KEY: &[&\'static str] = &["c.comp₁"', 'COMPOSE_FUEL_KEY: &[&\'static str] = &["c.npromoAt"'),
    ("forget_rec_key_has_comp1_first_and_four_components", FACTS,
     '&["BorrowCheck.BC.ForgetState.comp₁ c hf", "hf.size"', '&["hf.size"'),
    ("comp1_is_a_set_size_on_both_sides", FACTS,
     '("DerivSkel.card", "l.dedup.length")', '("DerivSkel.card", "l.length")'),
    ("compose_arms_are_accounted_for", FACTS, '"composeLoanCancel"];', '];'),
    ("lean_arm_can_name_every_compose_arm", SHAPES,
     '"composeForgetGateContra"', '"composeForgetGateFAMILY"'),
    ("forget_arms_are_fourteen", FACTS, '"forgetUnfoldFront"];', '];'),
    ("arm_lists_are_clean", FACTS, '"composeBox", "composeTuple"', '"composeBox", "composeBox", "composeTuple"'),
    ("ustruct_undercounts_where_lean_distinguishes_by_stamp", DERIV,
     "            let s = self.sh.stamp.get(&d).map(|x| *x as i64).unwrap_or(-1);",
     "            let s = -1i64;"),
    # ⚠ First attempt mutated the `Γ` premise, which the test does not read, and
    # so "survived" without the test being vacuous. The mutation has to touch
    # the stamp premise the assertion actually names.
    ("both_unfold_rules_carry_a_stamp_premise", FACTS,
     '("s", "scalar")', '("sX", "scalar")'),
    ("forget_gate_is_one_arm_per_polarity", FACTS,
     '("composeForgetGateContra", "contravariant"', '("composeForgetGateContra", "covariant"'),
    ("polarity_restricted_arms_are_exactly_five", FACTS,
     '("composeMutLoanRight", "covariant"', '("composeMutLoanRight", "any"'),
    ("polarity_table_covers_every_arm", FACTS,
     '("composeLoanCancel", "any", &["GenChain.asLoanCancel?"])];', '];'),
    ("fgen_has_a_block_constructor", FACTS,
     'FGEN_CTORS: &[Ctor] = &[("base", 2), ("subst", 12)]',
     'FGEN_CTORS: &[Ctor] = &[("base", 2), ("substX", 12)]'),
    # --- the inference rules themselves -------------------------------------
    ("subtype_rules_match_the_model_rule_tags", FACTS,
     '("box", "box", "box"', '("boxX", "box", "box"'),
    ("mut_borrow_promise_is_contravariant_in_lean", FACTS,
     '("Subtype", false, &["R1", "L1"], "")', '("Subtype", false, &["L1", "R1"], "")'),
    ("model_prover_reproduces_mut_borrow_orientation", "src/ce5/prover.rs",
     "                && self.subtype(g, b2, a2, dd)", "                && self.subtype(g, a2, b2, dd)"),
    ("mut_loan_right_kills_the_lifetime", FACTS,
     '&["L", "R1"], "Γ.kill α"', '&["L", "R1"], ""'),
    ("forgettable_rules_match_the_model_rule_tags", FACTS,
     'pub const FORGETTABLE_RULES: &[LeanRule] = &[\n    ("var"',
     'pub const FORGETTABLE_RULES: &[LeanRule] = &[\n    ("varX"'),
    ("rule_endpoints_are_value_constructors", FACTS,
     '("mutLoan", "mutLoan", "mutLoan"', '("mutLoan", "mutLoanX", "mutLoan"'),
]


def failing_tests():
    r = subprocess.run(["cargo", "test", "--test", "lean_facts"],
                       capture_output=True, text=True)
    if "error[" in r.stderr or "error: could not compile" in r.stderr:
        return None  # did not build
    out = r.stdout + r.stderr
    return {ln.split()[1] for ln in out.splitlines()
            if ln.startswith("test ") and ln.rstrip().endswith("FAILED")}


def main():
    baseline = failing_tests()
    if baseline is None or baseline:
        print(f"BASELINE NOT GREEN: {baseline}", file=sys.stderr)
        return 1
    killed, survived, broken = [], [], []
    for name, path, old, new in MUTANTS:
        src = open(path).read()
        if old not in src:
            broken.append((name, "mutation text not found"))
            continue
        shutil.copy(path, path + ".bak")
        try:
            open(path, "w").write(src.replace(old, new, 1))
            f = failing_tests()
            if f is None:
                broken.append((name, "did not compile"))
            elif name in f:
                killed.append(name)
            else:
                survived.append((name, sorted(f)))
        finally:
            shutil.move(path + ".bak", path)
            # ⚠ `shutil.move` carries the backup's mtime, which predates the
            # mutated write, so cargo can decide the build is fresh and reuse a
            # test binary compiled from the *mutant*. Touch to force a rebuild.
            os.utime(path, None)
    print(f"\nmutants: {len(MUTANTS)}   killed: {len(killed)}   "
          f"SURVIVED: {len(survived)}   unusable: {len(broken)}")
    for n, other in survived:
        print(f"  SURVIVED  {n}   (other tests that fired: {other})")
    for n, why in broken:
        print(f"  UNUSABLE  {n}   ({why})")
    return 0


if __name__ == "__main__":
    os.chdir(os.path.dirname(os.path.abspath(__file__)))
    sys.exit(main())
