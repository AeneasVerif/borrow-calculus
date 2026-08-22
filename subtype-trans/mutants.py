#!/usr/bin/env python3
"""Mutation harness for tests/lean_facts.rs.

One targeted mutation per test. A test that its own mutation does not kill is
vacuous — it asserts something that cannot be false. That already happened once
in this file (the `emass` flip-transparency assertion used a `declSub` element,
whose mass is 0, so it held for a model that ignored `Elem::F` entirely).

Usage:  python3 mutants.py          # from subtype-trans
"""
import subprocess, sys, shutil, os, hashlib, atexit

FACTS = "src/lean_facts.rs"
ELEM = "src/elem.rs"
DERIV = "src/deriv.rs"
SHAPES = "src/shapes.rs"
STEP = "src/step.rs"
ELEMR = "src/elem.rs"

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
    # ⚠ Updated for the `Step/BlockCancel.lean` repoint: the last row is now
    # `asLoanCancelBlk?`. The stale text made this mutant UNUSABLE, i.e. the
    # test was silently unmutated — the harness reported it, which is the point.
    ("polarity_table_covers_every_arm", FACTS,
     '("composeLoanCancel", "any", &["GenChain.asLoanCancelBlk?"])];', '];'),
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
    # --- tests/flip_binding.rs: the citation binding -------------------------
    # Drop a census row the model actually cites: the gap must GROW and be seen.
    ("cited_gen_functions_outside_the_census_are_exactly_the_known_gap", FACTS,
     '("Gen.nodes", "Transparent")', '("Gen.nodesX", "Transparent")', "flip_binding"),
    # Reword a chain citation: the `Reads` worklist must notice it moved.
    ("cited_chain_views_are_covered_by_the_reads_table", STEP,
     "`GenChain.pushFlips`", "`GenChain.pushFlipsX`", "flip_binding"),
    # ⚠ The real thing: put back the raw match this very test found in
    # `bdecl_of_base`, which cites `Gen.declSize` ("Transparent").
    ("flip_transparent_citations_are_honoured", SHAPES,
     "let Elem::B(s) = unflip(e) else { return 0 };",
     "let Elem::B(s) = e else { return 0 };", "flip_binding"),
    # ⚠⚠ M1 itself, re-injected: an `Elem::F` arm that is PRESENT but EMPTY.
    # The first version of `flip_aware` accepted any `Elem::F(` arm and this
    # mutant SURVIVED, which is exactly the vacuity this harness exists to find.
    # --- ⚠⚠ the ends assertion: M4, M5 and M9, re-injected ------------------
    # Each of these is a defect that was actually live in the model. A check
    # written for a defect it cannot reproduce is theatre, and this project has
    # been damaged repeatedly by checks that could not fail.
    #
    # M4: `composeMutLoanRightContra` guards `GenChain.asMutLoanRightFirst?`,
    # which matches `| .cons g t => match g.asMutLoanRightFirst?` — the HEAD.
    # Testing it at the last element misreports head-gated contravariant chains
    # as the `sorry` fall-through.
    ("arm_of_consults_the_ends_lean_reads", SHAPES,
     "        let g = self.head_elem(chain);\n        self.mlr_first_elem(&g)",
     "        let g = self.tail_elem(chain);\n        self.mlr_first_elem(&g)"),
    # M5: drop §64's "row 3" — the head-side alternative of
    # `GenChain.asMutLoanRight?`. This is the defect that manufactured thirteen
    # covariant "fall-throughs" out of chains Lean claims.
    ("arm_of_consults_the_ends_lean_reads", SHAPES,
     "        let g = self.head_elem(chain);\n        self.arm_ends |= ENDS_TAIL;\n"
     "        self.mlr_last_elem(&g) && self.mut_loan_chain(&chain[1..])",
     "        false"),
    # M10: collapse the intro/elim duality — make the contravariant branch of
    # `descMutLoanDeadLeft?` read the covariant rule, as the model used to.
    ("desc_views_swap_intro_and_elim_at_contravariant", FACTS,
     '("descMutLoanDeadLeft?", "contravariant", &["mutLoanSame"])',
     '("descMutLoanDeadLeft?", "contravariant", &["mutLoanDeadLeft"])'),
    # The name-suffix heuristic, re-proposed: if the generator is ever reverted
    # to it, `asMutLoanRight?` becomes SCAN and the both-ends invariant goes
    # vacuous again. Mutating the structural tag to the name-derived one must
    # be caught.
    ("the_name_suffix_heuristic_disagrees_with_the_lean_bodies", FACTS,
     '("GenChain.asMutLoanRight?", "BOTH")',
     '("GenChain.asMutLoanRight?", "SCAN")'),
    # The window axis: pretend `asLoanCancel?` is length-restricted.
    ("loan_cancel_is_pairwise_but_not_length_restricted", FACTS,
     '("GenChain.asLoanCancel?", "WINDOW2")',
     '("GenChain.asLoanCancel?", "WINDOW2-CLOSED")'),
    # The `Step/BlockCancel.lean` repoint, reverted.
    ("loan_cancel_guards_on_the_block_aware_view", FACTS,
     '("composeLoanCancel", "any", &["GenChain.asLoanCancelBlk?"])',
     '("composeLoanCancel", "any", &["GenChain.asLoanCancel?"])'),
    # ⚠ `chain_has_declsub` — the latent seventh instance, re-injected: read the
    # element raw where `Gen.NoDeclSub` is `Transparent`.
    ("flip_transparent_citations_are_honoured", "src/drivers.rs",
     ".any(|e| matches!(crate::shapes::unflip(e), Elem::D(_, _, _)))",
     ".any(|e| matches!(e, Elem::D(_, _, _)))", "flip_binding"),
    # ⚠⚠ M2, re-injected: read the refl-drop raw, as the model used to. `ehead`
    # answers `Head::Flip` on a flip, so `flip(refl)` stops being normalised and
    # the chain is handed to the dispatch and counted as fall-through.
    ("normalisation_sees_through_flip_and_both", STEP,
     "                let e = chain[i].clone();\n                if self.is_refl_deep(&e) {",
     "                if self.ehead(&chain[i]) == Head::R(Rule::Refl) {"),
    # The narrow/wide/F triple: pretend mutBorrow reaches an `…F?` step.
    ("the_dispatch_reaches_a_flip_transparent_step_for_all_but_mutborrow", FACTS,
     '("Gen.asMutBorrowB?", &["Gen.asMutBorrow?", "Gen.asMutBorrowF?"])',
     '("Gen.asMutBorrowB?", &["Gen.asMutBorrow?"])'),
    # …and that the chain view still reaches the WIDE view, not the narrow one.
    ("the_dispatch_reaches_a_flip_transparent_step_for_all_but_mutborrow", FACTS,
     '("GenChain.asBox?", &[("Gen.asBoxB?", "no-flip-clause")])',
     '("GenChain.asBox?", &[("Gen.asBox?", "no-flip-clause")])'),
    # ⚠ The sixth class: pretend the skeleton predicate is polymorphic like its
    # view. If that ever became true, a model predicate mirroring it would be
    # under-claiming rather than over-claiming, and the asymmetry this pins
    # would be gone.
    ("skeleton_predicates_are_covariant_only_while_their_views_are_not", FACTS,
     '("IsMutLoanRule", &["covariant"])',
     '("IsMutLoanRule", &["covariant", "contravariant"])'),
    # ⚠⚠ §A of the residue explanation: give `mutBorrow` the missing `…F?`
    # step. 316 of the 327 survivors are declined ONLY because it is absent, so
    # this must be caught — it is a ~97% change in the headline number.
    ("the_measured_residue_reduces_to_exactly_two_lean_facts", FACTS,
     '("Gen.asMutBorrowB?", &["Gen.asMutBorrow?", "Gen.asMutBorrowF?"])',
     '("Gen.asMutBorrowB?", &["Gen.asMutBorrowBlk?"])'),
    # ⚠⚠ §B: make a `desc…?` view read at contravariant the very rule the
    # residue shape carries. Those 11 survivors would become claimed.
    ("the_measured_residue_reduces_to_exactly_two_lean_facts", FACTS,
     '("descShrLoanRight?", "contravariant", &["shrLoanDeadLeft"])',
     '("descShrLoanRight?", "contravariant", &["shrLoanRight"])'),
    # ⚠⚠ The simulation flag must track shipped Lean. Turning it on by default
    # would make the model anticipate an unmerged edit — defect M11.
    ("the_mutborrow_flip_simulation_matches_shipped_lean", "src/ctx.rs",
     "            simulate_pre_step1_mutborrow: false,",
     "            simulate_pre_step1_mutborrow: true,"),
    # ⚠⚠ The contravariant swap, removed from the coverage predicates — the
    # exact defect that mis-scored AllElemView/NoStrandedElim on 327 chains and
    # turned antecedent-violations into apparent counterexamples.
    ("coverage_predicates_honour_the_contravariant_swap", SHAPES,
     "        self.desc_fires(e, Rule::MutLoanSame, Rule::MutLoanDeadLeft)\n"
     "            || self.desc_fires(e, Rule::ShrLoanRight, Rule::ShrLoanDeadLeft)\n"
     "    }",
     "        self.desc_fires(e, Rule::MutLoanSame, Rule::MutLoanSame)\n"
     "            || self.desc_fires(e, Rule::ShrLoanRight, Rule::ShrLoanRight)\n"
     "    }"),
    # ⚠⚠ `HasElemView`: make mutBorrow flip-transparent like the other five.
    # ⚠ Suppress step 1 inside `gc_has_elem_view` only: a flipped mutBorrow
    # BASE stops being readable, which is exactly what the test pins.
    ("has_elem_view_is_flip_transparent_per_family", SHAPES,
     "        {\n            let inner = match e {\n                Elem::F(x) => x.as_ref().clone(),",
     "        {\n            let inner = match e {\n                Elem::F(_) => e.clone(),"),
    # ⚠⚠ The ABSENCE that explains §A after step 1: invent a mutable-borrow
    # `…Blk?` view. If one ever exists and is routed in, `flip(subst at
    # mutBorrow)` becomes readable and the 523 `W1` chains must be re-measured.
    ("the_measured_residue_reduces_to_exactly_two_lean_facts", FACTS,
     'pub const GEN_BLK_VIEWS: &[&\'static str] = &["Gen.asMutLoanBlk?"',
     'pub const GEN_BLK_VIEWS: &[&\'static str] = &["Gen.asMutBorrowBlk?", "Gen.asMutLoanBlk?"'),
    # ⚠⚠ G3(b): drop the commuting-conversion row the 24-cell turned on.
    ("pair_rewrite_rows_include_the_commuting_conversions", FACTS,
     '("shrLoanRight", "shrLoan"),', '("shrLoanRight", "shrLoanX"),'),
    # ⚠⚠ G3: remove the contravariant swap from the ROW LOOKUP.
    ("pair_moves_applies_the_contravariant_swap", SHAPES,
     "            p if p == CON => (rh, rg),",
     "            p if p == CON => (rg, rh),"),
    # M9: stop peeling the one `Gen.flip` that `Gen.asBoxF?` sees through.
    ("exactly_mutborrow_lacks_a_flip_transparent_step", FACTS,
     '("Gen.asBoxB?", &["Gen.asBoxF?", "Gen.asBoxLeF?"])',
     '("Gen.asBoxB?", &["Gen.asBox?"])'),
    ("flip_transparent_citations_are_honoured", ELEMR,
     "            Elem::F(x) => self.emass(x),", "            Elem::F(_) => 0,",
     "flip_binding"),
    # ⚠ The `Gen.handOut?` fix was merged WITHOUT this test (see report §6).
    # Pinning the mutation makes "fix shipped, test dropped" impossible to
    # repeat silently.
    ("lean_handout_recurses_through_flip_and_both", STEP,
     """            Elem::F(inner) => {
                let inner = inner.clone();
                return Ok(self
                    .hand_out(&inner)?
                    .map(|w| Elem::F(std::rc::Rc::new(w))));
            }""",
     "            Elem::F(_) => return Ok(None),", "harness"),
    # The contrast allow-list must be a real exemption, not decoration.
    ("contrast_citations_are_still_contrasts", ELEMR,
     "            Elem::F(_) => Head::Flip,", "            Elem::F(x) => self.ehead(x),",
     "flip_binding"),
]


def failing_tests(target="lean_facts"):
    r = subprocess.run(["cargo", "test", "--test", target],
                       capture_output=True, text=True)
    if "error[" in r.stderr or "error: could not compile" in r.stderr:
        return None  # did not build
    out = r.stdout + r.stderr
    return {ln.split()[1] for ln in out.splitlines()
            if ln.startswith("test ") and ln.rstrip().endswith("FAILED")}


def _sha(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def _guard_stale_backups(paths):
    """⛔ **Refuse to start if a `.bak` is lying around.**

    A stale `.bak` means a previous run died between writing a mutant and
    restoring it — so the working tree may ALREADY contain a mutation in a
    tracked source file. Running again would then hash the mutated file as its
    own baseline and restore the mutant as if it were the original.

    ⚠ This is not hypothetical: a disk-full abort left `src/lean_facts.rs`
    holding `asLoanCancel?` where the generator emits `asLoanCancelBlk?`, and
    the tree looked green because the surviving mutant happened to be one the
    cross-check tolerated at the time.
    """
    # ⚠ Scan the whole tree, not just the paths this run will touch: a `.bak`
    # left by a run with a DIFFERENT mutant list is exactly as dangerous, and
    # that is the case that bit us (the guard looked only at its own paths and
    # walked straight into a disk-full abort).
    stale = sorted(set(
        [p + ".bak" for p in paths if os.path.exists(p + ".bak")]
        + [os.path.join(d, f)
           for root in ("src", "tests")
           for d, _, fs in os.walk(root)
           for f in fs if f.endswith(".bak")]))
    if stale:
        print("\n".join([
            "⛔ REFUSING TO RUN: stale mutation backups present.",
            "   A previous run died before restoring. The working tree may",
            "   already contain a MUTATION in a tracked source file.",
            "",
            *(f"   {b}" for b in stale),
            "",
            "   Restore each with:  cp FILE.bak FILE && rm FILE.bak",
            "   For src/lean_facts.rs prefer:  make lean-rust   (regenerate)",
        ]), file=sys.stderr)
        return False
    return True


def _restore(path, want_sha):
    """Put `path` back, and be loud if it cannot be done."""
    bak = path + ".bak"
    try:
        if os.path.exists(bak):
            with open(bak, "rb") as f:
                data = f.read()
            with open(path, "wb") as f:
                f.write(data)
                f.flush()
                os.fsync(f.fileno())
            os.remove(bak)
        # ⚠ `shutil.move` carries the backup's mtime, which predates the
        # mutated write, so cargo can decide the build is fresh and reuse a
        # test binary compiled from the *mutant*. Touch to force a rebuild.
        os.utime(path, None)
    except OSError as e:
        print(f"⛔⛔ COULD NOT RESTORE {path}: {e}", file=sys.stderr)
    if _sha(path) != want_sha:
        print(
            f"⛔⛔ {path} IS STILL MUTATED after restore — DO NOT COMMIT.\n"
            f"    Restore it by hand (for lean_facts.rs: `make lean-rust`).",
            file=sys.stderr,
        )
        return False
    return True


def main():
    # ⚠ Each mutant names the test binary it targets (default `lean_facts`).
    # Every targeted binary must be green before mutating, or a "kill" could
    # just be a pre-existing failure.
    paths = sorted({m[1] for m in MUTANTS})
    if not _guard_stale_backups(paths):
        return 2
    # ⚠ Baseline hashes: every touched file must come out byte-identical.
    shas = {p: _sha(p) for p in paths}
    # ⚠ Safety net for aborts the `finally` cannot reach (disk-full inside the
    # restore, SIGKILL of a child leaving us mid-write, …).
    atexit.register(lambda: [_restore(p, shas[p]) for p in paths
                             if os.path.exists(p + ".bak") or _sha(p) != shas[p]])
    targets = sorted({m[4] if len(m) > 4 else "lean_facts" for m in MUTANTS})
    for t in targets:
        baseline = failing_tests(t)
        if baseline is None or baseline:
            print(f"BASELINE NOT GREEN ({t}): {baseline}", file=sys.stderr)
            return 1
    killed, survived, broken = [], [], []
    for m in MUTANTS:
        name, path, old, new = m[0], m[1], m[2], m[3]
        target = m[4] if len(m) > 4 else "lean_facts"
        src = open(path).read()
        if old not in src:
            broken.append((name, "mutation text not found"))
            continue
        # ⚠ The copy is INSIDE the try: a disk-full here used to leave a
        # partial `.bak` beside an untouched source, and the next iteration
        # would then treat the partial file as the original.
        try:
            shutil.copy(path, path + ".bak")
            open(path, "w").write(src.replace(old, new, 1))
            f = failing_tests(target)
            if f is None:
                broken.append((name, "did not compile"))
            elif name in f:
                killed.append(name)
            else:
                survived.append((name, sorted(f)))
        except OSError as e:
            broken.append((name, f"aborted: {e}"))
        finally:
            restored = _restore(path, shas[path])
        if not restored:
            print(f"⛔ ABORTING after failed restore of {path}", file=sys.stderr)
            return 3
    # ⚠ Final integrity check: nothing may be left mutated.
    dirty = [p for p in paths if _sha(p) != shas[p]]
    if dirty:
        print(f"⛔⛔ LEFT MUTATED: {dirty} — DO NOT COMMIT", file=sys.stderr)
        return 4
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
