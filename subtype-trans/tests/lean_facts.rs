//! **The generated-facts cross-check.**
//!
//! `subtype-trans/src/lean_facts.rs` is emitted from the Lean development
//! by `lake exe subtype-trans`.  This file checks the *hand-written* model against it.
//!
//! It closes the one class the existing `tests/harness.rs` says plainly it
//! cannot close:
//!
//! > ⚠ **What this does NOT catch**, stated plainly: a definition transcribed
//! > wrongly *at birth* from a Lean comment rather than from Lean source —
//! > §141's `Ψ` key, which omitted `ForgetState.comp₁`. […] **Nothing automated
//! > here closes that class.**
//!
//! Every constant used below is *asked of Lean*, never transcribed, so a
//! renamed constructor, a new dispatch arm, a changed measure clause or a
//! changed key fails a test rather than drifting silently.
//!
//! Three kinds of assertion appear here, and they are not equally strong:
//!
//! 1. **Set/shape agreement** — the model's own enumerations must match Lean's.
//!    Fully mechanical.
//! 2. **Behavioural consequences of a clause shape** — Lean says `Gen.mass`'s
//!    `flip` clause is `Transparent`, so `emass` must be invariant under
//!    `Elem::F`.  The bridge from "Lean clause shape" to "Rust property" is
//!    hand-written *once*, here; what it is checked against is generated.
//! 3. **Declared exclusions** — where the model knowingly does not model
//!    something, the gap is listed explicitly so that it is reviewed, and so
//!    that anything *new* still fails.

use subtype_trans::ctx::Ctx;
use subtype_trans::elem::Elem;
use subtype_trans::lean_facts::*;
use subtype_trans::deriv::Rule;
use subtype_trans::measure::State;
use subtype_trans::value::{Val, COV};

// ---------------------------------------------------------------------------
// 1. Constructor sets
// ---------------------------------------------------------------------------

fn names(cs: &[Ctor]) -> Vec<&'static str> {
    let mut v: Vec<&'static str> = cs.iter().map(|c| c.0).collect();
    v.sort_unstable();
    v
}

/// `Elem` must have exactly one variant per `Gen` constructor.
///
/// The mapping is written out rather than counted: a count alone would survive
/// a constructor being renamed, and `Gen.both` — which the model lacked
/// entirely, making one design option unevaluatable — was a *missing name*, not
/// a wrong count.
#[test]
fn elem_mirrors_gen_constructors() {
    let mapping: [(&str, char); 5] = [
        ("base", 'b'),
        ("subst", 's'),
        ("declSub", 'd'),
        ("flip", 'f'),
        ("both", 'o'),
    ];
    assert_eq!(
        GEN_CTORS.len(),
        mapping.len(),
        "Lean `Gen` has {} constructors, the model maps {}: {:?}",
        GEN_CTORS.len(),
        mapping.len(),
        names(GEN_CTORS)
    );
    for (lean, _) in mapping {
        assert!(
            GEN_CTORS.iter().any(|c| c.0 == lean),
            "the model maps a `Gen` constructor `{lean}` that Lean does not have; \
             Lean has {:?}",
            names(GEN_CTORS)
        );
    }
    // and every Lean constructor is mapped
    for c in GEN_CTORS {
        assert!(
            mapping.iter().any(|(lean, _)| *lean == c.0),
            "Lean `Gen` has a constructor `{}` the model does not represent",
            c.0
        );
    }
    // the kind tags are distinct and match the mapping
    let mut kinds: Vec<char> = mapping.iter().map(|(_, k)| *k).collect();
    kinds.sort_unstable();
    kinds.dedup();
    assert_eq!(kinds.len(), 5, "`Elem::kind` tags are not distinct");
}

/// `Val` must have exactly one variant per Lean `Value` constructor.
///
/// Order is deliberately *not* required to agree: the model interns values and
/// never relies on constructor order.  The *set* is what has to agree.
#[test]
fn val_mirrors_value_constructors() {
    let mapping: [(&str, &str); 11] = [
        ("lit", "Lit"),
        ("var", "Var"),
        ("tuple", "Tuple"),
        ("box", "Box"),
        ("bot", "Bot"),
        ("mutBorrow", "MutB"),
        ("shrBorrow", "ShrB"),
        ("mutLoan", "MutL"),
        ("shrLoan", "ShrL"),
        ("adt", "Adt"),
        ("cons", "Cons"),
    ];
    let mut lean = names(VALUE_CTORS);
    let mut modelled: Vec<&str> = mapping.iter().map(|(l, _)| *l).collect();
    modelled.sort_unstable();
    lean.dedup();
    modelled.dedup();
    assert_eq!(
        lean, modelled,
        "the model's `Val` and Lean's `Value` no longer have the same constructors"
    );
}

/// The three variances, and the model's integer encoding of them.
#[test]
fn variance_is_ternary() {
    assert_eq!(
        VARIANCE_CTORS.len(),
        3,
        "Lean `Variance` is no longer ternary: {:?}",
        names(VARIANCE_CTORS)
    );
    assert_eq!(names(VARIANCE_CTORS), ["contravariant", "covariant", "invariant"]);
}

/// The rule-tag inductives must stay in step with the judgements they tag.
///
/// `SubTag` exists precisely so that a `SubtypeT` node has a context-free
/// identity; if `SubtypeT` gains a rule and `SubTag` does not, node identity
/// silently stops distinguishing it.
#[test]
fn tag_inductives_match_their_judgements() {
    assert_eq!(
        names(SUB_TAG_CTORS),
        names(SUBTYPE_T_CTORS),
        "`SubTag` and `SubtypeT` have diverged"
    );
    assert_eq!(
        names(SUB_V_TAG_CTORS),
        names(SUBTYPE_VT_CTORS),
        "`SubVTag` and `SubtypeVT` have diverged"
    );
    assert_eq!(
        names(FORG_TAG_CTORS),
        names(FORGETTABLE_T_CTORS),
        "`ForgTag` and `ForgettableT` have diverged"
    );
}

// ---------------------------------------------------------------------------
// 2. Measure clause shapes, and their behavioural consequences
// ---------------------------------------------------------------------------

fn shape_of(clauses: &[Clause], ctor: &str) -> &'static str {
    clauses
        .iter()
        .find(|c| c.0 == ctor)
        .unwrap_or_else(|| panic!("no `{ctor}` clause in the generated table"))
        .1
}

/// **Every structural measure over `Gen` is transparent to `Gen.flip`.**
///
/// This is the single fact that cost the most: the model skipped flipped
/// elements entirely, so once the splice produced real flips the promise half
/// contributed no charge, and a refutation was lost.  Lean states it clause by
/// clause; here it is read off rather than believed.
#[test]
fn every_gen_measure_is_flip_transparent() {
    let tables: [(&str, &[Clause]); 7] = [
        ("Gen.nodes", GEN_NODES_CLAUSES),
        ("Gen.declSize", GEN_DECLSIZE_CLAUSES),
        ("Gen.mass", GEN_MASS_CLAUSES),
        ("Gen.npromoAt", GEN_NPROMOAT_CLAUSES),
        ("Gen.realSize", GEN_REALSIZE_CLAUSES),
        ("Gen.npromo", GEN_NPROMO_CLAUSES),
        ("Gen.roots", GEN_ROOTS_CLAUSES),
    ];
    for (name, table) in tables {
        assert_eq!(
            table.len(),
            GEN_CTORS.len(),
            "`{name}` has {} clauses but `Gen` has {} constructors — a clause is \
             missing, and the model cannot be checked against a partial table",
            table.len(),
            GEN_CTORS.len()
        );
        assert_eq!(
            shape_of(table, "flip"),
            "Transparent",
            "`{name}`'s `flip` clause is no longer transparent; the model's \
             `unflip` before measuring is now wrong"
        );
        assert_eq!(
            shape_of(table, "both"),
            "Split",
            "`{name}`'s `both` clause no longer charges both halves"
        );
    }
}

/// **The full flip census: exactly eleven functions read through `Gen.flip`.**
///
/// This is the whole of the divergence in which the model was blind to flips at
/// ten sites, turned into one generated table. The set is asserted by name, not
/// by count: an additional transparent function is a new site the model has to
/// account for, and a renamed one is a site it has silently lost.
///
/// ⚠ It is **eleven**, not ten, and the discrepancy is instructive. Taken over
/// `SubtypeTCompose` and `ForgetBack` alone the answer is ten;
/// `Gen.baseCharge` lives in `SubtypeTGhost` and was simply out of scope. Any
/// census is relative to its import closure, and the generator now imports the
/// `Transitivity` aggregate for exactly this reason.
///
/// ⚠ `Gen.IsPromotion` is a **known hole**: Lean cannot generate its equational
/// theorems, so its `flip` clause is not machine-readable and it is absent from
/// this table. It is flip-transparent by inspection of the source, but that is
/// a *read*, not a check — the only such gap in this file.
#[test]
fn flip_transparent_set_is_exactly_the_known_sites() {
    let transparent: Vec<&str> = GEN_FLIP_CLAUSES
        .iter()
        .filter(|(_, shape)| *shape == "Transparent")
        .map(|(n, _)| *n)
        .collect();
    let mut got = transparent.clone();
    got.sort_unstable();
    let mut want = [
        "Gen.Bridging",
        "Gen.HasUnfoldBase",
        "Gen.NoDeclSub",
        "Gen.baseCharge",
        "Gen.declSize",
        "Gen.mass",
        "Gen.nodes",
        "Gen.npromo",
        "Gen.npromoAt",
        "Gen.realSize",
        "Gen.roots",
    ];
    want.sort_unstable();
    assert_eq!(
        got, want,
        "the set of functions transparent to `Gen.flip` has changed; every entry \
         is a site where the model must `unflip` before it measures"
    );
}

/// **`Gen.flipCount` is the only function that counts the wrapper.**
///
/// It is the designated exception, and it must stay the only one: a second
/// wrapper-counting function would mean `unflip` is no longer a sound
/// normalisation for the rest.
#[test]
fn flipcount_is_the_only_wrapper_counter() {
    let counters: Vec<&str> = GEN_FLIP_CLAUSES
        .iter()
        .filter(|(_, shape)| *shape == "Accum")
        .map(|(n, _)| *n)
        .collect();
    assert_eq!(counters, ["Gen.flipCount"]);
}

/// **The views do not agree with each other about `Gen.flip`, and the split is
/// generated rather than remembered.**
///
/// The ADT family reads *through* a flip; the loan/borrow family answers at it
/// without recursing. Testing the ADT arms as though they behaved like the
/// others made the model refuse where Lean accepts.
#[test]
fn adt_views_read_through_flip_and_the_others_do_not() {
    let shape = |n: &str| {
        GEN_FLIP_CLAUSES
            .iter()
            .find(|(k, _)| *k == n)
            .unwrap_or_else(|| panic!("no generated flip clause for `{n}`"))
            .1
    };
    for v in ["Gen.asAdtArg?", "Gen.asAdtField?", "Gen.asAdtHeader?"] {
        assert_eq!(
            shape(v),
            "Rec1",
            "`{v}` no longer reads through `Gen.flip`; the model's ADT arm tests \
             it on the *unflipped* head and would now diverge"
        );
    }
    for v in [
        "Gen.asBoxLeF?",
        "Gen.asMutLoanF?",
        "Gen.asShrBorrowF?",
        "Gen.asShrLoanF?",
        "Gen.asTupleLeF?",
    ] {
        assert_eq!(
            shape(v),
            "Leaf",
            "`{v}` now recurses at `Gen.flip`; the model tests it on the flipped \
             head and would now refuse where Lean accepts"
        );
    }
}

/// **`Gen.declSub` holds no derivation, but it does carry declared types.**
///
/// The asymmetry is easy to get backwards, and it is generated here rather than
/// remembered: `declSub` is `Zero` for the derivation-sized measures and a
/// `Leaf` (the two declared sizes) for `declSize`.
#[test]
fn declsub_clause_shapes() {
    assert_eq!(shape_of(GEN_MASS_CLAUSES, "declSub"), "Zero");
    assert_eq!(shape_of(GEN_NPROMOAT_CLAUSES, "declSub"), "Zero");
    assert_eq!(shape_of(GEN_REALSIZE_CLAUSES, "declSub"), "Zero");
    assert_eq!(shape_of(GEN_NODES_CLAUSES, "declSub"), "Zero");
    assert_eq!(
        shape_of(GEN_DECLSIZE_CLAUSES, "declSub"),
        "Leaf",
        "`Gen.declSize`'s `declSub` clause changed shape; the model charges \
         `size(σ_c) + size(σ_p)` there"
    );
    assert!(
        GEN_DECLSIZE_CLAUSES
            .iter()
            .any(|c| c.0 == "declSub" && c.2.contains("σ_c") && c.2.contains("σ_p")),
        "`Gen.declSize`'s `declSub` clause no longer charges both declared types"
    );
}

/// **The stamp field, made visible.**
///
/// Lean's `DerivSkel.sub` carries `tag, stamp, left, right, children` — five
/// fields. The model's `deriv::Skel` carries `rule, a, b, kids` — four. The
/// missing one is the birth stamp, and the model has no stamp machinery at all,
/// so node identity in the model is coarser than in Lean.
///
/// ⚠ This is a *declared gap*, asserted so that it stays a known quantity: if
/// Lean's node identity changes shape again, this fails rather than drifting.
#[test]
fn deriv_skel_carries_a_stamp_the_model_does_not() {
    let sub = DERIV_SKEL_CTORS
        .iter()
        .find(|(n, _)| *n == "sub")
        .expect("`DerivSkel.sub` is gone");
    assert_eq!(
        sub.1, 5,
        "`DerivSkel.sub` now has {} fields, not 5; Lean's node identity changed \
         shape and the model's 4-field `Skel` must be re-reviewed against it",
        sub.1
    );
    // The two ADT-unfolding tags are what a stamp distinguishes; if either is
    // renamed the model's unfold detection silently stops matching.
    for tag in ["consAdt", "adtStruct"] {
        assert!(
            SUB_TAG_CTORS.iter().any(|(n, _)| *n == tag),
            "`SubTag.{tag}` is gone; the model counts ADT-unfolding nodes by \
             exactly these two tags"
        );
    }
}

/// The chain measures accumulate: head element's charge joined to the tail's.
#[test]
fn chain_measures_accumulate() {
    let tables: [(&str, &[Clause]); 5] = [
        ("GenChain.nodes", GENCHAIN_NODES_CLAUSES),
        ("GenChain.decl", GENCHAIN_DECL_CLAUSES),
        ("GenChain.mass", GENCHAIN_MASS_CLAUSES),
        ("GenChain.npromoAt", GENCHAIN_NPROMOAT_CLAUSES),
        ("GenChain.declSize", GENCHAIN_DECLSIZE_CLAUSES),
    ];
    for (name, table) in tables {
        assert_eq!(table.len(), GEN_CHAIN_CTORS.len(), "`{name}`: clause count");
        assert_eq!(shape_of(table, "single"), "Leaf", "`{name}`: single");
        assert_eq!(shape_of(table, "cons"), "Accum", "`{name}`: cons");
    }
}

/// **The clause shapes, discharged against the model's actual arithmetic.**
///
/// The tests above check what Lean *says*; this one checks that the model
/// *does* it.  `Gen.declSize` and `Gen.mass` are the two measures the model
/// implements per element (`edecl_size`, `emass`), so they are the two that can
/// be discharged directly.
#[test]
fn model_arithmetic_matches_clause_shapes() {
    let mut c = Ctx::new();
    let lit = c.vals.intern(Val::Lit);
    let boxed = c.vals.intern(Val::Box(lit));

    // A `declSub` element: the only element type whose two clause shapes differ
    // between `declSize` (charges both declared types) and `mass` (charges
    // nothing).
    let dsub = Elem::D(lit, boxed, COV);
    assert_eq!(
        c.edecl_size(&dsub),
        c.vals.size_of(lit) + c.vals.size_of(boxed),
        "`edecl_size` on a declSub element disagrees with Lean's `Gen.declSize`"
    );
    assert_eq!(
        c.emass(&dsub),
        0,
        "`emass` on a declSub element disagrees with Lean's `Gen.mass`"
    );

    // A `base` element, which is the reverse: mass is the derivation's size and
    // `declSize` is zero.
    //
    // ⚠ Both element kinds are needed.  `declSub` alone makes every `emass`
    // assertion below vacuous — it charges 0, so `emass(F(e)) == emass(e)`
    // holds even for a model that ignores `Elem::F` entirely.  A mutation test
    // caught exactly that: dropping the `Elem::F` arm of `emass` passed a
    // `declSub`-only version of this test.
    let d = c.d0(Rule::Refl, Some(boxed), Some(boxed));
    let base = Elem::B(c.mk_sv(COV, Some(d), None).expect("mk_sv"));
    assert_eq!(
        c.edecl_size(&base),
        0,
        "`edecl_size` on a base element disagrees with Lean's `Gen.declSize`"
    );
    assert!(
        c.emass(&base) > 0,
        "a base element must carry non-zero mass, or the transparency and split \
         assertions below are vacuous"
    );

    for (kind, e0) in [("declSub", &dsub), ("base", &base)] {
        // `flip` → transparent, for both measures, and at nesting depth 2.
        let f1 = Elem::F(std::rc::Rc::new(e0.clone()));
        let f2 = Elem::F(std::rc::Rc::new(f1.clone()));
        for (label, e) in [("F", &f1), ("F∘F", &f2)] {
            assert_eq!(
                c.edecl_size(e),
                c.edecl_size(e0),
                "`edecl_size` is not transparent to {label} on a {kind} element, \
                 but Lean's `Gen.declSize` flip clause is `Transparent`"
            );
            assert_eq!(
                c.emass(e),
                c.emass(e0),
                "`emass` is not transparent to {label} on a {kind} element, but \
                 Lean's `Gen.mass` flip clause is `Transparent`"
            );
        }
    }

    // `both` → the sum of the two halves, with both halves charging.
    let both = Elem::O(std::rc::Rc::new(dsub.clone()), std::rc::Rc::new(base.clone()));
    assert_eq!(
        c.edecl_size(&both),
        c.edecl_size(&dsub) + c.edecl_size(&base),
        "`edecl_size` on a `both` element does not split, but Lean's clause is `Split`"
    );
    assert_eq!(
        c.emass(&both),
        c.emass(&dsub) + c.emass(&base),
        "`emass` on a `both` element does not split, but Lean's clause is `Split`"
    );
    // …and the sum is not trivially zero on either side.
    assert!(c.edecl_size(&both) > 0 && c.emass(&both) > 0);
}

// ---------------------------------------------------------------------------
// 3. The measure keys
// ---------------------------------------------------------------------------

/// **The `GC`-phase key the construction is actually ordered by.**
///
/// Note that this is *not* `GenChain.measure`: that declaration still reads
/// `c.npromoAt` first, while `composeFuel` takes its fuel from `c.comp₁`.  Both
/// are live in Lean; the model must not confuse them, and the generated tables
/// keep them apart by construction.
#[test]
fn compose_fuel_key_is_comp1_first() {
    assert_eq!(
        COMPOSE_FUEL_KEY,
        ["c.comp₁", "c.decl", "c.mass"],
        "`composeFuel`'s fuel key changed"
    );
    let genchain_measure = MEASURE_KEYS
        .iter()
        .find(|(n, _)| *n == "GenChain.measure")
        .expect("GenChain.measure key missing")
        .1;
    assert_ne!(
        genchain_measure[0], COMPOSE_FUEL_KEY[0],
        "`GenChain.measure` and `composeFuel`'s fuel key now agree on their first \
         component; the model's separate `pol` and `union` measures, and the \
         comments distinguishing them, need revisiting"
    );
}

/// **The `F`-phase key — the one whose mis-transcription produced a retracted
/// headline.**
///
/// Four components, `ForgetState.comp₁` first.  The comment it was once copied
/// from had three.  A length check alone would have caught it.
#[test]
fn forget_rec_key_has_comp1_first_and_four_components() {
    assert_eq!(
        FORGET_REC_KEY.len(),
        4,
        "the `F`-phase key is no longer a four-tuple: {FORGET_REC_KEY:?}"
    );
    assert!(
        FORGET_REC_KEY[0].contains("ForgetState.comp₁"),
        "the `F`-phase key no longer leads with `ForgetState.comp₁`: {FORGET_REC_KEY:?}"
    );
    assert!(FORGET_REC_KEY[1].contains("hf.size"));
    assert!(FORGET_REC_KEY[2].contains("decl"));
    assert!(FORGET_REC_KEY[3].contains("mass"));
}

/// `comp₁` is a *set* size, on both sides.  A sum was tried and can rise.
#[test]
fn comp1_is_a_set_size_on_both_sides() {
    let d = |n: &str| {
        DEFS.iter()
            .find(|(k, _)| *k == n)
            .unwrap_or_else(|| panic!("no generated definition for `{n}`"))
            .1
    };
    assert!(d("DerivSkel.card").contains("dedup"), "`card` is no longer a set size");
    assert!(d("GenChain.comp₁").contains("DerivSkel.card"));
    assert!(d("ForgetState.comp₁").contains("DerivSkel.card"));
    assert!(
        d("ForgetState.nodes").contains("c.nodes") && d("ForgetState.nodes").contains("hf.nodes"),
        "the `F` state's node list no longer unions both halves"
    );
}

// ---------------------------------------------------------------------------
// 4. Dispatch arms
// ---------------------------------------------------------------------------

/// **Arms of `composeFuel` that `Ctx::lean_arm` cannot name.**
///
/// ✅ Now empty. It previously held five entries: the two non-covariant
/// forget-gate arms and `composeMutLoanRightContra` (unreportable), and the two
/// `…DeadLeft` arms (collapsed into one label).
///
/// ⚠ The forget-gate case was worse than "unnamed": the whole branch sat inside
/// a covariant guard, so a contravariant or invariant gated chain fell through
/// and was reported as `FALLBACK (the sorry)` — a *different* arm, not a
/// missing label. Splitting by polarity against `COMPOSE_ARM_POLARITY` fixed a
/// misreport.
///
/// The list is kept rather than deleted so that a future gap has somewhere to
/// be declared, and so a nineteenth arm still fails the count below.
const UNNAMED_BY_LEAN_ARM: &[&str] = &[];

#[test]
fn compose_arms_are_accounted_for() {
    assert_eq!(
        COMPOSE_ARMS.len(),
        19,
        "`composeFuel` now has {} arms, not 19: {:?}",
        COMPOSE_ARMS.len(),
        COMPOSE_ARMS
    );
    // ⭐ The nineteenth arm. It was MISSING from the generated table for as
    // long as the facts file was stale, and a count that reads 18 is the
    // signal that `lean_facts.rs` has gone stale again — not that Lean shrank.
    assert!(
        COMPOSE_ARMS.contains(&"composeMutLoanRightInv"),
        "`composeMutLoanRightInv` is gone from `COMPOSE_ARMS`; \
         `lean_facts.rs` is almost certainly stale (run `make lean-rust`)"
    );
    assert_eq!(
        COMPOSE_ARMS.iter().position(|a| *a == "composeMutLoanRightInv"),
        Some(17),
        "`composeMutLoanRightInv` moved in `composeFuel`'s dispatch ORDER; \
         it must sit between `composeForgetGateInv` and `composeLoanCancel`, \
         because it serves exactly what the invariant forget gate declines"
    );
    for missing in UNNAMED_BY_LEAN_ARM {
        assert!(
            COMPOSE_ARMS.contains(missing),
            "`{missing}` is listed as an unmodelled arm but Lean no longer has it; \
             the exclusion list is stale"
        );
    }
    let named = COMPOSE_ARMS.len() - UNNAMED_BY_LEAN_ARM.len();
    assert_eq!(
        named, 19,
        "the set of `composeFuel` arms `lean_arm` can name has changed"
    );
}

/// **Every arm name Lean has, `lean_arm` can actually produce.**
///
/// Checked against the function's own vocabulary rather than against a comment:
/// each Lean arm name must appear as a literal in `lean_arm`'s source-visible
/// answers. This is the assertion that would have failed for five arms before
/// the fix, and it fails again the moment Lean grows a nineteenth.
#[test]
fn lean_arm_can_name_every_compose_arm() {
    let src = include_str!("../src/shapes.rs");
    let body_start = src.find("pub fn lean_arm").expect("lean_arm is gone");
    // Bound on the *next* method, not on a fixed window: a fixed window silently
    // truncates the function and reports arms as unnameable that are merely
    // further down.
    let body_end = src[body_start + 1..]
        .find("\n    pub fn ")
        .map(|i| body_start + 1 + i)
        .unwrap_or(src.len());
    // ⚠ **Comments are stripped before the scan.**  This is a *text* test, so
    // without this an arm name merely *mentioned* in a comment satisfies it.
    // `make lean-rust-mutate` found exactly that: renaming the returned
    // `"composeForgetGateContra"` left the name behind in the M8 note above the
    // guard, and the mutant survived.  A test a comment can satisfy is not a
    // test of the code.
    let body: String = src[body_start..body_end]
        .lines()
        .filter(|l| !l.trim_start().starts_with("//"))
        .collect::<Vec<_>>()
        .join("\n");
    let body = body.as_str();
    let mut unnameable: Vec<&str> = Vec::new();
    for arm in COMPOSE_ARMS {
        // `composeField`/`composeAdt` are produced with a decoration prefix.
        let bare = arm.trim_start_matches("compose");
        if !body.contains(arm) && !body.contains(bare) {
            unnameable.push(arm);
        }
    }
    assert!(
        unnameable.is_empty(),
        "`lean_arm` cannot name these `composeFuel` arms: {unnameable:?}"
    );
}

#[test]
fn forget_arms_are_fourteen() {
    assert_eq!(
        FORGET_ARMS.len(),
        14,
        "`forgetDispatch` now has {} arms, not 14: {:?}",
        FORGET_ARMS.len(),
        FORGET_ARMS
    );
    // `forgetFront` is the normalisation arm and must come first: the model's
    // walk relies on the front being peeled before any structural arm fires.
    assert_eq!(FORGET_ARMS[0], "forgetFront");
}

/// The arm lists must be free of duplicates and of internal auxiliaries.
///
/// A `._unary`/`._sunfold`/`._proof_N` name leaking into the list would mean the
/// extraction filter had drifted, and the counts above would be meaningless.
#[test]
fn arm_lists_are_clean() {
    for (label, arms) in [("compose", COMPOSE_ARMS), ("forget", FORGET_ARMS)] {
        let mut seen: Vec<&str> = arms.to_vec();
        seen.sort_unstable();
        let n = seen.len();
        seen.dedup();
        assert_eq!(n, seen.len(), "duplicate arm in the {label} list");
        for a in arms {
            assert!(
                !a.contains('.') && !a.starts_with('_'),
                "{label} arm `{a}` looks like an internal auxiliary; the \
                 extraction filter has drifted"
            );
        }
    }
}

// ---------------------------------------------------------------------------
// 5. Node identity: `ustruct` and `union` bracket Lean's `comp₁`
// ---------------------------------------------------------------------------

/// **Neither scored node identity is Lean's, and the gap is exhibited, not
/// argued.**
///
/// Lean's `DerivSkel.sub` carries the birth stamp as part of the skeleton, and
/// `SubtypeT.consAdt`/`.adtStruct` each take `(s : Nat)` for it — both facts are
/// generated (`DERIV_SKEL_CTORS`, `ADT_RULE_PREMISES`). The model's `Skel` has
/// four fields and no stamp, so `measure_ustruct` **merges two structurally
/// identical unfoldings born at different times** that Lean counts separately.
///
/// This test builds exactly that state and shows `ustruct` reporting one node
/// where Lean's identity reports two.
#[test]
fn ustruct_undercounts_where_lean_distinguishes_by_stamp() {
    let mut c = Ctx::new();
    let lit = c.vals.intern(Val::Lit);

    // Two separately allocated but structurally identical ADT-unfolding nodes.
    let d0 = c.mk_d(Rule::ConsAdt, Some(lit), Some(lit), vec![]);
    let d1 = c.mk_d(Rule::ConsAdt, Some(lit), Some(lit), vec![]);
    assert_ne!(d0, d1, "the two nodes must be distinct allocations");
    assert_eq!(
        c.canon(d0),
        c.canon(d1),
        "the two nodes must be structurally identical, or the test proves nothing"
    );

    // Distinct birth stamps — what Lean's `(s : Nat)` records.
    c.sh.stamp.insert(d0, 0);
    c.sh.stamp.insert(d1, 1);

    let e0 = Elem::B(c.mk_sv(COV, Some(d0), None).expect("mk_sv"));
    let e1 = Elem::B(c.mk_sv(COV, Some(d1), None).expect("mk_sv"));
    let st = State::GC(vec![e0, e1]);

    let ustruct = c.measure_ustruct(&st).expect("ustruct").0;
    let ustamp = c.measure_ustamp(&st).expect("ustamp").0;
    let union = c.measure_union(&st).expect("union").0;

    assert_eq!(ustruct, 1, "structural identity should merge the two nodes");
    assert_eq!(ustamp, 2, "Lean's stamped identity should keep them apart");
    assert_eq!(union, 2, "allocation identity also keeps them apart here");
    assert!(
        ustruct < ustamp,
        "`ustruct` under-counts relative to Lean's `comp₁`: {ustruct} < {ustamp}"
    );
}

/// The stamp is not incidental — it is a premise of the two unfolding rules.
#[test]
fn both_unfold_rules_carry_a_stamp_premise() {
    for rule in ["SubtypeT.consAdt", "SubtypeT.adtStruct"] {
        let ps = ADT_RULE_PREMISES
            .iter()
            .find(|(n, _)| *n == rule)
            .unwrap_or_else(|| panic!("no premise table for `{rule}`"))
            .1;
        assert!(
            ps.iter().any(|(n, k)| *n == "s" && *k == "scalar"),
            "`{rule}` no longer takes the birth stamp `s`; node identity changed \
             shape and `measure_ustamp` must be re-derived"
        );
    }
}

// ---------------------------------------------------------------------------
// 6. Arm polarity — the contravariant/invariant gate rows
// ---------------------------------------------------------------------------

fn arm_polarity(name: &str) -> &'static str {
    COMPOSE_ARM_POLARITY
        .iter()
        .find(|(n, _, _)| *n == name)
        .unwrap_or_else(|| panic!("no polarity entry for `{name}`"))
        .1
}

/// **The forget gate is three arms at three polarities, not one family.**
///
/// The model previously answered a single collective label, and — worse — only
/// under a covariant guard, so contravariant and invariant gated chains were
/// reported as the fall-through. This pins Lean's split.
#[test]
fn forget_gate_is_one_arm_per_polarity() {
    assert_eq!(arm_polarity("composeForgetGate"), "covariant");
    assert_eq!(arm_polarity("composeForgetGateContra"), "contravariant");
    assert_eq!(arm_polarity("composeForgetGateInv"), "invariant");
    assert_eq!(arm_polarity("composeMutLoanRight"), "covariant");
    assert_eq!(arm_polarity("composeMutLoanRightContra"), "contravariant");
    // ⭐ The invariant polarity is served TWICE.
    assert_eq!(arm_polarity("composeMutLoanRightInv"), "invariant");
}

/// Every arm is polarity-restricted or not, and the split must stay small:
/// exactly six arms case on the polarity, and each fires at exactly one.
///
/// ⭐ Six, not five: `composeMutLoanRightInv` is `invariant`-only, so the
/// invariant polarity now has **two** servers (`composeForgetGateInv` and this
/// one) where every other polarity has one gate arm and one `mutLoanRight` arm.
#[test]
fn polarity_restricted_arms_are_exactly_six() {
    let restricted: Vec<&str> = COMPOSE_ARM_POLARITY
        .iter()
        .filter(|(_, p, _)| *p != "any")
        .map(|(n, _, _)| *n)
        .collect();
    assert_eq!(
        restricted.len(),
        6,
        "the set of polarity-restricted arms changed: {restricted:?}"
    );
    for (n, p, _) in COMPOSE_ARM_POLARITY {
        assert!(
            !p.contains('+'),
            "arm `{n}` fires at more than one polarity ({p}); the extraction may \
             have regressed to reading the wrong `casesOn` arguments"
        );
        assert_ne!(*p, "none", "arm `{n}` can never fire");
    }
}

/// Every arm the polarity table names is an arm, and vice versa.
#[test]
fn polarity_table_covers_every_arm() {
    assert_eq!(COMPOSE_ARM_POLARITY.len(), COMPOSE_ARMS.len());
    for (n, _, _) in COMPOSE_ARM_POLARITY {
        assert!(COMPOSE_ARMS.contains(n), "`{n}` is not a `composeFuel` arm");
    }
}

// ---------------------------------------------------------------------------
// 7. F-side births
// ---------------------------------------------------------------------------

/// **`FGen.subst` is an `F`-side block**, and its existence is the birth
/// obligation a coverage counter has to discharge.
///
/// The model's dead generator branch — months of scoring a shape that was never
/// produced — is not detectable from a constructor set alone. What *is*
/// generatable is the list of things that must be born, which is what turns
/// "did we ever build one?" into a question with a fixed, checkable answer set.
#[test]
fn fgen_has_a_block_constructor() {
    assert_eq!(
        names(FGEN_CTORS),
        ["base", "subst"],
        "`FGen`'s constructors changed; the `F`-side birth obligations are no \
         longer the two the model assumes"
    );
}

// ---------------------------------------------------------------------------
// 8. THE RULES THEMSELVES — the calculus, generated from Lean
// ---------------------------------------------------------------------------
//
// Everything above is *about* the rules (measures, keys, dispatch). This section
// is the rules: `SUBTYPE_RULES` and `FORGETTABLE_RULES` are emitted from the
// `Subtype` and `Forgettable` inductives, and this is the model consuming them.
//
// Slots name where a premise argument sits in the conclusion: `L`n` is the n-th
// argument of the left endpoint, `R`n` the right, bare `L`/`R` the endpoint
// itself. A premise listed `["R1", "L1"]` is therefore **reversed**.

fn rule<'a>(rules: &'a [LeanRule], name: &str) -> &'a LeanRule {
    rules
        .iter()
        .find(|(c, _, _, _)| *c == name)
        .unwrap_or_else(|| panic!("no rule `{name}`"))
}

/// The generated rule set must be in bijection with the model's `Rule` tags.
///
/// ⚠ It is not, and this is a real finding: the model has **21** Subtype-side
/// tags where Lean has 19. `Rule::Var` and `Rule::Lit` have no `Subtype`
/// constructor — Lean derives a variable or literal at the head through
/// `Subtype-Refl`. They are reachable only through `blk_rule`, which labels a
/// substitution block by the *head shape* of its declared type, and for `var`
/// and `lit` heads there is no structural rule to name.
///
/// The two extra tags are declared here rather than silently tolerated.
const MODEL_ONLY_SUBTYPE_TAGS: &[&str] = &["Var", "Lit"];

#[test]
fn subtype_rules_match_the_model_rule_tags() {
    let lean: Vec<String> = SUBTYPE_RULES
        .iter()
        .map(|(c, _, _, _)| {
            let mut s = c.to_string();
            s[..1].make_ascii_uppercase();
            s
        })
        .collect();
    assert_eq!(
        lean.len(),
        19,
        "Lean `Subtype` no longer has 19 rules: {lean:?}"
    );
    // Every Lean rule must have a model tag.
    let src = include_str!("../src/deriv.rs");
    let enum_start = src.find("pub enum Rule {").expect("Rule enum is gone");
    let enum_end = src[enum_start..].find('}').unwrap() + enum_start;
    let body = &src[enum_start..enum_end];
    for r in &lean {
        assert!(
            body.contains(&format!("\n    {r},")),
            "Lean `Subtype.{r}` has no `Rule::{r}` tag in the model"
        );
    }
    for extra in MODEL_ONLY_SUBTYPE_TAGS {
        assert!(
            !lean.contains(&extra.to_string()),
            "`Rule::{extra}` now *is* a Lean `Subtype` rule; the declared \
             model-only list is stale"
        );
    }
}

/// **The orientation of `Subtype-MutableBorrow`, read from Lean.**
///
/// The promise half of a mutable borrow is *contravariant*: Lean's premise is
/// `Subtype D Δ Γ τ'_p τ_p`, i.e. right-then-left. The current half is
/// covariant. This is the single fact the model's hand-written block
/// (`self.subtype(g, b2, a2, dd)` — arguments swapped) has to get right, and
/// getting it backwards would be invisible to any test that only checks *which*
/// rules exist.
#[test]
fn mut_borrow_promise_is_contravariant_in_lean() {
    let (_, lhs, rhs, prems) = rule(SUBTYPE_RULES, "mutBorrow");
    assert_eq!((*lhs, *rhs), ("mutBorrow", "mutBorrow"));
    assert_eq!(prems.len(), 3);
    assert_eq!(prems[0], ("LftGe", false, &["L0", "R0"][..], ""));
    assert_eq!(
        prems[1],
        ("Subtype", false, &["R1", "L1"][..], ""),
        "the promise premise is no longer reversed; the model's swapped \
         `subtype(g, b2, a2)` would now be wrong"
    );
    assert_eq!(
        prems[2],
        ("Subtype", false, &["L2", "R2"][..], ""),
        "the current premise is no longer covariant"
    );
}

/// **A premise can change the lifetime context, and that is now extracted.**
///
/// `Subtype-MutableLoan-Right` checks its premise under `Γ.kill α`. The model
/// does this (`self.subtype(&g.kill(*b1), a, b2, dd)`), but until the context
/// column existed the generated table was *silent* about it — a model that
/// forgot the `kill` would have matched every other fact here while being
/// unsound. It is the one premise-level fact beyond endpoints and orientation
/// that this slice checks.
#[test]
fn mut_loan_right_kills_the_lifetime() {
    let (_, _, rhs, prems) = rule(SUBTYPE_RULES, "mutLoanRight");
    assert_eq!(*rhs, "mutLoan");
    assert_eq!(prems[0].0, "Subtype");
    assert_eq!(
        prems[0].3, "Γ.kill α",
        "`Subtype-MutableLoan-Right` no longer checks its premise under a killed \
         lifetime; `prover.rs`'s `g.kill(*b1)` is now wrong"
    );
    // …and the sibling rules do *not* kill.
    for r in ["mutLoanSame", "shrLoanRight"] {
        let (_, _, _, ps) = rule(SUBTYPE_RULES, r);
        assert!(
            ps.iter().all(|p| p.3.is_empty()),
            "`{r}` now changes the lifetime context; the model does not"
        );
    }
}

/// **…and the model actually behaves that way.** The structural check above
/// says what Lean requires; this one drives the model's own prover.
///
/// `&mut (⊥ i32 | i32) ≤ &mut (i32 | i32)` holds **iff** the promise half is
/// contravariant: it needs `i32 ≤ ⊥ i32` (true, by `Subtype-Bot`), not
/// `⊥ i32 ≤ i32` (false). The converse direction is the control: it must fail.
/// A model with the promise premise the right way round passes both; one with
/// it straight fails both.
#[test]
fn model_prover_reproduces_mut_borrow_orientation() {
    use subtype_trans::ce5::core::{bot, intern, litn, lopt, mb};
    use subtype_trans::ce5::decl::DeclCtx;
    use subtype_trans::ce5::lft::{set_universe, LftCtx};
    use subtype_trans::ce5::prover::{Prover, TyVarCtx};
    use std::collections::{BTreeSet, HashMap};

    let d = DeclCtx::new(HashMap::new());
    let delta = TyVarCtx::new(BTreeSet::new(), BTreeSet::new());
    // ⚠ The lifetime must be **live**. `lopt(None)` is dead by `Lft-Empty-Dead`
    // (`lft.rs`: `dead.insert(None)`), which makes
    // `Subtype-MutableBorrow-Dead-Right` fire and accept both directions — the
    // first version of this test used it and concluded the model had no
    // orientation at all. A vacuously-permissive context is as bad as a
    // vacuously-true assertion.
    // ⚠ …and it must be in the lifetime *universe*. `lft_sat` seeds reflexivity
    // only over `opts() = (None,) ++ UNIVERSE`, so a name outside it is not even
    // `≤` itself and `Subtype-MutableBorrow`'s `LftGe` premise fails — which
    // presents as the model rejecting a judgement it actually accepts.
    let al = intern("a");
    set_universe(&[al]);
    let g = LftCtx::new([al].into_iter().collect(), BTreeSet::new(), BTreeSet::new());
    let mut p = Prover::new(&d, delta);

    let lft = lopt(Some("a"));
    let i32v = litn("i32");
    let a = mb(lft, bot(i32v.clone()), i32v.clone()); // &'a mut (⊥ i32 | i32)
    let b = mb(lft, i32v.clone(), i32v.clone()); // &'a mut (i32 | i32)

    // The two ingredient facts, so a failure localises.
    assert!(
        p.subtype(&g, &i32v, &bot(i32v.clone()), 20),
        "`i32 ≤ ⊥ i32` must hold, or the orientation test proves nothing"
    );
    assert!(
        !p.subtype(&g, &bot(i32v.clone()), &i32v, 20),
        "`⊥ i32 ≤ i32` must fail, or the orientation test is symmetric and vacuous"
    );

    assert!(
        p.subtype(&g, &a, &b, 20),
        "the model rejects `&mut (⊥ i32 | i32) ≤ &mut (i32 | i32)`; its promise \
         premise is not contravariant, contradicting SUBTYPE_RULES"
    );
    assert!(
        !p.subtype(&g, &b, &a, 20),
        "the model accepts the converse; its promise premise is not oriented at all"
    );
}

/// The `Forgettable` rules, and their bijection with the model's `F…` tags.
#[test]
fn forgettable_rules_match_the_model_rule_tags() {
    assert_eq!(
        FORGETTABLE_RULES.len(),
        13,
        "Lean `Forgettable` no longer has 13 rules"
    );
    let src = include_str!("../src/deriv.rs");
    let enum_start = src.find("pub enum Rule {").expect("Rule enum is gone");
    let enum_end = src[enum_start..].find('}').unwrap() + enum_start;
    let body = &src[enum_start..enum_end];
    for (c, _, _, _) in FORGETTABLE_RULES {
        let mut s = c.to_string();
        s[..1].make_ascii_uppercase();
        assert!(
            body.contains(&format!("\n    F{s},")),
            "Lean `Forgettable.{c}` has no `Rule::F{s}` tag in the model"
        );
    }
}

/// Every rule's endpoints must be a known `Value` constructor or `?`
/// (an unconstrained endpoint, as in `Subtype-Refl`).
#[test]
fn rule_endpoints_are_value_constructors() {
    for rules in [SUBTYPE_RULES, FORGETTABLE_RULES] {
        for (c, lhs, rhs, _) in rules {
            for e in [lhs, rhs] {
                assert!(
                    *e == "?" || VALUE_CTORS.iter().any(|(n, _)| n == e),
                    "rule `{c}` has endpoint head `{e}`, which is not a `Value` \
                     constructor"
                );
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 8. ⚠⚠ The ends assertion — which END of the chain each guard reads
// ---------------------------------------------------------------------------

// (see the module header) — this section is the anti-drift check for the
// defect class that produced M1-M5, M8 and M9: *the model tests one end where
// Lean reads the other, or both*.

use subtype_trans::deriv::DId;
use subtype_trans::value::{ENDS_HEAD, ENDS_TAIL};
use subtype_trans::value::{CON, INV};

fn view_reads(name: &str) -> &'static str {
    CHAIN_VIEW_READS
        .iter()
        .find(|(n, _)| *n == name)
        .unwrap_or_else(|| panic!("no `Reads` entry for `{name}`; add it to `chainViews`"))
        .1
}

/// A `base` element applying `rule` at polarity `pol`, with a mutable-loan
/// right endpoint so the loan views have something to read.
fn base_at(c: &mut Ctx, rule: Rule, pol: i8) -> Elem {
    let inner = c.vals.intern(Val::Lit);
    let ml = c.vals.intern(Val::MutL(inner));
    let d: DId = c.mk_d(rule, Some(inner), Some(ml), vec![]);
    let sv = match pol {
        p if p == COV => c.mk_sv(COV, Some(d), None),
        p if p == CON => c.mk_sv(CON, None, Some(d)),
        _ => c.mk_sv(INV, Some(d), Some(d)),
    }
    .expect("mk_sv");
    Elem::B(sv)
}

fn ends_of(c: &mut Ctx, chain: &[Elem]) -> (String, u8) {
    let arm = c.lean_arm(chain).expect("lean_arm");
    (arm, c.arm_ends)
}

/// **⚠⚠ The ends assertion.**
///
/// For each `composeFuel` arm, the set of chain ENDS `lean_arm` consults before
/// answering must equal the set the arm's Lean view actually constrains, as
/// recorded in the *generated* `CHAIN_VIEW_READS` — which is derived from the
/// view's `cons` **equation body**, not from its name.
///
/// ⚠ Why the name is not good enough, stated once: `GenChain.asMutLoanRight?`
/// reads **both** ends (tail recursion, then §64's row 3 gating at the head)
/// while its name implies neither. A classifier keyed on the `…First?`/`…Last?`
/// suffix calls it `SCAN`, a "no arm reads both ends" invariant then passes
/// vacuously, and defect M5 — thirteen covariant chains reported as the `sorry`
/// although Lean claims them — survives the check that was written to catch it.
///
/// Acceptance, both verified by introducing the defect and watching this fail:
///
/// * **M4**: testing `composeMutLoanRightContra` at `chain[len-1]` makes the
///   observed ends `{TAIL}` where Lean's `asMutLoanRightFirst?` is `HEAD`.
/// * **M5**: testing `composeMutLoanRight` at `chain[len-1]` only makes the
///   observed ends `{TAIL}` where Lean's `asMutLoanRight?` is `BOTH`.
#[test]
fn arm_of_consults_the_ends_lean_reads() {
    // (arm, its Lean chain view, chains that must make the arm fire)
    let cases: &[(&str, &str, &[(Rule, i8, Rule, i8)])] = &[
        (
            "composeMutLoanRight",
            "GenChain.asMutLoanRight?",
            &[
                // gate at the TAIL — the alternative that recurses
                (Rule::MutLoan, COV, Rule::MutLoanRight, COV),
                // ⚠ gate at the HEAD with a `mutLoan` tail — §64 row 3 (M5)
                (Rule::MutLoanRight, COV, Rule::MutLoan, COV),
            ],
        ),
        (
            "composeMutLoanRightContra",
            "GenChain.asMutLoanRightFirst?",
            // ⚠ head only, and NOT recursive (M4)
            &[(Rule::MutLoanRight, CON, Rule::MutLoan, CON)],
        ),
        (
            "composeMutLoanDeadLeft",
            "GenChain.asMutLoanDeadLeft?",
            &[(Rule::MutLoanDeadLeft, COV, Rule::MutLoan, COV)],
        ),
        (
            "composeMutLoanSame",
            "GenChain.asMutLoanSame?",
            &[
                // gate at the TAIL — the plain `cons` recursion
                (Rule::MutLoan, COV, Rule::MutLoanSame, COV),
                // ⭐ gate at the HEAD, mutable-loan BLOCK at the tail — R1's
                // `GenChain.endReadArm?` fold (D7). No last-element rule test
                // can see this: the last element is a *block*.
                (Rule::MutLoanSame, COV, Rule::MutLoan, COV),
            ],
        ),
        (
            "composeShrLoanRight",
            "GenChain.asShrLoanRight?",
            &[
                (Rule::ShrLoan, COV, Rule::ShrLoanRight, COV),
                // ⭐ The shared twin has SINCE been folded too
                // (`GenChain.shrEndReadArm?`), so the mutable/shared fold
                // asymmetry is gone and this row must fire at the head.
                (Rule::ShrLoanRight, COV, Rule::ShrLoan, COV),
            ],
        ),
    ];
    for (arm, view, chains) in cases {
        let want = view_reads(view);
        let mut seen: u8 = 0;
        let mut fired = false;
        for (r0, p0, r1, p1) in *chains {
            let mut c = Ctx::new();
            let e0 = base_at(&mut c, *r0, *p0);
            let e1 = base_at(&mut c, *r1, *p1);
            let (got, ends) = ends_of(&mut c, &[e0, e1]);
            assert_eq!(
                &got, arm,
                "`{arm}` no longer claims a chain its Lean view \
                 (`{view}`, Reads = {want}) does claim. This is the M4/M5/M8 \
                 failure mode: re-check `shapes.rs::lean_arm`."
            );
            fired = true;
            seen |= ends;
        }
        assert!(fired, "no chain exercised `{arm}`");
        let got = match (seen & ENDS_HEAD != 0, seen & ENDS_TAIL != 0) {
            (true, true) => "BOTH",
            (true, false) => "HEAD",
            (false, true) => "TAIL",
            (false, false) => "NONE",
        };
        assert_eq!(
            got, want,
            "`{arm}` consults {got} of the chain, but its Lean view `{view}` \
             constrains {want} (generated from the `cons` equation body). \
             A guard that reads the wrong end does not merely mislabel — it \
             reports the `sorry` fall-through on chains Lean claims."
        );
    }
}

/// **⚠⚠ M9 — exactly one shape/loan/borrow family does not see through a
/// `Gen.flip`, and it is `mutBorrow`.**
///
/// Generated routing (`GEN_B_DELEGATES`), not a name: `Gen.asMutBorrowBlkF?`
/// exists, so "there is no F-view for mutBorrow" would have been false. What
/// decides is that `asMutBorrowB?` delegates to `Gen.asMutBorrow?`, whose
/// `flip` arm is a bare `none`, while the other five delegate to a `…F?`.
///
/// The model treated all six alike with a raw `ehead` (which answers `"FLIP"`),
/// so a chain of flipped boxes fell through to the `sorry` although
/// `composeBox` claims it — the dominant term in the measured residue.
#[test]
fn exactly_mutborrow_lacks_a_flip_transparent_step() {
    let delegates = |n: &str| -> &'static [&'static str] {
        GEN_B_DELEGATES
            .iter()
            .find(|(m, _)| *m == n)
            .unwrap_or_else(|| panic!("no `GEN_B_DELEGATES` row for `{n}`"))
            .1
    };
    for n in [
        "Gen.asBoxB?",
        "Gen.asTupleB?",
        "Gen.asMutLoanB?",
        "Gen.asShrLoanB?",
        "Gen.asShrBorrowB?",
    ] {
        assert!(
            delegates(n).iter().any(|d| d.ends_with("F?")),
            "`{n}` no longer delegates to a flip-transparent `…F?` view; \
             `lean_arm`'s `fheads` must stop peeling a flip for this family"
        );
    }
    // ⚠⚠ RESTATED AFTER STEP 1. `Gen.asMutBorrowF?` landed, so mutBorrow now
    // reaches a `…F?` step like the other five and THAT asymmetry is gone.
    assert!(
        delegates("Gen.asMutBorrowB?")
            .iter()
            .any(|d| d.ends_with("F?")),
        "`Gen.asMutBorrowB?` no longer reaches a `…F?` view — step 1 appears \
         to have been reverted"
    );
    // ⚠⚠ The asymmetry that REMAINS, and it is an ABSENCE: there is no
    // `Gen.asMutBorrowBlk?`, so `asMutBorrowF?` reads through the flip and
    // lands on a view with no block arm. That is why step 1's widening claims
    // ZERO — measured, identical residue with and without it.
    assert!(
        GEN_BLK_VIEWS.iter().any(|v| *v == "Gen.asMutLoanBlk?"),
        "`Gen.asMutLoanBlk?` has vanished; the contrast is meaningless"
    );
    assert!(
        !GEN_BLK_VIEWS.iter().any(|v| v.contains("MutBorrow")),
        "⚠⚠ A mutable-borrow `…Blk?` view now EXISTS ({GEN_BLK_VIEWS:?}). If it \
         is routed in, `flip(subst at mutBorrow)` becomes readable, \
         `AllElemView` starts HOLDING on §A's chains, and the `W1` \
         fall-throughs must be re-measured — step 1 would finally claim \
         something."
    );
}

/// **⚠⚠ M10 — the four intro/elim guards must read the rule Lean reads AT EACH
/// POLARITY, not the covariant one everywhere.**
///
/// `COMPOSE_ARM_POLARITY` records these arms as `"any"`, which is true and not
/// enough: the arm fires at all three variances, but the *rule it matches*
/// moves. `DESC_POLARITY_RULES` is generated from the `SubtypeVT.desc…?`
/// bodies — specifically from which alternatives of the inner `SubtypeT.casesOn`
/// are not literally `none` — and states the intro/elim duality directly.
///
/// The model gated all four on `pol == COV` with the covariant rule hard-coded,
/// so contravariant and invariant chains Lean claims were reported as the
/// `sorry` fall-through. `shapes.rs::desc_fires` is the fix; this pins it.
#[test]
fn desc_views_swap_intro_and_elim_at_contravariant() {
    let rules = |view: &str, pol: &str| -> &'static [&'static str] {
        DESC_POLARITY_RULES
            .iter()
            .find(|(v, p, _)| *v == view && *p == pol)
            .unwrap_or_else(|| panic!("no `DESC_POLARITY_RULES` row for {view}/{pol}"))
            .2
    };
    // The duality, stated as the pairs `shapes.rs::lean_arm` passes to
    // `desc_fires(elem, cov, con)`.
    for (view, cov, con) in [
        ("descMutLoanSame?", "mutLoanSame", "mutLoanDeadLeft"),
        ("descShrLoanRight?", "shrLoanRight", "shrLoanDeadLeft"),
        ("descMutLoanDeadLeft?", "mutLoanDeadLeft", "mutLoanSame"),
        ("descShrLoanDeadLeft?", "shrLoanDeadLeft", "shrLoanRight"),
    ] {
        assert_eq!(
            rules(view, "covariant"),
            [cov],
            "`{view}` no longer reads `{cov}` at covariant"
        );
        assert_eq!(
            rules(view, "contravariant"),
            [con],
            "`{view}` no longer reads `{con}` at contravariant. The model's \
             `desc_fires({cov}, {con})` pair in `lean_arm` is now wrong, and a \
             wrong pair here does not mislabel — it reports the `sorry` \
             fall-through on chains Lean claims (defect M10)."
        );
        assert_ne!(
            cov, con,
            "the intro/elim duality has collapsed for `{view}`; if covariant \
             and contravariant now read the same rule, `desc_fires` should be \
             simplified rather than left stating a distinction that is gone"
        );
    }
    // ⚠ And the gate views are the contrast: genuinely one polarity each.
    assert_eq!(rules("descMutLoanRight?", "covariant"), ["mutLoanRight"]);
    assert!(rules("descMutLoanRight?", "contravariant").is_empty());
    assert!(rules("descMutLoanRight?", "invariant").is_empty());
    assert!(rules("descMutLoanRightFirst?", "covariant").is_empty());
    assert_eq!(
        rules("descMutLoanRightFirst?", "contravariant"),
        ["mutLoanRight"]
    );
}

/// **⚠⚠ The name-suffix heuristic is WRONG, and this test says so mechanically.**
///
/// An earlier anti-drift proposal derived a view's end-reading from its name:
/// `…First?` ⇒ HEAD, `…Last?` ⇒ TAIL, else SCAN. Checked row-by-row against the
/// generated `CHAIN_VIEW_READS` — which is derived from each view's `cons`
/// **equation body** — that rule misclassifies **5 of the 14** views named in
/// `COMPOSE_ARM_POLARITY`.
///
/// This test asserts the divergence *in the direction that matters*: for each
/// known-misclassified view, the structural tag must NOT be what the name
/// implies. If someone ever "simplifies" the generator back to the name rule,
/// this fails.
///
/// ⚠ Two of the five are misclassified because the heuristic reads the wrong
/// name: `asMutLoanDeadLeft?` / `asShrLoanDeadLeft?` have no suffix themselves,
/// but their bodies *delegate* to `…First?` views. The information the rule
/// wants is one level down, in the body.
///
/// ⚠⚠ And the worst row: `asMutLoanRight?` reads BOTH ends with no suffix at
/// all, so the name rule calls it SCAN — making a "no arm may read both ends"
/// invariant pass vacuously on the one arm that violates it. That is how M5
/// survived a check written to catch it.
#[test]
fn the_name_suffix_heuristic_disagrees_with_the_lean_bodies() {
    fn name_derived(view: &str) -> &'static str {
        if view.ends_with("First?") {
            "HEAD"
        } else if view.ends_with("Last?") {
            "TAIL"
        } else {
            "SCAN"
        }
    }
    // (view, what the NAME implies, what the BODY says)
    let misclassified = [
        // ⭐ BOTH, not TAIL: `Step/Loans.lean` folded `GenChain.endReadArm?`
        // into `asMutLoanSame?`'s `cons`/`none` branch (D7) and has SINCE
        // folded `GenChain.shrEndReadArm?` into the shared twin. The
        // mutable/shared fold asymmetry no longer exists.
        ("GenChain.asMutLoanSame?", "BOTH"),
        ("GenChain.asShrLoanRight?", "BOTH"),
        ("GenChain.asMutLoanDeadLeft?", "HEAD"),
        ("GenChain.asShrLoanDeadLeft?", "HEAD"),
        ("GenChain.asMutLoanRight?", "BOTH"),
    ];
    for (view, structural) in misclassified {
        assert_eq!(
            view_reads(view),
            structural,
            "`{view}`'s structural end-reading changed"
        );
        assert_ne!(
            name_derived(view),
            structural,
            "`{view}` is no longer misclassified by the name-suffix rule. If the \
             Lean definition genuinely changed, update this list — but do NOT \
             conclude the name rule is safe: it is checked here precisely so \
             that reverting the generator to it is a build failure."
        );
    }
    // The one row the name rule gets right, kept as the non-vacuity control.
    assert_eq!(view_reads("GenChain.asMutLoanRightFirst?"), "HEAD");
    assert_eq!(name_derived("GenChain.asMutLoanRightFirst?"), "HEAD");
}

/// **⚠⚠ The window axis — a fact no HEAD/TAIL tag can express.**
///
/// `GenChain.asLoanCancel?` / `asLoanCancelBlk?` match `| .cons g (.single h)`
/// **and** `| .cons g (.cons h t)`: they destructure the **first two** elements
/// and accept any length ≥ 2. A model that tests a pair other than the leading
/// one, or that offers them a single-element chain, is wrong in a way the end
/// axis is blind to.
///
/// ⚠ This also refutes a claim made in review — that `asLoanCancel?` matches
/// "a chain of length exactly 2". It has a second, **open** clause, so it is
/// pairwise but not length-restricted, and the generator emits `WINDOW2`
/// *without* `-CLOSED` to say exactly that.
#[test]
fn loan_cancel_is_pairwise_but_not_length_restricted() {
    let window = |v: &str| -> &'static str {
        CHAIN_VIEW_WINDOW
            .iter()
            .find(|(n, _)| *n == v)
            .unwrap_or_else(|| panic!("no `CHAIN_VIEW_WINDOW` entry for `{v}`"))
            .1
    };
    for v in ["GenChain.asLoanCancel?", "GenChain.asLoanCancelBlk?"] {
        assert_eq!(
            window(v),
            "WINDOW2",
            "`{v}` changed its leading-window width or became length-restricted; \
             `step.rs::peel_middle_loan` scans ADJACENT PAIRS and must be \
             re-derived if either moved"
        );
    }
    // ⭐ `asMutLoanSame?` / `asShrLoanRight?` are ALSO WINDOW2 now: both
    // `cons` arms fall to an end-read arm on `| .single blk`, which is a
    // second leading element destructured. They are listed rather than
    // skipped so that a THIRD view widening its window still fails here.
    for v in ["GenChain.asMutLoanSame?", "GenChain.asShrLoanRight?"] {
        assert_eq!(
            window(v),
            "WINDOW2",
            "`{v}` is no longer a two-element window; the end-read fold in \
             `Step/Loans.lean` has been reverted and `shapes.rs`'s \
             `end_read_arm` / `shr_end_read_arm` must go with it"
        );
    }
    // Every other view destructures one leading element and recurses.
    for (v, w) in CHAIN_VIEW_WINDOW {
        if v.contains("LoanCancel")
            || *v == "GenChain.asMutLoanSame?"
            || *v == "GenChain.asShrLoanRight?"
        {
            continue;
        }
        assert_eq!(
            *w, "WINDOW1",
            "`{v}` now destructures a multi-element prefix; the model's \
             single-element guards cannot be right for it"
        );
    }
}

/// **⚠⚠ `composeLoanCancel` was repointed to `GenChain.asLoanCancelBlk?`.**
///
/// `Step/BlockCancel.lean` landed and moved the arm's guard off
/// `GenChain.asLoanCancel?`. The new view admits a pair Lean previously refused:
/// a covariant `Subtype-SharedBorrow-Dead-Right` gate followed by a **block**
/// over a `.shrBorrow` declared type (`Gen.contractShrBlk?`). The shipped
/// `Gen.pairContract?` is base-only in every arm, so the model's
/// `peel_middle_loan` — which demanded `Elem::B` on both sides — could not
/// represent that pair at all and reported the `sorry` fall-through.
///
/// If the arm is ever repointed again, this fails rather than the model quietly
/// mirroring a view Lean no longer uses.
#[test]
fn loan_cancel_guards_on_the_block_aware_view() {
    let views = COMPOSE_ARM_POLARITY
        .iter()
        .find(|(n, _, _)| *n == "composeLoanCancel")
        .expect("no polarity row for `composeLoanCancel`")
        .2;
    assert_eq!(
        views,
        &["GenChain.asLoanCancelBlk?"],
        "`composeLoanCancel` no longer guards on `GenChain.asLoanCancelBlk?`. \
         `step.rs::peel_middle_loan` mirrors `Gen.pairContractBlk?`, including \
         its `contractShrBlk?` half; re-derive it against whatever the arm now \
         reads."
    );
}

// ---------------------------------------------------------------------------
// 9. ⚠⚠ The narrow / wide / `…F?` triple — the standing check, encoded
// ---------------------------------------------------------------------------

/// **⚠⚠ Which LAYER of the view stack does the dispatch actually reach?**
///
/// The project's most productive source of false conclusions is *confusing a
/// narrow view with the wide view the dispatch actually calls* — four
/// independent appearances, twice in Lean docstrings and twice in this model.
/// An end-tag cannot catch any of them.
///
/// This walks the stack mechanically, over two generated tables:
///
/// ```text
///   GenChain.asX?  --CHAIN_VIEW_DELEGATES-->  Gen.asXB?
///   Gen.asXB?      --GEN_B_DELEGATES------->  Gen.asXF?   (flip-transparent)
///                                          or Gen.asX?    (NOT transparent)
/// ```
///
/// and asserts the answer the model's `lean_arm` depends on: five of the six
/// shape/loan/borrow families reach a flip-transparent `…F?` step, and
/// **`mutBorrow` does not**.
///
/// ⚠ A naming argument would be false here: `Gen.asMutBorrowBlkF?` exists. Only
/// the routing decides, which is why both tables are generated.
#[test]
fn the_dispatch_reaches_a_flip_transparent_step_for_all_but_mutborrow() {
    let chain_delegate = |cv: &str| -> &'static str {
        let ds = CHAIN_VIEW_DELEGATES
            .iter()
            .find(|(n, _)| *n == cv)
            .unwrap_or_else(|| panic!("no `CHAIN_VIEW_DELEGATES` row for `{cv}`"))
            .1;
        assert_eq!(
            ds.len(),
            1,
            "`{cv}` now reaches {} element views, not one; the stack walk below \
             assumes a single delegate and must be re-derived",
            ds.len()
        );
        ds[0].0
    };
    let b_delegates = |b: &str| -> &'static [&'static str] {
        GEN_B_DELEGATES
            .iter()
            .find(|(n, _)| *n == b)
            .unwrap_or_else(|| panic!("no `GEN_B_DELEGATES` row for `{b}`"))
            .1
    };
    for (chain_view, expect_transparent) in [
        ("GenChain.asBox?", true),
        ("GenChain.asTuple?", true),
        ("GenChain.asMutLoan?", true),
        ("GenChain.asShrLoan?", true),
        ("GenChain.asShrBorrow?", true),
        // ⚠ Step 1 landed `Gen.asMutBorrowF?`, so this is now `true` like the
        // other five. The asymmetry moved down: there is no `asMutBorrowBlk?`.
        ("GenChain.asMutBorrow?", true),
    ] {
        let wide = chain_delegate(chain_view);
        assert!(
            wide.ends_with("B?"),
            "`{chain_view}` no longer delegates to a `…B?` wide view but to \
             `{wide}`; the narrow/wide/F triple has changed shape"
        );
        let reaches_f = b_delegates(wide).iter().any(|d| d.ends_with("F?"));
        assert_eq!(
            reaches_f, expect_transparent,
            "`{chain_view}` -> `{wide}` -> {:?}: flip-transparency is now {}, \
             expected {}. `lean_arm` splits its head-set tests into `fheads` \
             (one flip peeled) and raw `heads` on exactly this fact.",
            b_delegates(wide), reaches_f, expect_transparent
        );
    }
}

/// **⚠⚠ M2 — normalisation is `flip`/`both`-transparent, and the model's is too.**
///
/// `Gen.isRefl?` has explicit `| .flip g` and `| .both g g'` arms
/// (`Step/Normalise.lean:499`), and the generated `GEN_FLIP_CLAUSES` records it
/// as `Rec1`. The model's normalisation tested `ehead(e) == Head::R(Rule::Refl)`
/// — and `ehead` answers `Head::Flip` on a flip — so it called chains Lean
/// normalises away normalisation-**stable** and handed them to the dispatch,
/// where they were counted as fall-through.
///
/// ⚠ The `both` arm is a **disjunction**: reflexivity in *either* half suffices.
#[test]
fn normalisation_sees_through_flip_and_both() {
    // The generated fact the fix rests on.
    let shape = GEN_FLIP_CLAUSES
        .iter()
        .find(|(n, _)| *n == "Gen.isRefl?")
        .expect("no flip clause recorded for `Gen.isRefl?`")
        .1;
    assert!(
        shape == "Rec1" || shape == "Transparent",
        "`Gen.isRefl?`'s flip clause is now `{shape}`; if reflexivity stopped \
         being visible under a flip, `step.rs::is_refl_deep` must stop \
         recursing"
    );

    let mut c = Ctx::new();
    let v = c.vals.intern(Val::Lit);
    let refl_d = c.mk_d(Rule::Refl, Some(v), Some(v), vec![]);
    let refl_sv = c.mk_sv(COV, Some(refl_d), None).expect("mk_sv");
    let refl = Elem::B(refl_sv);
    let ml = c.vals.intern(Val::MutL(v));
    let other_d = c.mk_d(Rule::MutLoan, Some(ml), Some(ml), vec![]);
    let other_sv = c.mk_sv(COV, Some(other_d), None).expect("mk_sv");
    let other = Elem::B(other_sv);

    // bare, flipped, and inside each half of a `both`
    for (label, e) in [
        ("bare", refl.clone()),
        ("flipped", subtype_trans::shapes::flipw(refl.clone())),
        (
            "both(refl, _)",
            subtype_trans::shapes::bothw(refl.clone(), other.clone()),
        ),
        (
            "both(_, refl)",
            subtype_trans::shapes::bothw(other.clone(), refl.clone()),
        ),
    ] {
        assert!(
            c.is_refl_deep(&e),
            "`is_refl_deep` does not see reflexivity through `{label}`; Lean's \
             `Gen.isRefl?` does, so the model would hand this chain to the \
             dispatch and count it as fall-through"
        );
        let chain = vec![e, other.clone()];
        assert!(
            c.normalise_push(&chain, true).expect("normalise").is_some(),
            "the model's normalisation does not fire on a chain containing \
             `{label}` reflexivity, but Lean's `normaliseFullFlip` does. Every \
             fall-through count taken from `lean_arm` is inflated while this \
             is true."
        );
    }
}

/// **⚠⚠ The sixth divergence class: the skeleton's predicates assume covariant;
/// the views do not.**
///
/// `SubtypeVT.IsMutLoanRule` is `| .covariant h => h.IsMutLoanRule | _ => False`
/// — covariant-only — while the corresponding *view* `descMutLoanSame?` fires at
/// **all three** variances, reading a different rule at each.
///
/// ⚠ A model predicate that mirrors one of the `Is…` predicates but is
/// consulted where the *view* decides is wrong at two of three polarities, and
/// — unusually for this model — in the **over**-claiming direction, which
/// *hides* residue rather than inflating it. Every one of the eleven defects
/// found so far erred the other way, so this is the direction with no prior.
///
/// This pins the mismatch so that it stays a conscious asymmetry rather than
/// something a future edit silently "harmonises".
#[test]
fn skeleton_predicates_are_covariant_only_while_their_views_are_not() {
    let pred = |n: &str| -> &'static [&'static str] {
        VT_PREDICATE_POLARITY
            .iter()
            .find(|(m, _)| *m == n)
            .unwrap_or_else(|| panic!("no `VT_PREDICATE_POLARITY` row for `{n}`"))
            .1
    };
    let view_pols = |v: &str| -> Vec<&'static str> {
        DESC_POLARITY_RULES
            .iter()
            .filter(|(m, _, rules)| *m == v && !rules.is_empty())
            .map(|(_, p, _)| *p)
            .collect()
    };
    for (predicate, view) in [
        ("IsMutLoanRule", "descMutLoanSame?"),
        ("IsShrLoanRule", "descShrLoanRight?"),
    ] {
        assert_eq!(
            pred(predicate),
            &["covariant"],
            "`SubtypeVT.{predicate}` is no longer covariant-only. If it became \
             polymorphic, any model predicate mirroring it may now be \
             UNDER-claiming instead."
        );
        let vp = view_pols(view);
        assert_eq!(
            vp.len(),
            3,
            "`{view}` no longer fires at all three variances ({vp:?}); the \
             predicate/view asymmetry this test exists to pin has changed"
        );
        assert!(
            vp.len() > pred(predicate).len(),
            "`{view}` no longer admits strictly more variances than \
             `SubtypeVT.{predicate}`"
        );
    }
    // ⚠ The contrast that keeps this non-vacuous: not every skeleton predicate
    // is covariant-only. `IsUnfold` is polymorphic, so "covariant-only" is a
    // property of these two, not an artefact of how the table is computed.
    assert_eq!(
        pred("IsUnfold"),
        &["covariant", "contravariant", "invariant"],
        "`IsUnfold` changed polarity; the non-vacuity control for this test is gone"
    );
}

// ---------------------------------------------------------------------------
// 10. ⚠⚠ The measured residue, pinned to the two Lean facts that explain it
// ---------------------------------------------------------------------------

/// **⚠⚠ The whole 327-visit residue reduces to TWO Lean facts. Pin both.**
///
/// Measured by `subtype-trans consume 400 4 1,2,3,5,7,11,13,17`, the surviving
/// fall-throughs are seven shapes, and every one is declined for one of two
/// reasons — each proved by `rfl` in `Scratch/ModelResidue.lean`:
///
/// ```text
/// §A  316/327 (97%)  mutBorrow+…  (flip-wrapped, all polarities)
///     `Gen.asMutBorrowB?` routes to the NARROW `Gen.asMutBorrow?`, whose
///     `flip` arm is a bare `none` — the one shape/loan/borrow family that
///     does not read through a `Gen.flip`.
///
/// §B  11/327            all CONTRAVARIANT, each carrying the COVARIANT rule
///     the four intro/elim views swap intro<->elim at contravariant, so the
///     rule present is not the rule read, at either end.
/// ```
///
/// ⚠⚠ **Why this test exists.** If a future Lean change makes `asMutBorrowB?`
/// flip-transparent, or makes one of the `desc…?` views fire at contravariant
/// on the covariant rule, **the residue changes and nothing else would notice**
/// — the model would keep reporting a fall-through that Lean now claims. That
/// is precisely the M1–M5 failure mode. These facts are now machine-checked, so
/// pin them here rather than leaving them in a report.
#[test]
fn the_measured_residue_reduces_to_exactly_two_lean_facts() {
    // ---- §A: 316 of 327 -----------------------------------------------
    let mb = GEN_B_DELEGATES
        .iter()
        .find(|(n, _)| *n == "Gen.asMutBorrowB?")
        .expect("no `GEN_B_DELEGATES` row for `Gen.asMutBorrowB?`")
        .1;
    // ⚠⚠ RESTATED AFTER STEP 1: the `…F?` step exists now, and it changed
    // nothing measurable — §A's elements are `flip(SUBST)` and the flip arm
    // lands on `Gen.asMutBorrow?`, which has no block arm.
    assert!(
        mb.iter().any(|d| d.ends_with("F?")),
        "§A HAS CHANGED: `Gen.asMutBorrowB?` no longer reaches a `…F?` step \
         ({mb:?}) — step 1 appears reverted."
    );
    assert!(
        !GEN_BLK_VIEWS.iter().any(|v| v.contains("MutBorrow")),
        "§A HAS CHANGED: a mutable-borrow `…Blk?` view now exists, so the `W1` \
         fall-throughs must be re-measured."
    );
    // and the contrast that makes §A a fact about mutable borrows, not flips
    for other in [
        "Gen.asBoxB?",
        "Gen.asTupleB?",
        "Gen.asMutLoanB?",
        "Gen.asShrLoanB?",
        "Gen.asShrBorrowB?",
    ] {
        let ds = GEN_B_DELEGATES
            .iter()
            .find(|(n, _)| *n == other)
            .unwrap_or_else(|| panic!("no `GEN_B_DELEGATES` row for `{other}`"))
            .1;
        assert!(
            ds.iter().any(|d| d.ends_with("F?")),
            "§A's contrast has gone: `{other}` no longer reaches a `…F?` step, \
             so `mutBorrow` is no longer the exception and `lean_arm`'s \
             `fheads`/`heads` split is wrong for `{other}` too"
        );
    }

    // ---- §B: the remaining 11, all contravariant ----------------------
    // (view, the rule the residue shape carries, the rule Lean reads at con)
    for (view, carried, read_at_con) in [
        ("descMutLoanSame?", "mutLoanSame", "mutLoanDeadLeft"),
        ("descShrLoanRight?", "shrLoanRight", "shrLoanDeadLeft"),
        ("descShrLoanDeadLeft?", "shrLoanDeadLeft", "shrLoanRight"),
    ] {
        let con = DESC_POLARITY_RULES
            .iter()
            .find(|(v, p, _)| *v == view && *p == "contravariant")
            .unwrap_or_else(|| panic!("no contravariant row for `{view}`"))
            .2;
        assert_eq!(
            con,
            &[read_at_con],
            "§B HAS CHANGED for `{view}`: at contravariant it now reads \
             {con:?}, not `{read_at_con}`."
        );
        assert!(
            !con.contains(&carried),
            "§B HAS CHANGED: `{view}` now reads `{carried}` at contravariant, \
             the very rule the residue shape carries. Those survivors are now \
             CLAIMED and the contravariant residue drops."
        );
    }
    // the gate view is covariant-only, which is why `mutLoan+mutLoanRight @ con`
    // is not read at the chain's end either
    let mlr_con = DESC_POLARITY_RULES
        .iter()
        .find(|(v, p, _)| *v == "descMutLoanRight?" && *p == "contravariant")
        .expect("no contravariant row for `descMutLoanRight?`")
        .2;
    assert!(
        mlr_con.is_empty(),
        "§B HAS CHANGED: `descMutLoanRight?` now fires at contravariant \
         ({mlr_con:?}); the `mutLoan+mutLoanRight @ con` survivor is claimed."
    );
}

/// **⚠⚠ The `--mbflip` simulation must default OFF.**
///
/// `Ctx::simulate_mutborrow_flip` answers "what would the residue be if the
/// approved `Gen.asMutBorrowF?` edit landed" — **327 → 11**, measured. But the
/// shipped Lean has no such step (`GEN_B_DELEGATES`:
/// `Gen.asMutBorrowB? -> Gen.asMutBorrow?`), so a model that had it on by
/// default would be mirroring a Lean that does not exist — defect M11, the one
/// class no fact table can catch.
///
/// ⚠ This pins the default *and* ties it to the generated fact, so that when
/// the edit really lands the two move together: the assertion below flips from
/// "must be off" to "must be on" only when `GEN_B_DELEGATES` says so.
#[test]
fn the_mutborrow_flip_simulation_matches_shipped_lean() {
    let c = Ctx::new();
    assert!(
        !c.simulate_pre_step1_mutborrow,
        "the `--pre-step1` counterfactual must default OFF"
    );
    let lean_has_it = GEN_B_DELEGATES
        .iter()
        .find(|(n, _)| *n == "Gen.asMutBorrowB?")
        .expect("no row for `Gen.asMutBorrowB?`")
        .1
        .iter()
        .any(|d| d.ends_with("F?"));
    assert_eq!(
        !c.simulate_pre_step1_mutborrow, lean_has_it,
        "the model's default mutBorrow flip-transparency ({}) disagrees with \
         shipped Lean ({lean_has_it}). If `Gen.asMutBorrowF?` has landed, drop \
         the counterfactual default and the shipped routing have diverged.",
        !c.simulate_pre_step1_mutborrow
    );
}

// ---------------------------------------------------------------------------
// 11. ⚠⚠ The contravariant swap, pinned BEHAVIOURALLY in the coverage predicates
// ---------------------------------------------------------------------------

/// **⚠⚠ `Gen.IsIntro` / `Gen.IsElim` must honour the contravariant swap.**
///
/// `desc_views_swap_intro_and_elim_at_contravariant` pins the generated *fact*.
/// This pins that the model's **coverage predicates actually use it** — which
/// they did not, and the omission invalidated a whole measurement.
///
/// ⛔ **The failure this prevents, stated because it happened:** `gc_is_intro`
/// tested the raw rule name (`r == MutLoanSame || r == ShrLoanRight`) — the
/// *covariant* reading only. `gc_has_elem_view` was `ehead(unflip1(e))` resolves
/// to a rule — which both ignores the swap and over-claims on a flipped
/// `mutBorrow`, the one family that does not read through a flip. Together they
/// scored `AllElemView` and `NoStrandedElim` as HOLDING on 327 chains where
/// Lean says they FAIL, and those chains were reported as candidate
/// counterexamples to the coverage theorem. They are not: they are
/// counterexamples to its **antecedent**, i.e. ordinary work queue.
#[test]
fn coverage_predicates_honour_the_contravariant_swap() {
    let mut c = Ctx::new();
    // `mutLoanSame` is an INTRODUCTION at covariant …
    let same_cov = base_at(&mut c, Rule::MutLoanSame, COV);
    assert!(c.gc_is_intro(&same_cov), "mutLoanSame @ cov must be IsIntro");
    assert!(!c.gc_is_elim(&same_cov), "mutLoanSame @ cov must not be IsElim");
    // … and an ELIMINATION at contravariant, because `descMutLoanDeadLeft?`
    // reads `mutLoanSame` there.
    let same_con = base_at(&mut c, Rule::MutLoanSame, CON);
    assert!(
        !c.gc_is_intro(&same_con),
        "mutLoanSame @ con must NOT be IsIntro: `asMutLoanSameLast?` reads \
         `mutLoanDeadLeft` at contravariant"
    );
    assert!(
        c.gc_is_elim(&same_con),
        "mutLoanSame @ con MUST be IsElim: `asMutLoanDeadLeftFirst?` reads \
         `mutLoanSame` at contravariant. Missing this mis-scores \
         `NoStrandedElim` on every contravariant chain."
    );
    // the mirror
    let dl_con = base_at(&mut c, Rule::MutLoanDeadLeft, CON);
    assert!(c.gc_is_intro(&dl_con), "mutLoanDeadLeft @ con must be IsIntro");
    assert!(!c.gc_is_elim(&dl_con), "mutLoanDeadLeft @ con must not be IsElim");
}

/// **⚠⚠ `Gen.HasElemView` is a FOURTEEN-view disjunction, not "ehead resolves".**
///
/// The two readings that matter, and both were wrong before:
///
/// * a **flipped `mutBorrow`** is read by **nothing** — `asMutBorrowB?` routes
///   to the narrow `Gen.asMutBorrow?` (`GEN_B_DELEGATES`), whose `flip` arm is
///   `none`, and no other view reads a mutable borrow. So `AllElemView`
///   **fails**, which is a counterexample to the coverage theorem's antecedent.
/// * a **flipped `box`** *is* read, because `asBoxB?` falls through to the
///   flip-transparent `asBoxF?`.
///
/// ⚠ That contrast is the whole of §A, and it is what routes 512 of the 592
/// fall-throughs to the element-view layer rather than to the pair-step layer.
#[test]
fn has_elem_view_is_flip_transparent_per_family() {
    let mut c = Ctx::new();
    let mb = base_at(&mut c, Rule::MutBorrow, COV);
    let bx = base_at(&mut c, Rule::Box, COV);
    assert!(c.gc_has_elem_view(&mb), "a bare mutBorrow is read by asMutBorrowB?");
    assert!(c.gc_has_elem_view(&bx), "a bare box is read by asBoxB?");

    let mb_f = subtype_trans::shapes::flipw(mb);
    let bx_f = subtype_trans::shapes::flipw(bx);
    // ⚠ Step 1: a flipped mutBorrow BASE is now read. A flipped mutBorrow
    // BLOCK still is not — no `asMutBorrowBlk?` exists — and that is what keeps
    // §A's chains failing `AllElemView`.
    assert!(
        c.gc_has_elem_view(&mb_f),
        "since step 1 a flipped mutBorrow BASE must be read, via \
         `asMutBorrowB? -> asMutBorrowF? -> asMutBorrow?`"
    );
    assert!(
        c.gc_has_elem_view(&bx_f),
        "a FLIPPED box must still be read: `asBoxB?` falls through to the \
         flip-transparent `asBoxF?`. If this fails, the per-family split in \
         `gc_has_elem_view` has collapsed to a uniform rule."
    );
}

// ---------------------------------------------------------------------------
// 12. ⚠⚠ G3 — composability, and the commuting-conversion rows
// ---------------------------------------------------------------------------

/// **⚠⚠ `Gen.pairStep?` is `cancel?` ∪ `pairRewriteStep?` — the model had one half.**
///
/// The rows are generated (`PAIR_REWRITE_ROWS`), never transcribed. A pair in
/// that table is **already moved**, so it can neither witness a `NoStranded*`
/// failure nor reach the fall-through.
///
/// ⛔ **The two rows that mattered**, both of which the model was reporting as
/// stranded: `shrLoanRight × shrLoan` and `mutLoanSame × mutLoan`. Between
/// them they accounted for 58 of the 120 measured strandings.
#[test]
fn pair_rewrite_rows_include_the_commuting_conversions() {
    let has = |l: &str, r: &str| PAIR_REWRITE_ROWS.iter().any(|(a, b)| *a == l && *b == r);
    assert!(
        has("shrLoanRight", "shrLoan"),
        "`shrLoanRight × shrLoan` is no longer a rewrite row; the 24-cell \
         census result depended on it being MOVED, not stranded"
    );
    assert!(
        has("mutLoanSame", "mutLoan"),
        "`mutLoanSame × mutLoan` is no longer a rewrite row"
    );
    // the cancellations must still be there — the contrast that keeps the
    // rewrite half from being the whole table
    assert!(has("mutLoanSame", "mutLoanDeadLeft"));
    assert!(has("mutLoan", "mutLoanDeadLeft"));
    // ⚠ and a NON-row, so the table is not vacuously "everything moves"
    assert!(
        !has("mutLoanSame", "bot"),
        "`mutLoanSame × bot` is now a rewrite row — the dominant stranding cell \
         (`bot`, 18) would be claimed and the step-2 queue must be re-measured"
    );
}

/// **⚠⚠ The contravariant swap governs the ROW LOOKUP, not just the scorer.**
///
/// `SubtypeVT.pairRewrite?`'s contravariant branch is literally
/// `h₀.pairRewrite? g₀` (`Step/Loans.lean:2869`) — **arguments reversed**. So a
/// contravariant `[R₀, R₁]` is moved when the table holds `R₁ × R₀`.
///
/// ⚠ This is the fifth distinct place the swap changes an answer, and the first
/// where it decides whether a pair MOVES rather than whether a view fires.
#[test]
fn pair_moves_applies_the_contravariant_swap() {
    let mut c = Ctx::new();
    // covariant [mutLoanSame, mutLoan] is a rewrite row → moves
    let a = base_at(&mut c, Rule::MutLoanSame, COV);
    let b = base_at(&mut c, Rule::MutLoan, COV);
    assert!(
        c.gc_pair_moves(&a, &b),
        "covariant [mutLoanSame, mutLoan] is `PAIR_REWRITE_ROWS`' row and must move"
    );
    // …and the REVERSED pair at covariant is not a row, so it must not move
    assert!(
        !c.gc_pair_moves(&b, &a),
        "covariant [mutLoan, mutLoanSame] is not a row; if it moves, the lookup \
         has lost its direction"
    );
    // ⚠ at CONTRAVARIANT the lookup reverses: [mutLoan, mutLoanSame] moves.
    let ac = base_at(&mut c, Rule::MutLoanSame, CON);
    let bc = base_at(&mut c, Rule::MutLoan, CON);
    assert!(
        c.gc_pair_moves(&bc, &ac),
        "contravariant [mutLoan, mutLoanSame] must move — the row is looked up \
         REVERSED, per `SubtypeVT.pairRewrite?`'s contravariant branch"
    );
    assert!(
        !c.gc_pair_moves(&ac, &bc),
        "contravariant [mutLoanSame, mutLoan] must NOT move; the swap is missing"
    );
}

// ---------------------------------------------------------------------------
// 15. ⭐ `VIEW_RULE_DOMAIN` — the last level of the arm → view → RULE chain
// ---------------------------------------------------------------------------

/// **The generated view→rule table must be complete, resolved and consistent.**
///
/// This lives in `lean_facts.rs` rather than in `instrument_audit.rs` because
/// `make lean-rust-check` runs **only** `--test lean_facts`. A guard that the
/// enforcement target does not run is the "built but not wired" failure the
/// `lean-rust-check` comment in the `Makefile` warns about.
#[test]
fn view_rule_domain_is_resolved_and_consistent() {
    assert!(
        VIEW_RULE_DOMAIN.len() > 40,
        "`VIEW_RULE_DOMAIN` has only {} rows; the environment scan in \
         `RustGen/ToRust.lean::subtypeVTViews` has stopped finding views",
        VIEW_RULE_DOMAIN.len()
    );
    // ⛔ Never a silent hole. `UNRESOLVED` is the marker the generator emits
    // when it can neither read a view's `SubtypeT` cases nor find a delegate;
    // an empty rule list at a real polarity means the branch is `none`, which
    // is a positive statement and is fine.
    for (v, pol, rules) in VIEW_RULE_DOMAIN {
        assert_ne!(
            *pol, "UNRESOLVED",
            "`{v}` has no resolvable rule domain — the cross-check is blind to it"
        );
        if *pol == "delegates" {
            assert!(
                !rules.is_empty(),
                "`{v}` is marked `delegates` but names no delegate"
            );
            for d in *rules {
                assert!(
                    d.starts_with("SubtypeT."),
                    "`{v}` delegates to `{d}`, which is not a `SubtypeT` view"
                );
            }
            continue;
        }
        assert!(
            matches!(*pol, "covariant" | "contravariant" | "invariant"),
            "`{v}` has an unknown status `{pol}`"
        );
    }
    // Every readable view has exactly three polarity rows, or one `delegates`
    // row. A view with one or two rows means the extraction half-succeeded.
    let mut per_view: std::collections::BTreeMap<&str, Vec<&str>> = Default::default();
    for (v, pol, _) in VIEW_RULE_DOMAIN {
        per_view.entry(v).or_default().push(pol);
    }
    for (v, pols) in &per_view {
        assert!(
            *pols == vec!["delegates"]
                || *pols == vec!["covariant", "contravariant", "invariant"],
            "`{v}` has rows {pols:?}, which is neither a delegate nor a full \
             three-polarity reading"
        );
    }
    // The wide table subsumes the narrow one it generalises.
    for (v, pol, rules) in DESC_POLARITY_RULES {
        let row = VIEW_RULE_DOMAIN
            .iter()
            .find(|(w, q, _)| w == v && q == pol)
            .unwrap_or_else(|| panic!("`{v}`@{pol} missing from `VIEW_RULE_DOMAIN`"));
        assert_eq!(row.2, *rules, "`{v}`@{pol}: generated tables disagree");
    }
    // No rule name may be a marker leaking into a domain.
    for (v, _, rules) in VIEW_RULE_DOMAIN {
        for r in *rules {
            assert!(
                !r.contains("UNKNOWN") && !r.contains("FAILED"),
                "`{v}` records a marker `{r}` as if it were a rule"
            );
        }
    }
}

/// ⭐ **The forget gate's domain is exactly three constructors**, and it is the
/// end of the four-level `composeForgetGate → … → SubtypeVT.asForgetGate?`
/// chain that no generated artefact could state before.
#[test]
fn the_forget_gate_domain_is_generated() {
    let cov = VIEW_RULE_DOMAIN
        .iter()
        .find(|(v, p, _)| *v == "asForgetGate?" && *p == "covariant")
        .expect("no covariant row for `asForgetGate?`");
    assert_eq!(cov.2, &["bot", "mutBorrowDeadRight", "shrBorrowDeadRight"]);
    let con = VIEW_RULE_DOMAIN
        .iter()
        .find(|(v, p, _)| *v == "asForgetGateFirst?" && *p == "contravariant")
        .expect("no contravariant row for `asForgetGateFirst?`");
    assert_eq!(con.2, &["bot", "mutBorrowDeadRight", "shrBorrowDeadRight"]);
    // ⭐ The mirror is exact: each is live at exactly one polarity, and they are
    // opposite ones. This is what makes `composeForgetGate` /
    // `composeForgetGateContra` two arms rather than one family.
    for (v, live) in [
        ("asForgetGate?", "covariant"),
        ("asForgetGateFirst?", "contravariant"),
    ] {
        for (w, p, rules) in VIEW_RULE_DOMAIN {
            if *w == v && *p != live {
                assert!(rules.is_empty(), "`{v}` also reads {rules:?} at {p}");
            }
        }
    }
}
