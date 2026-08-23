//! **lanerust3 — THE INSTRUMENT AUDIT, as a live regression.**
//!
//! Per the supervisor's standing order: *report the instrument audit; do not
//! report coverage conclusions for arms it cannot see.*  Prose rots; these
//! assertions do not.
//!
//! Every pinned list below is a **worklist, not a permission**: it may shrink
//! to empty, it may **never grow**.  That is the same contract
//! `UNCLASSIFIED_GEN_CITATIONS` carries in `tests/flip_binding.rs`, and it is
//! why regenerating `lean_facts.rs` will make these tests *pass more*, never
//! fail.
//!
//! ⚠⚠ **The audit's headline is a SIGNED bias table.**  Four defects push the
//! model toward **over**-reporting inhabitation (it declines where Lean claims);
//! three push it toward **under**-reporting (it claims where Lean declines).
//! A reader who knows only the first four will mis-scope every number this
//! model produces.

use std::collections::BTreeSet;

use subtype_trans::lean_facts::{COMPOSE_ARMS, COMPOSE_ARM_POLARITY, DESC_POLARITY_RULES};

// ---------------------------------------------------------------------------
// §1 — the arms `composeFuel` actually dispatches
// ---------------------------------------------------------------------------

/// **The 19 arms `composeFuel` dispatches, in order**, read at source
/// (`SubtypeTCompose.lean:1963-2107`).  Transcribed here **only** because the
/// generated `COMPOSE_ARMS` is stale; `dispatched_arms_vs_generated_table`
/// pins the difference so the transcription cannot quietly outlive it.
const DISPATCHED_ARMS: [&str; 19] = [
    "composeBox",
    "composeTuple",
    "composeAdt",
    "composeField",
    "composeMutLoan",
    "composeShrLoan",
    "composeMutBorrow",
    "composeShrBorrow",
    "composeMutLoanSame",
    "composeShrLoanRight",
    "composeMutLoanDeadLeft",
    "composeShrLoanDeadLeft",
    "composeMutLoanRight",
    "composeMutLoanRightContra",
    "composeForgetGate",
    "composeForgetGateContra",
    "composeForgetGateInv",
    "composeMutLoanRightInv",
    "composeLoanCancel",
];

/// **D1.** Arms the generated table omits.  ⚠ May shrink to empty (that is what
/// `make lean-rust` will do); may never grow.
const GENERATED_TABLE_OMITS: &[&str] = &["composeMutLoanRightInv"];

#[test]
fn dispatched_arms_vs_generated_table() {
    let generated: BTreeSet<&str> = COMPOSE_ARMS.iter().copied().collect();
    let dispatched: BTreeSet<&str> = DISPATCHED_ARMS.iter().copied().collect();
    let missing: BTreeSet<&str> = dispatched.difference(&generated).copied().collect();
    let extra: BTreeSet<&str> = generated.difference(&dispatched).copied().collect();
    eprintln!("[audit §1] composeFuel dispatches {} arms; the generated table lists {}",
        dispatched.len(), generated.len());
    eprintln!("[audit §1] omitted by the table : {missing:?}");
    assert!(
        extra.is_empty(),
        "the generated table lists an arm `composeFuel` does not dispatch: {extra:?}"
    );
    let pinned: BTreeSet<&str> = GENERATED_TABLE_OMITS.iter().copied().collect();
    assert!(
        missing.is_subset(&pinned),
        "⛔ the generated arm table has fallen FURTHER behind: {:?} is newly \
         omitted.  Run `make lean-rust`.",
        missing.difference(&pinned).collect::<Vec<_>>()
    );
}

// ---------------------------------------------------------------------------
// §2 — arms whose guard set the generator cannot see
// ---------------------------------------------------------------------------

/// **Arms recorded with NO guard view** (`&[]`).  `tests/lean_facts.rs`'s
/// "the model reproduces this arm's guards" assertions are **vacuous** for
/// these, so no coverage conclusion may be reported for them.
///
/// `composeAdt` guards through `composeHeader` (`SubtypeTCompose.lean:409`),
/// which calls `GenChain.asAdtHeader?` and `GenChain.asAdtArg?` — neither name
/// survives `armViews`' `.as`/`Front?`/`orget` filter
/// (`RustGen/ToRust.lean:334-357`) because the *body* of `composeAdt` names
/// `composeHeader`, not the views.
const ARMS_WITH_NO_RECORDED_GUARD: &[&str] = &["composeAdt"];

#[test]
fn arms_the_generator_records_no_guard_for() {
    let blind: BTreeSet<&str> = COMPOSE_ARM_POLARITY
        .iter()
        .filter(|(_, _, views)| views.is_empty())
        .map(|(a, _, _)| *a)
        .collect();
    eprintln!("[audit §2] arms with `&[]` recorded guards (cross-check VACUOUS): {blind:?}");
    let pinned: BTreeSet<&str> = ARMS_WITH_NO_RECORDED_GUARD.iter().copied().collect();
    assert!(
        blind.is_subset(&pinned),
        "⛔ a NEW arm has become guard-invisible: {:?}",
        blind.difference(&pinned).collect::<Vec<_>>()
    );
    // …and the arms the table does not mention at all are equally invisible.
    let mentioned: BTreeSet<&str> = COMPOSE_ARM_POLARITY.iter().map(|(a, _, _)| *a).collect();
    for a in DISPATCHED_ARMS {
        if !mentioned.contains(a) {
            assert!(
                GENERATED_TABLE_OMITS.contains(&a),
                "arm `{a}` is dispatched but absent from COMPOSE_ARM_POLARITY \
                 and is not a pinned omission"
            );
        }
    }
}

// ---------------------------------------------------------------------------
// §3 — arms whose RECORDED guard is not the guard the arm calls
// ---------------------------------------------------------------------------

/// **D6.**  `(arm, recorded guard, guard actually called)` — read at source.
/// A recorded name that is a *different function* makes the cross-check worse
/// than vacuous: it checks the model against the arm's **predecessor**.
const STALE_GUARD_NAMES: &[(&str, &str, &str)] = &[
    (
        "composeMutLoanRightContra",
        "GenChain.mutLoanRightForgetFrontWalk?",
        "GenChain.mutLoanRightForgetFrontScanWalk?", // SubtypeTCompose.lean:1666
    ),
    (
        "composeMutLoanRightContra",
        "GenChain.asMutLoanRightFirst?",
        "GenChain.asMutLoanRightFirstScan?", // SubtypeTCompose.lean:1670
    ),
];

#[test]
fn arms_whose_recorded_guards_are_stale() {
    for (arm, recorded, actual) in STALE_GUARD_NAMES {
        let row = COMPOSE_ARM_POLARITY
            .iter()
            .find(|(a, _, _)| a == arm)
            .unwrap_or_else(|| panic!("arm `{arm}` not in COMPOSE_ARM_POLARITY"));
        // The pin holds while the table still names the predecessor.  Once
        // `make lean-rust` runs, `recorded` disappears and the pin is
        // satisfied vacuously — the worklist has shrunk.
        if row.2.contains(recorded) {
            eprintln!(
                "[audit §3] ⛔ `{arm}` is recorded against `{recorded}` but calls `{actual}`"
            );
            assert!(
                !row.2.contains(actual),
                "the table now names BOTH — investigate before trusting either"
            );
        } else {
            eprintln!("[audit §3] ✅ `{arm}` no longer recorded against `{recorded}` (table regenerated?)");
        }
    }
}

// ---------------------------------------------------------------------------
// §4 — ⭐ THE CONSTRUCTOR → ARM LINK IS NOWHERE IN THE GENERATED DATA
// ---------------------------------------------------------------------------

/// The element views the model's readability matrix relies on **whose
/// `SubtypeT`-constructor domain no generated table records**.
///
/// `DESC_POLARITY_RULES` is the *only* generated table that maps a view to the
/// rules it reads, and it covers **six** views.  For every other view the
/// model's rule domain is **hand-transcribed from Lean source** and is not
/// machine-cross-checked — including `SubtypeVT.asForgetGate?`, which is the
/// link that decides whether `bot` / `mutBorrowDeadRight` /
/// `shrBorrowDeadRight` are served at all.
const VIEWS_WITH_NO_GENERATED_RULE_DOMAIN: &[&str] = &[
    "SubtypeVT.descBox?",
    "SubtypeVT.descTuple?",
    "SubtypeVT.descMutLoan?",
    "SubtypeVT.descShrLoan?",
    "SubtypeVT.descMutBorrow?",
    "SubtypeVT.descShrBorrow?",
    "SubtypeVT.adtHeader?",
    "SubtypeVT.asForgetGate?",      // ⭐ the gate family's whole domain
    "SubtypeVT.asForgetGateFirst?", // ⭐ its contravariant mirror
];

#[test]
fn the_constructor_to_arm_link_is_not_generated() {
    let with_domain: BTreeSet<&str> = DESC_POLARITY_RULES.iter().map(|(v, _, _)| *v).collect();
    eprintln!(
        "[audit §4] views with a GENERATED rule domain ({}): {with_domain:?}",
        with_domain.len()
    );
    eprintln!(
        "[audit §4] views whose rule domain is HAND-TRANSCRIBED ({}): {:?}",
        VIEWS_WITH_NO_GENERATED_RULE_DOMAIN.len(),
        VIEWS_WITH_NO_GENERATED_RULE_DOMAIN
    );
    for v in VIEWS_WITH_NO_GENERATED_RULE_DOMAIN {
        let short = v.trim_start_matches("SubtypeVT.");
        assert!(
            !with_domain.iter().any(|w| w.trim_end_matches('?') == short.trim_end_matches('?')),
            "⭐ `{v}` now HAS a generated rule domain — remove it from the \
             hand-transcribed list and route the model through the table"
        );
    }
    // ⭐ And the arm→view→rule chain for arm 15, spelled out, because the
    // supervisor's question turns on it:
    //
    //   composeForgetGate
    //     → GenChain.forgetGateBackOr?     (recorded in COMPOSE_ARM_POLARITY,
    //                                       but in NO Reads/Window/Delegates row)
    //     → GenChain.forgetGateBack? / …BackWalk?
    //     → Gen.asForgetGate?
    //     → SubtypeVT.asForgetGate?        (bot | mutBorrowDeadRight |
    //                                       shrBorrowDeadRight | _ => none)
    //
    // Four levels; the generated data covers levels 1 and 3 only, and never the
    // last.  So *no* Rust-side artefact can say which constructors arm 15
    // serves.
    let arm15 = COMPOSE_ARM_POLARITY
        .iter()
        .find(|(a, _, _)| *a == "composeForgetGate")
        .expect("arm 15 row");
    assert_eq!(
        arm15.2,
        &["GenChain.forgetGateBackOr?"],
        "arm 15's recorded guard changed; re-derive the four-level chain above"
    );
    assert!(
        !subtype_trans::lean_facts::CHAIN_VIEW_READS
            .iter()
            .any(|(n, _)| *n == "GenChain.forgetGateBackOr?"),
        "⭐ `forgetGateBackOr?` now HAS a Reads row — the chain is one level \
         shorter than this audit claims"
    );
    assert!(
        !subtype_trans::lean_facts::CHAIN_VIEW_DELEGATES
            .iter()
            .any(|(n, _)| *n == "GenChain.forgetGateBackOr?"),
        "⭐ `forgetGateBackOr?` now HAS a Delegates row"
    );
}

// ---------------------------------------------------------------------------
// §5 — ⭐⭐ THE AXIS THE INSTRUMENT CANNOT SEE AT ALL
// ---------------------------------------------------------------------------

/// **The model's decline predicate is a function of the CHAIN ALONE.**
///
/// `Ctx::lean_arm(&[Elem]) -> Res<String>` takes no `ComposeRec`, no fuel
/// triple and no frozen budget, and the model has no `ComposeRec` type at all
/// (`grep -rn ComposeRec src/` is empty).  Every guard it evaluates is a pure
/// function of the chain's shape.
///
/// ⛔⛔ So the model measures the **shape-driven** decline set — the projection
/// of Lean's decline set onto its first coordinate.  Once the decline set is
/// understood as a set of **(chain, `rec`)** pairs, the model is blind to the
/// second coordinate **entirely**, and:
///
/// * a "no witness up to bound N" result from this model is a statement about
///   *shape-driven* decline only, and is **not** evidence that the true decline
///   set is empty there;
/// * a witness from this model is still a genuine decline (a shape-driven
///   decline is a decline), so the *positive* direction survives.
///
/// This test exists to make that statement un-loseable, and to fail the moment
/// somebody wires a `rec` notion in without re-scoping the reports.
#[test]
fn the_model_has_no_rec_axis() {
    // A structural pin: `lean_arm`'s signature.  If a `rec` parameter is ever
    // added this stops compiling, which is the alarm.
    fn assert_shape_only(f: fn(&mut subtype_trans::ctx::Ctx, &[subtype_trans::elem::Elem])
        -> subtype_trans::err::Res<String>) {
        let _ = f;
    }
    assert_shape_only(subtype_trans::ctx::Ctx::lean_arm);
    eprintln!(
        "[audit §5] ⛔ `lean_arm` is a pure function of the chain: no ComposeRec, \
         no fuel triple, no frozen budget.  The model measures SHAPE-DRIVEN \
         decline only and is blind to the `rec` axis."
    );
}

// ---------------------------------------------------------------------------
// §6 — the signed bias table
// ---------------------------------------------------------------------------

/// `(id, what, direction)` — `true` = the model **over**-reports inhabitation
/// (declines where Lean claims); `false` = it **under**-reports (claims where
/// Lean declines).
const BIAS_TABLE: &[(&str, &str, bool)] = &[
    ("D1", "arm 18 `composeMutLoanRightInv` absent from the generated table", true),
    ("D3", "`pairContract?`'s two borrow-mirror rows were unmodelled", true),
    ("D4", "ADT family collapsed a two-rule invariant element to Head::Mixed", true),
    ("D5", "invariant gate arms required fwd = bwd on both ends", true),
    ("D6", "arm 14 modelled as HEAD-only; the shipped arm SCANS", true),
    ("D2", "`composeMutBorrow` accepted `mutBorrowDeadRight`", false),
    ("F1", "forgettability preconditions (`mutLoanRightForget*`) modelled as satisfied", false),
    ("F2", "derivations built without checking their premises are inhabited", true),
    ("A1", "⛔⛔ NO `rec` AXIS AT ALL — shape-driven decline only", false),
];

#[test]
fn the_signed_bias_table() {
    eprintln!("[audit §6] SIGNED BIAS TABLE");
    for (id, what, over) in BIAS_TABLE {
        eprintln!(
            "  {id:<3} {:<6} {what}",
            if *over { "OVER" } else { "UNDER" }
        );
    }
    let over = BIAS_TABLE.iter().filter(|(_, _, o)| *o).count();
    let under = BIAS_TABLE.len() - over;
    eprintln!("  ⇒ {over} biases OVER-report inhabitation, {under} UNDER-report it.");
    eprintln!(
        "  ⚠ D1, D3, D4, D5, D6 are FIXED in this tree; D2 is behind \
         `Ctx::strict_mutborrow_dead_right`; F1, F2 and A1 are STRUCTURAL and remain."
    );
    assert_eq!(BIAS_TABLE.len(), 9, "bias table changed — re-scope the reports");
}

// ---------------------------------------------------------------------------
// §7 — RULE 63 STRENGTHENED: enumerate the arms by IDIOM, not by name
// ---------------------------------------------------------------------------
//
// `lanerepair`'s standard: a name-based grep is a *claim*; enumerate by the
// structural idiom instead.  `composeFuel`'s dispatch idiom is
// `match <arm> … with | some r => r | none => …`, so the arm count is the
// number of `| some r => r` lines in its body — which no rename can move:
//
//   $ sed -n '1963,2110p' lean/…/SubtypeTCompose.lean | grep -cE '^\s*\| some r => r$'
//   19
//
// and the same slice's `match <ident>` lines give the ordered names.  Both agree
// with `DISPATCHED_ARMS` above, so that transcription is closed by construction
// rather than by inspection.
const DISPATCH_IDIOM_COUNT: usize = 19;

#[test]
fn arm_count_is_closed_by_idiom_not_by_name() {
    assert_eq!(
        DISPATCHED_ARMS.len(),
        DISPATCH_IDIOM_COUNT,
        "the name list and the idiom count disagree — re-run the idiom grep"
    );
    eprintln!(
        "[audit §7] arms by IDIOM (`| some r => r`) = {DISPATCH_IDIOM_COUNT}; \
         by NAME = {}; generated table = {}",
        DISPATCHED_ARMS.len(),
        COMPOSE_ARMS.len()
    );
}

// ---------------------------------------------------------------------------
// §8 — ⭐ THE MUTABLE / SHARED MIRROR AUDIT (supervisor's new lead)
// ---------------------------------------------------------------------------
//
// > Should `asShrLoanRight?` get the same arm as `asMutLoanSame?` did (R1)?
//
// ⛔ Do not assume symmetry and "fix" it.  This section establishes, from the
// GENERATED tables only, exactly **where** the two halves differ and whether
// each difference is forced by the calculus or is a candidate oversight.

/// The mutable↔shared mirror on rule names.  `None` = the rule has **no**
/// counterpart on the other side.
fn mirror_rule(r: &str) -> Option<&'static str> {
    Some(match r {
        "mutLoan" => "shrLoan",
        "shrLoan" => "mutLoan",
        "mutLoanSame" => "shrLoanRight",
        "shrLoanRight" => "mutLoanSame",
        "mutLoanDeadLeft" => "shrLoanDeadLeft",
        "shrLoanDeadLeft" => "mutLoanDeadLeft",
        "mutBorrow" => "shrBorrow",
        "shrBorrow" => "mutBorrow",
        "mutBorrowDeadRight" => "shrBorrowDeadRight",
        "shrBorrowDeadRight" => "mutBorrowDeadRight",
        // ⭐ `Subtype-MutableLoan-Right` — the GATED introduction — has no
        // shared counterpart in `SubtypeT` at all.  Asserted below from
        // `SUBTYPE_T_CTORS`, not assumed here.
        "mutLoanRight" => return None,
        _ => return Some("<self>"),
    })
}

#[test]
fn the_mutable_shared_asymmetry_from_generated_tables_only() {
    use subtype_trans::lean_facts::{GEN_BLK_VIEWS, PAIR_REWRITE_ROWS, SUBTYPE_RULES, SUBTYPE_T_CTORS};
    let ctors: BTreeSet<&str> = SUBTYPE_T_CTORS.iter().map(|(c, _)| *c).collect();

    // (1) ⭐ RULE LEVEL — is the constructor set mirrored?
    let mut rule_gaps: Vec<String> = Vec::new();
    for c in &ctors {
        match mirror_rule(c) {
            Some("<self>") => {}
            Some(m) => {
                if !ctors.contains(m) {
                    rule_gaps.push(format!("{c} -> {m} (MISSING constructor)"));
                }
            }
            None => rule_gaps.push(format!("{c} -> (no shared counterpart exists)")),
        }
    }
    eprintln!("[audit §8.1] RULE-level mirror gaps: {rule_gaps:?}");
    assert_eq!(
        rule_gaps,
        vec!["mutLoanRight -> (no shared counterpart exists)".to_string()],
        "the rule-level mutable/shared asymmetry changed"
    );
    // …and it is forced: `mutLoanRight` is the only introduction with a
    // `Forgettable` premise.  Read off the GENERATED rule table.
    let prem = |n: &str| {
        SUBTYPE_RULES
            .iter()
            .find(|(r, _, _, _)| *r == n)
            .map(|(_, _, _, p)| p.iter().map(|(j, _, _, _)| *j).collect::<Vec<_>>())
            .unwrap_or_default()
    };
    assert_eq!(prem("mutLoanRight"), vec!["Subtype", "Forgettable"]);
    assert_eq!(prem("mutLoanSame"), vec!["Subtype"]);
    assert_eq!(prem("shrLoanRight"), vec!["Subtype"]);
    eprintln!(
        "[audit §8.1] ⇒ FORCED, not an oversight: `mutLoanRight` is the only \
         introduction carrying a `Forgettable` premise; `mutLoanSame` and \
         `shrLoanRight` are the un-gated pair and DO mirror each other."
    );

    // (2) ⭐ PAIR-REWRITE LEVEL — is `SubtypeT.pairRewrite?` mirrored?
    let rows: BTreeSet<(&str, &str)> = PAIR_REWRITE_ROWS.iter().copied().collect();
    let mut row_gaps: Vec<String> = Vec::new();
    for (l, r) in &rows {
        let (ml, mr) = (mirror_rule(l), mirror_rule(r));
        match (ml, mr) {
            (Some(a), Some(b)) => {
                let a = if a == "<self>" { *l } else { a };
                let b = if b == "<self>" { *r } else { b };
                if !rows.contains(&(a, b)) {
                    row_gaps.push(format!("({l},{r}) has no mirror ({a},{b})"));
                }
            }
            _ => row_gaps.push(format!("({l},{r}) is unmirrorable (mutLoanRight)")),
        }
    }
    eprintln!("[audit §8.2] PAIR_REWRITE_ROWS mirror gaps: {row_gaps:?}");
    assert_eq!(
        row_gaps,
        vec!["(mutLoanRight,mutLoanDeadLeft) is unmirrorable (mutLoanRight)".to_string()],
        "⭐ `SubtypeT.pairRewrite?` is otherwise PERFECTLY mirrored — if this \
         changed, the mutable/shared asymmetry has moved"
    );

    // (3) ⛔ BLOCK-VIEW LEVEL — the asymmetry that is NOT forced, and it runs
    //     the OTHER WAY from R1.
    let blk: BTreeSet<&str> = GEN_BLK_VIEWS.iter().copied().collect();
    eprintln!("[audit §8.3] Gen.as…Blk? views that exist: {blk:?}");
    assert!(blk.contains("Gen.asShrBorrowBlk?"), "shared borrow block view");
    assert!(
        !blk.contains("Gen.asMutBorrowBlk?"),
        "⭐ `Gen.asMutBorrowBlk?` has appeared in the shipped environment — the \
         lanerust3 witness class W-A may now be served; re-run the reachable walk"
    );
    assert!(blk.contains("Gen.asMutLoanBlk?") && blk.contains("Gen.asShrLoanBlk?"));
    eprintln!(
        "[audit §8.3] ⛔ ASYMMETRY, and it is the MIRROR IMAGE of R1's: the \
         LOAN block views are symmetric (asMutLoanBlk? / asShrLoanBlk?), but on \
         the BORROW side only the SHARED one exists.  R1 folded the MUTABLE \
         loan half; the borrow blocks are missing their MUTABLE half."
    );
}

/// **(4) The F-phase half of the asymmetry** — `laneep3` noted that
/// `shrBorrowDeadRight` seeds a *shared* `ForgettableT` which `forgetMutBorrow`
/// never reads, while `mutBorrowDeadRight` seeds a mutable one which it does.
/// This checks the corresponding *arm* asymmetry and whether it is forced.
#[test]
fn the_forget_dispatch_mirror() {
    use subtype_trans::lean_facts::{FORGETTABLE_RULES, FORGET_ARMS};
    let arms: BTreeSet<&str> = FORGET_ARMS.iter().copied().collect();
    let pairs = [
        ("forgetMutLoan", "forgetShrLoan"),
        ("forgetMutLoanSame", "forgetShrLoanRight"),
        ("forgetMutLoanDeadLeft", "forgetShrLoanDeadLeft"),
        ("forgetMutBorrow", "forgetShrBorrow"),
    ];
    let mut gaps: Vec<String> = Vec::new();
    for (m, s) in pairs {
        match (arms.contains(m), arms.contains(s)) {
            (true, false) => gaps.push(format!("{m} exists, {s} MISSING")),
            (false, true) => gaps.push(format!("{s} exists, {m} MISSING")),
            _ => {}
        }
    }
    eprintln!("[audit §8.4] forgetDispatch arms: {}", FORGET_ARMS.len());
    eprintln!("[audit §8.4] mirror gaps: {gaps:?}");
    assert_eq!(
        gaps,
        vec!["forgetMutBorrow exists, forgetShrBorrow MISSING".to_string()],
        "the forgetDispatch mutable/shared asymmetry changed"
    );
    // ⭐ …and it is FORCED, read off the generated rule table: the shared-borrow
    // forgettability rule has **no premises at all**, so there is nothing for an
    // arm to descend into.  The mutable one has two.
    let prem = |n: &str| {
        FORGETTABLE_RULES
            .iter()
            .find(|(r, _, _, _)| *r == n)
            .map(|(_, _, _, p)| p.iter().map(|(j, _, _, _)| *j).collect::<Vec<_>>())
            .unwrap_or_default()
    };
    assert!(
        prem("shrBorrow").is_empty(),
        "Forgettable-SharedBorrow now has premises — `forgetShrBorrow` may be needed"
    );
    assert_eq!(prem("mutBorrow"), vec!["Subtype", "Forgettable"]);
    eprintln!(
        "[audit §8.4] ⇒ FORCED, not an oversight: `Forgettable-SharedBorrow` has \
         ZERO premises (a leaf), so no descent arm can exist for it; \
         `Forgettable-MutableBorrow` has two (a `Subtype` and a `Forgettable`), \
         which is why `forgetMutBorrow` exists and needs the GC splice."
    );
}

// ---------------------------------------------------------------------------
// §9 — ⭐ H1 (`GateResidual`): laneep3's ENDPOINT-INTERSECTION three-row table
// ---------------------------------------------------------------------------
//
// H1 takes no `rec`, so it is on this instrument's axis (lane report §10, A1).
// `laneep3`'s argument: `Gen.IsCmp` is exactly the seven congruence views, each
// pinning an endpoint; the gate pins the **same** value; intersecting gives
// three rows — `Bot` **vacuous**, `mutBorrowDeadRight` served by `asMutBorrowB?`,
// `shrBorrowDeadRight` served by `asShrBorrowB?`.
//
// ⭐ This is decided ENTIRELY by the generated `SUBTYPE_RULES` endpoint table,
// so it is checkable here without any hand transcription — which is exactly the
// kind of claim exhaustive enumeration settles better than a proof search.
//
// ⚠ The pinning direction matters and is stated explicitly: the gate's **right**
// endpoint is the congruence's **left** endpoint, i.e. the shape is
// `[gate, congruence]`.  (`Subtype-Bot` concludes at `.bot`;
// `…-Dead-Right` at `.mutBorrow` / `.shrBorrow`.  Their LEFT ends are all `"?"`,
// so the other reading pins nothing and cannot produce a three-row table —
// asserted below so the direction cannot be silently flipped.)

/// The seven congruence views' rules — `asBox?`, `asTuple?`, `asMutLoan?`,
/// `asShrLoan?`, `asMutBorrow?`, `asShrBorrow?`, `asAdtHeader?` — where the last
/// reads all four ADT-family rules (`SubtypeT.adtHeader?`, `Step/Adt.lean:99`).
const CONGRUENCE_RULES: &[&str] = &[
    "box", "tuple", "mutLoan", "shrLoan", "mutBorrow", "shrBorrow",
    "adt", "cons", "consAdt", "adtStruct",
];

const GATE_RULES_H1: &[&str] = &["bot", "mutBorrowDeadRight", "shrBorrowDeadRight"];

#[test]
fn h1_gate_congruence_endpoint_intersection() {
    use subtype_trans::lean_facts::SUBTYPE_RULES;
    let ends = |n: &str| {
        SUBTYPE_RULES
            .iter()
            .find(|(r, _, _, _)| *r == n)
            .map(|(_, l, r, _)| (*l, *r))
            .unwrap_or(("?", "?"))
    };
    eprintln!("========== H1 — [gate, congruence] ENDPOINT INTERSECTION ==========");
    let mut rows: Vec<(String, Vec<&str>)> = Vec::new();
    for g in GATE_RULES_H1 {
        let (gl, gr) = ends(g);
        // ⚠ direction check: the gate's LEFT end is unconstrained for all three,
        // so only the RIGHT end can pin anything.
        assert_eq!(gl, "?", "gate `{g}`'s left endpoint is no longer unconstrained");
        let hits: Vec<&str> = CONGRUENCE_RULES
            .iter()
            .copied()
            .filter(|c| ends(c).0 == gr)
            .collect();
        eprintln!(
            "  gate {g:<20} ends at `{gr}`  ⇒  congruences that can follow: {}",
            if hits.is_empty() { "⭐ NONE — VACUOUS".to_string() } else { hits.join(", ") }
        );
        rows.push((g.to_string(), hits));
    }
    eprintln!("===================================================================");

    // ⭐ ROW 1 — `Bot` is VACUOUS.  No congruence's left endpoint is `.bot`.
    assert!(
        rows[0].1.is_empty(),
        "⛔ laneep3's obligation 3 FAILS: a congruence can follow `Subtype-Bot` \
         — {:?}",
        rows[0].1
    );
    // ⭐ ROWS 2 and 3 — exactly the matching borrow congruence, and nothing else.
    assert_eq!(rows[1].1, vec!["mutBorrow"], "mutBorrowDeadRight row");
    assert_eq!(rows[2].1, vec!["shrBorrow"], "shrBorrowDeadRight row");
    eprintln!(
        "[audit §9] ⭐ CONFIRMED, from the generated endpoint table alone:\n\
         \x20 row 1  bot                 → `.bot`       → NO congruence   ⇒ VACUOUS\n\
         \x20 row 2  mutBorrowDeadRight  → `.mutBorrow` → mutBorrow only  ⇒ asMutBorrowB?\n\
         \x20 row 3  shrBorrowDeadRight  → `.shrBorrow` → shrBorrow only  ⇒ asShrBorrowB?"
    );
    // ⚠ AND THE NARROW SCOPE, stated: this says nothing about whether a
    // `.bot`-ended chain is reachable — `Scratch/BotReach.lean` has a reachable
    // invariant `Subtype-Bot` witness.  The claim checked here is only that no
    // CONGRUENCE rule begins at `.bot`.
    let bot_left: Vec<&str> = SUBTYPE_RULES
        .iter()
        .filter(|(_, l, _, _)| *l == "bot")
        .map(|(r, _, _, _)| *r)
        .collect();
    assert!(
        bot_left.is_empty(),
        "some rule DOES begin at `.bot`: {bot_left:?} — re-check the vacuity claim"
    );
    eprintln!(
        "[audit §9] ⚠ narrow scope: NO `SubtypeT` rule at all begins at `.bot` \
         (not just no congruence).  This does NOT say `.bot` chains are \
         unreachable — `Scratch/BotReach.lean` has a reachable invariant witness."
    );

    // ⛔⛔ **DO NOT CONFLATE THE TWO EXCLUSION REASONS** (supervisor's warning).
    //
    // `mutLoanDeadLeft` / `shrLoanDeadLeft` have a **completely unconstrained**
    // right endpoint (`("mutLoanDeadLeft", "mutLoan", "?", …)`), so as *rules*
    // they sit below anything — including `.bot`.  They are excluded from the
    // `Bot` row because they are **eliminations, not congruences**, i.e. they
    // are not in `Gen.IsCmp` — NOT because an endpoint forbids them.
    //
    // Asserted both ways so an enumeration cannot silently merge the two.
    let unconstrained_right: Vec<&str> = SUBTYPE_RULES
        .iter()
        .filter(|(r, _, rr, _)| *rr == "?" && *r != "refl")
        .map(|(r, _, _, _)| *r)
        .collect();
    eprintln!(
        "[audit §9] rules with an UNCONSTRAINED right endpoint: {unconstrained_right:?}"
    );
    assert_eq!(
        unconstrained_right,
        vec!["mutLoanDeadLeft", "shrLoanDeadLeft"],
        "the set of rules that can sit below ANY value changed"
    );
    // …and neither is a congruence, which is the ONLY reason they are absent
    // from the `Bot` row.
    for e in &unconstrained_right {
        assert!(
            !CONGRUENCE_RULES.contains(e),
            "`{e}` is a congruence AND sits below anything — the `Bot` vacuity \
             argument would then be FALSE"
        );
    }
    eprintln!(
        "[audit §9] ⭐ TWO DISTINCT EXCLUSIONS, kept apart:\n\
         \x20 (i)  congruences are excluded from the `Bot` row by ENDPOINT — none begins at `.bot`;\n\
         \x20 (ii) `mutLoanDeadLeft`/`shrLoanDeadLeft` CAN begin at `.bot` (right end `?`),\n\
         \x20      and are excluded only because they are ELIMINATIONS, not congruences.\n\
         \x20 ⇒ the `Bot` vacuity rests on (i) alone; (ii) is a separate obligation."
    );
}

// ---------------------------------------------------------------------------
// §10 — ⭐ THE CHAIN-LEVEL AXIS: which views are modelled AS CHAINS, and which
//        are collapsed to an element test
// ---------------------------------------------------------------------------
//
// Third entry in the fleet's map of what this instrument can see, alongside
// `the_model_has_no_rec_axis` (§5).
//
// ⛔⛔ **The failure mode this pins is D7.**  A `GenChain.…?` view has a
// `.single` arm AND a `.cons` arm.  When the `.cons` arm is a plain recursion
// the whole view is extensionally a one-element test, and a model may implement
// it as `desc_fires(chain.last, …)` and be *behaviourally correct*.  It is then
// correct **by accident of shape**: nothing represents the `cons` branch, so the
// moment Lean adds an alternative there (R1 did exactly this to
// `asMutLoanSame?`) the model is silently stale and reports FALSE ZEROES.
//
// ⇒ Every end-keyed view the dispatch consults must be modelled as a
// **chain-level recursion**, so that a fold is a one-line change and an
// asymmetry between two twins is visible to `grep`.  This test pins that.

/// Chain-level views the model implements as a **recursion over the chain**,
/// with the shape of their `cons` branch.  `Fold` = the `none` branch does more
/// than recurse; `Plain` = it is the literal `| none => none`.
const CHAIN_LEVEL_MODELLED: &[(&str, &str, &str)] = &[
    ("GenChain.asMutLoanSame?", "Ctx::as_mut_loan_same", "Fold(endReadArm?)"),
    ("GenChain.asShrLoanRight?", "Ctx::as_shr_loan_right", "Plain(| none => none)"),
    ("GenChain.asMutLoanRight?", "Ctx::as_mut_loan_right", "Fold(row 3)"),
    ("GenChain.asMutLoanRightFirstScan?", "Ctx::as_mut_loan_right_first", "Fold(scan)"),
];

/// ⛔ End-keyed views the model still collapses to a **single-element** test.
/// ⚠ Worklist, not a permission: may shrink to empty, may never grow.  Each
/// entry is a view whose `cons` branch is unrepresented, and therefore a place
/// where a future Lean fold would reproduce D7 silently.
const STILL_COLLAPSED_TO_AN_ELEMENT_TEST: &[&str] = &[
    // both are `| .cons g t => match t.as…? with | none => none | …` today
    // (`Step/Loans.lean`), i.e. genuinely head-irrelevant — but unrepresented.
    "GenChain.asMutLoanDeadLeft?",
    "GenChain.asShrLoanDeadLeft?",
    // `forgetGateBack?` / `…BackWalk?` / `forgetGateFront?` / `…FrontWalk?`:
    // modelled as first/last-element `is_forget_right` tests.
    "GenChain.forgetGateBackOr?",
    "GenChain.forgetGateFrontWalk?",
    "GenChain.forgetGateBack?",
];

#[test]
fn chain_view_fold_asymmetry() {
    // Structural pin: each modelled view is a `fn(&mut Ctx, &[Elem]) -> bool`,
    // i.e. it takes the WHOLE CHAIN.  If any is ever narrowed to an element the
    // coercion stops compiling — that is the alarm.
    fn takes_a_chain(f: fn(&mut subtype_trans::ctx::Ctx, &[subtype_trans::elem::Elem]) -> bool) {
        let _ = f;
    }
    takes_a_chain(subtype_trans::ctx::Ctx::as_mut_loan_same);
    takes_a_chain(subtype_trans::ctx::Ctx::as_shr_loan_right);
    takes_a_chain(subtype_trans::ctx::Ctx::as_mut_loan_right);
    takes_a_chain(subtype_trans::ctx::Ctx::as_mut_loan_right_first);

    eprintln!("========== CHAIN-LEVEL VIEW COVERAGE ==========");
    for (view, f, cons) in CHAIN_LEVEL_MODELLED {
        eprintln!("  ✅ {view:<38} -> {f:<32} cons: {cons}");
    }
    for v in STILL_COLLAPSED_TO_AN_ELEMENT_TEST {
        eprintln!("  ⛔ {v:<38} -> collapsed to a single-element test (cons branch UNREPRESENTED)");
    }
    eprintln!("===============================================");

    // ⭐ THE ASYMMETRY, as a live regression.  The mutable introduction view
    // FOLDS at `cons`; its shared twin does NOT.  This is the whole content of
    // `lanerepair`'s `asShrLoanRight_cons_head_irrelevant`, mirrored here so it
    // cannot drift out of the model unnoticed.
    let cons_of = |v: &str| {
        CHAIN_LEVEL_MODELLED
            .iter()
            .find(|(n, _, _)| *n == v)
            .map(|(_, _, c)| *c)
            .unwrap_or("<not modelled at chain level>")
    };
    assert_eq!(cons_of("GenChain.asMutLoanSame?"), "Fold(endReadArm?)");
    assert_eq!(cons_of("GenChain.asShrLoanRight?"), "Plain(| none => none)");
    eprintln!(
        "[audit §10] ⭐ PINNED: `asMutLoanSame?` FOLDS at `cons` (R1's \
         `endReadArm?`); `asShrLoanRight?` does NOT (`| none => none`).  \
         If Lean folds the shared twin, `Ctx::as_shr_loan_right` must gain the \
         alternative and this assertion must be updated in the same commit."
    );
    assert_eq!(
        STILL_COLLAPSED_TO_AN_ELEMENT_TEST.len(),
        5,
        "⛔ the collapsed-view worklist changed — it may SHRINK, never grow"
    );
}
