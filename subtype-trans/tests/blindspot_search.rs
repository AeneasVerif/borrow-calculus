//! Ad-hoc exhaustive search harness for the transitivity blind-spot audit.
//!
//! Tasks:
//!  * Positive control: the pipeline (build chain -> `lean_arm`) can find a
//!    KNOWN-POSITIVE served forget-gate chain (covariant), so a clean zero
//!    elsewhere is meaningful.
//!  * Task 2: search the model's chain space for an INVARIANT chain that is
//!    gated ONLY at the tail and is nonetheless "successfully composed" by the
//!    model (`lean_arm` returns a concrete arm, i.e. not the `sorry`
//!    fall-through). Such a chain is a candidate refutation of the pending
//!    `gatedAtClaimedEnd` restriction (invariant := head ∧ last).

use subtype_trans::ctx::Ctx;
use subtype_trans::deriv::{DId, Rule};
use subtype_trans::elem::Elem;
use subtype_trans::value::{Val, CON, COV, INV};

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

/// `Gen.IsGated` census predicate as the model states it
/// (`shapes.rs:2523` — `is_forget_right() || MutLoanRight`).
fn gated(r: Rule) -> bool {
    r.is_forget_right() || r == Rule::MutLoanRight
}

/// The rule alphabet: every base gate rule plus a broad set of non-gate
/// structural / loan / borrow filler rules.
fn alphabet() -> Vec<Rule> {
    use Rule::*;
    vec![
        // gates
        Bot,
        MutBorrowDeadRight,
        ShrBorrowDeadRight,
        MutLoanRight,
        // non-gate fillers
        MutLoan,
        ShrLoan,
        Box,
        Tuple,
        MutBorrow,
        ShrBorrow,
        MutLoanSame,
        ShrLoanRight,
        MutLoanDeadLeft,
        ShrLoanDeadLeft,
    ]
}

fn served(arm: &str) -> bool {
    !arm.starts_with("FALLBACK") && !arm.starts_with("normaliseFullFlip")
}

#[test]
fn positive_control_covariant_forget_gate_is_served() {
    // KNOWN-POSITIVE: a covariant chain whose LAST element is a forget-right
    // gate must be served by `composeForgetGate`. If this does not fire the
    // whole search below is worthless.
    let mut found = 0usize;
    for &g in &[Rule::Bot, Rule::MutBorrowDeadRight, Rule::ShrBorrowDeadRight] {
        for &filler in &[Rule::MutLoan, Rule::ShrLoan, Rule::Box] {
            let mut c = Ctx::new();
            let e0 = base_at(&mut c, filler, COV);
            let e1 = base_at(&mut c, g, COV);
            let arm = c.lean_arm(&[e0, e1]).expect("lean_arm");
            if arm == "composeForgetGate" {
                found += 1;
            }
        }
    }
    assert!(
        found > 0,
        "POSITIVE CONTROL FAILED: no covariant forget-gate chain was served by \
         composeForgetGate; the search pipeline is broken and any zero below is \
         a false zero"
    );
    eprintln!("[positive-control] covariant forget-gate served in {found}/9 constructions");
}

#[test]
fn task2_invariant_tail_only_gated_served_search() {
    let alpha = alphabet();
    let mut total = 0u64;
    let mut inv_tail_only = 0u64;
    let mut inv_tail_only_served = 0u64;
    let mut by_arm: std::collections::BTreeMap<String, u64> = Default::default();
    let mut examples: Vec<String> = Vec::new();
    let mut scanned = 0u64;
    let t0 = std::time::Instant::now();

    // Exhaustive over invariant chains of length 2..=4.
    for len in 2..=4usize {
        let mut idx = vec![0usize; len];
        loop {
            let rules: Vec<Rule> = idx.iter().map(|&i| alpha[i]).collect();
            total += 1;
            scanned += 1;
            let head_gated = gated(rules[0]);
            let tail_gated = gated(rules[len - 1]);
            // "gated only at the tail"
            if !head_gated && tail_gated {
                inv_tail_only += 1;
                let mut c = Ctx::new();
                let chain: Vec<Elem> = rules.iter().map(|&r| base_at(&mut c, r, INV)).collect();
                let arm = c.lean_arm(&chain).expect("lean_arm");
                if served(&arm) {
                    inv_tail_only_served += 1;
                    *by_arm.entry(arm.clone()).or_default() += 1;
                    if examples.len() < 20 {
                        let names: Vec<&str> = rules.iter().map(|r| r.py()).collect();
                        examples.push(format!("{names:?} -> {arm}"));
                    }
                }
            }
            // increment mixed-radix counter
            let mut k = len;
            loop {
                if k == 0 {
                    break;
                }
                k -= 1;
                idx[k] += 1;
                if idx[k] < alpha.len() {
                    break;
                }
                idx[k] = 0;
                if k == 0 {
                    // overflow => done
                    k = usize::MAX;
                    break;
                }
            }
            if k == usize::MAX {
                break;
            }
        }
    }

    eprintln!("========== TASK 2 EXHAUSTION ==========");
    eprintln!("alphabet size            : {}", alpha.len());
    eprintln!("lengths                  : 2..=4");
    eprintln!("chains scanned           : {scanned}  (time {:?})", t0.elapsed());
    eprintln!("total invariant chains   : {total}");
    eprintln!("  of which tail-only-gated: {inv_tail_only}");
    eprintln!("  ...and SERVED by model : {inv_tail_only_served}");
    eprintln!("served-by-arm breakdown  : {by_arm:?}");
    for e in &examples {
        eprintln!("   example: {e}");
    }
    eprintln!("=======================================");

    // This census is now a live regression: after the `lean_arm` fix, NO
    // invariant tail-only-gated chain may be served by the forget-gate arm
    // `composeForgetGateInv` (the real arm needs BOTH ends —
    // SubtypeTCompose.lean:1719-1755). Any remaining "served" chain must be a
    // structural arm (e.g. composeMutBorrow) whose service is independent of
    // the gate marker.
    assert_eq!(
        by_arm.get("composeForgetGateInv"),
        None,
        "model over-claims composeForgetGateInv on a tail-only-gated invariant \
         chain; the both-ends dispatch fix regressed (shapes.rs lean_arm)"
    );
}

/// Positive control for Task 3: a BOTH-ends-gated invariant chain must be
/// served by `composeForgetGateInv` in the model — the class the arm
/// legitimately handles.
#[test]
fn positive_control_invariant_both_ends_gated_is_served() {
    let mut found = 0usize;
    for &g0 in &[Rule::Bot, Rule::MutBorrowDeadRight, Rule::ShrBorrowDeadRight] {
        for &g1 in &[Rule::Bot, Rule::MutBorrowDeadRight, Rule::ShrBorrowDeadRight] {
            let mut c = Ctx::new();
            let e0 = base_at(&mut c, g0, INV);
            let e1 = base_at(&mut c, g1, INV);
            let arm = c.lean_arm(&[e0, e1]).expect("lean_arm");
            if arm == "composeForgetGateInv" {
                found += 1;
            }
        }
    }
    assert!(
        found > 0,
        "POSITIVE CONTROL FAILED: no both-ends-gated invariant chain served by \
         composeForgetGateInv"
    );
    eprintln!("[positive-control] invariant both-ends-gated served in {found}/9 constructions");
}

/// ⛔⛔ **`faithful_forgetinv_serves` IS GONE — the arm is no longer modelled twice.**
///
/// It used to be a *second* copy of `composeForgetGateInv`'s guard,
/// `rules.first().is_forget_right() && rules.last().is_forget_right()`, taken
/// over a `&[Rule]` — one rule per element. It was wrong three ways and it
/// **said so in its own docstring** while continuing to feed live numbers:
///
/// 1. **pre-D5.** It projected both ends through the same half.
///    `Ctx::lean_arm` was repaired for D5 (head read via `ehalf_rules(..).1`);
///    this copy was not. ⭐ The same arm modelled twice, one copy fixed.
/// 2. **single-half.** `Gen.IsInvGated` conjoins over **both** halves of an
///    element; a `&[Rule]` cannot express that at all.
/// 3. **superseded markers.** Its callers scanned `lastIsGated` and
///    `headIsGated ∧ lastIsGated`; the tree's marker is the *existential*
///    `GenChain.HoldsInvGated`, which is neither.
///
/// ⭐ **A self-flagged-unreliable helper feeding live numbers is the same
/// disease as a silent `&[]`: it produces figures that read as measurements.**
/// The cure is the same one applied to `armViews` — remove the second,
/// unmaintained copy and route through the single repaired one. There is now
/// **no** local model of the arm here: `Ctx::lean_arm` is asked directly.
///
/// ⚠ `base_at` builds an invariant element as `mk_sv(INV, Some(d), Some(d))` —
/// the **same derivation in both halves** (defect D8,
/// `reports/report-lanerustfix-generator.md` §8). That is fine for a chain of
/// *gates*, whose two halves genuinely carry the same rule, and it is what the
/// two positive controls above use. ⛔ It is NOT fine for ranging over the
/// invariant space, so the search below uses `inv_elem` instead.
///
/// An invariant element with its two halves ranged independently and oriented
/// as the model's own `sv_left`/`sv_right` require: `fwd : a → b`,
/// `bwd : b → a`.
fn inv_elem(c: &mut Ctx, fwd: Rule, bwd: Rule) -> Elem {
    let inner = c.vals.intern(Val::Lit);
    let ml = c.vals.intern(Val::MutL(inner));
    let df: DId = c.mk_d(fwd, Some(inner), Some(ml), vec![]);
    let db: DId = c.mk_d(bwd, Some(ml), Some(inner), vec![]);
    Elem::B(c.mk_sv(INV, Some(df), Some(db)).expect("mk_sv"))
}

// ⭐ §21 step 1: the marker lives in `src/markers.rs` and is defined ONCE.
// It used to be transcribed here AND in `tests/residue_survey.rs` — two copies
// of a thing is two things to go stale, which is precisely how
// `faithful_forgetinv_serves` rotted while `Ctx::lean_arm` was repaired.
use subtype_trans::markers::{holds_inv_gated, INV_GATED_SERVERS};

/// **⭐ RE-DERIVED. The widening analysis, against the marker the tree ACTUALLY
/// has, with the elements built correctly.**
///
/// What changed from the version this replaces:
///
/// * the marker is `GenChain.HoldsInvGated` — *existential over positions*,
///   *conjunctive over halves* — not `lastIsGated` and not
///   `headIsGated ∧ lastIsGated`, both of which are superseded;
/// * elements range their two halves independently and correctly-oriented
///   (`inv_elem`), so the invariant space is actually explored rather than its
///   `fwd = bwd` diagonal;
/// * service is `Ctx::lean_arm` — the one repaired model of the dispatch — not
///   a second local copy of one arm's guard.
///
/// ⛔⛔ **AND ITS CONCLUSION IS INVERTED.** The old test asserted that the
/// restriction leaves **no** admitted-but-unserved invariant chain, and passed.
/// That pass was an artefact of all three defects above. Against the real
/// marker the family is **non-empty**, which is `laneH4`'s refutation of
/// `InvGatedResidual` reproduced independently here — see
/// `reports/report-lanerustfix-generator.md` §19 for the exhaustive,
/// endpoint-consistent count (88 at length 2, none served by arm 17 or 18).
#[test]
fn holds_inv_gated_admits_chains_no_arm_serves() {
    let alpha = alphabet();
    let mut admitted = 0u64;
    let mut unserved = 0u64;
    let mut served_by_other: std::collections::BTreeMap<String, u64> = Default::default();
    let mut by_arm17_18 = 0u64;
    let mut examples: Vec<String> = Vec::new();

    // ⚠ Length 3 is 196³ ≈ 7.5 M chains and costs ~55 s. It is behind an env
    // var because the *defensible* numbers are in the residue survey (§19 of
    // the lane report), which is endpoint-consistent; this scan's job is to
    // state the QUALITATIVE fact — the marker admits chains no arm serves —
    // and length 2 does that.
    let max_len = if std::env::var("BLINDSPOT_DEEP").is_ok() { 3 } else { 2 };
    for len in 2..=max_len {
        // (fwd, bwd) per position
        let pairs: Vec<(Rule, Rule)> = alpha
            .iter()
            .flat_map(|&f| alpha.iter().map(move |&b| (f, b)))
            .collect();
        let mut idx = vec![0usize; len];
        'outer: loop {
            let halves: Vec<(Rule, Rule)> = idx.iter().map(|&i| pairs[i]).collect();
            let mut c = Ctx::new();
            let chain: Vec<Elem> = halves.iter().map(|&(f, b)| inv_elem(&mut c, f, b)).collect();
            if holds_inv_gated(&mut c, &chain) {
                admitted += 1;
                let arm = c.lean_arm(&chain).expect("lean_arm");
                if arm == "composeForgetGateInv" || arm == "composeMutLoanRightInv" {
                    by_arm17_18 += 1;
                } else if served(&arm) {
                    *served_by_other.entry(arm).or_default() += 1;
                } else {
                    unserved += 1;
                    if examples.len() < 10 {
                        let names: Vec<String> = halves
                            .iter()
                            .map(|(f, b)| format!("[{}|{}]", f.py(), b.py()))
                            .collect();
                        examples.push(names.join(" , "));
                    }
                }
            }
            let mut k = len;
            loop {
                if k == 0 {
                    break 'outer;
                }
                k -= 1;
                idx[k] += 1;
                if idx[k] < pairs.len() {
                    break;
                }
                idx[k] = 0;
            }
        }
    }

    eprintln!("========== `HoldsInvGated` vs SERVICE (lengths 2..={max_len}) ==========");
    eprintln!("⚠ RAW RULE-PATTERN space: endpoint well-formedness is NOT imposed here.");
    eprintln!("⚠ The endpoint-consistent counts are in the residue survey (report §19).");
    eprintln!("chains admitted by `HoldsInvGated`      : {admitted}");
    eprintln!("…served by arm 17 or arm 18             : {by_arm17_18}");
    eprintln!("…served by some OTHER arm               : {}", served_by_other.values().sum::<u64>());
    for (a, n) in &served_by_other {
        eprintln!("      {n:6}  {a}");
    }
    eprintln!("…NOT SERVED AT ALL                      : {unserved}");
    for e in &examples {
        eprintln!("      UNSERVED: {e}");
    }
    eprintln!("================================================================");

    // ⛔ Non-vacuity first: the marker must admit things, and service must be
    // reachable, or the numbers below say nothing.
    assert!(admitted > 100, "the marker admits almost nothing — vacuous scan");
    assert!(
        by_arm17_18 > 0,
        "no admitted chain is served by an invariant server — the scan cannot \
         see arm 17/18 at all and every figure here is void"
    );
    // ⭐ The measurement, asserted in the direction the tree is actually in.
    assert!(
        unserved > 0,
        "⭐ `HoldsInvGated` now implies service. That would REINSTATE \
         `InvGatedResidual`, which laneH4 refuted in Lean — report it \
         immediately rather than trusting it."
    );
}
