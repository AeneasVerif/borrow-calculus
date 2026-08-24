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

/// **`faithful_forgetinv_serves` — ⛔⛔ NOT ACTUALLY FAITHFUL. Defect D5, in
/// comment form.**
///
/// The real Lean arm (`composeForgetGateInv`, `SubtypeTCompose.lean`) runs
/// `GenChain.forgetGateBack?` on BOTH `w.1.covHalf` (which reads the ORIGINAL
/// TAIL) and `w.1.reverse.covHalf` (which reads the ORIGINAL HEAD), requiring
/// `| some v, some v'`. So it serves an invariant chain only when BOTH ends are
/// forget-gated — **and the two ends are read on DIFFERENT HALVES**: the last
/// element's *forward* half and the first element's *backward* half, which need
/// not carry the same rule.
///
/// ⛔ **The body below tests `rules.first()` and `rules.last()` with the same
/// projection**, i.e. it is the pre-D5 model. `Ctx::lean_arm` in `src/shapes.rs`
/// **was** repaired for D5 (it uses `ehalf_rules(&first).1` for the head); this
/// copy was not. ⭐ **The same arm is modelled twice and only one copy was
/// fixed** — so this predicate over-claims exactly the invariant chains whose two
/// halves run in opposite directions, which is nearly all real ones.
///
/// ⚠ **FLAGGED, NOT FIXED** (comment-only pass): repairing it is a code change,
/// and it needs half-level information that `&[Rule]` does not carry — the
/// signature has to change. ⇒ **Treat every number this function feeds
/// (`task3_widening_newly_admitted_unserved_search`'s served/unserved counts) as
/// unreliable until it is re-derived through `Ctx::ehalf_rules`.**
fn faithful_forgetinv_serves(rules: &[Rule]) -> bool {
    rules.first().is_some_and(|r| r.is_forget_right())
        && rules.last().is_some_and(|r| r.is_forget_right())
}

#[test]
fn task3_widening_newly_admitted_unserved_search() {
    let alpha = alphabet();
    // Under the BotHole "sixteenth disjunct", an invariant element becomes
    // `Gen.IsGated` exactly when it is a forget gate (its covariant half is
    // `asForgetGate?`), i.e. `is_forget_right`.
    let inv_gated = |r: Rule| r.is_forget_right();

    let mut old_marker_admitted = 0u64; // widening + OLD marker (lastIsGated)
    let mut old_unserved_total = 0u64;
    let mut old_unserved: Vec<String> = Vec::new();
    let mut old_served_by_other_total = 0u64;
    let mut old_served_by_other: Vec<String> = Vec::new();
    let mut new_marker_admitted = 0u64; // widening + NEW marker (head ∧ last)
    let mut new_unserved: Vec<String> = Vec::new();
    let mut scanned = 0u64;
    let t0 = std::time::Instant::now();

    for len in 2..=4usize {
        let mut idx = vec![0usize; len];
        loop {
            let rules: Vec<Rule> = idx.iter().map(|&i| alpha[i]).collect();
            scanned += 1;
            let head_g = inv_gated(rules[0]);
            let last_g = inv_gated(rules[len - 1]);

            // Widening + OLD invariant marker == `lastIsGated`.
            if last_g {
                old_marker_admitted += 1;
                let faithful = faithful_forgetinv_serves(&rules);
                // Does any OTHER (structural) arm serve it in the model?
                let mut c = Ctx::new();
                let chain: Vec<Elem> =
                    rules.iter().map(|&r| base_at(&mut c, r, INV)).collect();
                let arm = c.lean_arm(&chain).expect("lean_arm");
                let other_serves = served(&arm) && arm != "composeForgetGateInv";
                if !faithful && !other_serves {
                    old_unserved_total += 1;
                    let names: Vec<&str> = rules.iter().map(|r| r.py()).collect();
                    if old_unserved.len() < 20 {
                        old_unserved.push(format!("{names:?} (model lean_arm={arm})"));
                    }
                } else if !faithful && other_serves {
                    old_served_by_other_total += 1;
                    let names: Vec<&str> = rules.iter().map(|r| r.py()).collect();
                    if old_served_by_other.len() < 20 {
                        old_served_by_other.push(format!("{names:?} -> {arm}"));
                    }
                }
            }

            // Widening + NEW invariant marker == `headIsGated ∧ lastIsGated`.
            if head_g && last_g {
                new_marker_admitted += 1;
                if !faithful_forgetinv_serves(&rules) {
                    let names: Vec<&str> = rules.iter().map(|r| r.py()).collect();
                    new_unserved.push(format!("{names:?}"));
                }
            }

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
                    k = usize::MAX;
                    break;
                }
            }
            if k == usize::MAX {
                break;
            }
        }
    }

    let elapsed = t0.elapsed();
    eprintln!("========== TASK 3 WIDENING ANALYSIS ==========");
    eprintln!(
        "lengths 2..=4, alphabet size {}, chains scanned {scanned}, time {:?}",
        alpha.len(),
        elapsed
    );
    eprintln!("--- Widening + OLD marker (invariant := lastIsGated) ---");
    eprintln!("  newly-admitted invariant chains : {old_marker_admitted}");
    eprintln!(
        "  NEWLY-ADMITTED-BUT-UNSERVED     : {old_unserved_total} (tail-only-gated; real arm needs both ends)"
    );
    for e in &old_unserved {
        eprintln!("     UNSERVED (sample): {e}");
    }
    eprintln!(
        "  admitted & served by a STRUCTURAL arm (needs Lean check): {old_served_by_other_total}"
    );
    for e in &old_served_by_other {
        eprintln!("     struct-served (sample): {e}");
    }
    eprintln!("--- Widening + NEW marker (invariant := headIsGated ∧ lastIsGated) [the restriction] ---");
    eprintln!("  newly-admitted invariant chains : {new_marker_admitted}");
    eprintln!("  NEWLY-ADMITTED-BUT-UNSERVED     : {}", new_unserved.len());
    for e in &new_unserved {
        eprintln!("     UNSERVED: {e}");
    }
    eprintln!("==============================================");

    // The restriction must leave NO newly-admitted-but-unserved invariant chain
    // under faithful arm semantics.
    assert_eq!(
        new_unserved.len(),
        0,
        "widening + restriction still admits an UNSERVED invariant chain: {new_unserved:?}"
    );
}
