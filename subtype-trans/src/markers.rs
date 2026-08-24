//! # Chain-level MARKERS, and containment against them
//!
//! ## Why this module exists
//!
//! ⛔⛔ **`Ctx::lean_arm` computes a FIRING DOMAIN. It cannot compute a
//! CONTAINMENT, and the difference is what let a load-bearing hypothesis stand
//! unrefuted.**
//!
//! `InvGatedResidual` asserts
//!
//! ```text
//! { c : c.HoldsInvGated }  ⊆  { c : composeForgetGateInv or composeMutLoanRightInv fires }
//! ```
//!
//! The model computed the right-hand side exhaustively and had **nothing** for
//! the left: `grep -rn "HoldsInvGated|IsInvGated" subtype-trans/` was 0 hits.
//! Service tells you the RHS is large; it never tells you the LHS sits inside
//! it. That is the arm-18 blindness one level up — the generator could not see
//! the *arm*, and the model could not see the *marker* that decides whether the
//! arm is reachable from the hypothesis.
//!
//! ## What is and is not machine-derived here
//!
//! ⚠ **The marker DEFINITIONS below are TRANSCRIBED from Lean, and this comment
//! is the honesty that a generated artefact would not need.** A generated
//! marker would carry the authority of the generator; a subtly wrong one would
//! be worse than a transcription, because nobody would re-read it. So each
//! marker cites its Lean source and is required to carry a known-positive
//! control at its use site.
//!
//! ⭐ What *is* machine-derived is every **rule set** a marker tests against:
//! those are read out of the generated `lean_facts::VIEW_RULE_DOMAIN`, so if a
//! view's domain moves in Lean the marker moves with it and its control fails
//! loudly.

use crate::ctx::Ctx;
use crate::deriv::Rule;
use crate::elem::Elem;
use crate::lean_facts::VIEW_RULE_DOMAIN;
use crate::value::INV;

/// The rule domain of a `SubtypeVT.…?` view at a polarity, from the generated
/// table. Panics rather than defaulting: a missing row is a generator problem
/// and must not be silently read as "no rules".
pub fn view_domain(view: &str, polarity: &str) -> &'static [&'static str] {
    VIEW_RULE_DOMAIN
        .iter()
        .find(|(v, p, _)| *v == view && *p == polarity)
        .unwrap_or_else(|| {
            panic!("`VIEW_RULE_DOMAIN` has no `{view}`@{polarity} row; regenerate with `make lean-rust`")
        })
        .2
}

/// **`Gen.IsInvGated`** — `Scratch/GlobalCoverage.lean`, TRANSCRIBED:
///
/// ```text
/// (∃ hp : p = .invariant,
///     (InvSplit.Gen.halvesS g hp).1.asForgetGate?.isSome ∧
///     (InvSplit.Gen.halvesS g hp).2.asForgetGate?.isSome)
/// ∨ (∃ hp : p = .invariant,
///     (InvSplit.Gen.halvesS g hp).1.asMutLoanRightLast?.isSome ∧
///     (InvSplit.Gen.halvesS g hp).2.asForgetGate?.isSome)
/// ```
///
/// ⚠ Three things a careless reading gets wrong, each of which produced a live
/// defect in this repository:
///
/// 1. **both halves.** Each clause conjoins over `halvesS.1` *and* `halvesS.2`.
///    A single-half predicate (`|r: Rule| r.is_forget_right()`) is not this
///    marker — that was `blindspot_search.rs`'s `inv_gated`.
/// 2. **the COVARIANT rows.** `InvSplit.Gen.halvesS` produces *covariant*
///    halves, so each half is tested by the covariant branch of the view.
///    Reading the invariant row here is defect D5's species.
/// 3. **two clauses, not one.** Clause 1 is both-gated; clause 2 is the MIXED
///    shape (`mutLoanRight` forward, gate backward) served by
///    `composeMutLoanRightInv`. Clause 1 correctly *rejects* the mixed shape,
///    which is why two clauses exist.
pub fn is_inv_gated(c: &mut Ctx, e: &Elem) -> bool {
    if c.epol(e) != INV {
        return false;
    }
    let (f, b) = c.ehalf_rules(e);
    let (Some(f), Some(b)) = (f, b) else {
        return false;
    };
    let gates = view_domain("asForgetGate?", "covariant");
    let mlr = view_domain("descMutLoanRight?", "covariant");
    let bwd_gated = gates.contains(&b.py());
    (gates.contains(&f.py()) && bwd_gated) || (mlr.contains(&f.py()) && bwd_gated)
}

/// **`GenChain.HoldsInvGated`** — `Scratch/GlobalCoverage.lean`, TRANSCRIBED:
///
/// ```text
/// | .single g  => Gen.IsInvGated g
/// | .cons g t  => Gen.IsInvGated g ∨ HoldsInvGated t
/// ```
///
/// ⚠⚠ **EXISTENTIAL over positions — not head-only and not last-only.** The
/// head-only form (`headIsInvGated`) was proposed and rejected: it does not
/// survive `Assembly.viewFiresA`'s `cons` step. Anything scanning
/// `lastIsGated` or `headIsGated ∧ lastIsGated` is testing a **superseded**
/// marker.
pub fn holds_inv_gated(c: &mut Ctx, chain: &[Elem]) -> bool {
    (0..chain.len()).any(|i| {
        let e = chain[i].clone();
        is_inv_gated(c, &e)
    })
}

/// The two arms that serve `HoldsInvGated` — the right-hand side of
/// `InvGatedResidual`'s containment.
pub const INV_GATED_SERVERS: [&str; 2] = ["composeForgetGateInv", "composeMutLoanRightInv"];

/// Is `r` in `SubtypeVT.asForgetGate?`'s covariant domain? Generated, not
/// `Rule::is_forget_right` — so a change in Lean is visible here.
pub fn is_gate_rule(r: Rule) -> bool {
    view_domain("asForgetGate?", "covariant").contains(&r.py())
}

// ---------------------------------------------------------------------------
// ⭐ THE CONTAINMENT EVALUATOR
// ---------------------------------------------------------------------------

/// The outcome of evaluating `{c : marker c} ⊆ {c : arm c ∈ servers}` over an
/// enumeration.
#[derive(Debug, Default, Clone)]
pub struct Containment {
    /// Chains the enumeration produced at all.
    pub enumerated: u64,
    /// …satisfying the marker (the hypothesis).
    pub admitted: u64,
    /// …and served by one of the named servers (the conclusion).
    pub served_by_servers: u64,
    /// ⚠ …served, but by an arm the containment does NOT name. These are
    /// counterexamples to the containment **as stated**, and reporting them as
    /// "served" is the mistake that would have understated `laneH4`'s query by
    /// 24 of 88.
    pub served_by_other: std::collections::BTreeMap<String, u64>,
    /// …not served by any arm at all.
    pub unserved: u64,
    /// Up to 20 counterexample descriptions.
    pub examples: Vec<String>,
}

impl Containment {
    /// Counterexamples to the containment **as stated**: admitted, but not
    /// served by a named server. ⭐ This is the number to quote.
    pub fn counterexamples(&self) -> u64 {
        self.unserved + self.served_by_other.values().sum::<u64>()
    }
    pub fn holds(&self) -> bool {
        self.counterexamples() == 0
    }
    pub fn report(&self, name: &str) {
        eprintln!("========== CONTAINMENT: {name} ==========");
        eprintln!("  enumerated                 : {}", self.enumerated);
        eprintln!("  admitted by the marker     : {}", self.admitted);
        eprintln!("  served by a NAMED server   : {}", self.served_by_servers);
        eprintln!(
            "  served by ANOTHER arm      : {}",
            self.served_by_other.values().sum::<u64>()
        );
        for (a, n) in &self.served_by_other {
            eprintln!("        {n:6}  {a}");
        }
        eprintln!("  not served at all          : {}", self.unserved);
        eprintln!("  ⭐ COUNTEREXAMPLES          : {}", self.counterexamples());
        for e in self.examples.iter().take(10) {
            eprintln!("        {e}");
        }
        eprintln!("========================================");
    }
}

/// **⭐ Evaluate a containment, with a MANDATORY known-positive control.**
///
/// ⛔⛔ The control is a parameter, not an option. Four searches in this project
/// have reported a clean result because a driver was broken rather than because
/// a property held. `control` must be a chain that the caller has hand-checked
/// to satisfy `marker`; if `marker` does not fire on it, this **panics** rather
/// than returning a number, because every count would be void.
///
/// `label` describes each chain for the counterexample list.
pub fn check_containment<F, M>(
    c: &mut Ctx,
    name: &str,
    marker: &M,
    servers: &[&str],
    control: &[Elem],
    negative_control: Option<&[Elem]>,
    chains: impl IntoIterator<Item = Vec<Elem>>,
    label: F,
) -> Containment
where
    F: Fn(&mut Ctx, &[Elem]) -> String,
    M: Fn(&mut Ctx, &[Elem]) -> bool,
{
    // ⛔ KNOWN-POSITIVE FIRST. Nothing below runs if this fails.
    assert!(
        marker(c, control),
        "⛔ CONTAINMENT `{name}`: the marker does NOT fire on its own \
         known-positive control. Every count would be void; refusing to \
         produce one."
    );
    // ⛔ And the marker must be able to say NO, or "admitted" is just "all".
    if let Some(neg) = negative_control {
        assert!(
            !marker(c, neg),
            "⛔ CONTAINMENT `{name}`: the marker fires on its NEGATIVE control, \
             so it is degenerate and `admitted` means nothing."
        );
    }
    let mut out = Containment::default();
    for ch in chains {
        out.enumerated += 1;
        if !marker(c, &ch) {
            continue;
        }
        out.admitted += 1;
        let arm = match c.lean_arm(&ch) {
            Ok(a) => a,
            Err(_) => continue,
        };
        if servers.contains(&arm.as_str()) {
            out.served_by_servers += 1;
            continue;
        }
        if arm.starts_with("FALLBACK") || arm.starts_with("normaliseFullFlip") {
            out.unserved += 1;
        } else {
            *out.served_by_other.entry(arm.clone()).or_default() += 1;
        }
        if out.examples.len() < 20 {
            let l = label(c, &ch);
            out.examples.push(format!("{l}  -> {arm}"));
        }
    }
    // ⛔ Non-vacuity: a containment over an enumeration that admits nothing is
    // not a result.
    assert!(
        out.admitted > 0,
        "⛔ CONTAINMENT `{name}`: the marker admitted NOTHING out of {} \
         enumerated chains. That is a broken enumeration, not a true \
         containment.",
        out.enumerated
    );
    out
}
