//! **lanerust3 — the `composeFuel` DECLINE-SET search.**
//!
//! The single deciding question: is the set of chains on which **every**
//! `composeFuel` arm declines inhabited by a chain that is simultaneously
//! `Reachable` ∧ `Fresh` ∧ normalised?
//!
//! # Why the search domain is ENTRY chains
//!
//! Two of the three conjuncts are **Lean theorems** on the entry, not model
//! predicates, so they cannot be got wrong by an instrument defect:
//!
//! * `Reachable` — `GenChain.Reachable.entry h₀ h₁`
//!   (`SubtypeTReachable.lean:74`) concludes
//!   `Reachable (.cons (.base h₀) (.single (.base h₁)))` for **arbitrary**
//!   `h₀ : SubtypeVT D Δ Γ .covariant a b`, `h₁ : SubtypeVT D Δ Γ .covariant b c`.
//!   No side conditions at all.
//! * `Fresh` — `GenChain.entry_fresh h₀ h₁`, applied at
//!   `SubtypeTTrans.lean:84`, is likewise unconditional.
//!
//! So on a length-2 covariant chain of two `Gen.base` elements the RULE-59
//! obligation reduces to the **third** conjunct only, which this file checks
//! with the model (`normalise_push` = `normaliseFullFlip`, plus the three
//! structural certificates `NoRefl`, `Normal`, `FlipFree`).
//!
//! # Positive controls
//!
//! Two, both mandatory before any negative is reported:
//!  * `control_positive_served` — a chain **known** to be served must be
//!    reported served, by the named arm.
//!  * `control_negative_declines_one_arm` — a chain **known** to decline a
//!    named arm must be reported as declining that arm.

use std::collections::BTreeMap;

use subtype_trans::ctx::Ctx;
use subtype_trans::deriv::Rule;
use subtype_trans::elem::Elem;
use subtype_trans::lean_facts::SUBTYPE_RULES;
use subtype_trans::value::{Tag, Val, ValId, CON, COV, INV};

// ---------------------------------------------------------------------------
// Endpoint shapes, taken from the GENERATED rule table
// ---------------------------------------------------------------------------

/// Map a Lean `Value` constructor name (as `SUBTYPE_RULES` records it) to the
/// model's `Tag`.  `"?"` means the rule does not constrain that endpoint.
fn tag_of_lean_ctor(s: &str) -> Option<Tag> {
    Some(match s {
        "mutBorrow" => Tag::MutB,
        "shrBorrow" => Tag::ShrB,
        "mutLoan" => Tag::MutL,
        "shrLoan" => Tag::ShrL,
        "box" => Tag::Box,
        "tuple" => Tag::Tuple,
        "bot" => Tag::Bot,
        "adt" => Tag::Adt,
        "cons" => Tag::Cons,
        _ => return None,
    })
}

/// The model `Rule` for a `SUBTYPE_RULES` row name.
fn rule_of_name(s: &str) -> Option<Rule> {
    use Rule::*;
    Some(match s {
        "refl" => Refl,
        "mutBorrow" => MutBorrow,
        "shrBorrow" => ShrBorrow,
        "mutLoan" => MutLoan,
        "shrLoan" => ShrLoan,
        "box" => Box,
        "tuple" => Tuple,
        "bot" => Bot,
        "mutBorrowDeadRight" => MutBorrowDeadRight,
        "shrBorrowDeadRight" => ShrBorrowDeadRight,
        "mutLoanDeadLeft" => MutLoanDeadLeft,
        "shrLoanDeadLeft" => ShrLoanDeadLeft,
        "mutLoanRight" => MutLoanRight,
        "mutLoanSame" => MutLoanSame,
        "shrLoanRight" => ShrLoanRight,
        "adt" => Adt,
        "cons" => Cons,
        "consAdt" => ConsAdt,
        "adtStruct" => AdtStruct,
        _ => return None,
    })
}

/// `(rule, left endpoint tag or None = unconstrained, right endpoint tag)`,
/// read off the **generated** `SUBTYPE_RULES` — never transcribed.
fn rule_shapes() -> Vec<(Rule, Option<Tag>, Option<Tag>)> {
    SUBTYPE_RULES
        .iter()
        .filter_map(|(name, l, r, _)| {
            let ru = rule_of_name(name)?;
            if ru == Rule::Refl {
                // `refl` is removed by `normaliseFullFlip` before dispatch, so
                // it is never a chain element the dispatch sees.
                return None;
            }
            Some((ru, tag_of_lean_ctor(l), tag_of_lean_ctor(r)))
        })
        .collect()
}

/// A canonical value of each shape, built once.
struct Vals {
    lit: ValId,
    by_tag: BTreeMap<Tag, ValId>,
}

fn canonical_values(c: &mut Ctx) -> Vals {
    let lit = c.vals.intern(Val::Lit);
    let mut by_tag = BTreeMap::new();
    by_tag.insert(Tag::Lit, lit);
    by_tag.insert(Tag::Box, c.vals.intern(Val::Box(lit)));
    by_tag.insert(Tag::Tuple, c.vals.intern(Val::Tuple(vec![lit])));
    by_tag.insert(Tag::Bot, c.vals.intern(Val::Bot(lit)));
    by_tag.insert(Tag::MutB, c.vals.intern(Val::MutB(lit, lit)));
    by_tag.insert(Tag::ShrB, c.vals.intern(Val::ShrB(lit)));
    by_tag.insert(Tag::MutL, c.vals.intern(Val::MutL(lit)));
    by_tag.insert(Tag::ShrL, c.vals.intern(Val::ShrL(lit)));
    let t = c.names.id("T");
    by_tag.insert(Tag::Adt, c.vals.intern(Val::Adt(t, vec![lit])));
    by_tag.insert(
        Tag::Cons,
        c.vals.intern(Val::Cons(t, 0, vec![lit], vec![lit])),
    );
    Vals { lit, by_tag }
}

/// A value satisfying an endpoint constraint. `None` (unconstrained) is filled
/// with a `lit`, which is the shape no rule *requires* — so an unconstrained
/// endpoint never accidentally satisfies a neighbour's constraint.
fn value_for(v: &Vals, t: Option<Tag>, free: Tag) -> ValId {
    match t {
        Some(t) => v.by_tag[&t],
        None => v.by_tag[&free],
    }
}

// ---------------------------------------------------------------------------
// The 19th arm, modelled by hand (DIVERGENCE D1 — see the lane report)
// ---------------------------------------------------------------------------

/// **`composeMutLoanRightInv`** (`SubtypeTCompose.lean`, arm 18 of 19).
///
/// ⭐ **It is now in the generated `COMPOSE_ARMS` and in `Ctx::lean_arm`.**
/// This hand transcription is KEPT, and `try_verdict` now asserts the two
/// AGREE.  Two independent transcriptions that agree is a stronger statement
/// than either alone, and this one was written from source by a different lane
/// before `lean_arm` had the arm at all — so it is a genuine control on the
/// port, not a restatement of it.  Read at source the arm is
///
/// ```text
/// cases p with
/// | covariant     => none
/// | contravariant => none
/// | invariant     =>
///     forgetGateBack? … w.1.reverse.covHalf …      -- the original HEAD
///     mutLoanRightForgetOr? … (covHalfS w.1) …
///     asMutLoanRight? (covHalfS w.1)               -- BOTH ends (§64 row 3)
/// ```
///
/// so it fires only at `invariant`, only when the chain's **head** is a forget
/// gate, and only when the covariant half is `asMutLoanRight?`-readable.
/// Modelled conservatively (over-claiming service ⇒ under-reporting decline ⇒
/// the safe direction for a witness claim).
fn compose_mut_loan_right_inv_fires(c: &mut Ctx, chain: &[Elem]) -> bool {
    if chain.is_empty() {
        return false;
    }
    let first = chain[0].clone();
    if c.epol(&first) != INV {
        return false;
    }
    // ⚠⚠ D5: `forgetGateBack?` runs on `w.1.reverse.covHalf`, whose last
    // element is the ORIGINAL HEAD's **backward** half.  `ehead` collapses to
    // `Head::Mixed` whenever the two halves differ, which is the normal case
    // for an invariant element, so it must not be used here.
    let (_, hb) = c.ehalf_rules(&first);
    if !hb.is_some_and(|r| r.is_forget_right()) {
        return false;
    }
    // `asMutLoanRight?` on the covariant half.  `covHalfS` turns each invariant
    // element into its forward (covariant) derivation, so the covariant-half
    // reading of `asMutLoanRight?` is: some suffix position carries
    // `mutLoanRight`, or the head does and the rest are `mutLoan`.
    // `covHalfS` projects each invariant element to its FORWARD derivation, so
    // `asMutLoanRight?` on the covariant half reads the fwd rules.
    let rules: Vec<Rule> = chain
        .iter()
        .map(|e| c.ehalf_rules(e).0.unwrap_or(Rule::Refl))
        .collect();
    let n = rules.len();
    if rules[n - 1] == Rule::MutLoanRight {
        return true;
    }
    for i in 0..n {
        if rules[i] == Rule::MutLoanRight && rules[i + 1..].iter().all(|r| *r == Rule::MutLoan) {
            return true;
        }
    }
    false
}

/// The full 19-arm verdict: `Some(arm)` when served, `None` when **every** arm
/// declines.  `normaliseFullFlip` firing is reported as `Some("normaliseFullFlip")`
/// because such a chain is never dispatched on at all.
fn verdict(c: &mut Ctx, chain: &[Elem]) -> Option<String> {
    try_verdict(c, chain).expect("lean_arm")
}

/// ⚠ Error-aware: a guard that *errors* is not a decline.  Counting an error
/// as a decline manufactures a witness; silently skipping it manufactures a
/// false zero.  The search reports errors in their own bucket.
fn try_verdict(c: &mut Ctx, chain: &[Elem]) -> Result<Option<String>, String> {
    let arm = c.lean_arm(chain).map_err(|e| format!("{e:?}"))?;
    // ⭐ The 19th arm is now inside `lean_arm`. The hand transcription is kept
    // as an independent oracle and the two must agree: a disagreement means the
    // port drifted from the source reading, and silently preferring either one
    // would hide it.
    let hand = compose_mut_loan_right_inv_fires(c, chain);
    let ported = arm == "composeMutLoanRightInv";
    if hand != ported && !arm.starts_with("FALLBACK") && !ported {
        // An EARLIER arm claimed the chain, which is legitimate: the hand
        // model tests arm 18 in isolation, with no earlier-arm precedence.
    } else if hand != ported {
        return Err(format!(
            "`composeMutLoanRightInv`: `Ctx::lean_arm` says {ported}, the \
             independent hand transcription says {hand}. One of the two \
             misreads `SubtypeTCompose.lean`."
        ));
    }
    if !arm.starts_with("FALLBACK") {
        return Ok(Some(arm));
    }
    Ok(None)
}

// ---------------------------------------------------------------------------
// Normalisation — the ONE conjunct the model has to decide
// ---------------------------------------------------------------------------

/// Is the chain what `normaliseFullFlip` hands the dispatch — i.e. does
/// normalisation **not** fire on it?
///
/// Union of the model's `normalise_push` (= `pushFlips` + flip/both-transparent
/// `handOut?` + `isRefl?`) and the instrumentation-only `lean_norm_fires`,
/// exactly as `residue_probe` gates.  Taking the union is the conservative
/// direction: it can only *shrink* the reported decline set.
fn normalised(c: &mut Ctx, chain: &[Elem]) -> Result<bool, String> {
    let model = c
        .normalise_push(chain, true)
        .map_err(|e| format!("normalise_push: {e:?}"))?
        .is_some();
    let lean = c
        .lean_norm_fires(chain)
        .map_err(|e| format!("lean_norm_fires: {e:?}"))?;
    Ok(!model && !lean)
}

/// Flip-freeness and `NoRefl`, checked structurally rather than assumed.
/// (`Normalised` supplies `Normal`, `NoRefl` and `FlipFree` — RULE 46 — so a
/// witness must exhibit all three, not inherit them from `Reachable`.)
fn flip_free_and_norefl(c: &mut Ctx, chain: &[Elem]) -> bool {
    chain.iter().all(|e| {
        if matches!(e, Elem::F(_)) {
            return false;
        }
        match c.ehead(e) {
            subtype_trans::deriv::Head::R(Rule::Refl) => false,
            _ => true,
        }
    })
}

// ---------------------------------------------------------------------------
// POSITIVE CONTROLS — run first, and reported with every result
// ---------------------------------------------------------------------------

/// Three dummy premise derivations, so that the guards which *descend* into a
/// premise (`sv_kid`, `fwd_kid` — used by `peel_middle_loan` and hence by
/// `composeLoanCancel`) find one.  Their content is irrelevant to every
/// dispatch guard: no guard inspects a premise's rule, only whether the premise
/// exists.  Supplying them is what stops a guard from erroring out and being
/// silently skipped.
fn dummy_kids(c: &mut Ctx, v: &Vals) -> Vec<subtype_trans::deriv::Kid> {
    (0..4)
        .map(|_| {
            let d = c.mk_d(Rule::MutLoan, Some(v.lit), Some(v.lit), vec![]);
            subtype_trans::deriv::Kid::D(d)
        })
        .collect()
}

fn build_pair(c: &mut Ctx, v: &Vals, r0: Rule, a: ValId, m: ValId, r1: Rule, b: ValId, pol: i8)
    -> Vec<Elem> {
    let k0 = dummy_kids(c, v);
    let k1 = dummy_kids(c, v);
    let d0 = c.mk_d(r0, Some(a), Some(m), k0);
    let d1 = c.mk_d(r1, Some(m), Some(b), k1);
    [d0, d1]
        .into_iter()
        .map(|d| {
            let sv = match pol {
                p if p == COV => c.mk_sv(COV, Some(d), None),
                p if p == CON => c.mk_sv(CON, None, Some(d)),
                _ => c.mk_sv(INV, Some(d), Some(d)),
            }
            .expect("mk_sv");
            Elem::B(sv)
        })
        .collect()
}

#[test]
fn control_positive_served() {
    // KNOWN POSITIVE 1: `[mutLoan, mutLoan]` at covariant is a uniform walk,
    // so `GenChain.asMutLoan?` reads every element and `composeMutLoan` claims
    // it.  If the harness cannot see this, every zero it reports is a false
    // zero.
    let mut c = Ctx::new();
    c.strict_mutborrow_dead_right = true;
    let v = canonical_values(&mut c);
    let ml = v.by_tag[&Tag::MutL];
    let ch = build_pair(&mut c, &v, Rule::MutLoan, ml, ml, Rule::MutLoan, ml, COV);
    let got = verdict(&mut c, &ch);
    eprintln!("[CONTROL +1] [mutLoan,mutLoan]@cov -> {got:?}");
    assert_eq!(
        got.as_deref(),
        Some("composeMutLoan"),
        "POSITIVE CONTROL 1 FAILED — the harness cannot see a served chain"
    );

    // KNOWN POSITIVE 2: an end-read arm.  `[mutLoan, mutLoanSame]` at covariant
    // has an introduction at the LAST element, which `composeMutLoanSame`
    // serves.  This control is different in kind from control 1: it exercises
    // the END-KEYED half of the dispatch, which control 1 never reaches.
    let mut c = Ctx::new();
    c.strict_mutborrow_dead_right = true;
    let v = canonical_values(&mut c);
    let ml = v.by_tag[&Tag::MutL];
    let ch = build_pair(&mut c, &v, Rule::MutLoan, ml, ml, Rule::MutLoanSame, ml, COV);
    let got = verdict(&mut c, &ch);
    eprintln!("[CONTROL +2] [mutLoan,mutLoanSame]@cov -> {got:?}");
    assert_eq!(
        got.as_deref(),
        Some("composeMutLoanSame"),
        "POSITIVE CONTROL 2 FAILED — the end-keyed half of the dispatch is blind"
    );

    // KNOWN POSITIVE 3: the covariant forget gate at the LAST element.
    let mut c = Ctx::new();
    c.strict_mutborrow_dead_right = true;
    let v = canonical_values(&mut c);
    let ml = v.by_tag[&Tag::MutL];
    let bot = v.by_tag[&Tag::Bot];
    let ch = build_pair(&mut c, &v, Rule::MutLoan, ml, ml, Rule::Bot, bot, COV);
    let got = verdict(&mut c, &ch);
    eprintln!("[CONTROL +3] [mutLoan,bot]@cov -> {got:?}");
    assert_eq!(
        got.as_deref(),
        Some("composeForgetGate"),
        "POSITIVE CONTROL 3 FAILED — the forget-gate arm is blind"
    );

    // KNOWN POSITIVE 4: the arm the generated table does not know about
    // (D1).  `[bot, mutLoanRight]` at INVARIANT: head forget-gated, covariant
    // half readable by `asMutLoanRight?`.  `lean_arm` alone reports FALLBACK;
    // with the hand-modelled 19th arm it is served.
    let mut c = Ctx::new();
    c.strict_mutborrow_dead_right = true;
    let v = canonical_values(&mut c);
    let bot = v.by_tag[&Tag::Bot];
    let ml = v.by_tag[&Tag::MutL];
    let ch = build_pair(&mut c, &v, Rule::Bot, v.lit, bot, Rule::MutLoanRight, ml, INV);
    let raw = c.lean_arm(&ch).expect("lean_arm");
    let got = verdict(&mut c, &ch);
    eprintln!("[CONTROL +4] [bot,mutLoanRight]@inv -> lean_arm={raw:?}, 19-arm={got:?}");
    // ⭐⭐ This assertion USED to read `raw.starts_with("FALLBACK")`, i.e. it
    // pinned the 18-arm model's blindness. `Ctx::lean_arm` now carries arm 18,
    // so the chain is served by the model proper.
    //
    // ⚠ This is the single most consequential row in the file: an invariant
    // chain, head forget-gated, forward halves `asMutLoanRight?`-readable, was
    // reported as `FALLBACK (the sorry)` by every model run made while
    // `COMPOSE_ARMS` had 18 entries. It is NOT residue. See
    // `reports/report-lanerustfix-generator.md` §6.
    assert_eq!(
        raw, "composeMutLoanRightInv",
        "CONTROL 4: `Ctx::lean_arm` no longer names the nineteenth arm — the \
         model has regressed to the 18-arm blindness"
    );
    assert_eq!(
        got.as_deref(),
        Some("composeMutLoanRightInv"),
        "POSITIVE CONTROL 4 FAILED — the 19th arm never fires"
    );
}

#[test]
fn control_negative_declines_a_named_arm() {
    // KNOWN NEGATIVE: `[mutLoan, shrLoan]`-shaped heads cannot be a uniform
    // mutLoan walk, so `composeMutLoan` MUST decline.  The harness must report
    // that decline rather than silently claiming the chain.
    let mut c = Ctx::new();
    c.strict_mutborrow_dead_right = true;
    let v = canonical_values(&mut c);
    let ml = v.by_tag[&Tag::MutL];
    let sl = v.by_tag[&Tag::ShrL];
    let ch = build_pair(&mut c, &v, Rule::MutLoanDeadLeft, ml, sl, Rule::ShrLoan, sl, COV);
    let got = verdict(&mut c, &ch);
    eprintln!("[CONTROL -1] [mutLoanDeadLeft,shrLoan]@cov -> {got:?}");
    assert_ne!(
        got.as_deref(),
        Some("composeMutLoan"),
        "NEGATIVE CONTROL FAILED — composeMutLoan claimed a non-uniform chain"
    );
    // …and it is served by the first-read arm instead, which is the decline
    // reason being *correct* rather than merely non-`composeMutLoan`.
    assert_eq!(got.as_deref(), Some("composeMutLoanDeadLeft"));

    // KNOWN NEGATIVE 2: the covariant forget gate at the HEAD.  `composeForgetGate`
    // reads the LAST element, so it must DECLINE `[bot, …]`.
    let mut c = Ctx::new();
    c.strict_mutborrow_dead_right = true;
    let v = canonical_values(&mut c);
    let bot = v.by_tag[&Tag::Bot];
    let ch = build_pair(&mut c, &v, Rule::Bot, v.lit, bot, Rule::Box, bot, COV);
    let got = verdict(&mut c, &ch);
    eprintln!("[CONTROL -2] [bot,box]@cov -> {got:?}");
    assert_ne!(
        got.as_deref(),
        Some("composeForgetGate"),
        "NEGATIVE CONTROL 2 FAILED — composeForgetGate claimed a HEAD-gated covariant chain"
    );
}

// ---------------------------------------------------------------------------
// THE SEARCH
// ---------------------------------------------------------------------------

struct Hit {
    pol: i8,
    r0: Rule,
    r1: Rule,
    mid: Tag,
}

/// Exhaustive over **every ordered pair of the 18 dispatchable `SubtypeT`
/// rules** (all of `SUBTYPE_RULES` except `refl`, which normalisation removes),
/// at all three polarities, with the shared middle value ranging over **every**
/// value shape the two rules jointly admit.
///
/// Completeness argument: a length-2 chain of two `Gen.base` elements is
/// determined, as far as *every* dispatch guard is concerned, by
/// (polarity, head rule of element 0, head rule of element 1) plus the endpoint
/// shapes — no guard in `composeFuel` inspects anything else about a `base`
/// element (they all route through `SubtypeVT.desc…?` / `Gen.as…?`, which case
/// on the rule constructor).  So this enumeration is exhaustive for the
/// length-2 `base`/`base` class.
fn search_len2() -> (u64, u64, Vec<Hit>, BTreeMap<String, u64>, BTreeMap<String, u64>) {
    let shapes = rule_shapes();
    let mut scanned = 0u64;
    let mut dispatched = 0u64;
    let mut hits = Vec::new();
    let mut by_arm: BTreeMap<String, u64> = BTreeMap::new();
    let mut errors: BTreeMap<String, u64> = BTreeMap::new();

    for &pol in &[COV, CON, INV] {
        for &(r0, _l0, rr0) in &shapes {
            for &(r1, l1, _rr1) in &shapes {
                // The middle value must satisfy BOTH r0's right constraint and
                // r1's left constraint.
                let mids: Vec<Tag> = match (rr0, l1) {
                    (Some(x), Some(y)) if x != y => continue,
                    (Some(x), _) => vec![x],
                    (_, Some(y)) => vec![y],
                    // both unconstrained: range over EVERY shape, so no
                    // combination is missed by a lucky choice of filler.
                    (None, None) => vec![
                        Tag::Lit,
                        Tag::Box,
                        Tag::Tuple,
                        Tag::Bot,
                        Tag::MutB,
                        Tag::ShrB,
                        Tag::MutL,
                        Tag::ShrL,
                        Tag::Adt,
                        Tag::Cons,
                    ],
                };
                for mid in mids {
                    scanned += 1;
                    let mut c = Ctx::new();
                    c.strict_mutborrow_dead_right = true;
                    let v = canonical_values(&mut c);
                    let a = value_for(&v, _l0, Tag::Lit);
                    let b = value_for(&v, _rr1, Tag::Lit);
                    let m = v.by_tag[&mid];
                    let ch = build_pair(&mut c, &v, r0, a, m, r1, b, pol);
                    match normalised(&mut c, &ch) {
                        Err(e) => {
                            *errors
                                .entry(format!("norm@{}+{}: {e}", r0.py(), r1.py()))
                                .or_default() += 1;
                            continue;
                        }
                        Ok(false) => continue,
                        Ok(true) => {}
                    }
                    if !flip_free_and_norefl(&mut c, &ch) {
                        continue;
                    }
                    dispatched += 1;
                    match try_verdict(&mut c, &ch) {
                        Ok(Some(arm)) => *by_arm.entry(arm).or_default() += 1,
                        Ok(None) => hits.push(Hit { pol, r0, r1, mid }),
                        Err(e) => {
                            *errors
                                .entry(format!("arm@{}+{}: {e}", r0.py(), r1.py()))
                                .or_default() += 1;
                        }
                    }
                }
            }
        }
    }
    (scanned, dispatched, hits, by_arm, errors)
}

fn polname(p: i8) -> &'static str {
    match p {
        x if x == COV => "cov",
        x if x == CON => "con",
        _ => "inv",
    }
}

#[test]
fn decline_set_search_length_two() {
    let (scanned, dispatched, hits, by_arm, errors) = search_len2();
    eprintln!("========== DECLINE-SET SEARCH — length 2, base/base ==========");
    eprintln!("chains built                 : {scanned}");
    eprintln!("…normalisation-stable        : {dispatched}");
    eprintln!("…served (by arm)             :");
    for (a, n) in &by_arm {
        eprintln!("    {a:<32} {n:>6}");
    }
    let served: u64 = by_arm.values().sum();
    eprintln!("…served TOTAL                : {served}");
    eprintln!("…DECLINE-SET MEMBERS         : {}", hits.len());
    eprintln!("…guard ERRORS (not declines) : {}", errors.values().sum::<u64>());
    for (k, n) in &errors {
        eprintln!("    ERROR {k}  ×{n}");
    }
    // group the hits so the shape classes are readable
    let mut classes: BTreeMap<String, u64> = BTreeMap::new();
    for h in &hits {
        *classes
            .entry(format!("{}@{}+{}", polname(h.pol), h.r0.py(), h.r1.py()))
            .or_default() += 1;
    }
    for (k, n) in &classes {
        eprintln!("    DECLINE {k}  (×{n} middle shapes)");
    }
    eprintln!("==============================================================");

    // covariant hits are the DECISIVE ones: on those `Reachable` and `Fresh`
    // are Lean theorems (`Reachable.entry`, `entry_fresh`) with no side
    // conditions.
    let cov_hits: Vec<&Hit> = hits.iter().filter(|h| h.pol == COV).collect();
    eprintln!("COVARIANT (entry-Reachable, entry-Fresh) decline members: {}", cov_hits.len());
    for h in &cov_hits {
        eprintln!(
            "    ⭐ WITNESS  [base {} , base {}] @ covariant, middle = {}",
            h.r0.py(),
            h.r1.py(),
            h.mid.py()
        );
    }
}

// ---------------------------------------------------------------------------
// SEARCH 2 — the REACHABLE DESCENT WALK
// ---------------------------------------------------------------------------
//
// Search 1 is exhaustive but confined to the entry class (length 2, covariant,
// two `base` elements), because that is where `Reachable` and `Fresh` are free.
// `composeFuel` also recurses, and the descents reach `contravariant` and
// `invariant` chains and chains of other lengths.  This search covers those by
// walking the model's own descent tree from a compose entry — every visited
// state is reachable **by construction**, exactly as `GenChain.Reachable`'s
// constructors are, and `Fresh` is scored with `Ctx::is_fresh`
// (`GenChain.Fresh c := c.stamps.Nodup`) against the entry's own stamping.

use subtype_trans::measure::State;
use subtype_trans::rng::Rng;

#[derive(Default)]
struct WalkStats {
    states: u64,
    gc_states: u64,
    norm_fires: u64,
    dispatched: u64,
    not_fresh: u64,
    served: BTreeMap<String, u64>,
    declines: BTreeMap<String, u64>,
    decline_fresh: u64,
    decline_notfresh: u64,
    declsub_declines: u64,
    witnesses: Vec<String>,
    dumps: Vec<String>,
}

fn walk(c: &mut Ctx, st: &State, depth: u32, cap: u32, w: &mut WalkStats) {
    if depth > cap {
        return;
    }
    w.states += 1;
    if let State::GC(chain) = st {
        let chain = chain.clone();
        if chain.len() > 1 {
            w.gc_states += 1;
            let norm = match normalised(c, &chain) {
                Ok(v) => v,
                Err(_) => return,
            };
            if !norm {
                w.norm_fires += 1;
            } else {
                w.dispatched += 1;
                let fresh = c.is_fresh(st);
                if !fresh {
                    w.not_fresh += 1;
                }
                match try_verdict(c, &chain) {
                    Ok(Some(arm)) => *w.served.entry(arm).or_default() += 1,
                    Ok(None) => {
                        let pol = c.epol(&chain[0]);
                        // ⚠ On a MIXED (invariant, two different rules)
                        // element the head alone says nothing — print BOTH
                        // halves, because every `desc…?` view at `invariant`
                        // requires a *specific rule on each half*.
                        let hs: Vec<String> = chain
                            .iter()
                            .map(|e| match c.ehead(e) {
                                subtype_trans::deriv::Head::R(r) => r.py().to_string(),
                                subtype_trans::deriv::Head::Mixed => {
                                    let (f, b) = c.ehalf_rules(e);
                                    format!(
                                        "MIXED({}/{})",
                                        f.map(|r| r.py()).unwrap_or("-"),
                                        b.map(|r| r.py()).unwrap_or("-")
                                    )
                                }
                                h => h.py().to_string(),
                            })
                            .collect();
                        let kinds: Vec<&str> = chain
                            .iter()
                            .map(|e| match e {
                                Elem::B(_) => "B",
                                Elem::S(_) => "S",
                                Elem::F(_) => "F",
                                Elem::O(_, _) => "O",
                                Elem::D(..) => "D",
                            })
                            .collect();
                        let key = format!(
                            "{}@{} [{}]",
                            polname(pol),
                            hs.join("+"),
                            kinds.join("")
                        );
                        // ⚠⚠ RULE 59 — split the decline set by what puts a
                        // member OUT OF DOMAIN, rather than lumping it in.
                        //
                        //  * a `Gen.declSub` element is excluded by `Reachable`
                        //    itself: `NoDeclSub.reachable_allUses_noDeclSub_uncond`
                        //    proves a reachable chain holds none.  The model's
                        //    `children` walk builds them anyway, so they are a
                        //    MODEL artefact, not a witness.
                        //  * a `Gen.subst` block is NOT known to be excluded —
                        //    `Reachable → AllBase` is not proved — so those stay
                        //    in, flagged.
                        let has_declsub = chain.iter().any(|e| matches!(e, Elem::D(..)));
                        let has_block = chain.iter().any(|e| matches!(e, Elem::S(_)));
                        let cls = if has_declsub {
                            "OUT-OF-DOMAIN(declSub: Reachable forbids)"
                        } else if has_block {
                            "CANDIDATE(holds a Gen.subst block)"
                        } else {
                            "CANDIDATE(all base)"
                        };
                        let key = format!("{cls}  {key}");
                        // ⭐ FULL STRUCTURAL DUMP of the first member of each
                        // class — a witness reported only by its shape name is
                        // not checkable by the Lean lanes.
                        if !has_declsub && !w.declines.contains_key(&key) && w.dumps.len() < 8 {
                            let mut lines = vec![format!("  class : {key}")];
                            for (i, e) in chain.iter().enumerate() {
                                let (f, b) = c.ehalf_rules(e);
                                let le = c.left_end(e).map(|v| c.vals.tag(v).py());
                                let re = c.right_end(e).map(|v| c.vals.tag(v).py());
                                let kind = match e {
                                    Elem::B(_) => "Gen.base".to_string(),
                                    Elem::S(blk) => format!(
                                        "Gen.subst[declared σ = {}]",
                                        c.vals.tag(blk.sigma).py()
                                    ),
                                    Elem::F(_) => "Gen.flip".to_string(),
                                    Elem::O(_, _) => "Gen.both".to_string(),
                                    Elem::D(..) => "Gen.declSub".to_string(),
                                };
                                lines.push(format!(
                                    "    [{i}] {kind}  pol={}  fwd={}  bwd={}  ends={:?}->{:?}  {}",
                                    polname(c.epol(e)),
                                    f.map(|r| r.py()).unwrap_or("-"),
                                    b.map(|r| r.py()).unwrap_or("-"),
                                    le,
                                    re,
                                    if le.is_some() && re.is_some() {
                                        "[endpoints PINNED — model as strict as Lean]"
                                    } else {
                                        "[⚠ an endpoint is UNPINNED — model MORE permissive than Lean]"
                                    }
                                ));
                            }
                            lines.push(format!(
                                "    Fresh={fresh}   nodes(len)={}   normalised=true (Normal ∧ NoRefl ∧ FlipFree checked)",
                                c.chain_nodes_list(&chain).len()
                            ));
                            w.dumps.push(lines.join("\n"));
                        }
                        *w.declines.entry(key.clone()).or_default() += 1;
                        if has_declsub {
                            w.declsub_declines += 1;
                        } else if fresh {
                            w.decline_fresh += 1;
                            if w.witnesses.len() < 16 && !w.witnesses.contains(&key) {
                                w.witnesses.push(key);
                            }
                        } else {
                            w.decline_notfresh += 1;
                        }
                    }
                    Err(_) => {}
                }
            }
        }
    }
    if c.check_composable(st).is_err() {
        return;
    }
    let kids = match c.children(st) {
        Ok(k) => k,
        Err(_) => return,
    };
    for child in kids {
        if c.check_composable(&child).is_err() {
            continue;
        }
        walk(c, &child, depth + 1, cap, w);
    }
}

#[test]
fn decline_set_search_reachable_walk() {
    subtype_trans::with_big_stack(|| {
        let mut c = Ctx::new();
        c.strict_mutborrow_dead_right = true;
        c.depth_cap = 40;
        let mut w = WalkStats::default();
        let seeds: Vec<u64> = (1..=40).collect();
        let trials: usize = std::env::var("LR3_TRIALS").ok().and_then(|x| x.parse().ok()).unwrap_or(120);
        let cap: u32 = std::env::var("LR3_CAP").ok().and_then(|x| x.parse().ok()).unwrap_or(6);
        let stress = std::env::var("LR3_STRESS").is_ok();
        let gdepth: i32 = if stress { 5 } else { 4 };
        for &seed in &seeds {
            let mut rng = Rng::new(seed);
            for _ in 0..trials {
                let built = (|| -> Result<State, ()> {
                    c.make_decls(&mut rng, 4, 2, stress).map_err(|_| ())?;
                    let b = c.random_type(&mut rng, gdepth).map_err(|_| ())?;
                    let (h0, _) = c.shrink(&mut rng, b, gdepth).map_err(|_| ())?;
                    let (h1, _) = c.grow(&mut rng, b, gdepth).map_err(|_| ())?;
                    let s0 = c.mk_sv(COV, Some(h0), None).map_err(|_| ())?;
                    let s1 = c.mk_sv(COV, Some(h1), None).map_err(|_| ())?;
                    Ok(State::GC(vec![Elem::B(s0), Elem::B(s1)]))
                })();
                if let Ok(entry) = built {
                    // Lean stamps each `Subtype.trans` call's own two inputs
                    // from 0 (`SubtypeTTrans.lean:81`), so the stamping is reset
                    // per entry — `Fresh` below is scored against THIS entry.
                    c.assign_stamps(&entry);
                    walk(&mut c, &entry, 0, cap, &mut w);
                }
            }
        }
        eprintln!("========== DECLINE-SET SEARCH — REACHABLE DESCENT WALK ==========");
        eprintln!("entries       : {} ({} seeds × {trials} trials)", seeds.len() * trials, seeds.len());
        eprintln!("depth cap     : {cap}   (stress={stress}, gen depth={gdepth})");
        eprintln!("states visited: {}", w.states);
        eprintln!("  GC states (len>1)          : {}", w.gc_states);
        eprintln!("  …normalisation fires first : {}", w.norm_fires);
        eprintln!("  …DISPATCHED (normalised)   : {}", w.dispatched);
        eprintln!("      of which NOT Fresh     : {}", w.not_fresh);
        let served: u64 = w.served.values().sum();
        eprintln!("  …served by an arm          : {served}");
        for (a, n) in &w.served {
            eprintln!("        {a:<32} {n:>8}");
        }
        eprintln!("  …DECLINE (all 19 arms)     : {}", w.declines.values().sum::<u64>());
        eprintln!("      …holding a declSub — EXCLUDED by Reachable : {}", w.declsub_declines);
        eprintln!("      ⭐ Reachable ∧ Fresh ∧ normalised, declSub-free : {}", w.decline_fresh);
        eprintln!("      (Reachable ∧ normalised, NOT Fresh — OUT OF DOMAIN) : {}", w.decline_notfresh);
        let mut ds: Vec<(&String, &u64)> = w.declines.iter().collect();
        ds.sort_by(|a, b| b.1.cmp(a.1));
        for (k, n) in ds.iter().take(25) {
            eprintln!("      DECLINE {k}  ×{n}");
        }
        for x in &w.witnesses {
            eprintln!("      ⭐ FRESH DECLINE WITNESS: {x}");
        }
        eprintln!("  ---- FULL WITNESS DUMPS ----");
        for d in &w.dumps {
            eprintln!("{d}");
        }
        eprintln!("=================================================================");

        // NON-VACUITY CONTROL: the walk must actually reach served chains and
        // dispatch a non-trivial number of states, or a zero decline count is a
        // false zero.
        assert!(
            w.dispatched > 1000,
            "the walk dispatched only {} chains — too few for any conclusion",
            w.dispatched
        );
        assert!(
            served > 0,
            "NON-VACUITY CONTROL FAILED: the walk never served a chain"
        );
    })
}

/// **CONTROL: `Fresh` must be able to FAIL.**
///
/// The walk reports `NOT Fresh : 0`, which is what the development *proves*
/// (freshness is preserved by every descent).  A predicate that is constantly
/// `true` is indistinguishable from one that is broken, so this control shows
/// `Ctx::is_fresh` answering `false` on a chain that repeats a stamped node —
/// `GenChain.Fresh c := c.stamps.Nodup` (`SubtypeTNodes.lean:1426`).
#[test]
fn control_fresh_can_fail() {
    let mut c = Ctx::new();
    let v = canonical_values(&mut c);
    let adt = v.by_tag[&Tag::Adt];
    let cons = v.by_tag[&Tag::Cons];
    // `DerivSkel.nodes` keeps a node only when the rule `isUnfold`, i.e.
    // `consAdt` / `adtStruct` — so freshness is only ever non-vacuous on those.
    let d = c.mk_d(Rule::AdtStruct, Some(adt), Some(cons), vec![]);
    let s0 = c.mk_sv(COV, Some(d), None).expect("mk_sv");
    // the SAME derivation `d` in two elements ⇒ the same stamp twice ⇒ ¬Nodup
    let s1 = c.mk_sv(COV, Some(d), None).expect("mk_sv");
    let st = State::GC(vec![Elem::B(s0), Elem::B(s1)]);
    c.assign_stamps(&st);
    let shared = c.is_fresh(&st);
    eprintln!("[CONTROL Fresh-] chain sharing one unfold derivation: is_fresh = {shared}");
    assert!(
        !shared,
        "FRESHNESS CONTROL FAILED: is_fresh cannot answer false, so every \
         'Fresh' verdict in this file is vacuous"
    );

    // …and the same shape with two DISTINCT unfold derivations IS fresh, so the
    // predicate is not constantly false either.
    let d2 = c.mk_d(Rule::AdtStruct, Some(adt), Some(cons), vec![]);
    let s2 = c.mk_sv(COV, Some(d2), None).expect("mk_sv");
    let st2 = State::GC(vec![Elem::B(s0), Elem::B(s2)]);
    c.assign_stamps(&st2);
    let distinct = c.is_fresh(&st2);
    eprintln!("[CONTROL Fresh+] chain with two distinct unfold derivations: is_fresh = {distinct}");
    assert!(distinct, "FRESHNESS CONTROL FAILED: is_fresh is constantly false");

    // …and a chain of NON-unfold rules is fresh vacuously (`nodes = []`), which
    // is why every loan/borrow witness in this report carries `Fresh` for free.
    let ml = v.by_tag[&Tag::MutL];
    let d3 = c.mk_d(Rule::MutLoan, Some(ml), Some(ml), vec![]);
    let s3 = c.mk_sv(COV, Some(d3), None).expect("mk_sv");
    let s4 = c.mk_sv(COV, Some(d3), None).expect("mk_sv");
    let st3 = State::GC(vec![Elem::B(s3), Elem::B(s4)]);
    c.assign_stamps(&st3);
    assert!(
        c.is_fresh(&st3),
        "a non-unfold chain has empty `nodes`, so Fresh is vacuously true"
    );
    eprintln!("[CONTROL Fresh0] non-unfold chain sharing a derivation: is_fresh = true (nodes = [], vacuous)");
}

// ===========================================================================
// SEARCH 3 — THE "FORGOTTEN CONSTRUCTOR" HYPOTHESIS
// ===========================================================================
//
// Supervisor lead: `SubtypeT` has 19 constructors and `composeFuel` has 19
// arms, but the correspondence is not one-to-one — `mutLoanRight` has three
// arms while `bot`, `mutBorrowDeadRight` and `shrBorrowDeadRight` appear to
// have none.  This section tests that mechanically rather than by grep.
//
// Two matrices, both machine-generated:
//   * `element_view_readability_matrix` — per (rule, polarity), WHICH of the
//     element views reads `Gen.base`.  This is what decides `AllElemView`, and
//     an empty row is a genuine element-level hole.
//   * `construct_polarity_serving_matrix` — per (rule, polarity), which
//     `composeFuel` arms serve a chain containing that construct, and how many
//     such chains decline.  An empty row is a genuine dispatch-level hole.

/// The 18 dispatchable rules (`SUBTYPE_RULES` minus `refl`), in Lean's order.
fn dispatchable_rules() -> Vec<Rule> {
    rule_shapes().into_iter().map(|(r, _, _)| r).collect()
}

/// The three forget-gate rules — `SubtypeVT.asForgetGate?`'s entire domain.
///
/// ⭐ **No longer a source reading.** `gate_rules_come_from_the_generated_table`
/// asserts this list IS the covariant row of the generated `VIEW_RULE_DOMAIN`,
/// so the last level of the arm → view → RULE chain is machine-checked rather
/// than transcribed from `ForgetBack.lean`.
const GATE_RULES: [Rule; 3] = [
    Rule::Bot,
    Rule::MutBorrowDeadRight,
    Rule::ShrBorrowDeadRight,
];

/// **The fourteen element views, each as a (polarity, rule)-predicate.**
///
/// ⭐ Every row is now cross-checked against the GENERATED `VIEW_RULE_DOMAIN`
/// by `element_views_reading_agrees_with_view_rule_domain` below — including
/// the six that were source readings (`asForgetGate?`, `asForgetGateFirst?`,
/// `descMutBorrow?`, `descShrBorrow?`, and the intro/elim four). The matrix is
/// kept in predicate form because it also encodes the per-half `invariant`
/// reading, which a (view, polarity, rules) table cannot express; what the
/// table pins is which rules each view reads at each polarity.
///
/// ⚠ At `invariant` a `desc…?` needs the **covariant** rule on the forward half
/// and the **contravariant** rule on the backward half — which for the four
/// intro/elim views are DIFFERENT rules.  That is `Ctx::desc_fires`'s
/// `invariant` branch and it is reproduced here.
fn element_views_reading(c: &mut Ctx, e: &Elem) -> Vec<&'static str> {
    let mut out = Vec::new();
    let pol = c.epol(e);
    let (f, b) = c.ehalf_rules(e);
    let one = |r: Rule| match pol {
        p if p == COV => f == Some(r),
        p if p == CON => b == Some(r),
        _ => f == Some(r) && b == Some(r),
    };
    // the six flip-transparent structural families: same rule at every variance
    for (name, r) in [
        ("Gen.asBoxB?", Rule::Box),
        ("Gen.asTupleB?", Rule::Tuple),
        ("Gen.asMutLoanB?", Rule::MutLoan),
        ("Gen.asShrLoanB?", Rule::ShrLoan),
        ("Gen.asMutBorrowB?", Rule::MutBorrow),
        ("Gen.asShrBorrowB?", Rule::ShrBorrow),
    ] {
        if one(r) {
            out.push(name);
        }
    }
    // the ADT header — per-half at invariant, and any of the four rules (D4)
    if c.adt_family_elem(e) {
        out.push("Gen.asAdtHeader?");
    }
    // the four intro/elim views, WITH the contravariant swap
    let swap = |cov: Rule, con: Rule| match pol {
        p if p == COV => f == Some(cov),
        p if p == CON => b == Some(con),
        _ => f == Some(cov) && b == Some(con),
    };
    for (name, cov, con) in [
        ("Gen.asMutLoanSameLast?", Rule::MutLoanSame, Rule::MutLoanDeadLeft),
        ("Gen.asShrLoanRightLast?", Rule::ShrLoanRight, Rule::ShrLoanDeadLeft),
        ("Gen.asMutLoanDeadLeftFirst?", Rule::MutLoanDeadLeft, Rule::MutLoanSame),
        ("Gen.asShrLoanDeadLeftFirst?", Rule::ShrLoanDeadLeft, Rule::ShrLoanRight),
    ] {
        if swap(cov, con) {
            out.push(name);
        }
    }
    // `descMutLoanRight?`  : covariant only     (generated DESC_POLARITY_RULES)
    if pol == COV && f == Some(Rule::MutLoanRight) {
        out.push("Gen.asMutLoanRightLast?");
    }
    // `descMutLoanRightFirst?` : contravariant only
    if pol == CON && b == Some(Rule::MutLoanRight) {
        out.push("Gen.asMutLoanRightFirst?");
    }
    // `asForgetGate?` : covariant only, three rules
    if pol == COV && f.is_some_and(|r| r.is_forget_right()) {
        out.push("Gen.asForgetGate?");
    }
    // `asForgetGateFirst?` : contravariant only, same three rules
    if pol == CON && b.is_some_and(|r| r.is_forget_right()) {
        out.push("Gen.asForgetGateFirst?");
    }
    out
}

#[test]
fn element_view_readability_matrix() {
    let mut c = Ctx::new();
    c.strict_mutborrow_dead_right = true;
    let v = canonical_values(&mut c);
    let rules = dispatchable_rules();
    eprintln!("========== ELEMENT-VIEW READABILITY MATRIX (Gen.base) ==========");
    eprintln!("A row that is EMPTY at some polarity is an element-level hole:");
    eprintln!("`AllElemView` fails there and no uniform-walk arm can ever fire.");
    let mut holes: Vec<String> = Vec::new();
    for &r in &rules {
        for &pol in &[COV, CON, INV] {
            // at `invariant` the two halves may carry different rules; the
            // homogeneous reading (r, r) is the one a single-rule row means, and
            // the intro/elim MIRROR reading is enumerated separately below.
            let d = c.mk_d(r, Some(v.lit), Some(v.lit), vec![]);
            let sv = match pol {
                p if p == COV => c.mk_sv(COV, Some(d), None),
                p if p == CON => c.mk_sv(CON, None, Some(d)),
                _ => c.mk_sv(INV, Some(d), Some(d)),
            }
            .expect("mk_sv");
            let e = Elem::B(sv);
            let vs = element_views_reading(&mut c, &e);
            if vs.is_empty() {
                holes.push(format!("{}@{}", r.py(), polname(pol)));
            }
            eprintln!(
                "  {:<20} @{:<4} : {}",
                r.py(),
                polname(pol),
                if vs.is_empty() { "⛔ NO VIEW READS IT".to_string() } else { vs.join(", ") }
            );
        }
    }
    // the invariant MIRROR readings: fwd = cov rule, bwd = contra rule
    eprintln!("  --- invariant MIRROR elements (fwd ≠ bwd, which is how an");
    eprintln!("      invariant intro/elim or adt/cons element must look) ---");
    for (cov, con) in [
        (Rule::MutLoanSame, Rule::MutLoanDeadLeft),
        (Rule::ShrLoanRight, Rule::ShrLoanDeadLeft),
        (Rule::MutLoanDeadLeft, Rule::MutLoanSame),
        (Rule::ShrLoanDeadLeft, Rule::ShrLoanRight),
        (Rule::AdtStruct, Rule::ConsAdt),
        (Rule::ConsAdt, Rule::AdtStruct),
    ] {
        let df = c.mk_d(cov, Some(v.lit), Some(v.lit), vec![]);
        let db = c.mk_d(con, Some(v.lit), Some(v.lit), vec![]);
        let sv = c.mk_sv(INV, Some(df), Some(db)).expect("mk_sv");
        let e = Elem::B(sv);
        let vs = element_views_reading(&mut c, &e);
        eprintln!(
            "  inv({:<16}/{:<16}) : {}",
            cov.py(),
            con.py(),
            if vs.is_empty() { "⛔ NO VIEW".to_string() } else { vs.join(", ") }
        );
    }
    eprintln!("  ---- ELEMENT-LEVEL HOLES ----");
    for h in &holes {
        eprintln!("  ⛔ {h}");
    }
    eprintln!("================================================================");

    // ⭐ THE SUPERVISOR'S HYPOTHESIS, TESTED: are the three gate rules read?
    for &g in &GATE_RULES {
        for (pol, expect) in [(COV, "Gen.asForgetGate?"), (CON, "Gen.asForgetGateFirst?")] {
            let d = c.mk_d(g, Some(v.lit), Some(v.lit), vec![]);
            let sv = if pol == COV {
                c.mk_sv(COV, Some(d), None)
            } else {
                c.mk_sv(CON, None, Some(d))
            }
            .expect("mk_sv");
            let vs = element_views_reading(&mut c, &Elem::B(sv));
            assert!(
                vs.contains(&expect),
                "{}@{} is NOT read by {expect} — the gate family really is unserved",
                g.py(),
                polname(pol)
            );
        }
    }
}

/// A rule sequence with the concrete value shape chosen at every junction.
struct Seq {
    rules: Vec<Rule>,
    /// `vals[i]` is the shape at position `i` (0 = chain's left endpoint,
    /// `len` = chain's right endpoint), so `vals.len() == rules.len() + 1`.
    vals: Vec<Tag>,
}

/// **Exhaustive enumeration of endpoint-compatible rule sequences of length
/// `n`.**  A junction whose two sides are both unconstrained (`"?"` in the
/// generated `SUBTYPE_RULES`) ranges over **all ten** `Value` shapes, so no
/// combination is missed by a lucky choice of filler.
fn enumerate_seqs(n: usize, filter: &dyn Fn(&[Rule]) -> bool) -> Vec<Seq> {
    const ALL: [Tag; 10] = [
        Tag::Lit, Tag::Box, Tag::Tuple, Tag::Bot, Tag::MutB,
        Tag::ShrB, Tag::MutL, Tag::ShrL, Tag::Adt, Tag::Cons,
    ];
    let shapes = rule_shapes();
    let mut out = Vec::new();
    fn go(
        n: usize,
        shapes: &[(Rule, Option<Tag>, Option<Tag>)],
        all: &[Tag],
        rules: &mut Vec<Rule>,
        vals: &mut Vec<Tag>,
        out: &mut Vec<Seq>,
        filter: &dyn Fn(&[Rule]) -> bool,
    ) {
        if rules.len() == n {
            if filter(rules) {
                out.push(Seq { rules: rules.clone(), vals: vals.clone() });
            }
            return;
        }
        let prev_right: Option<Tag> = vals.last().copied();
        let first = rules.is_empty();
        for &(r, l, rr) in shapes {
            // left-endpoint compatibility with the previous element's right end
            let lefts: Vec<Tag> = if first {
                match l {
                    Some(t) => vec![t],
                    None => all.to_vec(),
                }
            } else {
                let p = prev_right.unwrap();
                match l {
                    Some(t) if t != p => continue,
                    _ => vec![p],
                }
            };
            for lt in lefts {
                let rights: Vec<Tag> = match rr {
                    Some(t) => vec![t],
                    // an unconstrained right end: range over everything, since a
                    // later element may pin it
                    None => all.to_vec(),
                };
                for rt in rights {
                    if first {
                        vals.push(lt);
                    }
                    rules.push(r);
                    vals.push(rt);
                    go(n, shapes, all, rules, vals, out, filter);
                    vals.pop();
                    rules.pop();
                    if first {
                        vals.pop();
                    }
                }
            }
        }
    }
    let mut rules = Vec::new();
    let mut vals = Vec::new();
    go(n, &shapes, &ALL, &mut rules, &mut vals, &mut out, filter);
    out
}

fn build_seq(c: &mut Ctx, v: &Vals, s: &Seq, pol: i8) -> Vec<Elem> {
    let mut out = Vec::new();
    for (i, &r) in s.rules.iter().enumerate() {
        let k = dummy_kids(c, v);
        let a = v.by_tag[&s.vals[i]];
        let b = v.by_tag[&s.vals[i + 1]];
        let d = c.mk_d(r, Some(a), Some(b), k);
        let sv = match pol {
            p if p == COV => c.mk_sv(COV, Some(d), None),
            p if p == CON => c.mk_sv(CON, None, Some(d)),
            _ => c.mk_sv(INV, Some(d), Some(d)),
        }
        .expect("mk_sv");
        out.push(Elem::B(sv));
    }
    out
}

#[test]
fn construct_polarity_serving_matrix() {
    let rules = dispatchable_rules();
    // (rule, polarity) -> arms that served a chain containing it / decline count
    let mut served: BTreeMap<(String, &'static str), BTreeMap<String, u64>> = BTreeMap::new();
    let mut declined: BTreeMap<(String, &'static str), u64> = BTreeMap::new();
    let mut total: BTreeMap<(String, &'static str), u64> = BTreeMap::new();
    let seqs = enumerate_seqs(2, &|_| true);
    for pol in [COV, CON, INV] {
        for s in &seqs {
            let mut c = Ctx::new();
            c.strict_mutborrow_dead_right = true;
            let v = canonical_values(&mut c);
            let ch = build_seq(&mut c, &v, s, pol);
            if !matches!(normalised(&mut c, &ch), Ok(true)) || !flip_free_and_norefl(&mut c, &ch) {
                continue;
            }
            let verdict = try_verdict(&mut c, &ch);
            for &r in &s.rules {
                let key = (r.py().to_string(), polname(pol));
                *total.entry(key.clone()).or_default() += 1;
                match &verdict {
                    Ok(Some(arm)) => {
                        *served.entry(key).or_default().entry(arm.clone()).or_default() += 1
                    }
                    Ok(None) => *declined.entry(key).or_default() += 1,
                    Err(_) => {}
                }
            }
        }
    }
    eprintln!("========== CONSTRUCT × POLARITY → SERVING ARM (length-2, exhaustive) ==========");
    eprintln!("{:<20} {:<5} {:>7} {:>8}  arms that serve a chain holding this construct", "construct", "pol", "chains", "decline");
    let mut unserved: Vec<String> = Vec::new();
    for &r in &rules {
        for pol in [COV, CON, INV] {
            let key = (r.py().to_string(), polname(pol));
            let t = total.get(&key).copied().unwrap_or(0);
            let d = declined.get(&key).copied().unwrap_or(0);
            let empty = BTreeMap::new();
            let sv = served.get(&key).unwrap_or(&empty);
            let arms: Vec<String> = sv.iter().map(|(a, n)| format!("{a}×{n}")).collect();
            if sv.is_empty() && t > 0 {
                unserved.push(format!("{}@{}", r.py(), polname(pol)));
            }
            eprintln!(
                "{:<20} {:<5} {:>7} {:>8}  {}",
                r.py(),
                polname(pol),
                t,
                d,
                if arms.is_empty() { "⛔ NEVER SERVED".to_string() } else { arms.join("  ") }
            );
        }
    }
    eprintln!("  ---- CONSTRUCTS NEVER SERVED AT SOME POLARITY ----");
    if unserved.is_empty() {
        eprintln!("  (none — every construct is served at every polarity)");
    }
    for u in &unserved {
        eprintln!("  ⛔ {u}");
    }
    eprintln!("==============================================================================");

    // ⭐ THE SUPERVISOR'S HYPOTHESIS AT THE DISPATCH LEVEL.
    for &g in &GATE_RULES {
        for pol in [COV, CON, INV] {
            let key = (g.py().to_string(), polname(pol));
            let empty = BTreeMap::new();
            let sv = served.get(&key).unwrap_or(&empty);
            assert!(
                !sv.is_empty(),
                "{}@{} is served by NO arm on any length-2 chain — the gate \
                 family really is unserved at that polarity",
                g.py(),
                polname(pol)
            );
        }
    }
}

#[test]
fn gate_biased_search_length_three() {
    // ⭐ Supervisor lead: bias toward chains using `bot`, `mutBorrowDeadRight`,
    // `shrBorrowDeadRight`.  Exhaustive over length-3 endpoint-compatible rule
    // sequences containing at least one gate rule, at all three polarities.
    let seqs = enumerate_seqs(3, &|rs: &[Rule]| rs.iter().any(|r| r.is_forget_right()));
    let mut scanned = 0u64;
    let mut dispatched = 0u64;
    let mut by_arm: BTreeMap<String, u64> = BTreeMap::new();
    let mut declines: BTreeMap<String, u64> = BTreeMap::new();
    let mut errors = 0u64;
    for pol in [COV, CON, INV] {
        for s in &seqs {
            scanned += 1;
            let mut c = Ctx::new();
            c.strict_mutborrow_dead_right = true;
            let v = canonical_values(&mut c);
            let ch = build_seq(&mut c, &v, s, pol);
            match normalised(&mut c, &ch) {
                Ok(true) => {}
                Ok(false) => continue,
                Err(_) => {
                    errors += 1;
                    continue;
                }
            }
            if !flip_free_and_norefl(&mut c, &ch) {
                continue;
            }
            dispatched += 1;
            match try_verdict(&mut c, &ch) {
                Ok(Some(a)) => *by_arm.entry(a).or_default() += 1,
                Ok(None) => {
                    let names: Vec<&str> = s.rules.iter().map(|r| r.py()).collect();
                    *declines
                        .entry(format!("{}@{}", polname(pol), names.join("+")))
                        .or_default() += 1;
                }
                Err(_) => errors += 1,
            }
        }
    }
    eprintln!("========== GATE-BIASED LENGTH-3 SEARCH (bot / mutBorrowDeadRight / shrBorrowDeadRight) ==========");
    eprintln!("endpoint-compatible length-3 sequences holding >=1 gate rule : {}", seqs.len());
    eprintln!("chains built (× 3 polarities)                               : {scanned}");
    eprintln!("…normalisation-stable, dispatched                           : {dispatched}");
    eprintln!("…guard ERRORS (not declines)                                : {errors}");
    let served: u64 = by_arm.values().sum();
    eprintln!("…served                                                     : {served}");
    for (a, n) in &by_arm {
        eprintln!("      {a:<32} {n:>7}");
    }
    let dec: u64 = declines.values().sum();
    eprintln!("…DECLINE (all 19 arms)                                      : {dec}");
    let mut ds: Vec<(&String, &u64)> = declines.iter().collect();
    ds.sort_by(|a, b| b.1.cmp(a.1));
    for (k, n) in ds.iter().take(30) {
        eprintln!("      DECLINE {k}  ×{n}");
    }
    // covariant declines are the decisive ones only at length 2 (entry class);
    // at length 3 no polarity is entry-Reachable, so ALL of these are
    // Reachable-UNCONFIRMED and are reported as leads, not witnesses.
    eprintln!("⚠ length-3 chains are NOT entry-Reachable at any polarity — every");
    eprintln!("  row above is Reachable-UNCONFIRMED and is a LEAD, not a witness.");
    eprintln!("==================================================================================================");
    assert!(served > 0, "NON-VACUITY: the gate-biased search never served a chain");
}

// ===========================================================================
// SEARCH 4 — INVARIANT ELEMENTS, BUILT CORRECTLY
// ===========================================================================
//
// ⛔⛔ SELF-CORRECTION.  `construct_polarity_serving_matrix` builds an invariant
// element as `mk_sv(INV, Some(d), Some(d))` — the SAME derivation on both
// halves.  In Lean, `SubtypeVT.invariant (h₀ : SubtypeT … τ τ') (h₁ : SubtypeT
// … τ' τ)`, so the two halves run in OPPOSITE directions; using one derivation
// for both forces `τ = τ'`.  An invariant element between two *different*
// values therefore has two DIFFERENT derivations, and in general two different
// RULES — which is exactly what `Head::Mixed` is, and exactly what D4 was
// about.
//
// So every `@inv` row of that matrix is an artefact and its four
// "⛔ NEVER SERVED" entries prove nothing.  This search redoes the invariant
// case properly: an invariant element is a PAIR of rules
// `(r_fwd : a → b, r_bwd : b → a)` with a consistent shape assignment.

/// Shapes admissible for a position constrained by two rule-slots.
fn compat2(x: Option<Tag>, y: Option<Tag>, free: &[Tag]) -> Vec<Tag> {
    match (x, y) {
        (Some(p), Some(q)) => {
            if p == q {
                vec![p]
            } else {
                vec![]
            }
        }
        (Some(p), None) => vec![p],
        (None, Some(q)) => vec![q],
        (None, None) => free.to_vec(),
    }
}

fn mk_inv_elem(c: &mut Ctx, v: &Vals, rf: Rule, rb: Rule, a: Tag, b: Tag) -> Elem {
    let (av, bv) = (v.by_tag[&a], v.by_tag[&b]);
    let kf = dummy_kids(c, v);
    let kb = dummy_kids(c, v);
    let df = c.mk_d(rf, Some(av), Some(bv), kf);
    let db = c.mk_d(rb, Some(bv), Some(av), kb);
    Elem::B(c.mk_sv(INV, Some(df), Some(db)).expect("mk_sv"))
}

#[test]
fn invariant_element_view_matrix_corrected() {
    let mut c = Ctx::new();
    c.strict_mutborrow_dead_right = true;
    let v = canonical_values(&mut c);
    let shapes = rule_shapes();
    const FREE: [Tag; 10] = [
        Tag::Lit, Tag::Box, Tag::Tuple, Tag::Bot, Tag::MutB,
        Tag::ShrB, Tag::MutL, Tag::ShrL, Tag::Adt, Tag::Cons,
    ];
    let mut existing = 0u64;
    let mut unread: BTreeMap<String, u64> = BTreeMap::new();
    let mut read: BTreeMap<String, u64> = BTreeMap::new();
    for &(rf, lf, rrf) in &shapes {
        for &(rb, lb, rrb) in &shapes {
            let as_ = compat2(lf, rrb, &FREE);
            let bs = compat2(rrf, lb, &FREE);
            if as_.is_empty() || bs.is_empty() {
                continue;
            }
            // one representative shape assignment is enough: no element view
            // inspects a `base` element's endpoint SHAPE, only its rule
            // constructor (verified at source, §2.1).
            let (a, b) = (as_[0], bs[0]);
            existing += 1;
            let e = mk_inv_elem(&mut c, &v, rf, rb, a, b);
            let vs = element_views_reading(&mut c, &e);
            let key = format!("inv({}/{})", rf.py(), rb.py());
            if vs.is_empty() {
                *unread.entry(key).or_default() += 1;
            } else {
                *read.entry(format!("{key} -> {}", vs.join(","))).or_default() += 1;
            }
        }
    }
    eprintln!("========== INVARIANT ELEMENTS, BUILT CORRECTLY (r_fwd : a→b, r_bwd : b→a) ==========");
    eprintln!("endpoint-consistent (r_fwd, r_bwd) pairs that EXIST : {existing}  (of {}×{} = {})",
        shapes.len(), shapes.len(), shapes.len() * shapes.len());
    eprintln!("  …read by >=1 element view : {}", read.values().sum::<u64>());
    eprintln!("  …read by NO element view  : {}", unread.values().sum::<u64>());
    eprintln!("  ---- READ (AllElemView holds) ----");
    for k in read.keys() {
        eprintln!("    ✅ {k}");
    }
    eprintln!("  ---- ⛔ READ BY NOTHING (AllElemView FAILS) ----");
    for k in unread.keys() {
        eprintln!("    ⛔ {k}");
    }
    eprintln!("====================================================================================");
}

#[test]
fn invariant_chain_decline_search_corrected() {
    // Exhaustive over invariant length-2 chains built from CORRECTLY-formed
    // invariant elements: `e₀ = (rf₀ : a→m, rb₀ : m→a)`, `e₁ = (rf₁ : m→b,
    // rb₁ : b→m)`.  18⁴ = 104 976 rule quadruples, pruned by endpoint
    // consistency.
    //
    // ⚠ Shape reduction, stated rather than hidden: no dispatch guard inspects a
    // `base` element's endpoint SHAPE except `composeField`, which asks only
    // whether an outer endpoint is a `cons`.  So an unconstrained OUTER endpoint
    // ranges over `{lit, cons}` (generic vs the one shape a guard keys on) while
    // an unconstrained MIDDLE ranges over all ten.
    let shapes = rule_shapes();
    const FREE_MID: [Tag; 10] = [
        Tag::Lit, Tag::Box, Tag::Tuple, Tag::Bot, Tag::MutB,
        Tag::ShrB, Tag::MutL, Tag::ShrL, Tag::Adt, Tag::Cons,
    ];
    const FREE_END: [Tag; 2] = [Tag::Lit, Tag::Cons];
    let mut scanned = 0u64;
    let mut dispatched = 0u64;
    let mut errors = 0u64;
    let mut by_arm: BTreeMap<String, u64> = BTreeMap::new();
    let mut declines: BTreeMap<String, u64> = BTreeMap::new();
    for &(rf0, lf0, rr0) in &shapes {
        for &(rb0, lb0, rrb0) in &shapes {
            let as_ = compat2(lf0, rrb0, &FREE_END);
            if as_.is_empty() {
                continue;
            }
            let m0 = compat2(rr0, lb0, &FREE_MID);
            if m0.is_empty() {
                continue;
            }
            for &(rf1, lf1, rr1) in &shapes {
                for &(rb1, lb1, rrb1) in &shapes {
                    let m1 = compat2(lf1, rrb1, &FREE_MID);
                    let mids: Vec<Tag> =
                        m0.iter().copied().filter(|t| m1.contains(t)).collect();
                    if mids.is_empty() {
                        continue;
                    }
                    let bs = compat2(rr1, lb1, &FREE_END);
                    if bs.is_empty() {
                        continue;
                    }
                    for &a in &as_ {
                        for &b in &bs {
                            for &m in &mids {
                                scanned += 1;
                                let mut c = Ctx::new();
                                c.strict_mutborrow_dead_right = true;
                                let v = canonical_values(&mut c);
                                let e0 = mk_inv_elem(&mut c, &v, rf0, rb0, a, m);
                                let e1 = mk_inv_elem(&mut c, &v, rf1, rb1, m, b);
                                let ch = vec![e0, e1];
                                match normalised(&mut c, &ch) {
                                    Ok(true) => {}
                                    Ok(false) => continue,
                                    Err(_) => {
                                        errors += 1;
                                        continue;
                                    }
                                }
                                if !flip_free_and_norefl(&mut c, &ch) {
                                    continue;
                                }
                                dispatched += 1;
                                match try_verdict(&mut c, &ch) {
                                    Ok(Some(arm)) => *by_arm.entry(arm).or_default() += 1,
                                    Ok(None) => {
                                        *declines
                                            .entry(format!(
                                                "inv[({}/{}) , ({}/{})]",
                                                rf0.py(), rb0.py(), rf1.py(), rb1.py()
                                            ))
                                            .or_default() += 1;
                                    }
                                    Err(_) => errors += 1,
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    eprintln!("========== INVARIANT LENGTH-2 DECLINE SEARCH (corrected elements) ==========");
    eprintln!("chains built                : {scanned}");
    eprintln!("…dispatched                 : {dispatched}");
    eprintln!("…guard ERRORS (not declines): {errors}");
    eprintln!("…served                     : {}", by_arm.values().sum::<u64>());
    for (a, n) in &by_arm {
        eprintln!("      {a:<32} {n:>8}");
    }
    eprintln!("…DECLINE (all 19 arms)      : {}", declines.values().sum::<u64>());
    eprintln!("…distinct declining (rule-quadruple) SHAPES : {}", declines.len());
    let mut ds: Vec<(&String, &u64)> = declines.iter().collect();
    ds.sort_by(|a, b| b.1.cmp(a.1));
    for (k, n) in ds.iter().take(40) {
        eprintln!("      DECLINE {k}  ×{n}");
    }
    eprintln!("⚠ An invariant chain is NOT entry-Reachable (the entry is covariant),");
    eprintln!("  so every row above is Reachable-UNCONFIRMED: a LEAD, not a witness.");
    eprintln!("  Cross-check against the reachable walk (§4.3) before claiming any.");
    eprintln!("============================================================================");
    assert!(by_arm.values().sum::<u64>() > 0, "NON-VACUITY: nothing served");
}

// ===========================================================================
// SEARCH 5 — ⭐ THE MUTABLE / SHARED DISPATCH MIRROR
// ===========================================================================
//
// Supervisor's lead: R1 folded only the **mutable** half; should
// `asShrLoanRight?` get the same arm `asMutLoanSame?` did?  ⛔ "Do not assume
// symmetry and fix it — prove the shared side actually needs it, at the guards."
//
// This is the guard-level measurement.  For every endpoint-compatible chain
// whose rules all have a shared/mutable counterpart, build the chain AND its
// mirror image and compare the two verdicts under the arm mirror.  A shape
// where the mutable side is SERVED and the shared mirror DECLINES (or vice
// versa) is a candidate asymmetry; a shape where both decline, or both are
// served by mirrored arms, is symmetric and needs nothing.

fn mirror_rule_r(r: Rule) -> Option<Rule> {
    use Rule::*;
    Some(match r {
        MutLoan => ShrLoan,
        ShrLoan => MutLoan,
        MutLoanSame => ShrLoanRight,
        ShrLoanRight => MutLoanSame,
        MutLoanDeadLeft => ShrLoanDeadLeft,
        ShrLoanDeadLeft => MutLoanDeadLeft,
        MutBorrow => ShrBorrow,
        ShrBorrow => MutBorrow,
        MutBorrowDeadRight => ShrBorrowDeadRight,
        ShrBorrowDeadRight => MutBorrowDeadRight,
        // no shared counterpart — the gated introduction
        MutLoanRight => return None,
        other => other,
    })
}

fn mirror_tag(t: Tag) -> Tag {
    match t {
        Tag::MutL => Tag::ShrL,
        Tag::ShrL => Tag::MutL,
        Tag::MutB => Tag::ShrB,
        Tag::ShrB => Tag::MutB,
        o => o,
    }
}

fn mirror_arm(a: &str) -> String {
    let pairs = [
        ("composeMutLoanSame", "composeShrLoanRight"),
        ("composeMutLoanDeadLeft", "composeShrLoanDeadLeft"),
        ("composeMutLoan", "composeShrLoan"),
        ("composeMutBorrow", "composeShrBorrow"),
    ];
    for (x, y) in pairs {
        if a == x {
            return y.to_string();
        }
        if a == y {
            return x.to_string();
        }
    }
    a.to_string()
}

#[test]
fn mutable_shared_dispatch_mirror() {
    let mirrorable = |rs: &[Rule]| rs.iter().all(|r| mirror_rule_r(*r).is_some());
    let mut seqs = enumerate_seqs(2, &mirrorable);
    let n2 = seqs.len();
    seqs.extend(enumerate_seqs(3, &mirrorable));
    let mut compared = 0u64;
    let mut symmetric = 0u64;
    let mut asym: BTreeMap<String, u64> = BTreeMap::new();
    for pol in [COV, CON, INV] {
        for s in &seqs {
            let mrules: Vec<Rule> = s.rules.iter().map(|r| mirror_rule_r(*r).unwrap()).collect();
            let mvals: Vec<Tag> = s.vals.iter().map(|t| mirror_tag(*t)).collect();
            let ms = Seq { rules: mrules, vals: mvals };

            let mut c = Ctx::new();
            c.strict_mutborrow_dead_right = true;
            let v = canonical_values(&mut c);
            let ch = build_seq(&mut c, &v, s, pol);
            let mch = build_seq(&mut c, &v, &ms, pol);
            let (n1, n2) = (normalised(&mut c, &ch), normalised(&mut c, &mch));
            if !matches!(n1, Ok(true)) || !matches!(n2, Ok(true)) {
                continue;
            }
            compared += 1;
            let a = try_verdict(&mut c, &ch);
            let b = try_verdict(&mut c, &mch);
            let (a, b) = match (a, b) {
                (Ok(a), Ok(b)) => (a, b),
                _ => continue,
            };
            let expect = a.as_deref().map(mirror_arm);
            if expect.as_deref() == b.as_deref() {
                symmetric += 1;
            } else {
                let names: Vec<&str> = s.rules.iter().map(|r| r.py()).collect();
                let mnames: Vec<&str> = ms.rules.iter().map(|r| r.py()).collect();
                *asym
                    .entry(format!(
                        "{}@[{}] -> {:?}   ||   MIRROR [{}] -> {:?}",
                        polname(pol),
                        names.join("+"),
                        a.as_deref().unwrap_or("DECLINE"),
                        mnames.join("+"),
                        b.as_deref().unwrap_or("DECLINE")
                    ))
                    .or_default() += 1;
            }
        }
    }
    eprintln!("========== MUTABLE / SHARED DISPATCH MIRROR (length-2, exhaustive) ==========");
    eprintln!("mirrorable endpoint-compatible sequences : {} (len 2: {n2}, len 3: {})",
        seqs.len(), seqs.len() - n2);
    eprintln!("chain/mirror pairs compared             : {compared}");
    eprintln!("…SYMMETRIC (verdicts mirror each other) : {symmetric}");
    eprintln!("…ASYMMETRIC                             : {}", compared - symmetric);
    let mut xs: Vec<(&String, &u64)> = asym.iter().collect();
    xs.sort_by(|a, b| b.1.cmp(a.1));
    for (k, n) in xs.iter().take(30) {
        eprintln!("   ⛔ ASYM ×{n}  {k}");
    }
    eprintln!("⚠ `mutLoanRight` sequences are EXCLUDED — the rule has no shared");
    eprintln!("  counterpart at all (`SUBTYPE_T_CTORS`), so a mirror does not exist.");
    eprintln!("=============================================================================");
    assert!(compared > 100, "NON-VACUITY: too few mirror pairs compared");
}

// ===========================================================================
// SEARCH 6 — ⭐ THE R1 FOLD, AND THE MUTABLE/SHARED [intro, block] MIRROR
// ===========================================================================
//
// ⛔⛔ SUPERVISOR ESCALATION.  PART IV §17.1 reported "22 362 mirror pairs,
// 0 ASYMMETRIC" and concluded there was no dispatch-coverage difference to
// close.  `lanerepair` has a machine-checked Lean witness saying otherwise.
// The supervisor's hypothesis — *your model predates R1* — is CORRECT, and the
// harness was blind **twice over**:
//
//   B1  `lean_arm`'s `composeMutLoanSame` guard was a LAST-ELEMENT rule test,
//       which is `GenChain.asMutLoanSame?` as it was BEFORE R1 (defect D7).
//   B2  `enumerate_seqs`/`build_seq` build `Gen.base` elements ONLY, so the
//       `[intro, BLOCK]` shape was **outside the mirror test's domain**
//       entirely.  Even a D7-fixed `lean_arm` would not have found it there.
//
// This section rebuilds the comparison on the shape that matters, with the
// positive control the supervisor asked for.

/// Build a `Gen.subst` block whose declared type is `σ`, at polarity `pol`,
/// with both substituted endpoints pinned (so the model is as strict as Lean —
/// `residue_probe`'s `P0g` condition).
fn mk_block(c: &mut Ctx, sigma: Tag, pol: i8, v: &Vals) -> Elem {
    let x = c.names.id("X");
    let t = c.names.id("Tblk");
    let sig = v.by_tag[&sigma];
    let decl = subtype_trans::value::Decl::new(t, vec![x], vec![COV], vec![vec![sig]]);
    let fam = c.fams.len() as u32;
    c.fams.push(vec![]);
    subtype_trans::elem::block(
        sig,
        fam,
        pol,
        decl,
        Some(std::rc::Rc::new(vec![v.lit])),
        Some(std::rc::Rc::new(vec![v.lit])),
        None,
    )
}

/// `[ introduction , trailing block ]` at `pol`, for the mutable
/// (`mutLoanSame` + `.mutLoan` block) or shared (`shrLoanRight` + `.shrLoan`
/// block) half.  This is `lanerepair`'s witness shape.
fn intro_block_chain(c: &mut Ctx, v: &Vals, mutable: bool, pol: i8) -> Vec<Elem> {
    let (rule, tag) = if mutable {
        (Rule::MutLoanSame, Tag::MutL)
    } else {
        (Rule::ShrLoanRight, Tag::ShrL)
    };
    let loan = v.by_tag[&tag];
    let k = dummy_kids(c, v);
    // the introduction's right end is the loan the block then compares
    let d = c.mk_d(rule, Some(v.lit), Some(loan), k);
    let sv = match pol {
        p if p == COV => c.mk_sv(COV, Some(d), None),
        p if p == CON => c.mk_sv(CON, None, Some(d)),
        _ => c.mk_sv(INV, Some(d), Some(d)),
    }
    .expect("mk_sv");
    let blk = mk_block(c, tag, pol, v);
    vec![Elem::B(sv), blk]
}

#[test]
fn control_r1_fold_serves_the_mutable_intro_block() {
    // ⭐ THE POSITIVE CONTROL THE SUPERVISOR ASKED FOR.  Seeded with
    // `lanerepair`'s concrete witness shape.  If the harness cannot report the
    // MUTABLE half SERVED, every mirror negative it produces is void.
    let mut c = Ctx::new();
    c.strict_mutborrow_dead_right = true;
    let v = canonical_values(&mut c);
    let ch = intro_block_chain(&mut c, &v, true, COV);
    let got = verdict(&mut c, &ch);
    eprintln!("[CONTROL R1+] covariant [mutLoanSame intro, mutLoan block] -> {got:?}");
    assert_eq!(
        got.as_deref(),
        Some("composeMutLoanSame"),
        "⛔ POSITIVE CONTROL FAILED — the harness cannot see R1's `endReadArm?` \
         fold (`Step/Loans.lean:2322, 2372`).  Every mirror negative is VOID."
    );

    // …and the fold is COVARIANT ONLY (`| .contravariant, _, _ => none`,
    // `| .invariant, _, _ => none`), so the same shape must DECLINE elsewhere.
    for pol in [CON, INV] {
        let mut c = Ctx::new();
        c.strict_mutborrow_dead_right = true;
        let v = canonical_values(&mut c);
        let ch = intro_block_chain(&mut c, &v, true, pol);
        let got = verdict(&mut c, &ch);
        eprintln!("[CONTROL R1±] {} [mutLoanSame intro, mutLoan block] -> {got:?}", polname(pol));
        assert_ne!(
            got.as_deref(),
            Some("composeMutLoanSame"),
            "`endReadArm?` is covariant-only; it must not fire at {}",
            polname(pol)
        );
    }
}

/// **⭐ THE MUTABLE/SHARED ASYMMETRY IS GONE — measured, not assumed.**
///
/// This test used to assert `asym == 1`: `GenChain.asShrLoanRight?` had the
/// literal `| .cons g t => match t.asShrLoanRight? with | none => none`, no
/// fold, where the mutable twin fell to `GenChain.endReadArm?`.
///
/// ⛔ Read at source **now** (`Step/Loans.lean:2551`), the shared twin falls to
/// `GenChain.shrEndReadArm?` on `| .single blk` — the fold landed, with its own
/// `shrEndReadCert2`, and it is covariant-only in the same way. The generated
/// `CHAIN_VIEW_READS` is what caught it: the `asShrLoanRight?` row moved
/// `TAIL → BOTH` on the first regeneration after the `armViews` repair.
///
/// The test is kept, inverted, because "0 asymmetric" is only meaningful
/// alongside `control_r1_fold_serves_the_mutable_intro_block`, which proves the
/// harness can see the covariant fold fire at all. A symmetric result from a
/// harness that serves nothing would be a false zero.
#[test]
fn the_shared_intro_block_mirror_is_now_symmetric() {
    let mut rows: Vec<String> = Vec::new();
    let mut asym = 0usize;
    for pol in [COV, CON, INV] {
        let mut c = Ctx::new();
        c.strict_mutborrow_dead_right = true;
        let v = canonical_values(&mut c);
        let m = intro_block_chain(&mut c, &v, true, pol);
        let s = intro_block_chain(&mut c, &v, false, pol);
        let (nm, ns) = (normalised(&mut c, &m), normalised(&mut c, &s));
        let vm = verdict(&mut c, &m);
        let vs = verdict(&mut c, &s);
        let mirrored = vm.as_deref().map(mirror_arm);
        let same = mirrored.as_deref() == vs.as_deref();
        if !same {
            asym += 1;
        }
        rows.push(format!(
            "  {:<4} MUTABLE [mutLoanSame,mutLoan-blk] -> {:<22} || SHARED [shrLoanRight,shrLoan-blk] -> {:<22} {}  (normalised m={:?} s={:?})",
            polname(pol),
            vm.as_deref().unwrap_or("⛔ DECLINE"),
            vs.as_deref().unwrap_or("⛔ DECLINE"),
            if same { "symmetric" } else { "⛔ ASYMMETRIC" },
            nm.as_ref().ok(),
            ns.as_ref().ok(),
        ));
    }
    eprintln!("========== R1 MUTABLE/SHARED [intro, block] MIRROR ==========");
    for r in &rows {
        eprintln!("{r}");
    }
    eprintln!("asymmetric polarities : {asym} of 3");
    eprintln!("=============================================================");
    assert_eq!(
        asym, 0,
        "expected the mutable and shared halves to MIRROR at every polarity — \
         `GenChain.shrEndReadArm?` folded the shared twin. {asym} polarity/ies \
         diverged, so either the fold was reverted in Lean or `shapes.rs`'s \
         `as_shr_loan_right` no longer mirrors `as_mut_loan_same`"
    );
    // ⛔ NON-VACUITY. `asym == 0` would also hold if every row declined. The
    // covariant row must be SERVED on both halves, which is exactly the fold
    // firing.
    assert!(
        rows[0].contains("composeMutLoanSame") && rows[0].contains("composeShrLoanRight"),
        "covariant row is not served on both halves; a symmetric result from a \
         harness that serves nothing is a FALSE ZERO: {}",
        rows[0]
    );
}

// ===========================================================================
// SEARCH 7 — ⭐ W-A: REACHABILITY FIRST.  The descent path, recovered.
// ===========================================================================
//
// Supervisor: *push W-A to the same standard the shared-loan gap reached —
// reachability first, then guards.  If it fails either, say so plainly.*
//
// "Reachability first" means: exhibit the DESCENT PATH from a compose entry, so
// that each step can be matched against a `GenChain.Reachable` constructor.  A
// witness the model merely *visited* is not a witness Lean's inductive
// predicate admits.

fn state_tag(c: &mut Ctx, st: &State) -> String {
    let (kind, chain) = match st {
        State::GC(ch) => ("GC", ch.clone()),
        State::F(ch, _) => ("F ", ch.clone()),
        State::FG(ch, _, _, _) => ("FG", ch.clone()),
    };
    let parts: Vec<String> = chain
        .iter()
        .map(|e| {
            let k = match e {
                Elem::B(_) => "B",
                Elem::S(_) => "S",
                Elem::F(_) => "F",
                Elem::O(_, _) => "O",
                Elem::D(..) => "D",
            };
            let h = match c.ehead(e) {
                subtype_trans::deriv::Head::R(r) => r.py().to_string(),
                subtype_trans::deriv::Head::Mixed => {
                    let (f, b) = c.ehalf_rules(e);
                    format!("MIX({}/{})", f.map(|r| r.py()).unwrap_or("-"), b.map(|r| r.py()).unwrap_or("-"))
                }
                o => o.py().to_string(),
            };
            format!("{k}:{h}")
        })
        .collect();
    format!("{kind} len={} [{}]", chain.len(), parts.join(" "))
}

/// Is this state the W-A shape — a covariant/contravariant/invariant chain
/// holding a `Gen.subst` block over a `.mutBorrow` declared type, next to a
/// mutable-borrow base, and declining every arm?
fn is_wa(c: &mut Ctx, st: &State) -> bool {
    let State::GC(chain) = st else { return false };
    let chain = chain.clone();
    if chain.len() != 2 {
        return false;
    }
    let has_mb_block = chain.iter().any(|e| match e {
        Elem::S(b) => c.vals.tag(b.sigma) == Tag::MutB,
        _ => false,
    });
    if !has_mb_block {
        return false;
    }
    if !matches!(normalised(c, &chain), Ok(true)) {
        return false;
    }
    matches!(try_verdict(c, &chain), Ok(None))
}

fn walk_paths(
    c: &mut Ctx,
    st: &State,
    depth: u32,
    cap: u32,
    path: &mut Vec<String>,
    found: &mut Vec<Vec<String>>,
) {
    if depth > cap || found.len() >= 3 {
        return;
    }
    let tag = state_tag(c, st);
    path.push(format!("  d{depth:<2} {tag}"));
    if depth > 0 && is_wa(c, st) {
        let mut p = path.clone();
        p.push("      ⭐ ^^^ W-A WITNESS".into());
        found.push(p);
    }
    if c.check_composable(st).is_ok() {
        if let Ok(kids) = c.children(st) {
            for k in kids {
                if c.check_composable(&k).is_ok() {
                    walk_paths(c, &k, depth + 1, cap, path, found);
                }
            }
        }
    }
    path.pop();
}

#[test]
fn wa_reachability_the_descent_path() {
    subtype_trans::with_big_stack(|| {
        let mut c = Ctx::new();
        c.strict_mutborrow_dead_right = true;
        c.depth_cap = 40;
        let mut found: Vec<Vec<String>> = Vec::new();
        let seeds: Vec<u64> = (1..=40).collect();
        'outer: for &seed in &seeds {
            let mut rng = Rng::new(seed);
            for _ in 0..400 {
                let built = (|| -> Result<State, ()> {
                    c.make_decls(&mut rng, 4, 2, true).map_err(|_| ())?;
                    let b = c.random_type(&mut rng, 5).map_err(|_| ())?;
                    let (h0, _) = c.shrink(&mut rng, b, 5).map_err(|_| ())?;
                    let (h1, _) = c.grow(&mut rng, b, 5).map_err(|_| ())?;
                    let s0 = c.mk_sv(COV, Some(h0), None).map_err(|_| ())?;
                    let s1 = c.mk_sv(COV, Some(h1), None).map_err(|_| ())?;
                    Ok(State::GC(vec![Elem::B(s0), Elem::B(s1)]))
                })();
                if let Ok(entry) = built {
                    c.assign_stamps(&entry);
                    let mut path = Vec::new();
                    walk_paths(&mut c, &entry, 0, 8, &mut path, &mut found);
                    if found.len() >= 3 {
                        break 'outer;
                    }
                }
            }
        }
        eprintln!("========== W-A REACHABILITY — DESCENT PATHS FROM A COMPOSE ENTRY ==========");
        eprintln!("⭐ d0 is the compose entry `.cons (.base h₀) (.single (.base h₁))`,");
        eprintln!("   i.e. `GenChain.Reachable.entry` (SubtypeTReachable.lean:74).");
        eprintln!("   Each subsequent line is one `Ctx::children` transition.");
        for (i, p) in found.iter().enumerate() {
            eprintln!("--- path {} ---", i + 1);
            for l in p {
                eprintln!("{l}");
            }
        }
        eprintln!("paths found : {}", found.len());
        eprintln!("===========================================================================");
        assert!(
            !found.is_empty(),
            "no W-A witness reached within depth 8 — the class may be deeper than \
             this search, or may not be reachable at all"
        );
    })
}

// ---------------------------------------------------------------------------
// ⭐ ROUTING THE HAND MATRIX THROUGH `VIEW_RULE_DOMAIN`
// ---------------------------------------------------------------------------

/// `Gen`-level view name ⟶ the `SubtypeVT.…?` view whose rule domain decides it.
///
/// ⚠ This map is the one hand-written thing left in the chain, and it is
/// deliberately tiny and pinned: `CHAIN_VIEW_DELEGATES` records
/// `GenChain.… → Gen.…`, and `VIEW_RULE_DOMAIN` records `SubtypeVT.… → rules`,
/// but nothing generated records the `Gen.… → SubtypeVT.…` step. Naming it here
/// makes it arguable; leaving the matrix untethered made it invisible.
const GEN_TO_VT: &[(&str, &str)] = &[
    ("Gen.asMutLoanB?", "descMutLoan?"),
    ("Gen.asShrLoanB?", "descShrLoan?"),
    ("Gen.asMutBorrowB?", "descMutBorrow?"),
    ("Gen.asShrBorrowB?", "descShrBorrow?"),
    ("Gen.asMutLoanSameLast?", "descMutLoanSame?"),
    ("Gen.asShrLoanRightLast?", "descShrLoanRight?"),
    ("Gen.asMutLoanDeadLeftFirst?", "descMutLoanDeadLeft?"),
    ("Gen.asShrLoanDeadLeftFirst?", "descShrLoanDeadLeft?"),
    ("Gen.asMutLoanRightLast?", "descMutLoanRight?"),
    ("Gen.asMutLoanRightFirst?", "descMutLoanRightFirst?"),
    ("Gen.asForgetGate?", "asForgetGate?"),
    ("Gen.asForgetGateFirst?", "asForgetGateFirst?"),
];

fn vrd_rules(view: &str, pol: &str) -> Option<&'static [&'static str]> {
    subtype_trans::lean_facts::VIEW_RULE_DOMAIN
        .iter()
        .find(|(v, p, _)| *v == view && *p == pol)
        .map(|(_, _, r)| *r)
}

/// **⭐ The model's readability matrix must agree with the generated table.**
///
/// For every mapped view and every dispatchable rule, at covariant and
/// contravariant, `element_views_reading` must include the view exactly when
/// `VIEW_RULE_DOMAIN` says that polarity's branch reads that rule.
///
/// ⛔ This is the assertion that was impossible before `VIEW_RULE_DOMAIN`
/// existed: six of the twelve rows below had **no generated counterpart at all**
/// and were source readings in a comment.
#[test]
fn element_views_reading_agrees_with_view_rule_domain() {
    let mut checked = 0u32;
    let mut mismatches: Vec<String> = Vec::new();
    for (gen_name, vt_name) in GEN_TO_VT {
        for (pol, label) in [(COV, "covariant"), (CON, "contravariant")] {
            let Some(want) = vrd_rules(vt_name, label) else {
                panic!("`{vt_name}`@{label} is missing from VIEW_RULE_DOMAIN");
            };
            for r in dispatchable_rules() {
                let mut c = Ctx::new();
                c.strict_mutborrow_dead_right = true;
                let v = canonical_values(&mut c);
                let k = dummy_kids(&mut c, &v);
                let d = c.mk_d(r, Some(v.lit), Some(v.lit), k);
                let sv = if pol == COV {
                    c.mk_sv(COV, Some(d), None)
                } else {
                    c.mk_sv(CON, None, Some(d))
                }
                .expect("mk_sv");
                let e = Elem::B(sv);
                let got = element_views_reading(&mut c, &e).contains(gen_name);
                let expect = want.contains(&r.py());
                checked += 1;
                if got != expect {
                    mismatches.push(format!(
                        "{gen_name} ({vt_name}) @{label} rule {}: matrix says {got}, \
                         VIEW_RULE_DOMAIN says {expect}",
                        r.py()
                    ));
                }
            }
        }
    }
    eprintln!("[VIEW_RULE_DOMAIN routing] {checked} (view, polarity, rule) cells checked");
    assert!(checked > 300, "vacuous routing check");
    assert!(mismatches.is_empty(), "{mismatches:#?}");
}

/// `GATE_RULES` is the generated covariant domain of `SubtypeVT.asForgetGate?`,
/// not a transcription — the non-vacuity partner of the test above.
#[test]
fn gate_rules_come_from_the_generated_table() {
    let want = vrd_rules("asForgetGate?", "covariant").expect("no gate row");
    let got: Vec<&str> = GATE_RULES.iter().map(|r| r.py()).collect();
    assert_eq!(
        got, want,
        "`GATE_RULES` and the generated `VIEW_RULE_DOMAIN` disagree about which \
         `SubtypeT` constructors the forget gate reads"
    );
    // …and `Rule::is_forget_right`, which `shapes.rs` actually dispatches on,
    // must agree with both.
    for r in dispatchable_rules() {
        assert_eq!(
            r.is_forget_right(),
            want.contains(&r.py()),
            "`Rule::{}::is_forget_right` disagrees with the generated gate domain",
            r.py()
        );
    }
}
