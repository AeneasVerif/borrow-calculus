//! §4 — THE COVERAGE GOAL.
//!
//! The Python `main` driver reports `polarity-changing block descents: NONE`,
//! which is why §48 had to be hand-built.  This module raises the budgets until
//! each of the four §4 configurations is reached **by search**, and reports
//! where it was reached, at what depth, and how many times — or states
//! precisely why it is unreachable.

use crate::ctx::{Ctx, MEASURES};
use crate::rng::Rng;
use crate::value::Tag;

/// The four §4 targets, plus §59/§61 `declSub` shapes, plus the §65.5
/// load-bearing-`comp₁` target — keyed by the counter that proves each was
/// reached.
pub const TARGETS: [(&str, &str); 7] = [
    (
        "polarity-changing block descent",
        "§4.1 — the §48 shape: a block descended into an ADT argument whose \
         declared variance is not covariant",
    ),
    (
        "fmutBorrow sandwich",
        "§4.2 — one block descended into both the promise and the current side \
         of a mutable borrow, putting two derivations descended from one block \
         into a single chain",
    ),
    (
        "hand-out of the LAST family element (§32.5 shape)",
        "§4.3 — the demo_handout shape: a premise family stops being charged \
         while derivations it paid for are still in the chain",
    ),
    (
        "declSub born",
        "§4.4 — a declSub element (holds no derivation) is created at all",
    ),
    (
        "declSub laundering foldedness (§59)",
        "§4.4a — the laundering shape: the two declared types differ in foldedness",
    ),
    (
        "declSub both folded (§61)",
        "§4.4b — the both-folded shape",
    ),
    (
        "comp₁ load-bearing (comp1_must_pay > 0)",
        "§65.5 — a transition where the lexicographic tail (comp₂,comp₃) does \
         NOT strictly drop, so comp₁ is the ONLY component that can pay.  A \
         driver that never reaches this carries no evidence about comp₁.",
    ),
];

/// §21 — print the candidate duplication-insensitive tail scores.
fn print_tailcands(c: &Ctx, hg: &impl Fn(&str) -> u64) {
    use crate::tailcand::TAIL_CANDS;
    let fc = hg("TAILCAND_FIELD_CHECKED");
    let fc_lb = hg("TAILCAND_FIELD_CHECKED_load_bearing");
    println!(
        "    §21 CANDIDATE DUPLICATION-INSENSITIVE TAILS  (field transitions checked={fc}, load-bearing {fc_lb}):"
    );
    println!(
        "      {:<9} | {:>10} | {:>10} | {:>14} | {:>16} | {:>20}",
        "candidate", "TAIL_RISES", "LEX_VIOL", "FIELD_DROPS", "FIELD_FAILS(LB)", "verdict"
    );
    for name in TAIL_CANDS {
        let rises = hg(&format!("TAIL_RISES_{name}"));
        let lexv = hg(&format!("LEX_VIOL_{name}"));
        let drops = hg(&format!("FIELD_TAIL_DROPS_{name}"));
        let fails = hg(&format!("FIELD_TAIL_FAILS_{name}"));
        let fails_lb = hg(&format!("FIELD_TAIL_FAILS_{name}_load_bearing"));
        // (b) verdict: a genuine field Descends ⟺ it never fails to drop at a
        // field transition.  The control `sum` is expected to fail (that is the
        // whole problem); a winning candidate has FIELD_FAILS = 0.
        let verdict = if name == "sum" {
            "control"
        } else if fails == 0 && fc > 0 {
            "FIELD Descends ✓"
        } else if fails_lb == 0 && fails > 0 {
            "drops where needed"
        } else {
            "FAILS"
        };
        println!(
            "      {name:<9} | {rises:>10} | {lexv:>10} | {drops:>14} | {fails:>7}({fails_lb:>6}) | {verdict:>20}"
        );
    }
    // site attribution of the failures, for the two mass-fixing candidates.
    for name in ["setcard", "dmass", "max", "xmass"] {
        let fails = hg(&format!("FIELD_TAIL_FAILS_{name}"));
        if fails == 0 {
            continue;
        }
        println!(
            "      [{name}] FIELD_FAILS by site: adtAdtFields(promotion)={}  declSubAdtFields={}  baseAdtFields={}  consAdtFields={}  cons-only={}",
            hg(&format!("FTF_{name}_site_adtAdtFields")),
            hg(&format!("FTF_{name}_site_declSubAdtFields")),
            hg(&format!("FTF_{name}_site_baseAdtFields")),
            hg(&format!("FTF_{name}_site_consAdtFields")),
            hg(&format!("FTF_{name}_site_cons_only")),
        );
    }
    if !c.tail_wit.is_empty() {
        println!("      field-tail-fails witnesses (setcard/dmass, for hand-check):");
        for w in &c.tail_wit {
            println!("        {w}");
        }
    }
}

fn show(c: &Ctx, label: &str) {
    println!("--- {label} ---");
    println!("  transitions checked : {}", c.total);
    println!("  max run depth       : {}", c.max_depth);
    for (key, _) in TARGETS {
        let n = c.stats.cov.get(key).copied().unwrap_or(0);
        let d = c.cov_depth.get(key);
        match d {
            Some(d) if n > 0 => println!("  {key:45} : {n:>10}  (first at depth {d})"),
            _ => println!("  {key:45} : {n:>10}  NOT REACHED"),
        }
    }
    let v: Vec<(&str, usize)> = MEASURES.iter().map(|m| (*m, c.nviol(m))).collect();
    println!("  violations          : {v:?}");
    // §65.4/§65.5 — the twin and comp₁-load-bearingness counters.  These are
    // the decisive numbers for the Lean `DerivSkel` design.
    c.print_probes();
    // §65.5 decisive line, plus §9 field-case lemma check.
    let must = c.stats.comp1.get("comp1_must_pay").copied().unwrap_or(0);
    let sfail = c
        .stats
        .comp1
        .get("STRUCT_FAILED_TO_PAY")
        .copied()
        .unwrap_or(0);
    let ufail = c
        .stats
        .comp1
        .get("UNION_FAILED_TO_PAY")
        .copied()
        .unwrap_or(0);
    println!(
        "  comp1_must_pay={must}  STRUCT_FAILED_TO_PAY={sfail}  UNION_FAILED_TO_PAY={ufail}"
    );
    if must == 0 {
        println!("  ^ comp1_must_pay=0 => THIS DRIVER CARRIES NO EVIDENCE ABOUT comp₁ (§65.5)");
    }
    if !c.payfail.is_empty() {
        println!("  STRUCT_FAILED_TO_PAY examples (parent,child,(u0,u1),(s0,s1),(d0,d1),(m0,m1)):");
        for e in &c.payfail {
            println!("      {e:?}");
        }
    }
    // §9 — the field-case lemma predicate (H1)/(H2).
    let hg = |k: &str| c.stats.hcheck.get(k).copied().unwrap_or(0);
    if hg("gated_transitions") > 0 {
        println!(
            "  FIELD-CASE LEMMA (dedup_length_lt_of_subset):  gated_transitions={} (load-bearing {})",
            hg("gated_transitions"),
            hg("gated_load_bearing")
        );
        println!(
            "    H1_VIOLATIONS (new ⊄ old) = {}  (load-bearing {})",
            hg("H1_VIOLATIONS"),
            hg("H1_VIOLATIONS_load_bearing"),
        );
        println!(
            "    H2_WITNESS_MISSING (no consumed node vanished) = {}  (LOAD-BEARING {})",
            hg("H2_WITNESS_MISSING"),
            hg("H2_WITNESS_MISSING_load_bearing"),
        );
        println!(
            "    consumed nodes = {}:  witness free (A, no twin) = {}   witness tight (B, twin removed) = {}   cannot witness (C, twin survives) = {}",
            hg("consumed_nodes"),
            hg("witness_no_twin_A"),
            hg("witness_twin_removed_B"),
            hg("consumed_twin_survived_C"),
        );
        if hg("H1_VIOLATIONS") == 0 && hg("H2_WITNESS_MISSING_load_bearing") == 0 {
            println!(
                "    => the field-case strict drop is DISCHARGEABLE at every load-bearing gated transition reached"
            );
            if hg("consumed_twin_survived_C") > 0 {
                println!(
                    "       (note: {} consumed nodes individually retain a twin, but a sibling consumed node witnesses the drop — benign)",
                    hg("consumed_twin_survived_C")
                );
            }
        } else {
            println!("    => ⚠⚠ FIELD-CASE STRICT DROP REFUTED — see witnesses below");
        }
        // §16 — the EXTREMAL witness (maximal-skeleton-size node) the Lean field
        // case now selects.
        println!(
            "    EXTREMAL (max-size node dominates child): checked={} (load-bearing {})",
            hg("EXTREMAL_CHECKED"),
            hg("EXTREMAL_CHECKED_load_bearing")
        );
        println!(
            "      EXTREMAL_VIOLATIONS = {}  (LOAD-BEARING {})   [a maximal parent node survives into the child]",
            hg("EXTREMAL_VIOLATIONS"),
            hg("EXTREMAL_VIOLATIONS_load_bearing"),
        );
        println!(
            "      cross-check with dsize metric: EXTREMAL_dsize_VIOLATIONS = {} (LOAD-BEARING {})",
            hg("EXTREMAL_dsize_VIOLATIONS"),
            hg("EXTREMAL_dsize_VIOLATIONS_load_bearing"),
        );
        println!(
            "      witness distribution (of transitions where it holds): unique max = {}   tied max = {}   (max node consumed = {})",
            hg("extremal_max_unique"),
            hg("extremal_max_tied"),
            hg("extremal_max_all_consumed"),
        );
        if hg("EXTREMAL_VIOLATIONS_load_bearing") == 0 {
            println!("      => an extremal witness EXISTS at every load-bearing field transition reached (card_lt_of_forall_sizeOf_lt dischargeable)");
        } else {
            println!("      => ⚠⚠ EXTREMAL WITNESS MISSING at a load-bearing transition — the planned composeFuel field case CANNOT be discharged; see witnesses");
            if !c.extremal_lb.is_empty() {
                println!("      LOAD-BEARING extremal-violation witnesses (for hand-check):");
                for w in &c.extremal_lb {
                    println!("        {w}");
                }
            }
        }
        // §17 — the REFINED max-within-C witness.
        println!(
            "    MAX-WITHIN-C witness (m = argmax size over CONSUMED nodes): checked={} (load-bearing {})",
            hg("CONSUMED_MAX_CHECKED"),
            hg("CONSUMED_MAX_CHECKED_load_bearing")
        );
        println!(
            "      CONSUMED_MAX survives — ANY max-in-C node: {} (LB {})   ALL max-in-C nodes: {} (LB {})  [ALL = the canonical witness genuinely fails]",
            hg("CONSUMED_MAX_SURVIVES_ANY"),
            hg("CONSUMED_MAX_SURVIVES_ANY_load_bearing"),
            hg("CONSUMED_MAX_SURVIVES_ALL"),
            hg("CONSUMED_MAX_SURVIVES_ALL_load_bearing"),
        );
        println!(
            "      classification of surviving copies: pass-through(.subst)={}  built={}",
            hg("cmax_survivor_passthrough"),
            hg("cmax_survivor_built"),
        );
        println!(
            "      Q-A (§30.4) max-consumed pass-through carrier: promotion(adtAdt)={}  cons(consAdt)={}  base={}  declsub={}  unknown={}   (LB pass-throughs={})",
            hg("QA_maxpass_promotion"),
            hg("QA_maxpass_cons"),
            hg("QA_maxpass_base"),
            hg("QA_maxpass_declsub"),
            hg("QA_maxpass_unknown"),
            hg("QA_maxpass_load_bearing"),
        );
        println!(
            "      WEAKEST (∃ consumed node vanishes): fails at {} transitions (LB {})",
            hg("WEAKEST_no_consumed_vanishes"),
            hg("WEAKEST_no_consumed_vanishes_load_bearing"),
        );
        if hg("CONSUMED_MAX_SURVIVES_ALL_load_bearing") == 0 {
            println!("      => the max-within-C witness HOLDS at every load-bearing field transition reached (canonical witness dischargeable)");
        } else {
            println!("      => ⚠⚠ max-within-C witness FAILS at a load-bearing transition — see witnesses");
            for w in &c.cmax_lb {
                println!("        {w}");
            }
        }
        // §18 — pairwise disjointness of distinct chain elements' unfold-skeletons.
        println!(
            "    PAIRWISE disjointness (distinct chain elements share an unfold skeleton?):"
        );
        println!(
            "      per-STATE: checked={} violations={}   ({:.2}% of states)",
            hg("PAIRWISE_CHECKED"),
            hg("PAIRWISE_VIOLATIONS"),
            if hg("PAIRWISE_CHECKED") == 0 { 0.0 } else { 100.0 * hg("PAIRWISE_VIOLATIONS") as f64 / hg("PAIRWISE_CHECKED") as f64 },
        );
        println!(
            "      at FIELD transitions: checked={} (LB {})  violations={} (LB {})",
            hg("PAIRWISE_FIELD_CHECKED"),
            hg("PAIRWISE_FIELD_CHECKED_load_bearing"),
            hg("PAIRWISE_FIELD_VIOLATIONS"),
            hg("PAIRWISE_FIELD_VIOLATIONS_load_bearing"),
        );
        println!(
            "      (a) LOAD-BEARING max-within-C node in a DISTINCT element = {}   [decisive — what the proof needs]",
            hg("PAIRWISE_A_VIOLATIONS_load_bearing"),
        );
        println!(
            "      (b) LOAD-BEARING any consumed node in a distinct element   = {}",
            hg("PAIRWISE_B_VIOLATIONS_load_bearing"),
        );
        if hg("PAIRWISE_A_VIOLATIONS_load_bearing") == 0 {
            println!("      => (a) HOLDS: at every load-bearing field transition, the maximal consumed node lives in NO other element (pass-through structurally excluded)");
        } else {
            println!("      => ⚠⚠ (a) FAILS: the maximal consumed node shares an element — see witnesses");
            for w in &c.pairwise_lb {
                println!("        {w}");
            }
        }
        if !c.pairwise_state_wit.is_empty() {
            println!("      (probe validation — general pairwise violations do occur and are detected:)");
            for w in &c.pairwise_state_wit {
                println!("        {w}");
            }
        }
        // §19 — root disjointness (the compose entry point) and the element-kind
        // tabulation of where sharing occurs.
        println!(
            "    ROOT (initial glued 2-element chain) disjointness: checked={} violations={}",
            hg("ROOT_CHECKED"),
            hg("ROOT_PAIRWISE_VIOLATIONS"),
        );
        let kinds: Vec<(String, u64)> = c
            .stats
            .hcheck
            .iter()
            .filter(|(k, _)| k.starts_with("share_kinds_"))
            .map(|(k, v)| (k.clone(), *v))
            .collect();
        if !kinds.is_empty() {
            let parts: Vec<String> = kinds
                .iter()
                .map(|(k, v)| format!("{}={}", k.trim_start_matches("share_kinds_"), v))
                .collect();
            println!("      sharing element-kind pairs (§19c): {}", parts.join(" "));
        }
        println!(
            "      (§19b) tail at sharing field transitions: DROPS={}  FLAT/RISES(load-bearing)={}",
            hg("share_field_TAIL_DROPS"),
            hg("share_field_TAIL_FLAT_OR_RISES"),
        );
        for w in &c.field_share_wit {
            println!("        {w}");
        }
        // §26.7 — the Route 1 descent-invariant, measured at EVERY reachable
        // state: does any subst/declSub element's premise family carry a
        // base-header HEAD node held by another chain element?
        println!(
            "    §26.7 Route-1 invariant (S/D premise family ⊇ another element's base HEAD?):"
        );
        println!(
            "      states checked={}  with-load-bearing-config(≥1 B & ≥1 S/D)={}",
            hg("R1_CHECKED"),
            hg("R1_COVERED"),
        );
        println!(
            "      HEAD violations (§26.7 predicate)      : {}   (of which at ROOT/entry: {})",
            hg("R1_HEAD_VIOLATIONS"),
            hg("R1_ROOT_HEAD_VIOLATIONS"),
        );
        println!(
            "      ANY-base violations (S/D meets any base node, superset) : {}   (ROOT: {})",
            hg("R1_ANY_BASE_VIOLATIONS"),
            hg("R1_ROOT_ANY_BASE_VIOLATIONS"),
        );
        println!(
            "      ROOT/entry states checked={}  with-load-bearing-config={}",
            hg("R1_ROOT_CHECKED"),
            hg("R1_ROOT_COVERED"),
        );
        for w in &c.route1_wit {
            println!("        {w}");
        }
        // §26.7 preservation — which descents BREAK the invariant (parent ok,
        // child violates), and the full parent→child tally of violating states.
        let breaks: Vec<(String, u64)> = c
            .stats
            .hcheck
            .iter()
            .filter(|(k, _)| k.starts_with("R1BREAK_"))
            .map(|(k, v)| (k.trim_start_matches("R1BREAK_").to_string(), *v))
            .collect();
        println!(
            "      §26.7 PRESERVATION: descents that BREAK it (parent ok → child violates) = {}",
            hg("R1_BREAKING_DESCENTS")
        );
        println!(
            "      §26.7 AT LOAD-BEARING transitions (comp₁ must pay): parent-violates = {} / {} lb-transitions  (of which parents with load-bearing config ≥1B&≥1S/D: {})",
            hg("R1_LB_PARENT_VIOLATES"),
            hg("R1_LB_TRANSITIONS"),
            hg("R1_LB_PARENT_COVERED"),
        );
        if !breaks.is_empty() {
            let parts: Vec<String> = breaks.iter().map(|(k, v)| format!("{k}={v}")).collect();
            println!("        breaking descent kinds: {}", parts.join("  "));
        }
        for w in &c.route1_detail {
            println!("{w}");
        }
        // §81 INV-C / INV-C′ (field-descendable reachable chains).  §65.5 —
        // firing (CHECKED) count precedes violation count.
        println!("    §81 INV-C (field-descendable reachable chain holds a promotion?):");
        println!(
            "      field-descendable chains CHECKED={}  INV-C VIOLATIONS (holds a promotion)={}",
            hg("INVC_FD_CHECKED"),
            hg("INVC_VIOLATIONS"),
        );
        println!(
            "    §81 INV-D (`.cons`-endpoint reachable chain is promotion-free? — VISIBLE antecedent):"
        );
        println!(
            "      .cons-endpoint chains CHECKED={}  INV-D VIOLATIONS (holds a promotion)={}  [of which ALSO field-descendable={} (must be 0), .cons-ended-but-NOT-fd={}]",
            hg("INVD_CHECKED"),
            hg("INVD_VIOLATIONS"),
            hg("INVD_VIOL_ALSO_FIELD_DESCENDABLE"),
            hg("INVD_VIOL_NOT_FIELD_DESCENDABLE"),
        );
        for w in &c.invd_wit {
            println!("        {w}");
        }
        println!(
            "      nearest-true candidates:  X1 [.cons ∧ both-endpoints-ADT] CHECKED={} VIOL={}   X2 [.cons ∧ all-heads-ADT-ish] CHECKED={} VIOL={}",
            hg("INVD1_CHECKED"),
            hg("INVD1_VIOLATIONS"),
            hg("INVD2_CHECKED"),
            hg("INVD2_VIOLATIONS"),
        );
        println!(
            "      INV-C′ — of field-descendable chains holding a declSub (CHECKED={}), tail-RAISING declSub present={}   [probe validation: tail-raising declSub seen anywhere={} of {} declSub states]",
            hg("INVCP_FD_DECLSUB_CHECKED"),
            hg("INVCP_TAILRAISE_VIOLATIONS"),
            hg("DECLSUB_TAILRAISE_ANY_STATE"),
            hg("DECLSUB_ANY_STATE"),
        );
        println!(
            "      Q-INVC-2 — promotion-free field-descendable chains CHECKED={}  of which a subst holds a base HEAD (states)={}",
            hg("INVC_FD_PROMOFREE"),
            hg("QINVC2_STATES"),
        );
        println!(
            "        [cross-check] §26.7 head-violation states total={}  of which field-descendable={}",
            hg("R1_HEADVIOL_STATES"),
            hg("R1_HEADVIOL_STATES_field_descendable"),
        );
        // §88 Q-COCREATE — per promotion-creation site, is a promotion ever born
        // into an `AllAdtHeaded ∧ .cons`-ended child chain?  §65.5 — firing
        // (CHECKED) count precedes violation count, per site (not aggregated).
        println!("    §88 Q-COCREATE (promotion born into an AllAdtHeaded ∧ .cons chain?  per site):");
        let mut sites: Vec<String> = c
            .stats
            .hcheck
            .iter()
            .filter(|(k, _)| k.starts_with("COCREATE_") && k.ends_with("_CHECKED"))
            .map(|(k, _)| {
                k.trim_start_matches("COCREATE_")
                    .trim_end_matches("_CHECKED")
                    .to_string()
            })
            .collect();
        sites.sort();
        if sites.is_empty() {
            println!("      (no promotion-creation site exercised on this driver — NO EVIDENCE, §65.5)");
        }
        for site in &sites {
            println!(
                "      site {site:<16} CHECKED={:<9} VIOL(head-based)={:<6} VIOL(value-based)={}",
                hg(&format!("COCREATE_{site}_CHECKED")),
                hg(&format!("COCREATE_{site}_VIOL_head")),
                hg(&format!("COCREATE_{site}_VIOL_value")),
            );
        }
        for w in &c.cocreate_wit {
            println!("        {w}");
        }
        // §91 Q-NOWRAP — per birth site, does a `.subst`/`.declSub` over a
        // (bare or shape-wrapped) ADT ever get INTRODUCED?  §65.5 firing first.
        println!("    §91 Q-NOWRAP (a .subst/.declSub over a wrapped/bare ADT ever born?  per site):");
        let mut nsites: Vec<String> = c
            .stats
            .hcheck
            .iter()
            .filter(|(k, _)| k.starts_with("NOWRAP_") && k.ends_with("_CHECKED"))
            .map(|(k, _)| {
                k.trim_start_matches("NOWRAP_")
                    .trim_end_matches("_CHECKED")
                    .to_string()
            })
            .collect();
        nsites.sort();
        if nsites.is_empty() {
            println!("      (no .subst/.declSub birth site exercised on this driver — NO EVIDENCE, §65.5)");
        }
        for site in &nsites {
            println!(
                "      site {site:<16} CHECKED={:<9} VIOL_bare(promotion)={:<6} VIOL_WRAPPED-ADT={:<6} of-which-onto-FIELD-DESCENDABLE-child={}",
                hg(&format!("NOWRAP_{site}_CHECKED")),
                hg(&format!("NOWRAP_{site}_VIOL_bare")),
                hg(&format!("NOWRAP_{site}_VIOL_wrapped")),
                hg(&format!("NOWRAP_{site}_VIOL_ONFD")),
            );
        }
        // the wrapped-ADT shape/depth breakdown (the decisive numbers, if any).
        let mut wraps: Vec<(String, u64)> = c
            .stats
            .hcheck
            .iter()
            .filter(|(k, _)| k.starts_with("NOWRAP_") && k.contains("_wrap_"))
            .map(|(k, v)| (k.trim_start_matches("NOWRAP_").to_string(), *v))
            .collect();
        wraps.sort();
        if !wraps.is_empty() {
            let parts: Vec<String> = wraps.iter().map(|(k, v)| format!("{k}={v}")).collect();
            println!("        WRAPPED-ADT births by site/shape/depth: {}", parts.join("  "));
        }
        for w in &c.nowrap_wit {
            println!("        {w}");
        }
        // §92 Q-CONSSOURCE — on field-descendable promotion-holding chains, is
        // the promotion ever the maximal-consumed node?  (Search: 0 by INV-C —
        // no evidence, §65.5; the deliberate control is the real measurement.)
        println!(
            "    §92 Q-CONSSOURCE (promotion is the max-consumed node at a field descent?): CHECKED={} VIOLATIONS={}   [load-bearing: CHECKED={} VIOL={}]  (0 CHECKED ⇒ unreachable by INV-C, see deliberate control in `demos`)",
            hg("CONSSOURCE_CHECKED"),
            hg("CONSSOURCE_VIOLATIONS"),
            hg("CONSSOURCE_CHECKED_lb"),
            hg("CONSSOURCE_VIOLATIONS_lb"),
        );
        let carriers: Vec<(String, u64)> = c
            .stats
            .hcheck
            .iter()
            .filter(|(k, _)| k.starts_with("QINVC2_carrier_"))
            .map(|(k, v)| (k.trim_start_matches("QINVC2_carrier_").to_string(), *v))
            .collect();
        if !carriers.is_empty() {
            let parts: Vec<String> = carriers.iter().map(|(k, v)| format!("{k}={v}")).collect();
            println!("        Q-INVC-2 base-head carriers (pairs): {}", parts.join("  "));
        }
        // §30.4 — candidate S★: at a field transition with a tail-growing
        // element (promotion / declSub) present, does the STRUCTURAL comp₁
        // strictly drop?  §65.5 — firing (CHECKED) count precedes violations.
        println!("    §30.4 candidate S★ (tail-growing element present ⟹ comp₁ strictly drops):");
        println!(
            "      coverage: promotion present at ANY transition={}  (of which field-descent-with-no-consume={})  declSub present at ANY={}",
            hg("PROMO_PRESENT_ANY"),
            hg("PROMO_PRESENT_NO_CONSUME"),
            hg("DECLSUB_PRESENT_ANY"),
        );
        println!(
            "      S★ (promotion OR declSub) : CHECKED={} VIOLATIONS={}   [load-bearing: CHECKED={} VIOLATIONS={}]",
            hg("S_STAR_CHECKED"),
            hg("S_STAR_VIOLATIONS"),
            hg("S_STAR_CHECKED_lb"),
            hg("S_STAR_VIOLATIONS_lb"),
        );
        println!(
            "      Q-B promotion-only        : CHECKED={} VIOLATIONS={}   [load-bearing: CHECKED={} VIOLATIONS={}]",
            hg("S_STAR_PROMO_CHECKED"),
            hg("S_STAR_PROMO_VIOLATIONS"),
            hg("S_STAR_PROMO_CHECKED_lb"),
            hg("S_STAR_PROMO_VIOLATIONS_lb"),
        );
        println!(
            "      declSub-only              : CHECKED={} VIOLATIONS={}   [load-bearing: CHECKED={} VIOLATIONS={}]",
            hg("S_STAR_DECLSUB_CHECKED"),
            hg("S_STAR_DECLSUB_VIOLATIONS"),
            hg("S_STAR_DECLSUB_CHECKED_lb"),
            hg("S_STAR_DECLSUB_VIOLATIONS_lb"),
        );
        for w in &c.s_star_wit {
            println!("        {w}");
        }
        println!(
            "      BASELINE (control: field transition, NO tail-growing element): comp₁ flat {}/{} = {:.1}%  [vs S★ antecedent flat {}/{} = {:.1}%]",
            hg("S_STAR_BASELINE_comp1_flat"),
            hg("S_STAR_BASELINE_CHECKED"),
            100.0 * hg("S_STAR_BASELINE_comp1_flat") as f64 / hg("S_STAR_BASELINE_CHECKED").max(1) as f64,
            hg("S_STAR_VIOLATIONS"),
            hg("S_STAR_CHECKED"),
            100.0 * hg("S_STAR_VIOLATIONS") as f64 / hg("S_STAR_CHECKED").max(1) as f64,
        );
        println!(
            "      PROMOTION BIRTH (rationale test: child gains a promotion): CHECKED={} comp₁-flat={}  [field-only CHECKED={} flat={}]  [load-bearing CHECKED={} flat={}]",
            hg("PROMO_BIRTH_CHECKED"),
            hg("PROMO_BIRTH_comp1_flat"),
            hg("PROMO_BIRTH_field_CHECKED"),
            hg("PROMO_BIRTH_field_comp1_flat"),
            hg("PROMO_BIRTH_CHECKED_lb"),
            hg("PROMO_BIRTH_comp1_flat_lb"),
        );
        for w in &c.s_star_detail {
            println!("{w}");
        }
        // §21 — the candidate duplication-insensitive tails.
        print_tailcands(c, &hg);
        if !c.hwitness.is_empty() {
            println!("    witnesses:");
            for w in &c.hwitness {
                println!("      {w}");
            }
        }
    }
    println!("  all coverage counters:");
    for (k, v) in &c.stats.cov {
        println!("      {k:50} : {v}");
    }
    match c.union_ustruct_example {
        None => println!("  union == ustruct on every state reached"),
        Some((k, u, s)) => println!("  union != ustruct  FIRST AT: {k} union {u:?} ustruct {s:?}"),
    }
    if !c.declsub_witness.is_empty() {
        println!("  §59 laundering declSub witnesses reached by search:");
        for w in &c.declsub_witness {
            println!("      {w}");
        }
    }
    println!();
}

pub fn coverage(blocks_trials: usize, fg_trials: usize, main_trials: usize, cap: u32) {
    let seeds: Vec<u64> = (1..=20).collect();

    println!("=== §4 COVERAGE ===");
    println!();

    let mut c = Ctx::new();
    c.depth_cap = cap;
    c.hcheck = true;
    let s = c.driver_blocks(blocks_trials, &seeds, 2);
    println!("blocks: completed {} aborted {}", s.ok, s.bad);
    show(&c, &format!("blocks, {blocks_trials} trials x 20 seeds, cap {cap}"));

    let mut c = Ctx::new();
    c.depth_cap = cap;
    c.hcheck = true;
    let s = c.driver_fg(fg_trials, &seeds, 2);
    println!("fg: completed {} aborted {}", s.ok, s.bad);
    show(&c, &format!("fg, {fg_trials} trials x 20 seeds, cap {cap}"));

    let mseeds: Vec<u64> = (1..=40).collect();
    let mut c = Ctx::new();
    c.depth_cap = cap;
    c.hcheck = true;
    let s = c.driver_main(main_trials, 4, &mseeds, false);
    println!("main: completed {} aborted {}", s.ok, s.bad);
    show(&c, &format!("main, {main_trials} trials x 40 seeds, depth 4, cap {cap}"));

    let mut c = Ctx::new();
    c.depth_cap = cap;
    c.hcheck = true;
    let s = c.driver_main(main_trials, 5, &mseeds, true);
    println!("main(stress): completed {} aborted {}", s.ok, s.bad);
    show(
        &c,
        &format!("main STRESS, {main_trials} trials x 40 seeds, depth 5, cap {cap}"),
    );

    let mut c = Ctx::new();
    c.depth_cap = cap;
    c.hcheck = true;
    let s = c.driver_fgx(fg_trials, &seeds, 2);
    println!("fgx (EXTENDED generator, cons declared types): completed {} aborted {}", s.ok, s.bad);
    show(&c, &format!("fgx EXTENDED, {fg_trials} trials x 20 seeds, cap {cap}"));

    // -- generator reach: can the shapes even be built? ----------------------
    println!("=== generator reach diagnostics ===");
    generator_reach(main_trials.max(2000));

    // -- §21/§78 — the promotion+sharing configuration, built deliberately ----
    println!();
    println!("=== §21/§78 deliberate promotion+sharing check ===");
    let mut c = Ctx::new();
    if let Err(e) = c.demo_tail78(true) {
        println!("  demo_tail78 error: {e:?}");
    }
    println!();
    println!("=== §81 INV-C probe validation (deliberately placed) ===");
    println!();
    println!("=== §88 Q-COCREATE positive control (deliberately placed box-peel) ===");
    let mut c = Ctx::new();
    if let Err(e) = c.demo_cocreate_probe(true) {
        println!("  demo_cocreate_probe error: {e:?}");
    }
    println!();
    println!("=== §91 Q-NOWRAP positive control (deliberately placed wrapped-ADT birth) ===");
    let mut c = Ctx::new();
    if let Err(e) = c.demo_nowrap_probe(true) {
        println!("  demo_nowrap_probe error: {e:?}");
    }
    println!();
    println!("=== §92 Q-CONSSOURCE control (deliberate; INV-C makes it unreachable) ===");
    let mut c = Ctx::new();
    if let Err(e) = c.demo_conssource(true) {
        println!("  demo_conssource error: {e:?}");
    }
}

/// A `declSub` is born only in `children_FG`'s `mutb` case, from the declared
/// type `σ = &mut σ_p σ_c` — `("d", σ_c, σ_p, COV)`.  So the laundering shape
/// of §59 needs `σ_c` or `σ_p` to be a **`cons`**, and the both-folded shape of
/// §61 needs both to be `adt`s.  This measures how often `random_decl_type`
/// produces each.
fn generator_reach(n: usize) {
    let mut c = Ctx::new();
    let mut rng = Rng::new(12345);
    let mut counts = std::collections::BTreeMap::<&str, u64>::new();
    let mut pair = std::collections::BTreeMap::<String, u64>::new();
    for _ in 0..n {
        c.decl_set().unwrap();
        let tvs = vec![c.n_a0, c.n_a1];
        let p = c.random_decl_type(&mut rng, &tvs, 2).unwrap();
        let q = c.random_decl_type(&mut rng, &tvs, 2).unwrap();
        for v in [p, q] {
            *counts.entry(c.vals.tag(v).py()).or_insert(0) += 1;
        }
        *pair
            .entry(format!(
                "({}, {})",
                c.vals.tag(p).py(),
                c.vals.tag(q).py()
            ))
            .or_insert(0) += 1;
    }
    println!("random_decl_type top-level shapes over {} draws:", 2 * n);
    for (k, v) in &counts {
        println!("    {k:8} : {v}");
    }
    let cons = counts.get("cons").copied().unwrap_or(0);
    println!(
        "  'cons' produced by random_decl_type: {cons}  \
         -> the §59 laundering declSub is {} by this generator",
        if cons == 0 { "UNREACHABLE" } else { "reachable" }
    );
    let bothadt: u64 = pair
        .iter()
        .filter(|(k, _)| k.as_str() == "(adt, adt)")
        .map(|(_, v)| *v)
        .sum();
    println!(
        "  (adt, adt) declared mutable-borrow pairs: {bothadt} / {n}  \
         -> the §61 both-folded declSub is {} by this generator",
        if bothadt == 0 {
            "UNREACHABLE"
        } else {
            "reachable"
        }
    );
    let _ = Tag::Cons;
}
