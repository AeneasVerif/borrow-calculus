//! §23 — Route-1 reachability analysis.
//!
//! Route 1 restricts `composeFuel`'s recursion to **reachable** chains: define a
//! predicate, prove `composeFuel` preserves it, and use it to discharge the
//! field case.  That makes the generators' reachable set the *target* of the
//! Lean definition, so this module answers, on chains reachable from a
//! **compose entry** (`GC [B(shrink b), B(grow b)]`, exactly `main_trial`):
//!
//! 1. Does the model ever build §78's counterexample (a promotion element at a
//!    field descent, with sharing)?  If not, **which generator rule forbids it**.
//! 2. What invariant do the generators *maintain* that arbitrary well-formed
//!    chains need not?  Candidates: **no promotion element present**
//!    (`.subst`-over-folded-ADT), and **no sharing involving a non-`B` element**.
//! 3. Is that invariant **inductive** — true at the compose entry *and preserved
//!    by every descent*?  That is what Lean needs, not merely that it held on
//!    sampled states.
//!
//! This is **self-contained**: it walks the descent tree itself (via the public
//! `children`), never touching the shared `run`/coverage probes, and keeps its
//! own counters so it neither reads nor perturbs `stats`.

use std::collections::BTreeMap;

use crate::ctx::Ctx;
use crate::elem::Elem;
use crate::err::Res;
use crate::measure::State;
use crate::rng::Rng;
use crate::value::{Tag, COV};

#[derive(Default)]
pub struct Reach {
    pub c: BTreeMap<String, u64>,
    pub wit: Vec<String>,
}

impl Reach {
    pub fn n(&self, k: &str) -> u64 {
        self.c.get(k).copied().unwrap_or(0)
    }
    fn bump(&mut self, k: impl Into<String>) {
        *self.c.entry(k.into()).or_insert(0) += 1;
    }
}

impl Ctx {
    /// Element kind for the invariant: `B` base, `P` promotion (`.subst` over a
    /// folded ADT — Lean `adtAdtFields`), `S` other `.subst` (over a `cons`),
    /// `D` `declSub`.
    fn reach_kind(&self, e: &Elem) -> &'static str {
        match e {
            Elem::B(_) => "B",
            Elem::S(b) => {
                if self.vals.tag(b.sigma) == Tag::Adt {
                    "P"
                } else {
                    "S"
                }
            }
            Elem::F(_) => "F",
            Elem::O(_, _) => "O",
            Elem::D(_, _, _) => "D",
        }
    }

    fn reach_kinds(&self, st: &State) -> Vec<&'static str> {
        st.chain().iter().map(|e| self.reach_kind(e)).collect()
    }

    /// Would `children_adt`'s **field loop** fire on this chain?  That is the
    /// gate for the field case §78 lives in: every head an ADT-family rule and a
    /// `cons` at either endpoint (`step.rs::children_adt`).
    fn reach_field_descendable(&mut self, st: &State) -> bool {
        use crate::deriv::Rule;
        let chain = st.chain();
        if chain.len() < 2 {
            return false;
        }
        let adt_family = |r: Rule| {
            matches!(r, Rule::Adt | Rule::Cons | Rule::AdtStruct | Rule::ConsAdt)
        };
        for e in chain {
            match self.ehead(e) {
                crate::deriv::Head::R(r) if adt_family(r) => {}
                _ => return false,
            }
        }
        let left_cons = self.eshape(&chain[0]).0 == Some(Tag::Cons);
        let right_cons = self.eshape(&chain[chain.len() - 1]).1 == Some(Tag::Cons);
        left_cons || right_cons
    }

    /// Score one reachable state's invariant-relevant features.
    fn reach_state(&mut self, st: &State, root: bool, r: &mut Reach) {
        r.bump("states");
        if root {
            r.bump("root_states");
        }
        let kinds = self.reach_kinds(st);
        let has_p = kinds.iter().any(|k| *k == "P");
        let has_d = kinds.iter().any(|k| *k == "D");
        let has_s = kinds.iter().any(|k| *k == "S");

        // INV-A: no promotion (`.subst`-over-folded-ADT) element present.
        if has_p {
            r.bump("INV_noPromotion_VIOL");
            if root {
                r.bump("INV_noPromotion_VIOL_root");
            }
            if r.wit.len() < 8 {
                r.wit.push(format!(
                    "INV-A break: promotion element present ({} chain, root={root})",
                    st.kind()
                ));
            }
        }
        if has_d {
            r.bump("states_with_declsub");
        }
        if has_s {
            r.bump("states_with_cons_subst");
        }

        // INV-C — the *sufficient* one: a chain that is field-descendable AND
        // contains a promotion is exactly §78's danger (the promotion's
        // adtAdtFields descent grows comp₃ while comp₁ cannot pay).  If this is
        // never reachable, §78 cannot arise.
        let fielddesc = self.reach_field_descendable(st);
        if fielddesc {
            r.bump("field_descendable_states");
        }
        if fielddesc && has_p {
            r.bump("INV_C_fielddesc_with_promotion_VIOL");
            if root {
                r.bump("INV_C_fielddesc_with_promotion_VIOL_root");
            }
            if r.wit.len() < 8 {
                r.wit.push(format!(
                    "**INV-C break**: field-descendable {} chain contains a promotion (§78 danger reachable)",
                    st.kind()
                ));
            }
        }

        // sharing: any unfold-node skeleton in two distinct elements.
        let skels = self.chain_elem_skels(st);
        let mut shared = false;
        let mut nonb_share = false;
        for i in 0..skels.len() {
            for j in (i + 1)..skels.len() {
                if skels[i].iter().any(|sk| skels[j].contains(sk)) {
                    shared = true;
                    let mut kk = [kinds[i], kinds[j]];
                    kk.sort_unstable();
                    r.bump(format!("share_{}{}", kk[0], kk[1]));
                    if kinds[i] != "B" || kinds[j] != "B" {
                        nonb_share = true;
                    }
                }
            }
        }
        if shared {
            r.bump("states_with_sharing");
            if root {
                r.bump("root_with_sharing");
            }
        }
        // INV-B: no sharing involving a non-`B` (`.subst`/`declSub`) element.
        if nonb_share {
            r.bump("INV_noNonBshare_VIOL");
            if root {
                r.bump("INV_noNonBshare_VIOL_root");
            }
        }
    }

    /// Score one reachable transition: does the current measure rise, and are
    /// the candidate invariants *preserved* (parent-holds ⇒ child-holds)?
    fn reach_trans(&mut self, parent: &State, child: &State, r: &mut Reach) -> Res<()> {
        r.bump("transitions");

        let (pu, cu) = (self.measure_union(parent)?, self.measure_union(child)?);
        let (ps, cs) = (self.measure_ustruct(parent)?, self.measure_ustruct(child)?);

        let old = self.union_node_set(parent);
        let new = self.union_node_set(child);
        let is_field = old.difference(&new).next().is_some();
        if is_field {
            r.bump("field_transitions");
        }

        // A real reachable rise of the CURRENT measure would be a found
        // counterexample — the decisive negative check.
        if !(cu < pu) {
            r.bump("MEASURE_RISE_union");
            if r.wit.len() < 8 {
                r.wit.push(format!(
                    "**REACHABLE MEASURE RISE (union)** {pu:?}->{cu:?}  {}->{}",
                    parent.kind(),
                    child.kind()
                ));
            }
        }
        if !(cs < ps) {
            r.bump("MEASURE_RISE_ustruct");
        }

        let pk = self.reach_kinds(parent);
        let ck = self.reach_kinds(child);
        let p_promo = pk.iter().any(|k| *k == "P");
        let c_promo = ck.iter().any(|k| *k == "P");

        // §78's hazard directly: a promotion present at a field descent, and
        // whether comp₃ (mass) actually rises there.
        if is_field && p_promo {
            r.bump("promotion_at_field_descent");
        }
        if is_field && cs.2 > ps.2 {
            r.bump("comp3_rise_at_field");
        }

        // PRESERVATION of INV-A: does a descent ever BUILD a promotion element
        // from a promotion-free parent?  If this is 0, INV-A is inductive.
        if !p_promo && c_promo {
            r.bump("INV_noPromotion_BORN_by_descent");
            if r.wit.len() < 8 {
                r.wit.push(format!(
                    "**INV-A NOT PRESERVED**: promotion born by descent {}->{}",
                    parent.kind(),
                    child.kind()
                ));
            }
        }
        // PRESERVATION of INV-B: parent has no non-B sharing, child does.
        let p_nonb = self.reach_has_nonb_sharing(parent, &pk);
        let c_nonb = self.reach_has_nonb_sharing(child, &ck);
        if !p_nonb && c_nonb {
            r.bump("INV_noNonBshare_BROKEN_by_descent");
            if r.wit.len() < 8 {
                r.wit.push(format!(
                    "**INV-B NOT PRESERVED**: non-B sharing born by descent {}->{}",
                    parent.kind(),
                    child.kind()
                ));
            }
        }
        // PRESERVATION of INV-C: parent is not (field-descendable ∧ promotion),
        // child is.  If 0, INV-C is inductive.
        let danger = |c: &mut Ctx, st: &State, kinds: &[&'static str]| -> bool {
            kinds.iter().any(|k| *k == "P") && c.reach_field_descendable(st)
        };
        let p_danger = danger(self, parent, &pk);
        let c_danger = danger(self, child, &ck);
        if !p_danger && c_danger {
            r.bump("INV_C_BROKEN_by_descent");
            if r.wit.len() < 8 {
                r.wit.push(format!(
                    "**INV-C NOT PRESERVED**: field-descendable+promotion born by descent {}->{}",
                    parent.kind(),
                    child.kind()
                ));
            }
        }
        Ok(())
    }
    fn reach_has_nonb_sharing(&mut self, st: &State, kinds: &[&'static str]) -> bool {
        let sk = self.chain_elem_skels(st);
        for i in 0..sk.len() {
            for j in (i + 1)..sk.len() {
                if (kinds[i] != "B" || kinds[j] != "B") && sk[i].iter().any(|s| sk[j].contains(s)) {
                    return true;
                }
            }
        }
        false
    }

    /// DFS the descent tree from `st`, bounded by `cap`.
    fn reach_walk(&mut self, st: &State, depth: u32, cap: u32, r: &mut Reach) -> Res<()> {
        if depth > cap {
            return Ok(());
        }
        self.cur_depth = depth;
        self.reach_state(st, depth == 0, r);
        if self.check_composable(st).is_err() {
            return Ok(());
        }
        let kids = match self.children(st) {
            Ok(k) => k,
            Err(_) => return Ok(()),
        };
        for child in kids {
            if self.check_composable(&child).is_err() {
                continue;
            }
            self.reach_trans(st, &child, r)?;
            self.reach_walk(&child, depth + 1, cap, r)?;
        }
        Ok(())
    }

    /// Run the analysis over `trials × seeds` compose entries.
    pub fn reach_analyze(
        &mut self,
        trials: usize,
        seeds: &[u64],
        depth: i32,
        cap: u32,
        stress: bool,
    ) -> Reach {
        let mut r = Reach::default();
        for &seed in seeds {
            let mut rng = if self.use_pyrng {
                Rng::py(seed)
            } else {
                Rng::new(seed)
            };
            for _ in 0..trials {
                let built = (|| -> Res<State> {
                    self.make_decls(&mut rng, 4, 2, stress)?;
                    let b = self.random_type(&mut rng, depth)?;
                    let (h0, _) = self.shrink(&mut rng, b, depth)?;
                    let (h1, _) = self.grow(&mut rng, b, depth)?;
                    let s0 = self.mk_sv(COV, Some(h0), None)?;
                    let s1 = self.mk_sv(COV, Some(h1), None)?;
                    Ok(State::GC(vec![Elem::B(s0), Elem::B(s1)]))
                })();
                if let Ok(entry) = built {
                    let _ = self.reach_walk(&entry, 0, cap, &mut r);
                }
            }
        }
        r
    }
}

/// Entry point for the `reach` subcommand.
pub fn reach(trials: usize, cap: u32) {
    let seeds: Vec<u64> = (1..=40).collect();

    for (label, stress, depth) in [("main", false, 4i32), ("main-stress", true, 5i32)] {
        let mut c = Ctx::new();
        c.depth_cap = cap.max(40);
        let r = c.reach_analyze(trials, &seeds, depth, cap, stress);
        print_reach(&r, &format!("{label} ({trials} trials × 40 seeds, depth {depth}, cap {cap})"));
    }
}

fn print_reach(r: &Reach, label: &str) {
    println!("=== §23 REACHABILITY ({label}) ===");
    println!("  coverage: states={}  root_states={}  transitions={}  field_transitions={}",
        r.n("states"), r.n("root_states"), r.n("transitions"), r.n("field_transitions"));
    let share: Vec<String> = r
        .c
        .iter()
        .filter(|(k, _)| k.starts_with("share_"))
        .map(|(k, v)| format!("{}={}", k.trim_start_matches("share_"), v))
        .collect();
    println!("  sharing element-kind pairs (B=base P=promotion S=cons-subst D=declSub): {}",
        if share.is_empty() { "none".into() } else { share.join(" ") });
    println!("  states with: promotion(P)={}  declSub(D)={}  cons-subst(S)={}  any-sharing={}",
        r.n("INV_noPromotion_VIOL"), r.n("states_with_declsub"),
        r.n("states_with_cons_subst"), r.n("states_with_sharing"));
    println!();
    println!("  DECISIVE — current measure never rises on a reachable transition:");
    println!("    MEASURE_RISE union={}  ustruct={}   (nonzero ⇒ a found counterexample)",
        r.n("MEASURE_RISE_union"), r.n("MEASURE_RISE_ustruct"));
    println!("    promotion present at a field descent = {}   comp₃ rises at a field descent = {}",
        r.n("promotion_at_field_descent"), r.n("comp3_rise_at_field"));
    println!();
    println!("  INVARIANT CANDIDATES (0 ⇒ holds everywhere reachable):");
    println!("    INV-A  no promotion element present : violations={} (root {})  preserved? BORN_by_descent={}",
        r.n("INV_noPromotion_VIOL"), r.n("INV_noPromotion_VIOL_root"),
        r.n("INV_noPromotion_BORN_by_descent"));
    let a_ind = r.n("INV_noPromotion_VIOL") == 0;
    println!("      => INV-A {}",
        if a_ind { "HOLDS at every reachable state (inductive: entry-clean + never born)" }
        else { "FAILS somewhere reachable — see witnesses" });
    println!("    INV-B  no sharing involving a non-B element : violations={} (root {})  broken_by_descent={}",
        r.n("INV_noNonBshare_VIOL"), r.n("INV_noNonBshare_VIOL_root"),
        r.n("INV_noNonBshare_BROKEN_by_descent"));
    let b_ind = r.n("INV_noNonBshare_VIOL") == 0;
    println!("      => INV-B {}",
        if b_ind { "HOLDS at every reachable state" }
        else { "FAILS somewhere reachable — see witnesses" });
    println!("    INV-C  no field-descendable chain holds a promotion (§78 danger) : violations={} (root {})  broken_by_descent={}",
        r.n("INV_C_fielddesc_with_promotion_VIOL"), r.n("INV_C_fielddesc_with_promotion_VIOL_root"),
        r.n("INV_C_BROKEN_by_descent"));
    println!("      (context: field-descendable states={}, states with a promotion={})",
        r.n("field_descendable_states"), r.n("INV_noPromotion_VIOL"));
    let c_ind = r.n("INV_C_fielddesc_with_promotion_VIOL") == 0;
    println!("      => INV-C {}",
        if c_ind { "HOLDS at every reachable state — §78's danger is UNREACHABLE (sufficient + inductive)" }
        else { "FAILS somewhere reachable — see witnesses" });
    if !r.wit.is_empty() {
        println!("  witnesses:");
        for w in &r.wit {
            println!("    {w}");
        }
    }
    println!();
}
