//! The driver: `check_composable`, `run`, and the reporting.
//!
//! Port of `genchain_model_v2.py` lines 2385-2470 and the `main*` functions.

use crate::ctx::{bump, Ctx, Viol, MEASURES};
use crate::elem::Elem;
use crate::err::{Err, Res};
use crate::measure::{State, M};

impl Ctx {
    /// `check_composable`: reject states the generator built with mismatched
    /// endpoints.  Python lines 2415-2432.
    pub fn check_composable(&mut self, st: &State) -> Res<()> {
        let chain: Vec<Elem> = st.chain().to_vec();
        for w in chain.windows(2) {
            let rx = self.right_end(&w[0]);
            let ly = self.left_end(&w[1]);
            if let (Some(rx), Some(ly)) = (rx, ly) {
                if rx != ly {
                    return Err(Err::NotComposable("chain"));
                }
            }
        }
        if let State::F(_, hb) = st {
            if let Some(Elem::B(s)) = chain.last() {
                let r = self.sv_right(*s);
                let a = self.d(*hb).a;
                if let (Some(r), Some(a)) = (r, a) {
                    if r != a {
                        return Err(Err::NotComposable("F endpoint"));
                    }
                }
            }
        }
        Ok(())
    }

    /// `run` — Python lines 2435-2452.
    ///
    /// The ordering is load-bearing and is preserved verbatim: `children` is
    /// enumerated after the parent is scored, and each child is
    /// `check_composable`-checked **before** being scored.  The Python comment
    /// records that 6.4 % of transitions were being scored before the check was
    /// moved here.
    pub fn run(&mut self, st: &State, depth: u32) -> Res<()> {
        bump(&mut self.stats.kinds, st.kind());
        if depth > self.depth_cap {
            return Err(Err::Recursion);
        }
        if depth > self.max_depth {
            self.max_depth = depth;
        }
        self.cur_depth = depth;
        self.check_composable(st)?;
        let mut ms: [M; 9] = [(0, 0, 0); 9];
        for (i, name) in MEASURES.iter().enumerate() {
            ms[i] = self.measure(name, st)?;
        }
        // §4 / the supervisor's Lean design question: does object identity ever
        // distinguish two structurally equal unfold nodes in a state the model
        // actually reaches?  `ustruct <= union` always; a strict inequality is
        // a state where `List.dedup` with `Classical.decEq` would *not*
        // reproduce `union`.
        if ms[7].0 != ms[8].0 {
            self.cov_hit("union != ustruct (identity vs structure)");
            if self.union_ustruct_example.is_none() {
                self.union_ustruct_example = Some((st.kind(), ms[7], ms[8]));
            }
        }
        // §65.4 — the twin probe.  `union` identifies unfolding nodes by object
        // identity, `ustruct` structurally; they differ only when a state holds
        // structurally-identical but separately-built "twins".  `ustruct <=
        // union` always, so `u - s >= 0`.
        {
            let u = ms[7].0;
            let s = ms[8].0;
            bump(&mut self.stats.twin, "states");
            if u != s {
                bump(&mut self.stats.twin, "differ");
                bump(&mut self.stats.twin, format!("delta{}", u - s));
                if self.twins.len() < 5 {
                    self.twins.push((st.kind(), u, s));
                }
            }
        }
        if self.hcheck {
            self.pairwise_probe(st);
            self.route1_probe(st);
        }
        let kids = self.children(st)?;
        // ⚠ captured **immediately**, before any probe below can call
        // `children` again and clobber the flag.
        let is_norm = self.norm_step;
        for child in kids {
            match self.check_composable(&child) {
                Err(Err::NotComposable(why)) => {
                    bump(
                        &mut self.stats.skipreason,
                        format!("('{}', '{}', '{}')", st.kind(), child.kind(), why),
                    );
                    // a state no derivation could be: scoring it would attribute
                    // a violation to the measure that belongs to the transition
                    // system.
                    bump(&mut self.stats.skipped, st.kind());
                    continue;
                }
                Err(e) => return Err(e),
                Ok(()) => {}
            }
            self.total += 1;
            // ⚠⚠ **§45: a normalisation rewrite is not a Lean obligation.**
            // `composeFuel` matches on `normaliseFullFlip`'s result; only the
            // seventeen arm closures appear in `decreasing_by`.  Scoring
            // normalisation against the composition measure manufactured 114
            // `union`/`ustruct` "violations" on `flip → no-flip` steps that
            // `pushFlip?` is *designed* to tie on (only `flipCount` drops).
            let mut cm: [M; 9] = [(0, 0, 0); 9];
            for (i, name) in MEASURES.iter().enumerate() {
                let m2 = self.measure(name, &child)?;
                cm[i] = m2;
                // Python: `if not m2 < ms[k]` (`genchain_model_v2.py:2449`).
                // `M` is a total order, so this is the same test.
                if m2 >= ms[i] && !is_norm {
                    // §44.4 diagnostic: does the violating transition involve a
                    // `Gen.flip`?  Before §40 no measured chain contained one,
                    // so a violation on a flip-bearing chain is a transition the
                    // model **could not previously reach** — which would mean
                    // the measure was passing vacuously, not soundly.
                    let pf = st.chain().iter().any(|e| matches!(e, Elem::F(_)));
                    let cf = child.chain().iter().any(|e| matches!(e, Elem::F(_)));
                    bump(
                        &mut self.stats.skipped,
                        format!(
                            "VIOL {name} parentflip={pf} childflip={cf}"
                        ),
                    );
                    self.viol.entry(name).or_default().push(Viol {
                        pk: st.kind(),
                        pm: ms[i],
                        ck: child.kind(),
                        cm: m2,
                    });
                }
            }
            self.comp1_probe(st, &ms, &child, &cm);
            if self.hcheck {
                // The field-case lemma needs comp₁ to drop only where the tail
                // `(comp₂,comp₃)` does not — the load-bearing transitions.
                let lb = !((cm[7].1, cm[7].2) < (ms[7].1, ms[7].2));
                self.hcheck_probe(st, &child, &ms, &cm, lb);
                self.tailcand_probe(st, &child, ms[8].0, cm[8].0, lb);
                self.route1_descent_probe(st, &child, lb);
                self.cocreate_probe(st, &child);
                self.nowrap_probe(st, &child);
                self.conssource_probe(st, &child, lb);
            }
            self.run(&child, depth + 1)?;
        }
        Ok(())
    }

    /// §65.5 — does collapsing twins ever destroy a `comp₁` drop, and is
    /// `comp₁` ever the only component that can pay?  Port of the Python
    /// `comp1_probe` (`genchain_model_v2.py`).  `ms[7]`/`cm[7]` are the `union`
    /// triples `(comp₁, decl, mass)`, `ms[8]`/`cm[8]` the `ustruct` triples; the
    /// decl/mass halves are the same for every measure, so they *are*
    /// `_decl_mass`.
    fn comp1_probe(&mut self, _st: &State, ms: &[M; 9], child: &State, cm: &[M; 9]) {
        let (u0, d0, m0) = ms[7];
        let s0 = ms[8].0;
        let (u1, d1, m1) = cm[7];
        let s1 = cm[8].0;
        bump(&mut self.stats.comp1, "transitions");
        if u1 < u0 {
            bump(&mut self.stats.comp1, "union_drops");
            if !(s1 < s0) {
                bump(&mut self.stats.comp1, "STRUCT_LOST_THE_DROP");
                if self.losses.len() < 8 {
                    self.losses
                        .push((_st.kind(), child.kind(), (u0, u1), (s0, s1)));
                }
            }
        }
        if s1 < s0 {
            bump(&mut self.stats.comp1, "struct_drops");
            if !(u1 < u0) {
                bump(&mut self.stats.comp1, "struct_drops_more");
            }
        }
        // The decisive case: the tail `(comp₂, comp₃)` does **not** strictly
        // decrease lexicographically, so `comp₁` is the *only* component that
        // can pay — block entry and the field case.  If the structural `comp₁`
        // ever fails to drop here, `DerivSkel` needs a discriminator.
        if !((d1, m1) < (d0, m0)) {
            bump(&mut self.stats.comp1, "comp1_must_pay");
            self.cov_hit("comp₁ load-bearing (comp1_must_pay > 0)");
            if !(u1 < u0) {
                bump(&mut self.stats.comp1, "UNION_FAILED_TO_PAY");
            }
            if !(s1 < s0) {
                bump(&mut self.stats.comp1, "STRUCT_FAILED_TO_PAY");
                if self.payfail.len() < 8 {
                    self.payfail.push((
                        _st.kind(),
                        child.kind(),
                        (u0, u1),
                        (s0, s1),
                        (d0, d1),
                        (m0, m1),
                    ));
                }
            }
        }
    }

    /// §9 — the **exact** predicate the Lean field case will discharge with
    /// `DerivSkel.dedup_length_lt_of_subset` (per §5.3/§6.5 and the lemma
    /// signature in `report-nodes-gate-agent.md`:
    /// `(h : l ⊆ l') (hx : x ∈ l') (hnx : x ∉ l) → card l < card l'`).
    ///
    /// Here `l = child.nodes`, `l' = parent.nodes`, both as skeleton sets.
    /// The gate is "an unfolding node is consumed" — `nodes` only ever holds
    /// `ConsAdt`/`AdtStruct` nodes, so the object-identity node set *is* the set
    /// of consumable unfolding nodes, and `consumed = parent ∖ child`.
    ///
    /// * **(H1)** `l ⊆ l'`: the child's skeleton set ⊆ the parent's.
    /// * **(H2)** a witness `x ∈ l' ∖ l` exists.  Key fact: any node in
    ///   `parent ∖ child` is a *consumed* node, and its skeleton is a valid
    ///   witness **iff** it is absent from the child.  So a witness exists iff
    ///   **some** consumed node's skeleton vanished — and then the Lean proof's
    ///   natural choice (the consumed node's skeleton) *is* that witness.  There
    ///   is therefore no gap between "a witness exists" and "the consumed node
    ///   can be the witness": the only refutation is a load-bearing transition
    ///   where **no** consumed node vanished, i.e. the structural `card` did not
    ///   drop — which is exactly `STRUCT_FAILED_TO_PAY` at the skeleton level.
    ///
    /// The A/B split among vanished consumed nodes answers "how tight": class A
    /// = the witness had no twin at all; class B = a twin existed in the parent
    /// but every copy was removed (the interesting, tight case).  Class C =
    /// consumed nodes whose skeleton survived; benign, since a sibling consumed
    /// node witnesses the drop.
    fn hcheck_probe(&mut self, st: &State, child: &State, ms: &[M; 9], cm: &[M; 9], lb: bool) {
        use crate::deriv::{DId, SkelId};
        use std::collections::{HashMap, HashSet};

        let old_obj = self.union_node_set(st);
        let new_obj = self.union_node_set(child);
        let consumed: Vec<DId> = old_obj.difference(&new_obj).copied().collect();
        if consumed.is_empty() {
            return; // gate: no unfolding node consumed at this transition
        }
        bump(&mut self.stats.hcheck, "gated_transitions");
        if lb {
            bump(&mut self.stats.hcheck, "gated_load_bearing");
        }

        // skeleton multiset of the parent (multiplicity) and set of the child.
        let mut old_skel: HashMap<SkelId, u32> = HashMap::new();
        for &d in &old_obj {
            let sk = self.canon(d);
            *old_skel.entry(sk).or_insert(0) += 1;
        }
        let mut new_skel: HashSet<SkelId> = HashSet::new();
        for &d in &new_obj {
            let sk = self.canon(d);
            new_skel.insert(sk);
        }

        // (H1) new ⊆ old, as skeleton sets.
        let h1_bad: Vec<SkelId> = new_skel
            .iter()
            .filter(|sk| !old_skel.contains_key(sk))
            .copied()
            .collect();
        if !h1_bad.is_empty() {
            bump(&mut self.stats.hcheck, "H1_VIOLATIONS");
            if lb {
                bump(&mut self.stats.hcheck, "H1_VIOLATIONS_load_bearing");
            }
            if self.hwitness.len() < 8 {
                self.hwitness.push(format!(
                    "H1 VIOLATION  {} union{:?}/ustruct{:?} -> {} union{:?}/ustruct{:?}  \
                     {} child skeletons not in parent",
                    st.kind(), ms[7], ms[8], child.kind(), cm[7], cm[8], h1_bad.len()
                ));
            }
        }

        // (H2) per consumed node: did its skeleton vanish from the child?
        let mut any_vanished = false;
        let mut c_example: Option<DId> = None;
        for &d in &consumed {
            let sk = self.canon(d);
            bump(&mut self.stats.hcheck, "consumed_nodes");
            if new_skel.contains(&sk) {
                // class C — a structural twin survives: this node cannot be the
                // witness, but a sibling consumed node may be.
                bump(&mut self.stats.hcheck, "consumed_twin_survived_C");
                c_example.get_or_insert(d);
            } else {
                any_vanished = true;
                if old_skel.get(&sk).copied().unwrap_or(0) >= 2 {
                    // class B — a twin existed in the parent but every copy was
                    // removed: the witness is valid and it was *tight*.
                    bump(&mut self.stats.hcheck, "witness_twin_removed_B");
                } else {
                    // class A — the witness had no twin at all: free.
                    bump(&mut self.stats.hcheck, "witness_no_twin_A");
                }
            }
        }
        // The decisive test: a load-bearing transition where NO consumed node
        // vanished has no witness for `dedup_length_lt_of_subset` — the field
        // case's strict drop would be unprovable there.  (Equivalent to
        // `STRUCT_FAILED_TO_PAY` at the skeleton level, given H1.)
        if !any_vanished {
            bump(&mut self.stats.hcheck, "H2_WITNESS_MISSING");
            if lb {
                bump(&mut self.stats.hcheck, "H2_WITNESS_MISSING_load_bearing");
            }
            if self.hwitness.len() < 8 {
                let node = c_example.map(|d| self.fmt_dnode(d)).unwrap_or_default();
                self.hwitness.push(format!(
                    "H2 WITNESS MISSING{}  {} union{:?}/ustruct{:?} -> {} union{:?}/ustruct{:?}  \
                     NO consumed node's skeleton vanished (e.g. [{}])",
                    if lb { " (LOAD-BEARING)" } else { "" },
                    st.kind(), ms[7], ms[8], child.kind(), cm[7], cm[8], node
                ));
            }
        }

        // §16 — the EXTREMAL witness the Lean field case now uses: a parent node
        // `x` of **maximal skeleton size** that strictly dominates every child
        // node — `∃ x ∈ parent.nodes, ∀ y ∈ child.nodes, size(y) < size(x)`.
        // Given H1 (child skeletons ⊆ parent skeletons, so `child_max ≤
        // max_p`), this holds iff the maximum-size skeleton does NOT survive
        // into the child; a violation is a field transition where a maximal
        // node survives, and `card_lt_of_forall_sizeOf_lt` cannot be applied.
        {
            bump(&mut self.stats.hcheck, "EXTREMAL_CHECKED");
            if lb {
                bump(&mut self.stats.hcheck, "EXTREMAL_CHECKED_load_bearing");
            }
            let mut max_p = 0u32;
            let mut argmax: Vec<DId> = Vec::new();
            for &d in &old_obj {
                let s = self.skel_size(d);
                match s.cmp(&max_p) {
                    std::cmp::Ordering::Greater => {
                        max_p = s;
                        argmax.clear();
                        argmax.push(d);
                    }
                    std::cmp::Ordering::Equal => argmax.push(d),
                    std::cmp::Ordering::Less => {}
                }
            }
            let mut child_max = 0u32;
            for &d in &new_obj {
                let s = self.skel_size(d);
                if s > child_max {
                    child_max = s;
                }
            }
            let p_nonempty = !old_obj.is_empty();
            let holds = p_nonempty && (new_obj.is_empty() || child_max < max_p);
            // Cross-check with a SECOND, independent structural size (`dsize`:
            // pure derivation-node count, endpoint values ignored) — if the
            // load-bearing violation survives both metrics it is not a
            // size-weighting artefact.
            {
                let max_p2 = old_obj.iter().map(|&d| self.dsize(d)).max().unwrap_or(0);
                let child_max2 = new_obj.iter().map(|&d| self.dsize(d)).max().unwrap_or(0);
                let holds2 = p_nonempty && (new_obj.is_empty() || child_max2 < max_p2);
                if !holds2 {
                    bump(&mut self.stats.hcheck, "EXTREMAL_dsize_VIOLATIONS");
                    if lb {
                        bump(&mut self.stats.hcheck, "EXTREMAL_dsize_VIOLATIONS_load_bearing");
                    }
                }
            }
            if holds {
                let consumed_set: HashSet<DId> = consumed.iter().copied().collect();
                if argmax.len() == 1 {
                    bump(&mut self.stats.hcheck, "extremal_max_unique");
                } else {
                    bump(&mut self.stats.hcheck, "extremal_max_tied");
                }
                // when the predicate holds, every maximal node is necessarily
                // consumed (a survivor would give child_max == max_p); confirm.
                if argmax.iter().all(|d| consumed_set.contains(d)) {
                    bump(&mut self.stats.hcheck, "extremal_max_all_consumed");
                }
            } else {
                bump(&mut self.stats.hcheck, "EXTREMAL_VIOLATIONS");
                if lb {
                    bump(&mut self.stats.hcheck, "EXTREMAL_VIOLATIONS_load_bearing");
                    if self.extremal_lb.len() < 12 {
                        // the surviving maximal node(s)
                        let surv: Vec<DId> =
                            new_obj.iter().copied().filter(|&d| self.skel_size(d) >= max_p).collect();
                        let survd = surv.first().map(|&d| self.fmt_dnode(d)).unwrap_or_default();
                        // the consumed nodes and their sizes
                        let mut cons: Vec<String> = consumed
                            .iter()
                            .map(|&d| format!("size {} [{}]", self.skel_size(d), self.fmt_dnode(d)))
                            .collect();
                        cons.sort();
                        let max_consumed = consumed.iter().map(|&d| self.skel_size(d)).max().unwrap_or(0);
                        self.extremal_lb.push(format!(
                            "LOAD-BEARING EXTREMAL VIOLATION  {} u{:?}/s{:?} -> {} u{:?}/s{:?}\n\
                             \x20      maxParent={max_p} maxChild={child_max} maxConsumed={max_consumed}\n\
                             \x20      surviving max node: size {max_p} [{survd}]\n\
                             \x20      consumed nodes: {}",
                            st.kind(), ms[7], ms[8], child.kind(), cm[7], cm[8],
                            cons.join(" ; ")
                        ));
                    }
                }
                if self.hwitness.len() < 8 {
                    let surv = new_obj.iter().copied().find(|&d| self.skel_size(d) >= max_p);
                    let node = surv.map(|d| self.fmt_dnode(d)).unwrap_or_default();
                    self.hwitness.push(format!(
                        "EXTREMAL VIOLATION{}  {} union{:?}/ustruct{:?} -> {} union{:?}/ustruct{:?}  \
                         maxParent={} maxChild={} (a max-size node survives, e.g. [{}])",
                        if lb { " (LOAD-BEARING)" } else { "" },
                        st.kind(), ms[7], ms[8], child.kind(), cm[7], cm[8], max_p, child_max, node
                    ));
                }
            }
        }

        // §17 — the REFINED witness: maximise skeleton size over the **consumed**
        // set `C` only, and ask whether that node's skeleton survives into the
        // child.  If it never does, `m = argmax_{C} size` is a canonical,
        // computable witness for `dedup_length_lt_of_subset` that defeats both
        // dead ends (§16's surviving global-max is not in `C`; §68.2's twin of
        // `m` would sit strictly inside a consumed node and be strictly smaller).
        // The known gap (§64.2 obstruction 2): a `.subst` element passes its
        // nodes through **unchanged**, so a twin of `m` in an untouched element
        // survives at *equal* size without being inside anything consumed.
        {
            bump(&mut self.stats.hcheck, "CONSUMED_MAX_CHECKED");
            if lb {
                bump(&mut self.stats.hcheck, "CONSUMED_MAX_CHECKED_load_bearing");
            }
            // sizes and skeletons of the consumed nodes
            let cinfo: Vec<(DId, u32, SkelId)> =
                consumed.iter().map(|&d| (d, self.skel_size(d), self.canon(d))).collect();
            let max_c = cinfo.iter().map(|x| x.1).max().unwrap_or(0);
            let max_nodes: Vec<&(DId, u32, SkelId)> = cinfo.iter().filter(|x| x.1 == max_c).collect();
            let any_survive = max_nodes.iter().any(|x| new_skel.contains(&x.2));
            let all_survive = !max_nodes.is_empty() && max_nodes.iter().all(|x| new_skel.contains(&x.2));
            let some_consumed_vanishes = cinfo.iter().any(|x| !new_skel.contains(&x.2));

            if any_survive {
                bump(&mut self.stats.hcheck, "CONSUMED_MAX_SURVIVES_ANY");
                if lb {
                    bump(&mut self.stats.hcheck, "CONSUMED_MAX_SURVIVES_ANY_load_bearing");
                }
            }
            if all_survive {
                // DECISIVE: no maximal-within-C node vanishes — the canonical
                // max-within-C witness fails at this transition.
                bump(&mut self.stats.hcheck, "CONSUMED_MAX_SURVIVES_ALL");
                if lb {
                    bump(&mut self.stats.hcheck, "CONSUMED_MAX_SURVIVES_ALL_load_bearing");
                }
                // classify the surviving copy: pass-through (same obj-node in
                // parent — the `.subst` mechanism) or newly built.
                let mut child_by_skel: HashMap<SkelId, Vec<DId>> = HashMap::new();
                for &d in &new_obj {
                    let sk = self.canon(d);
                    child_by_skel.entry(sk).or_default().push(d);
                }
                let mut passthrough = false;
                let mut built = false;
                for m in &max_nodes {
                    if let Some(survs) = child_by_skel.get(&m.2) {
                        if survs.iter().any(|d| old_obj.contains(d)) {
                            passthrough = true;
                            // Q-A (§30.4): classify WHICH parent element passes
                            // the maximal-consumed node through — a promotion
                            // (`adtAdtFields`, S over adt) or a cons field
                            // (`consAdtFields`, S over cons / a base child).  If
                            // every pass-through is `consAdtFields`, the carrier
                            // pays comp₂ itself (a per-element structural drop).
                            let d = survs
                                .iter()
                                .copied()
                                .find(|d| old_obj.contains(d));
                            if let Some(d) = d {
                                match self.node_holder_kind(st.chain(), d) {
                                    Some("promotion") => {
                                        bump(&mut self.stats.hcheck, "QA_maxpass_promotion")
                                    }
                                    Some("cons") => {
                                        bump(&mut self.stats.hcheck, "QA_maxpass_cons")
                                    }
                                    Some("base") => {
                                        bump(&mut self.stats.hcheck, "QA_maxpass_base")
                                    }
                                    Some("declsub") => {
                                        bump(&mut self.stats.hcheck, "QA_maxpass_declsub")
                                    }
                                    _ => bump(&mut self.stats.hcheck, "QA_maxpass_unknown"),
                                }
                                if lb {
                                    bump(&mut self.stats.hcheck, "QA_maxpass_load_bearing");
                                }
                            }
                        } else {
                            built = true;
                        }
                    }
                }
                if passthrough {
                    bump(&mut self.stats.hcheck, "cmax_survivor_passthrough");
                }
                if built {
                    bump(&mut self.stats.hcheck, "cmax_survivor_built");
                }
                if lb && self.cmax_lb.len() < 12 {
                    let m = max_nodes[0];
                    let cls = if passthrough { "PASS-THROUGH (.subst, same obj-node in parent)" } else { "BUILT (fresh twin in child)" };
                    self.cmax_lb.push(format!(
                        "LOAD-BEARING CONSUMED-MAX VIOLATION  {} u{:?} -> {} u{:?}  maxC={} [{}]\n\
                         \x20      classification: {}",
                        st.kind(), ms[7], child.kind(), cm[7], max_c, self.fmt_dnode(m.0), cls
                    ));
                }
            }
            // the WEAKEST predicate: does SOME consumed node vanish at all?
            if !some_consumed_vanishes {
                bump(&mut self.stats.hcheck, "WEAKEST_no_consumed_vanishes");
                if lb {
                    bump(&mut self.stats.hcheck, "WEAKEST_no_consumed_vanishes_load_bearing");
                }
            }

            // §18 — pairwise disjointness at this field transition (parent chain).
            let psets = self.chain_elem_skels(st);
            bump(&mut self.stats.hcheck, "PAIRWISE_FIELD_CHECKED");
            if lb {
                bump(&mut self.stats.hcheck, "PAIRWISE_FIELD_CHECKED_load_bearing");
            }
            let n_elems_with = |sk: SkelId| psets.iter().filter(|s| s.contains(&sk)).count();
            if psets.iter().enumerate().any(|(i, s)| {
                psets
                    .iter()
                    .enumerate()
                    .any(|(j, t)| i != j && s.iter().any(|sk| t.contains(sk)))
            }) {
                bump(&mut self.stats.hcheck, "PAIRWISE_FIELD_VIOLATIONS");
                if lb {
                    bump(&mut self.stats.hcheck, "PAIRWISE_FIELD_VIOLATIONS_load_bearing");
                }
                // §19b — record the tail behaviour at sharing field transitions.
                let (d0, m0, d1, m1) = (ms[7].1, ms[7].2, cm[7].1, cm[7].2);
                let tail_drops = (d1, m1) < (d0, m0);
                if tail_drops {
                    bump(&mut self.stats.hcheck, "share_field_TAIL_DROPS");
                } else {
                    bump(&mut self.stats.hcheck, "share_field_TAIL_FLAT_OR_RISES");
                }
                if self.field_share_wit.len() < 6 {
                    self.field_share_wit.push(format!(
                        "sharing field transition {}->{}  tail (decl,mass) ({},{})->({},{})  {}  [{}]",
                        st.kind(), child.kind(), d0, m0, d1, m1,
                        if tail_drops { "TAIL DROPS" } else { "TAIL FLAT/RISES (load-bearing)" },
                        if lb { "LOAD-BEARING" } else { "not-lb" }
                    ));
                }
            }
            if lb {
                // (a) — the decisive one: a maximal-within-C node whose skeleton
                // also sits in a DISTINCT chain element.  This is exactly the
                // pass-through the proof must exclude.
                let a_bad: Vec<&&(DId, u32, SkelId)> =
                    max_nodes.iter().filter(|m| n_elems_with(m.2) >= 2).collect();
                if !a_bad.is_empty() {
                    bump(&mut self.stats.hcheck, "PAIRWISE_A_VIOLATIONS_load_bearing");
                    if self.pairwise_lb.len() < 12 {
                        let m = a_bad[0];
                        self.pairwise_lb.push(format!(
                            "LOAD-BEARING PAIRWISE-(a) VIOLATION  {} u{:?} -> {} u{:?}  \
                             maxC-node size {} in {} distinct chain elements: [{}]",
                            st.kind(), ms[7], child.kind(), cm[7], m.1,
                            n_elems_with(m.2), self.fmt_dnode(m.0)
                        ));
                    }
                }
                // (b) — any consumed node whose skeleton sits in another element.
                if cinfo.iter().any(|x| n_elems_with(x.2) >= 2) {
                    bump(&mut self.stats.hcheck, "PAIRWISE_B_VIOLATIONS_load_bearing");
                }
            }
        }
    }

    /// §21 — score the candidate **duplication-insensitive tails** at this
    /// transition.  `comp1_p`/`comp1_c` are the parent/child `ustruct` `comp₁`
    /// (the Lean set-valued design); `old_lb` is load-bearing under the *current*
    /// sum-tail (the transitions §16–§19 studied).
    ///
    /// A "field transition" is one that consumes an unfold node — the same gate
    /// §16–§19 used for "field transitions checked", kept for continuity.  Each
    /// such transition is also attributed to the Lean field-construction sites
    /// it exercises, read off the parent chain's element kinds:
    ///   * `B` with `erule = Adt`  → block birth (`baseAdtFields?`/`consAdtFields`)
    ///   * `B` otherwise           → structural sv-field (`consAdtFields`)
    ///   * `S` over a `cons` σ     → cons field (`consAdtFields`)
    ///   * `S` over an `adt` σ      → **promotion** (`adtAdtFields`, the §78 site)
    ///   * `D`                      → **declSub** (`declSubAdtFields?`)
    fn tailcand_probe(&mut self, st: &State, child: &State, comp1_p: u32, comp1_c: u32, old_lb: bool) {
        use crate::deriv::Rule;
        use crate::tailcand::TAIL_CANDS;
        use crate::value::Tag;

        // gate: an unfold node consumed (== a field transition, §16–§19 sense).
        let old_obj = self.union_node_set(st);
        let new_obj = self.union_node_set(child);
        let is_field = old_obj.difference(&new_obj).next().is_some();

        // site attribution from the parent chain's element kinds.
        let mut has_promotion = false; // adtAdtFields
        let mut has_declsub = false; // declSubAdtFields?
        let mut has_blockbirth = false; // baseAdtFields?
        let mut has_cons = false; // consAdtFields
        for e in st.chain() {
            // ⚠ Structural *presence* reads through a `Gen.flip` — `Gen.NoDeclSub`
            // and `Gen.HasUnfoldBase` are both "Transparent" in `GEN_FLIP_CLAUSES`.
            // The raw match attributed a flipped promotion / declSub / block
            // birth to nothing at all, which since §40 is most of an `fg` chain.
            let e = crate::shapes::unflip(e);
            match e {
                crate::elem::Elem::S(b) => match self.vals.tag(b.sigma) {
                    Tag::Adt => has_promotion = true,
                    Tag::Cons => has_cons = true,
                    _ => {}
                },
                crate::elem::Elem::D(_, _, _) => has_declsub = true,
                crate::elem::Elem::F(_) => unreachable!("unflip removes every Gen.flip"),
                crate::elem::Elem::O(_, _) => {}
                crate::elem::Elem::B(_) => {
                    if self.erule(e) == Some(Rule::Adt) {
                        has_blockbirth = true;
                    } else {
                        has_cons = true;
                    }
                }
            }
        }

        let tp = self.tail_cands(st);
        let tc = self.tail_cands(child);
        let pv = tp.vec();
        let cv = tc.vec();

        if is_field {
            bump(&mut self.stats.hcheck, "TAILCAND_FIELD_CHECKED");
            if old_lb {
                bump(&mut self.stats.hcheck, "TAILCAND_FIELD_CHECKED_load_bearing");
            }
        }

        // ── §30.4 candidate S★ ────────────────────────────────────────────────
        // §65.5 coverage: how often does a tail-growing element appear at all,
        // and does the field-transition gate exclude promotion-only descents?
        if has_promotion {
            bump(&mut self.stats.hcheck, "PROMO_PRESENT_ANY");
            if !is_field {
                bump(&mut self.stats.hcheck, "PROMO_PRESENT_NO_CONSUME");
            }
        }
        if has_declsub {
            bump(&mut self.stats.hcheck, "DECLSUB_PRESENT_ANY");
        }
        // §30.4 rationale test — "a promotion is paid for at its BIRTH".  S★ as
        // stated tests promotion PRESENT; the rationale is really about the
        // transition that BIRTHS a promotion (a base/ADT descent consuming the
        // node it unfolds).  Proxy for birth: the child chain holds strictly
        // more promotion (S-over-adt) elements than the parent.  At such a
        // birth transition, does the structural comp₁ strictly drop?
        {
            use crate::value::Tag;
            let promo_count = |ch: &[crate::elem::Elem], me: &Ctx| -> usize {
                ch.iter()
                    .filter(|e| matches!(e, crate::elem::Elem::S(b) if me.vals.tag(b.sigma) == Tag::Adt))
                    .count()
            };
            let pp = promo_count(st.chain(), self);
            let cp = promo_count(child.chain(), self);
            if cp > pp {
                bump(&mut self.stats.hcheck, "PROMO_BIRTH_CHECKED");
                if is_field {
                    bump(&mut self.stats.hcheck, "PROMO_BIRTH_field_CHECKED");
                }
                if comp1_c >= comp1_p {
                    bump(&mut self.stats.hcheck, "PROMO_BIRTH_comp1_flat");
                    if is_field {
                        bump(&mut self.stats.hcheck, "PROMO_BIRTH_field_comp1_flat");
                    }
                }
                if old_lb {
                    bump(&mut self.stats.hcheck, "PROMO_BIRTH_CHECKED_lb");
                    if comp1_c >= comp1_p {
                        bump(&mut self.stats.hcheck, "PROMO_BIRTH_comp1_flat_lb");
                    }
                }
            }
        }
        // S★: "whenever a tail-growing element (an adtAdt promotion, or a
        // tail-raising declSub) is present at a field transition, comp₁ strictly
        // drops."  `comp1_p`/`comp1_c` are the STRUCTURAL comp₁ (ustruct =
        // DerivSkel card) — the exact quantity the Lean field case must strictly
        // decrease.  A violation is: is_field, a tail-growing element present,
        // yet the structural comp₁ does NOT drop.
        // §65.5: the CHECKED (firing) count precedes the VIOLATION count.
        if is_field {
            let comp1_drops = comp1_c < comp1_p;
            // Q-B — promotion-only antecedent (the clean structural condition).
            if has_promotion {
                bump(&mut self.stats.hcheck, "S_STAR_PROMO_CHECKED");
                if old_lb {
                    bump(&mut self.stats.hcheck, "S_STAR_PROMO_CHECKED_lb");
                }
                if !comp1_drops {
                    bump(&mut self.stats.hcheck, "S_STAR_PROMO_VIOLATIONS");
                    if old_lb {
                        bump(&mut self.stats.hcheck, "S_STAR_PROMO_VIOLATIONS_lb");
                    }
                }
            }
            // declSub-only antecedent.
            if has_declsub {
                bump(&mut self.stats.hcheck, "S_STAR_DECLSUB_CHECKED");
                if old_lb {
                    bump(&mut self.stats.hcheck, "S_STAR_DECLSUB_CHECKED_lb");
                }
                if !comp1_drops {
                    bump(&mut self.stats.hcheck, "S_STAR_DECLSUB_VIOLATIONS");
                    if old_lb {
                        bump(&mut self.stats.hcheck, "S_STAR_DECLSUB_VIOLATIONS_lb");
                    }
                }
            }
            // Full S★: a tail-growing element (promotion OR declSub) present.
            if has_promotion || has_declsub {
                bump(&mut self.stats.hcheck, "S_STAR_CHECKED");
                if old_lb {
                    bump(&mut self.stats.hcheck, "S_STAR_CHECKED_lb");
                }
            } else {
                // BASELINE (the control): a field transition with NO tail-growing
                // element present.  If comp₁ is flat here just as often, then
                // "promotion/declSub present" predicts nothing — S★ is measuring
                // the wrong feature.
                bump(&mut self.stats.hcheck, "S_STAR_BASELINE_CHECKED");
                if !comp1_drops {
                    bump(&mut self.stats.hcheck, "S_STAR_BASELINE_comp1_flat");
                }
                if old_lb {
                    bump(&mut self.stats.hcheck, "S_STAR_BASELINE_CHECKED_lb");
                    if !comp1_drops {
                        bump(&mut self.stats.hcheck, "S_STAR_BASELINE_comp1_flat_lb");
                    }
                }
            }
            if has_promotion || has_declsub {
                if !comp1_drops {
                    bump(&mut self.stats.hcheck, "S_STAR_VIOLATIONS");
                    if old_lb {
                        bump(&mut self.stats.hcheck, "S_STAR_VIOLATIONS_lb");
                    }
                    if self.s_star_detail.len() < 6 {
                        self.s_star_dump(st, child, comp1_p, comp1_c, old_lb);
                    }
                    if self.s_star_wit.len() < 10 {
                        let kinds: String = st
                            .chain()
                            .iter()
                            .map(|e| match e {
                                crate::elem::Elem::B(_) => 'B',
                                crate::elem::Elem::S(_) => 'S',
                                crate::elem::Elem::D(_, _, _) => 'D',
                                crate::elem::Elem::F(_) => 'F',
                                crate::elem::Elem::O(_, _) => 'O',
                            })
                            .collect();
                        self.s_star_wit.push(format!(
                            "S★ VIOLATION{}  {} [{}] -> {}  comp₁(ustruct) {}->{} FLAT  (promotion={} declSub={})",
                            if old_lb { " (LOAD-BEARING)" } else { "" },
                            st.kind(),
                            kinds,
                            child.kind(),
                            comp1_p,
                            comp1_c,
                            has_promotion,
                            has_declsub,
                        ));
                    }
                }
            }
            // §65.5 coverage: promotion present at a field descent that consumes
            // NOTHING (is_field would be false) is invisible here; count the
            // complementary firing so the report can label promotion-only sites.
        }

        for (i, name) in TAIL_CANDS.iter().enumerate() {
            let p = pv[i];
            let c = cv[i];

            // (a) — does the candidate tail (standalone) strictly RISE?
            if c > p {
                bump(&mut self.stats.hcheck, format!("TAIL_RISES_{name}"));
                if is_field {
                    bump(&mut self.stats.hcheck, format!("TAIL_RISES_{name}_field"));
                }
            }

            // (c) — does the lexicographic whole (comp₁, comp₂', comp₃')
            // strictly decrease?
            let lex_dec = (comp1_c, c.0, c.1) < (comp1_p, p.0, p.1);
            if !lex_dec {
                bump(&mut self.stats.hcheck, format!("LEX_VIOL_{name}"));
            }

            // (b) — the decisive one: at FIELD transitions, does the tail ALONE
            // strictly drop (so the field case discharges WITHOUT comp₁)?
            if is_field {
                if c < p {
                    bump(&mut self.stats.hcheck, format!("FIELD_TAIL_DROPS_{name}"));
                } else {
                    bump(&mut self.stats.hcheck, format!("FIELD_TAIL_FAILS_{name}"));
                    if old_lb {
                        bump(
                            &mut self.stats.hcheck,
                            format!("FIELD_TAIL_FAILS_{name}_load_bearing"),
                        );
                    }
                    // site attribution of the failure.
                    if has_promotion {
                        bump(&mut self.stats.hcheck, format!("FTF_{name}_site_adtAdtFields"));
                    }
                    if has_declsub {
                        bump(
                            &mut self.stats.hcheck,
                            format!("FTF_{name}_site_declSubAdtFields"),
                        );
                    }
                    if has_blockbirth {
                        bump(&mut self.stats.hcheck, format!("FTF_{name}_site_baseAdtFields"));
                    }
                    if has_cons {
                        bump(&mut self.stats.hcheck, format!("FTF_{name}_site_consAdtFields"));
                    }
                    if !has_promotion && !has_declsub && !has_blockbirth && has_cons {
                        bump(&mut self.stats.hcheck, format!("FTF_{name}_site_cons_only"));
                    }
                    // hand-check dump for the mass-fixing candidates.
                    if (*name == "setcard" || *name == "dmass") && self.tail_wit.len() < 10 {
                        let sites = format!(
                            "{}{}{}{}",
                            if has_promotion { "promotion " } else { "" },
                            if has_declsub { "declSub " } else { "" },
                            if has_blockbirth { "blockBirth " } else { "" },
                            if has_cons { "cons " } else { "" },
                        );
                        self.tail_wit.push(format!(
                            "FIELD TAIL FAILS [{name}]{}  {} -> {}  tail ({},{})->({},{})  comp₁ {}->{}  sites: {}",
                            if old_lb { " (LOAD-BEARING)" } else { "" },
                            st.kind(),
                            child.kind(),
                            p.0, p.1, c.0, c.1,
                            comp1_p, comp1_c,
                            sites.trim_end(),
                        ));
                    }
                }
            }
        }
    }

    /// §18 — the unfold-node **skeleton set of one chain element**.
    pub(crate) fn elem_skels(&mut self, e: &crate::elem::Elem) -> std::collections::HashSet<crate::deriv::SkelId> {
        use crate::elem::Elem;
        let mut acc = std::collections::HashSet::new();
        // ⚠⚠ `Gen.flip` is transparent to every measure (`nodes | .flip g => g.nodes`).
        match crate::shapes::unflip(e) {
            Elem::B(s) => self.sv_snodes(*s, &mut acc),
            Elem::S(b) => {
                for j in 0..self.fam(b.pbar).len() {
                    let p = self.fam(b.pbar)[j];
                    self.sv_snodes(p, &mut acc);
                }
            }
            Elem::F(_) => unreachable!("unflip removes every Gen.flip"),
            Elem::O(_, _) => {}
            Elem::D(_, _, _) => {}
        }
        acc
    }

    /// §81 INV-C — is this chain **field-descendable**?  I.e. would a field
    /// descent (`children_adt`'s field branch = Lean `asAdtField?`) fire on it:
    /// every head is ADT-ish, an endpoint is a `cons`, and the declaration /
    /// constructor index are valid.
    ///
    /// ⚠⚠ **Give this the RAW chain.**  It is a predicate about `children_adt`,
    /// so it has to read the chain exactly as `children_adt` does, and
    /// `children_adt` reads it two different ways:
    /// * the ADT-head guard unflips (`step.rs:389` — `asAdtArg?`/`asAdtField?`
    ///   are `Rec1`, they recurse under a `Gen.flip` and re-wrap);
    /// * the `cons`-endpoint test does **not** (`step.rs:511` — raw `eshape`,
    ///   whose `flip` arm *swaps* the two endpoints, because the endpoints are
    ///   the visible `GenChain` indices `a`/`b`).
    ///
    /// This used to answer `false` on any flip-bearing chain (`Head::Flip =>
    /// false`), a pre-§41 reading.  Unflipping the *whole* chain at the call
    /// site fixes the head guard but silently drops `eshape`'s endpoint swap,
    /// which inflated INV-D's violation count (fg 25 → 42, fgx 237 → 465) and
    /// manufactured an INV-C′ population of 466 where there are none.
    pub(crate) fn field_descendable(&self, chain: &[crate::elem::Elem]) -> bool {
        use crate::deriv::{Head, Rule};
        use crate::value::Tag;
        if chain.is_empty() {
            return false;
        }
        let heads_adt = chain
            .iter()
            .all(|e| match self.ehead(crate::shapes::unflip(e)) {
                Head::R(r) => matches!(
                    r,
                    Rule::Adt | Rule::Cons | Rule::AdtStruct | Rule::ConsAdt
                ),
                Head::Flip => unreachable!("unflip removes every Gen.flip"),
                Head::Both => false,
                Head::Mixed => false,
            });
        if !heads_adt {
            return false;
        }
        let left_cons = self.eshape(&chain[0]).0 == Some(Tag::Cons);
        let right_cons = self.eshape(&chain[chain.len() - 1]).1 == Some(Tag::Cons);
        if !(left_cons || right_cons) {
            return false;
        }
        match self.decl_of(chain) {
            (Some(t), Some(n)) if self.decls.contains(t) => {
                self.decls.get(t).map(|td| n < td.ctors.len()).unwrap_or(false)
            }
            _ => false,
        }
    }

    /// INV-C — does the chain hold a **promotion** (`Elem::S` over an `adt` σ =
    /// `adtAdtFields`)?  Structural presence, so it reads **through** a
    /// `Gen.flip` — the same reading `Gen.NoDeclSub`/`Gen.HasUnfoldBase` get in
    /// `GEN_FLIP_CLAUSES` ("Transparent").
    pub(crate) fn holds_promotion(&self, chain: &[crate::elem::Elem]) -> bool {
        use crate::elem::Elem;
        use crate::value::Tag;
        chain.iter().any(
            |e| matches!(crate::shapes::unflip(e), Elem::S(b) if self.vals.tag(b.sigma) == Tag::Adt),
        )
    }

    /// INV-C′ — does the chain hold a **tail-raising `declSub`**?  A `declSub`
    /// `Elem::D(sc, sp, ·)` is tail-raising iff, at the chain's ctor, some field
    /// descent (`field_of_decl_val`) makes its `edecl_size` (= `sizeOf σ_c +
    /// sizeOf σ_p`, `comp₂`'s per-element charge) strictly grow.
    fn holds_tail_raising_declsub(&mut self, chain: &[crate::elem::Elem]) -> bool {
        use crate::elem::Elem;
        let (t, n) = self.decl_of(chain);
        let (Some(t), Some(n)) = (t, n) else {
            return false;
        };
        let Ok(td) = self.decls.get(t) else {
            return false;
        };
        let td = td.clone();
        if n >= td.ctors.len() {
            return false;
        }
        let nf = td.ctors[n].len();
        for e in chain {
            if let Elem::D(sc, sp, _) = e {
                let old = self.vals.size_of(*sc) + self.vals.size_of(*sp);
                for k in 0..nf {
                    if let (Ok(fc), Ok(fp)) = (
                        self.field_of_decl_val(*sc, &td, n, k),
                        self.field_of_decl_val(*sp, &td, n, k),
                    ) {
                        if self.vals.size_of(fc) + self.vals.size_of(fp) > old {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    // ── §88 Q-COCREATE helpers ────────────────────────────────────────────────
    /// A promotion = `Elem::S` over an `adt` σ (`adtAdtFields`).
    pub(crate) fn is_promo(&self, e: &crate::elem::Elem) -> bool {
        use crate::elem::Elem;
        use crate::value::Tag;
        matches!(e, Elem::S(b) if self.vals.tag(b.sigma) == Tag::Adt)
    }

    /// The promotion-creation SITE, read off the parent element that was
    /// descended to produce the promotion (its shape determines the descent):
    /// a base → block birth; an `S` over box/tuple/loan/borrow → that shape peel
    /// (`descBox?` etc.); an `S` over cons → a cons-field that is a folded ADT;
    /// a `D` → a declSub field.  (`S`-over-adt as parent is a carry, not a
    /// creation.)
    pub(crate) fn promotion_creation_site(&self, e: &crate::elem::Elem) -> &'static str {
        use crate::elem::Elem;
        use crate::value::Tag;
        match e {
            Elem::B(_) => "blockbirth",
            Elem::S(b) => match self.vals.tag(b.sigma) {
                Tag::Box => "boxpeel",
                Tag::Tuple => "tuplepeel",
                Tag::MutL => "mutloanpeel",
                Tag::ShrL => "shrloanpeel",
                Tag::MutB => "mutborrowpeel",
                Tag::Cons => "consfield",
                Tag::Adt => "promotioncarry",
                _ => "other_S",
            },
            Elem::F(_) => "flip",
            Elem::O(_, _) => "both",
            Elem::D(_, _, _) => "declsubfield",
        }
    }

    /// HEAD-based `AllAdtHeaded` — every element's head rule is ADT-family
    /// (`Adt`/`Cons`/`AdtStruct`/`ConsAdt`).  This is the version §24/§25 scored.
    pub(crate) fn all_adt_head(&self, chain: &[crate::elem::Elem]) -> bool {
        use crate::deriv::{Head, Rule};
        chain.iter().all(|e| matches!(self.ehead(e),
            Head::R(r) if matches!(r, Rule::Adt | Rule::Cons | Rule::AdtStruct | Rule::ConsAdt)))
    }

    /// VALUE-based `AllAdtHeaded` (§87.3) — every element's BOTH endpoints are
    /// ADT-family *values* (`.adt`/`.cons`).  A `None` endpoint (e.g. `⊥`) counts
    /// as non-ADT.  Coincides with the head version on `Normal` chains; measured
    /// separately here to see if they diverge inside the induction.
    pub(crate) fn all_adt_value(&self, chain: &[crate::elem::Elem]) -> bool {
        use crate::value::Tag;
        chain.iter().all(|e| {
            let (l, r) = self.eshape(e);
            matches!(l, Some(Tag::Adt) | Some(Tag::Cons))
                && matches!(r, Some(Tag::Adt) | Some(Tag::Cons))
        })
    }

    /// An endpoint of the chain is a `.cons` value.
    pub(crate) fn cons_ended(&self, chain: &[crate::elem::Elem]) -> bool {
        use crate::value::Tag;
        if chain.is_empty() {
            return false;
        }
        self.eshape(&chain[0]).0 == Some(Tag::Cons)
            || self.eshape(&chain[chain.len() - 1]).1 == Some(Tag::Cons)
    }

    // ── §91 Q-NOWRAP helpers ──────────────────────────────────────────────────
    /// Does value `v` reach a folded `.adt` through only wrapper shapes
    /// (box/tuple/loan/borrow), at any nesting depth?  Returns `(depth, path)`
    /// where depth 0 = a bare `.adt`, depth ≥1 = a shape-wrapped ADT, and `path`
    /// records the wrapper chain (e.g. `box[tuple[adt]]`).  A `.cons`/`var`/`lit`
    /// leaf returns `None` (only the folded `.adt` counts).
    pub(crate) fn reaches_adt_path(
        &self,
        v: crate::value::ValId,
        depth: u32,
    ) -> Option<(u32, String)> {
        use crate::value::Val;
        if depth > 24 {
            return None;
        }
        match self.vals.get(v).clone() {
            Val::Adt(_, _) => Some((0, "adt".to_string())),
            Val::Box(a) => self.reaches_adt_path(a, depth + 1).map(|(d, p)| (d + 1, format!("box[{p}]"))),
            Val::Tuple(xs) => {
                for x in xs {
                    if let Some((d, p)) = self.reaches_adt_path(x, depth + 1) {
                        return Some((d + 1, format!("tuple[{p}]")));
                    }
                }
                None
            }
            Val::MutL(a) => self.reaches_adt_path(a, depth + 1).map(|(d, p)| (d + 1, format!("mutl[{p}]"))),
            Val::ShrL(a) => self.reaches_adt_path(a, depth + 1).map(|(d, p)| (d + 1, format!("shrl[{p}]"))),
            Val::ShrB(a) => self.reaches_adt_path(a, depth + 1).map(|(d, p)| (d + 1, format!("shrb[{p}]"))),
            Val::MutB(p2, c2) => {
                if let Some((d, pp)) = self.reaches_adt_path(p2, depth + 1) {
                    return Some((d + 1, format!("mutb[{pp}]")));
                }
                self.reaches_adt_path(c2, depth + 1).map(|(d, pp)| (d + 1, format!("mutb[{pp}]")))
            }
            _ => None, // Cons, Var, Lit, Bot
        }
    }

    /// The declared type(s) of an `S`/`D` element reaching a (bare or wrapped)
    /// ADT.  A base `B` has no declared type → `None` (so a block birth `B → S`
    /// counts as an *introduction*, not a propagation).
    pub(crate) fn elem_reaches_adt(&self, e: &crate::elem::Elem) -> Option<(u32, String)> {
        use crate::elem::Elem;
        // ⚠ A `Gen.flip` does not change the element's declared type; reading
        // the raw element reported `None` for every flipped block.
        match crate::shapes::unflip(e) {
            Elem::B(_) => None,
            Elem::S(b) => self.reaches_adt_path(b.sigma, 0),
            Elem::F(_) => unreachable!("unflip removes every Gen.flip"),
            Elem::O(_, _) => None,
            Elem::D(sc, sp, _) => self
                .reaches_adt_path(*sc, 0)
                .or_else(|| self.reaches_adt_path(*sp, 0)),
        }
    }

    /// Was an `S`/`D` element freshly built by a descent at this position (as
    /// opposed to carried unchanged by a normalise step)?
    fn elem_created(p: &crate::elem::Elem, c: &crate::elem::Elem) -> bool {
        use crate::elem::Elem;
        match (p, c) {
            (Elem::S(bp), Elem::S(bc)) => bp.sigma != bc.sigma,
            (Elem::D(a, b, _), Elem::D(x, y, _)) => a != x || b != y,
            (Elem::B(_), Elem::S(_)) | (Elem::B(_), Elem::D(_, _, _)) => true,
            (Elem::S(_), Elem::D(_, _, _)) | (Elem::D(_, _, _), Elem::S(_)) => true,
            _ => false,
        }
    }

    /// §91 Q-NOWRAP — at each site that BIRTHS a `.subst`/`.declSub` element, does
    /// the birth INTRODUCE an element over a (bare or shape-wrapped) ADT — i.e.
    /// the created element reaches an `.adt` through wrappers while its parent
    /// source does not?  (Peels only propagate an already-present wrapped ADT, so
    /// they never introduce; only a declaration-read birth can.)  Reported PER
    /// SITE, firing count first (§65.5), split bare (depth 0) vs wrapped (≥1),
    /// with the wrapper shape.
    fn nowrap_probe(&mut self, st: &State, child: &State) {
        use crate::elem::Elem;
        let parent = st.chain().to_vec();
        let ch = child.chain().to_vec();
        if ch.is_empty() {
            return;
        }
        if parent.len() == ch.len() {
            let child_fd = self.all_adt_head(&ch) && self.cons_ended(&ch);
            for i in 0..ch.len() {
                if !matches!(ch[i], Elem::S(_) | Elem::D(_, _, _)) {
                    continue;
                }
                if !Self::elem_created(&parent[i], &ch[i]) {
                    continue;
                }
                let site = self.promotion_creation_site(&parent[i]);
                bump(&mut self.stats.hcheck, format!("NOWRAP_{site}_CHECKED"));
                let child_reach = self.elem_reaches_adt(&ch[i]);
                let parent_reach = self.elem_reaches_adt(&parent[i]);
                if let Some((depth, path)) = child_reach {
                    if parent_reach.is_none() {
                        // INTRODUCTION of an adt-reaching element by a birth
                        if depth == 0 {
                            bump(&mut self.stats.hcheck, format!("NOWRAP_{site}_VIOL_bare"));
                        } else {
                            bump(&mut self.stats.hcheck, format!("NOWRAP_{site}_VIOL_wrapped"));
                            let top = path.split('[').next().unwrap_or("?");
                            bump(&mut self.stats.hcheck, format!("NOWRAP_{site}_wrap_{top}_d{}", depth.min(4)));
                            if self.nowrap_wit.len() < 12 {
                                self.nowrap_wit.push(format!(
                                    "NOWRAP WRAPPED-ADT BIRTH  site={site} [{}->{}] depth={depth} shape={path}",
                                    st.kind(), child.kind()
                                ));
                            }
                        }
                        // decisive refinement: did it land on a FIELD-DESCENDABLE
                        // (AllAdtHeaded ∧ .cons) child?  (§26/INV-C bridge.)
                        if child_fd {
                            bump(&mut self.stats.hcheck, format!("NOWRAP_{site}_VIOL_ONFD"));
                        }
                    }
                }
            }
        } else {
            // non-positional (F/FG restructure): count adt-reaching S/D elements
            let padt = parent.iter().filter(|e| self.elem_reaches_adt(e).is_some()).count();
            let cadt = ch.iter().filter(|e| self.elem_reaches_adt(e).is_some()).count();
            if cadt > padt {
                bump(&mut self.stats.hcheck, "NOWRAP_restructure_CHECKED");
                // classify the deepest new adt-reacher present in the child
                let mut any_wrapped = false;
                for e in &ch {
                    if let Some((depth, path)) = self.elem_reaches_adt(e) {
                        if depth == 0 {
                            bump(&mut self.stats.hcheck, "NOWRAP_restructure_VIOL_bare");
                        } else {
                            any_wrapped = true;
                            let top = path.split('[').next().unwrap_or("?");
                            bump(&mut self.stats.hcheck, format!("NOWRAP_restructure_wrap_{top}_d{}", depth.min(4)));
                        }
                    }
                }
                if any_wrapped {
                    bump(&mut self.stats.hcheck, "NOWRAP_restructure_VIOL_wrapped");
                    if self.nowrap_wit.len() < 12 {
                        self.nowrap_wit.push(format!(
                            "NOWRAP WRAPPED-ADT (restructure) [{}->{}]",
                            st.kind(), child.kind()
                        ));
                    }
                }
            }
        }
    }

    /// §88 Q-COCREATE — at every transition that CREATES a promotion, classify
    /// the creation site and ask whether the promotion is born into a child
    /// chain that is simultaneously `AllAdtHeaded ∧ .cons`-ended (the violation:
    /// a promotion assembled directly into a field-descendable-shaped chain).
    /// Scored under BOTH head-based and value-based `AllAdtHeaded` (§87.3).
    /// Reported PER SITE, firing count before violations (§65.5).
    fn cocreate_probe(&mut self, st: &State, child: &State) {
        let parent = st.chain().to_vec();
        let ch = child.chain().to_vec();
        if ch.is_empty() {
            return;
        }
        let head_v = self.all_adt_head(&ch);
        let value_v = self.all_adt_value(&ch);
        let cons_e = self.cons_ended(&ch);
        let viol_head = head_v && cons_e;
        let viol_value = value_v && cons_e;

        let record = |me: &mut Self, site: &str| {
            bump(&mut me.stats.hcheck, format!("COCREATE_{site}_CHECKED"));
            if viol_head {
                bump(&mut me.stats.hcheck, format!("COCREATE_{site}_VIOL_head"));
            }
            if viol_value {
                bump(&mut me.stats.hcheck, format!("COCREATE_{site}_VIOL_value"));
            }
        };

        if parent.len() == ch.len() {
            // positional descent (desc_all / field / loan-inner / mutBorrow split)
            for i in 0..ch.len() {
                if self.is_promo(&ch[i]) && !self.is_promo(&parent[i]) {
                    let site = self.promotion_creation_site(&parent[i]);
                    record(self, site);
                    if (viol_head || viol_value) && self.cocreate_wit.len() < 10 {
                        let heads: Vec<String> = ch
                            .iter()
                            .map(|e| match self.ehead(e) {
                                crate::deriv::Head::R(r) => format!("{r:?}"),
                                crate::deriv::Head::Flip => "Flip".into(),
                                crate::deriv::Head::Both => "Both".into(),
                                crate::deriv::Head::Mixed => "Mixed".into(),
                            })
                            .collect();
                        self.cocreate_wit.push(format!(
                            "COCREATE VIOLATION site={site} [{}->{}] child heads={:?} head_v={} value_v={} cons_ended={}",
                            st.kind(), child.kind(), heads, head_v, value_v, cons_e
                        ));
                    }
                }
            }
        } else {
            // non-positional (F-state sandwich, loan F-children): count-based
            let pc = parent.iter().filter(|e| self.is_promo(e)).count();
            let cc = ch.iter().filter(|e| self.is_promo(e)).count();
            if cc > pc {
                record(self, "restructure");
                if (viol_head || viol_value) && self.cocreate_wit.len() < 10 {
                    self.cocreate_wit.push(format!(
                        "COCREATE VIOLATION site=restructure [{}->{}] head_v={} value_v={} cons_ended={}",
                        st.kind(), child.kind(), head_v, value_v, cons_e
                    ));
                }
            }
        }
    }

    /// §92 Q-CONSSOURCE — on a **field-descendable chain that holds a promotion**
    /// (which INV-C says is unreachable, so this fires 0× in search — see the
    /// deliberate `demo_conssource`), at a consuming field transition, is the
    /// **maximal-consumed** node ever contributed by the **promotion** rather
    /// than a base?  A violation would mean §72's max-within-consumed `comp₁`
    /// witness cannot be read off the base alone.  §65.5: firing first.
    fn conssource_probe(&mut self, st: &State, child: &State, lb: bool) {
        let parent = st.chain().to_vec();
        if !self.field_descendable(&parent) || !self.holds_promotion(&parent) {
            return;
        }
        let old = self.union_node_set(st);
        let new = self.union_node_set(child);
        let consumed: Vec<crate::deriv::DId> = old.difference(&new).copied().collect();
        if consumed.is_empty() {
            return;
        }
        bump(&mut self.stats.hcheck, "CONSSOURCE_CHECKED");
        if lb {
            bump(&mut self.stats.hcheck, "CONSSOURCE_CHECKED_lb");
        }
        let m = consumed
            .iter()
            .copied()
            .max_by_key(|&d| self.skel_size(d))
            .unwrap();
        match self.node_holder_kind(&parent, m) {
            Some("promotion") => {
                bump(&mut self.stats.hcheck, "CONSSOURCE_VIOLATIONS");
                if lb {
                    bump(&mut self.stats.hcheck, "CONSSOURCE_VIOLATIONS_lb");
                }
            }
            _ => {}
        }
    }

    /// Q-A (§30.4) — which chain element (by field-construction-site kind) holds
    /// a given object-identity node `d`?  `promotion` = `S` over an `adt` σ
    /// (`adtAdtFields`); `cons` = `S` over a `cons` σ (`consAdtFields`); `base` =
    /// a `B` element; `declsub` = a `D` element (which holds no unfold nodes, so
    /// never matched here).
    pub(crate) fn node_holder_kind(
        &self,
        chain: &[crate::elem::Elem],
        d: crate::deriv::DId,
    ) -> Option<&'static str> {
        use crate::elem::Elem;
        use crate::value::Tag;
        for e in chain {
            let mut acc = std::collections::HashSet::new();
            // ⚠⚠ `Gen.flip` is transparent to every measure (`nodes | .flip g => g.nodes`).
            match crate::shapes::unflip(e) {
                Elem::B(s) => self.sv_nodes(*s, &mut acc),
                Elem::S(b) => {
                    for j in 0..self.fam(b.pbar).len() {
                        let p = self.fam(b.pbar)[j];
                        self.sv_nodes(p, &mut acc);
                    }
                }
                Elem::F(_) => unreachable!("unflip removes every Gen.flip"),
                Elem::O(_, _) => {}
                Elem::D(_, _, _) => {}
            }
            if acc.contains(&d) {
                return Some(match e {
                    Elem::B(_) => "base",
                    Elem::S(b) => match self.vals.tag(b.sigma) {
                        Tag::Adt => "promotion",
                        _ => "cons",
                    },
                    Elem::F(_) => "flip",
                    Elem::O(_, _) => "both",
                    Elem::D(_, _, _) => "declsub",
                });
            }
        }
        None
    }

    /// §30.4 — hand-verification of a promotion-present S★ violation: dumps the
    /// parent's per-element unfold-skeleton sets, the parent/child union
    /// skeleton sets (comp₁ = their cardinality), and — the mechanism — whether
    /// the promotion element's premise family holds the base header that the
    /// base element consumes, so it survives structurally (comp₁ flat).
    fn s_star_dump(&mut self, st: &State, child: &State, c1p: u32, c1c: u32, lb: bool) {
        use crate::elem::Elem;
        use crate::value::Tag;
        let chain: Vec<Elem> = st.chain().to_vec();
        let mut out = String::new();
        out.push_str(&format!(
            "\n===== §30.4 S★ HAND-VERIFICATION ({} -> {}, {}, comp₁(ustruct) {}->{} FLAT) =====\n",
            st.kind(),
            child.kind(),
            if lb { "LOAD-BEARING" } else { "non-load-bearing" },
            c1p,
            c1c
        ));
        for (i, e) in chain.iter().enumerate() {
            let kind = match e {
                Elem::B(_) => "B(base)".to_string(),
                Elem::S(b) => format!(
                    "S({})",
                    match self.vals.tag(b.sigma) {
                        Tag::Adt => "promotion/adtAdt",
                        Tag::Cons => "cons/consAdt",
                        _ => "other",
                    }
                ),
                Elem::F(_) => "F(flip)".to_string(),
                Elem::O(_, _) => "O(both)".to_string(),
                Elem::D(_, _, _) => "D(declSub)".to_string(),
            };
            let mut sk: Vec<_> = self.elem_skels(e).into_iter().collect();
            sk.sort_unstable();
            let heads = if let Elem::B(s) = e {
                let mut h = Vec::new();
                for d in self.sv_halves(*s) {
                    if self.d(d).rule.is_unfold() {
                        h.push(self.canon(d));
                    }
                }
                h.sort_unstable();
                format!(" head(s)={h:?}")
            } else {
                String::new()
            };
            out.push_str(&format!(
                "  element #{i} {kind}: unfold skeletons={sk:?}{heads}\n"
            ));
        }
        let pu_obj = self.union_node_set(st);
        let cu_obj = self.union_node_set(child);
        let pu: std::collections::HashSet<crate::deriv::SkelId> =
            pu_obj.iter().map(|&d| self.canon(d)).collect();
        let cu: std::collections::HashSet<crate::deriv::SkelId> =
            cu_obj.iter().map(|&d| self.canon(d)).collect();
        let mut pv: Vec<_> = pu.iter().copied().collect();
        pv.sort_unstable();
        let mut cv: Vec<_> = cu.iter().copied().collect();
        cv.sort_unstable();
        out.push_str(&format!("  PARENT comp₁ skeleton set (|·|={}): {pv:?}\n", pu.len()));
        out.push_str(&format!("  CHILD  comp₁ skeleton set (|·|={}): {cv:?}\n", cu.len()));
        // what object-nodes were consumed, and did their skeletons survive?
        let consumed_objs: Vec<crate::deriv::DId> =
            pu_obj.difference(&cu_obj).copied().collect();
        let mut consumed_sk: Vec<crate::deriv::SkelId> =
            consumed_objs.iter().map(|&d| self.canon(d)).collect();
        consumed_sk.sort_unstable();
        consumed_sk.dedup();
        let twin_survivors: Vec<crate::deriv::SkelId> =
            consumed_sk.iter().copied().filter(|sk| cu.contains(sk)).collect();
        out.push_str(&format!(
            "  consumed object-nodes: {} (skeletons {:?}); of these, skeletons still in child (twin/pass-through survivors): {:?}\n",
            consumed_objs.len(),
            consumed_sk,
            twin_survivors,
        ));
        // mechanism: for each base head that is ALSO in a promotion family, note
        // it — that is the §26.7 pass-through keeping comp₁ flat.
        for (i, e) in chain.iter().enumerate() {
            if let Elem::B(s) = e {
                let mut heads = Vec::new();
                for d in self.sv_halves(*s) {
                    if self.d(d).rule.is_unfold() {
                        heads.push(self.canon(d));
                    }
                }
                for (j, f) in chain.iter().enumerate() {
                    if let Elem::S(b) = f {
                        if self.vals.tag(b.sigma) == Tag::Adt {
                            let fam = self.elem_skels(f);
                            for h in &heads {
                                if fam.contains(h) {
                                    out.push_str(&format!(
                                        "  >> MECHANISM: base #{i} head {h} is held by promotion #{j}'s premise family (§26.7 pass-through) — survives the descent\n"
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }
        out.push_str("===== end S★ dump =====\n");
        self.s_star_detail.push(out);
    }

    /// Per-chain-element unfold-skeleton sets of a state.
    pub(crate) fn chain_elem_skels(&mut self, st: &State) -> Vec<std::collections::HashSet<crate::deriv::SkelId>> {
        let chain: Vec<crate::elem::Elem> = st.chain().to_vec();
        chain.iter().map(|e| self.elem_skels(e)).collect()
    }

    /// §19 — the kind tag of a chain element, for the "which kinds share?" tab.
    fn elem_kind(e: &crate::elem::Elem) -> &'static str {
        use crate::elem::Elem;
        match e {
            Elem::B(_) => "B",
            Elem::S(_) => "S",
            Elem::F(_) => "F",
            Elem::O(_, _) => "O",
            Elem::D(_, _, _) => "D",
        }
    }

    /// §18 — the per-**state** pairwise-disjointness probe (Direction 2 of
    /// §64.3): do two *distinct* chain elements share an unfold-node skeleton?
    fn pairwise_probe(&mut self, st: &State) {
        use crate::deriv::SkelId;
        use std::collections::HashMap;
        let sets = self.chain_elem_skels(st);
        bump(&mut self.stats.hcheck, "PAIRWISE_CHECKED");
        let root = self.cur_depth == 0;
        if root {
            bump(&mut self.stats.hcheck, "ROOT_CHECKED");
        }
        let mut cnt: HashMap<SkelId, u32> = HashMap::new();
        for s in &sets {
            for &sk in s {
                *cnt.entry(sk).or_insert(0) += 1;
            }
        }
        if cnt.values().any(|&c| c >= 2) {
            bump(&mut self.stats.hcheck, "PAIRWISE_VIOLATIONS");
            if root {
                bump(&mut self.stats.hcheck, "ROOT_PAIRWISE_VIOLATIONS");
            }
            // (c) — which element KINDS share?  Tabulate the (sorted) kind pair
            // of the first two elements that share a skeleton.
            let shared: Option<SkelId> = cnt.iter().find(|(_, &c)| c >= 2).map(|(&k, _)| k);
            if let Some(sk) = shared {
                let idxs: Vec<usize> = sets
                    .iter()
                    .enumerate()
                    .filter(|(_, s)| s.contains(&sk))
                    .map(|(i, _)| i)
                    .collect();
                let chain: Vec<crate::elem::Elem> = st.chain().to_vec();
                let mut ks = [Self::elem_kind(&chain[idxs[0]]), Self::elem_kind(&chain[idxs[1]])];
                ks.sort_unstable();
                bump(&mut self.stats.hcheck, format!("share_kinds_{}{}", ks[0], ks[1]));
                if self.pairwise_state_wit.len() < 4 {
                    let d0 = self.elem_first_node_of_skel(&chain[idxs[0]], sk);
                    let d1 = self.elem_first_node_of_skel(&chain[idxs[1]], sk);
                    let w = format!(
                        "GENERAL PAIRWISE VIOLATION  {} state: elements #{} ({}) and #{} ({}) share unfold skeleton {}\n\
                         \x20      in #{}: [{}]\n\
                         \x20      in #{}: [{}]",
                        st.kind(), idxs[0], Self::elem_kind(&chain[idxs[0]]),
                        idxs[1], Self::elem_kind(&chain[idxs[1]]), sk,
                        idxs[0], d0.map(|d| self.fmt_dnode(d)).unwrap_or_default(),
                        idxs[1], d1.map(|d| self.fmt_dnode(d)).unwrap_or_default()
                    );
                    self.pairwise_state_wit.push(w);
                }
            }
        }
    }

    /// The first unfold node of a given skeleton inside one chain element.
    fn elem_first_node_of_skel(&mut self, e: &crate::elem::Elem, sk: crate::deriv::SkelId) -> Option<crate::deriv::DId> {
        use crate::elem::Elem;
        let mut acc = std::collections::HashSet::new();
        // ⚠⚠ `Gen.flip` is transparent to every measure (`nodes | .flip g => g.nodes`).
        match crate::shapes::unflip(e) {
            Elem::B(s) => self.sv_nodes(*s, &mut acc),
            Elem::S(b) => {
                for j in 0..self.fam(b.pbar).len() {
                    let p = self.fam(b.pbar)[j];
                    self.sv_nodes(p, &mut acc);
                }
            }
            Elem::F(_) => unreachable!("unflip removes every Gen.flip"),
            Elem::O(_, _) => {}
            Elem::D(_, _, _) => {}
        }
        acc.into_iter().find(|&d| self.canon(d) == sk)
    }

    /// §26.7 — the Route 1 invariant, measured at **every** reachable state.
    ///
    /// > No `.subst`/`.declSub` element's premise family contains a node
    /// > structurally equal to a **base-header HEAD** node held by another
    /// > chain element.
    ///
    /// Model mapping (`report-nodes-gate-agent.md` §26.2):
    /// * `Elem::B` = Lean `Gen.base h`: its unfold nodes are `h.skel ::
    ///   children`; the **head** `h.skel` is the root unfold node of each
    ///   derivation half (`fwd`/`bwd`), so a base element may present up to two
    ///   structurally distinct head skeletons.
    /// * `Elem::S` = Lean `Gen.subst`: holds *no* head of its own; its nodes
    ///   are exactly the premise family `⋃ⱼ (family j).nodes`.
    /// * `Elem::D` = Lean `Gen.declSub`: `nodes = []` (the comparison sits below
    ///   the fold), so it contributes no premise-family unfold node.
    ///
    /// A HEAD violation is an `S`/`D` element `j` and a `B` element `i ≠ j` such
    /// that some head skeleton of `i` lies in `j`'s premise family.  An ANY
    /// violation is the weaker event where `j`'s family meets *any* node of a
    /// base element `i` (head or child) — the superset the existing pairwise
    /// `BS`/`BD` tab measures.
    fn route1_probe(&mut self, st: &State) {
        use crate::deriv::SkelId;
        use crate::elem::Elem;
        use std::collections::HashSet;
        // ⚠⚠ **Two readings of the same chain, and they are not interchangeable.**
        //
        // * `raw` is what the *views* see.  `ehead` answers `Head::Flip` at a
        //   `Gen.flip` on purpose (eleven of the fourteen element views match on
        //   the constructor — `elem.rs:125`), and `eshape` **swaps** the two
        //   endpoints under one.  `field_descendable` / `endpoint_cons` /
        //   `holds_promotion` are statements about the visible `GenChain`
        //   indices, so they must read the raw chain or they report an invariant
        //   about a chain that does not exist.
        // * `chain` is what the *measures* see.  `Gen.nodes` / `Gen.roots` read
        //   straight through the wrapper (`GEN_FLIP_CLAUSES`, "Transparent"), so
        //   the head/premise skeleton scan below unflips first.
        let raw: &[Elem] = st.chain();
        let chain: Vec<Elem> = raw
            .iter()
            .map(|e| crate::shapes::unflip(e).clone())
            .collect();
        let root = self.cur_depth == 0;
        bump(&mut self.stats.hcheck, "R1_CHECKED");
        if root {
            bump(&mut self.stats.hcheck, "R1_ROOT_CHECKED");
        }
        // ── §81 INV-C / INV-C′ (field-descendable reachable chains) ───────────
        let raw: Vec<Elem> = raw.to_vec();
        let fd = self.field_descendable(&raw);
        let promo = self.holds_promotion(&raw);
        let has_declsub = chain.iter().any(|e| matches!(e, Elem::D(_, _, _)));
        // ── INV-D — a `.cons`-endpoint reachable chain is promotion-free.  The
        // antecedent "an endpoint is `.cons`" is a VISIBLE `GenChain` index (a/b),
        // strictly weaker than "field-descendable" (which also needs all-ADT-ish
        // heads + valid ctor).  INV-D ⇒ INV-C; measured separately because the
        // weaker antecedent admits more chains and so more room to fail.
        let endpoint_cons = {
            use crate::value::Tag;
            if raw.is_empty() {
                false
            } else {
                let l = self.eshape(&raw[0]).0 == Some(Tag::Cons);
                let r = self.eshape(&raw[raw.len() - 1]).1 == Some(Tag::Cons);
                l || r
            }
        };
        if endpoint_cons {
            bump(&mut self.stats.hcheck, "INVD_CHECKED"); // §65.5 firing count
            if promo {
                bump(&mut self.stats.hcheck, "INVD_VIOLATIONS"); // the decisive number
                if fd {
                    // would ALSO be an INV-C violation — must be 0 (else inconsistent)
                    bump(&mut self.stats.hcheck, "INVD_VIOL_ALSO_FIELD_DESCENDABLE");
                } else {
                    // `.cons`-ended but NOT field-descendable: INV-D too weak, INV-C stands
                    bump(&mut self.stats.hcheck, "INVD_VIOL_NOT_FIELD_DESCENDABLE");
                }
                if self.invd_wit.len() < 8 {
                    use crate::deriv::Head;
                    // the RAW chain: the witness must print the shape the
                    // antecedent was actually judged on, flips included
                    let heads: Vec<String> = raw
                        .iter()
                        .map(|e| match self.ehead(e) {
                            Head::R(r) => format!("{r:?}"),
                            Head::Flip => "Flip".into(),
                            Head::Both => "Both".into(),
                            Head::Mixed => "Mixed".into(),
                        })
                        .collect();
                    let kinds: String = raw
                        .iter()
                        .map(|e| match e {
                            Elem::B(_) => 'B',
                            Elem::S(_) => 'S',
                            Elem::F(_) => 'F',
                            Elem::O(_, _) => 'O',
                            Elem::D(_, _, _) => 'D',
                        })
                        .collect();
                    self.invd_wit.push(format!(
                        "INV-D VIOLATION  {} state (depth {}): [{}] heads={:?}  field_descendable={}  (endpoint .cons + holds promotion)",
                        st.kind(), self.cur_depth, kinds, heads, fd
                    ));
                }
            }
            // Nearest-true candidate antecedents (both stronger than plain
            // `.cons`-endpoint, both more visible than the opaque `asAdtField?`):
            //   X1 = `.cons` endpoint ∧ BOTH endpoints ADT-typed (a,b ∈ {adt,cons})
            //        — pure GenChain-index condition, no per-element recursion.
            //   X2 = `.cons` endpoint ∧ every element head is ADT-ish
            //        — an inductive predicate on the chain (matchable, unlike asAdtField?).
            let both_adt = {
                use crate::value::Tag;
                let l = self.eshape(&raw[0]).0;
                let r = self.eshape(&raw[raw.len() - 1]).1;
                matches!(l, Some(Tag::Adt) | Some(Tag::Cons))
                    && matches!(r, Some(Tag::Adt) | Some(Tag::Cons))
            };
            if both_adt {
                bump(&mut self.stats.hcheck, "INVD1_CHECKED");
                if promo {
                    bump(&mut self.stats.hcheck, "INVD1_VIOLATIONS");
                }
            }
            let all_adt_heads = {
                use crate::deriv::{Head, Rule};
                // an inductive predicate on the chain would recurse under a
                // `Gen.flip`, like `children_adt`'s own head guard (step.rs:389)
                chain.iter().all(|e| matches!(self.ehead(e),
                    Head::R(r) if matches!(r, Rule::Adt | Rule::Cons | Rule::AdtStruct | Rule::ConsAdt)))
            };
            if all_adt_heads {
                bump(&mut self.stats.hcheck, "INVD2_CHECKED");
                if promo {
                    bump(&mut self.stats.hcheck, "INVD2_VIOLATIONS");
                }
            }
        }
        // tail-raising declSub — computed once (used for INV-C′ and its probe
        // validation); only when a declSub is present.
        let traise = has_declsub && self.holds_tail_raising_declsub(&chain);
        if has_declsub {
            bump(&mut self.stats.hcheck, "DECLSUB_ANY_STATE");
            if traise {
                bump(&mut self.stats.hcheck, "DECLSUB_TAILRAISE_ANY_STATE"); // probe validation
            }
        }
        if fd {
            bump(&mut self.stats.hcheck, "INVC_FD_CHECKED"); // §65.5 coverage
            if promo {
                bump(&mut self.stats.hcheck, "INVC_VIOLATIONS"); // field-descendable holds a promotion
            } else {
                bump(&mut self.stats.hcheck, "INVC_FD_PROMOFREE"); // Q-INVC-2 population
            }
            if has_declsub {
                bump(&mut self.stats.hcheck, "INVCP_FD_DECLSUB_CHECKED"); // §65.5 coverage for INV-C′
                if traise {
                    bump(&mut self.stats.hcheck, "INVCP_TAILRAISE_VIOLATIONS");
                }
            }
        }
        // The load-bearing configuration: at least one base element AND at least
        // one subst/declSub element must co-occur, else the invariant is
        // vacuous on this state (coverage discipline, §65.5).
        let n_b = chain.iter().filter(|e| matches!(e, Elem::B(_))).count();
        let n_sd = chain
            .iter()
            .filter(|e| matches!(e, Elem::S(_) | Elem::D(_, _, _)))
            .count();
        let covered = n_b >= 1 && n_sd >= 1;
        if covered {
            bump(&mut self.stats.hcheck, "R1_COVERED");
            if root {
                bump(&mut self.stats.hcheck, "R1_ROOT_COVERED");
            }
        } else {
            return;
        }
        // Per-element head/all base skeletons (B) and premise-family skeletons (S/D).
        let mut b_head: Vec<HashSet<SkelId>> = Vec::with_capacity(chain.len());
        let mut b_all: Vec<HashSet<SkelId>> = Vec::with_capacity(chain.len());
        let mut sd_prem: Vec<Option<HashSet<SkelId>>> = Vec::with_capacity(chain.len());
        for e in &chain {
            match e {
                Elem::B(_) => {
                    let (h, a) = self.b_head_and_all(e);
                    b_head.push(h);
                    b_all.push(a);
                    sd_prem.push(None);
                }
                Elem::F(_) => unreachable!("unflip removes every Gen.flip"),
                // A `Gen.both` carries no base header and states no premise the
                // scan can capture, but it still occupies a chain position: push
                // placeholders so the three vectors stay index-aligned with
                // `chain` (they are indexed by `i`/`j` over `chain.len()`).
                Elem::O(_, _) => {
                    b_head.push(HashSet::new());
                    b_all.push(HashSet::new());
                    sd_prem.push(None);
                }
                Elem::S(_) | Elem::D(_, _, _) => {
                    b_head.push(HashSet::new());
                    b_all.push(HashSet::new());
                    sd_prem.push(Some(self.elem_skels(e)));
                }
            }
        }
        let mut head_hit = false;
        let mut any_hit = false;
        let mut qinvc2_hit = false;
        for j in 0..chain.len() {
            let Some(prem) = &sd_prem[j] else { continue };
            if prem.is_empty() {
                continue;
            }
            for i in 0..chain.len() {
                if i == j || !matches!(chain[i], Elem::B(_)) {
                    continue;
                }
                let head_sk: Option<SkelId> = b_head[i].iter().find(|sk| prem.contains(sk)).copied();
                let any_sk: Option<SkelId> = b_all[i].iter().find(|sk| prem.contains(sk)).copied();
                if any_sk.is_some() {
                    any_hit = true;
                }
                if let Some(sk) = head_sk {
                    head_hit = true;
                    // Q-INVC-2 — a subst holds a base HEAD on a PROMOTION-FREE,
                    // FIELD-DESCENDABLE chain.  Classify the carrying element's
                    // field-construction-site kind.
                    if fd && !promo {
                        qinvc2_hit = true;
                        let carrier = match &chain[j] {
                            Elem::S(b) => match self.vals.tag(b.sigma) {
                                crate::value::Tag::Cons => "consAdt",
                                crate::value::Tag::Adt => "promotion",
                                _ => "S_other",
                            },
                            Elem::D(_, _, _) => "declsub",
                            _ => "unknown",
                        };
                        bump(&mut self.stats.hcheck, format!("QINVC2_carrier_{carrier}"));
                    }
                    if self.route1_wit.len() < 8 {
                        let jk = Self::elem_kind(&chain[j]);
                        let w = format!(
                            "§26.7 HEAD VIOLATION  {} state (depth {}): {} element #{} premise family holds base element #{}'s HEAD skeleton {}",
                            st.kind(), self.cur_depth, jk, j, i, sk
                        );
                        self.route1_wit.push(w);
                    }
                    if self.route1_detail.is_empty() {
                        self.route1_dump_detail(st, &chain, i, j, sk);
                    }
                }
            }
        }
        if qinvc2_hit {
            bump(&mut self.stats.hcheck, "QINVC2_STATES");
        }
        if head_hit {
            bump(&mut self.stats.hcheck, "R1_HEAD_VIOLATIONS");
            bump(&mut self.stats.hcheck, "R1_HEADVIOL_STATES");
            if fd {
                bump(&mut self.stats.hcheck, "R1_HEADVIOL_STATES_field_descendable");
            }
            if root {
                bump(&mut self.stats.hcheck, "R1_ROOT_HEAD_VIOLATIONS");
            }
        }
        if any_hit {
            bump(&mut self.stats.hcheck, "R1_ANY_BASE_VIOLATIONS");
            if root {
                bump(&mut self.stats.hcheck, "R1_ROOT_ANY_BASE_VIOLATIONS");
            }
        }
    }

    /// Pure predicate: does this state HEAD-violate §26.7?  (Some `S`/`D`
    /// element's premise family holds a base-header head of a *distinct*
    /// element.)  Used to pinpoint the descent that first breaks the invariant.
    pub(crate) fn route1_head_violates(&mut self, st: &State) -> bool {
        use crate::deriv::SkelId;
        use crate::elem::Elem;
        use std::collections::HashSet;
        let chain: Vec<Elem> = st
            .chain()
            .iter()
            .map(|e| crate::shapes::unflip(e).clone())
            .collect();
        let mut b_head: Vec<HashSet<SkelId>> = Vec::with_capacity(chain.len());
        let mut sd_prem: Vec<Option<HashSet<SkelId>>> = Vec::with_capacity(chain.len());
        for e in &chain {
            match e {
                Elem::B(_) => {
                    let (h, _) = self.b_head_and_all(e);
                    b_head.push(h);
                    sd_prem.push(None);
                }
                Elem::F(_) => unreachable!("unflip removes every Gen.flip"),
                // A `Gen.both` carries no base header of its own and states no
                // premise the scan can capture, but it still occupies a chain
                // position: push placeholders so `b_head`/`sd_prem` stay index-
                // aligned with `chain`.
                Elem::O(_, _) => {
                    b_head.push(HashSet::new());
                    sd_prem.push(None);
                }
                Elem::S(_) | Elem::D(_, _, _) => {
                    b_head.push(HashSet::new());
                    sd_prem.push(Some(self.elem_skels(e)));
                }
            }
        }
        for j in 0..chain.len() {
            let Some(prem) = &sd_prem[j] else { continue };
            if prem.is_empty() {
                continue;
            }
            for i in 0..chain.len() {
                if i == j || !matches!(chain[i], Elem::B(_)) {
                    continue;
                }
                if b_head[i].iter().any(|sk| prem.contains(sk)) {
                    return true;
                }
            }
        }
        false
    }

    /// §26.7 preservation: tabulate the parent→child descent kinds where the
    /// invariant is **broken** — parent satisfies it, child violates it.  This
    /// exhibits exactly which descent births a subst that captures a base head.
    /// `lb` marks a load-bearing transition (the tail does not strictly drop,
    /// so `comp₁` alone must pay — the block-entry / field case the invariant is
    /// meant to serve).
    fn route1_descent_probe(&mut self, st: &State, child: &State, lb: bool) {
        // Does the invariant hold at the PARENT of a load-bearing transition —
        // the exact place the Lean field case would consume it?
        if lb {
            bump(&mut self.stats.hcheck, "R1_LB_TRANSITIONS");
            // §65.5 coverage: is the parent even capable of violating (≥1 base
            // AND ≥1 subst/declSub)?  A load-bearing transition whose parent is
            // all-`B` carries NO evidence about §26.7.
            let chain = st.chain();
            let has_b = chain.iter().any(|e| matches!(e, crate::elem::Elem::B(_)));
            let has_sd = chain
                .iter()
                .any(|e| matches!(e, crate::elem::Elem::S(_) | crate::elem::Elem::D(_, _, _)));
            if has_b && has_sd {
                bump(&mut self.stats.hcheck, "R1_LB_PARENT_COVERED");
            }
            if self.route1_head_violates(st) {
                bump(&mut self.stats.hcheck, "R1_LB_PARENT_VIOLATES");
                let k = format!("R1LBV_{}_to_{}", st.kind(), child.kind());
                bump(&mut self.stats.hcheck, k);
            }
        }
        let child_bad = self.route1_head_violates(child);
        if !child_bad {
            return;
        }
        let parent_bad = self.route1_head_violates(st);
        let key = format!("R1DESC_{}_to_{}", st.kind(), child.kind());
        bump(&mut self.stats.hcheck, key);
        if !parent_bad {
            // the descent CREATED the violation
            let key2 = format!("R1BREAK_{}_to_{}", st.kind(), child.kind());
            bump(&mut self.stats.hcheck, key2);
            bump(&mut self.stats.hcheck, "R1_BREAKING_DESCENTS");
        }
    }

    /// The head and full unfold-skeleton sets of a base (`Elem::B`) element.
    /// The head(s) are the **root** unfold nodes of the element's derivation
    /// halves (`fwd`/`bwd`) — Lean's `h.skel` for a `Gen.base h` with `h` a
    /// `consAdt`/`adtStruct`.  A base element whose root is not an unfold (e.g.
    /// a `box`/`refl`/loan derivation) contributes **no** head, matching
    /// §26.2's "base-header head node".  `all` is every unfold node (head plus
    /// strict-subterm children), for the ANY-base superset event.
    fn b_head_and_all(
        &mut self,
        e: &crate::elem::Elem,
    ) -> (
        std::collections::HashSet<crate::deriv::SkelId>,
        std::collections::HashSet<crate::deriv::SkelId>,
    ) {
        use crate::elem::Elem;
        use std::collections::HashSet;
        let mut heads = HashSet::new();
        let mut all = HashSet::new();
        let Elem::B(s) = e else {
            return (heads, all);
        };
        // head(s): the roots of the derivation halves, kept only when the root
        // is itself an ADT-unfold node (a genuine base header).
        for d in self.sv_halves(*s) {
            if self.d(d).rule.is_unfold() {
                let sk = self.canon(d);
                heads.insert(sk);
            }
        }
        // all: every unfold node reachable in the element.
        let mut dids = HashSet::new();
        self.sv_nodes(*s, &mut dids);
        for d in dids {
            all.insert(self.canon(d));
        }
        (heads, all)
    }

    /// §26.7 — full hand-verification dump for the first violation: the chain
    /// summary, the base element's shared head derivation tree, and the subst
    /// element's premise-family derivation tree that matches it.  If the two
    /// trees are printed identically they are structurally equal (same `canon`).
    fn route1_dump_detail(
        &mut self,
        st: &State,
        chain: &[crate::elem::Elem],
        i: usize,
        j: usize,
        sk: crate::deriv::SkelId,
    ) {
        use crate::elem::Elem;
        let mut out = String::new();
        out.push_str(&format!(
            "\n===== §26.7 HAND-VERIFICATION DUMP ({} state, depth {}) =====\n",
            st.kind(),
            self.cur_depth
        ));
        out.push_str(&format!(
            "chain has {} elements; base #{i}, subst/declSub #{j}, shared HEAD skeleton id = {sk}\n",
            chain.len()
        ));
        for (ix, e) in chain.iter().enumerate() {
            out.push_str(&format!("  element #{ix}: kind {}\n", Self::elem_kind(e)));
        }
        // WHY is this violating state not field-descendable?  (validates the
        // Q-INVC-2 cross-check: every head-violation is on a non-fd chain.)
        {
            use crate::deriv::Head;
            use crate::value::Tag;
            let heads: Vec<String> = chain
                .iter()
                .map(|e| match self.ehead(e) {
                    Head::R(r) => format!("{r:?}"),
                    Head::Flip => "Flip".into(),
                    Head::Both => "Both".into(),
                    Head::Mixed => "Mixed".into(),
                })
                .collect();
            let left = self.eshape(&chain[0]).0;
            let right = self.eshape(&chain[chain.len() - 1]).1;
            let heads_adt = chain.iter().all(|e| matches!(self.ehead(e),
                Head::R(r) if matches!(r, crate::deriv::Rule::Adt | crate::deriv::Rule::Cons | crate::deriv::Rule::AdtStruct | crate::deriv::Rule::ConsAdt)));
            out.push_str(&format!(
                "  FIELD-DESCENDABILITY: heads={heads:?}  all-ADT-ish={heads_adt}  left-end={:?} right-end={:?}  left_cons={} right_cons={}  ⇒ field_descendable={}\n",
                left, right,
                left == Some(Tag::Cons), right == Some(Tag::Cons),
                self.field_descendable(chain),
            ));
        }
        // base #i head derivation tree
        if let Elem::B(s) = &chain[i] {
            out.push_str(&format!("--- base element #{i} HEAD derivation (the h.skel) ---\n"));
            for d in self.sv_halves(*s) {
                if self.d(d).rule.is_unfold() && self.canon(d) == sk {
                    self.fmt_deriv_tree(d, 1, &mut out);
                    break;
                }
            }
        }
        // subst #j: find the family derivation node whose canon == sk
        if let Elem::S(b) = &chain[j] {
            out.push_str(&format!(
                "--- subst element #{j} PREMISE-FAMILY derivation matching that head ---\n"
            ));
            let fam: Vec<crate::deriv::SvId> = (0..self.fam(b.pbar).len())
                .map(|k| self.fam(b.pbar)[k])
                .collect();
            'outer: for sv in fam {
                for d in self.sv_halves(sv) {
                    let mut acc = std::collections::HashSet::new();
                    self.nodes(d, &mut acc);
                    for nd in acc {
                        if self.canon(nd) == sk {
                            self.fmt_deriv_tree(nd, 1, &mut out);
                            break 'outer;
                        }
                    }
                }
            }
        }
        out.push_str("===== end dump =====\n");
        self.route1_detail.push(out);
    }

    /// Recursive derivation-tree pretty-printer (structure + endpoint values).
    fn fmt_deriv_tree(&self, d: crate::deriv::DId, indent: usize, out: &mut String) {
        use crate::deriv::Kid;
        let pad = "  ".repeat(indent);
        let n = self.d(d);
        let a = n.a.map(|v| self.fmt_val(v)).unwrap_or_else(|| "None".into());
        let b = n.b.map(|v| self.fmt_val(v)).unwrap_or_else(|| "None".into());
        out.push_str(&format!("{pad}{:?} [{a} -> {b}]\n", n.rule));
        let kids = n.kids.clone();
        for k in kids {
            match k {
                Kid::D(x) => self.fmt_deriv_tree(x, indent + 1, out),
                Kid::Sv(s) => {
                    let sn = self.sv(s);
                    let (v, fwd, bwd) = (sn.variance, sn.fwd, sn.bwd);
                    out.push_str(&format!("{pad}  sv(var={v})\n"));
                    if let Some(f) = fwd {
                        self.fmt_deriv_tree(f, indent + 2, out);
                    }
                    if let Some(bw) = bwd {
                        out.push_str(&format!("{pad}  (bwd half)\n"));
                        self.fmt_deriv_tree(bw, indent + 2, out);
                    }
                }
            }
        }
    }

    pub fn nviol(&self, name: &str) -> usize {
        self.viol.get(name).map_or(0, |v| v.len())
    }

    pub fn record_abort(&mut self, e: &Err) {
        bump(&mut self.stats.aborts, e.kind());
        if let Err::Bug(msg) = e {
            bump(&mut self.stats.aborts, format!("BUG: {msg}"));
        }
    }

    // -- printing ------------------------------------------------------------

    pub fn print_counter(&self, label: &str, m: &std::collections::BTreeMap<String, u64>) {
        if m.is_empty() {
            println!("{label}NONE");
            return;
        }
        let s: Vec<String> = m.iter().map(|(k, v)| format!("{k}={v}")).collect();
        println!("{label}{}", s.join(", "));
    }

    pub fn print_violation_counts(&self) {
        for k in MEASURES {
            println!("violations {k:6}: {}", self.nviol(k));
        }
    }

    /// The §65.4/§65.5 twin and `comp₁` counters, printed in exactly the form
    /// `genchain_model_v2.py::_print_probes` uses so the two can be diffed.
    pub fn print_probes(&self) {
        let t: Vec<String> = self
            .stats
            .twin
            .iter()
            .map(|(k, v)| format!("{k}={v}"))
            .collect();
        println!("twin   : {}", t.join(", "));
        let c: Vec<String> = self
            .stats
            .comp1
            .iter()
            .map(|(k, v)| format!("{k}={v}"))
            .collect();
        println!("comp1  : {}", c.join(", "));
    }

    pub fn print_violation_examples(&self, limit: usize) {
        for k in MEASURES {
            let mut seen: Vec<(&str, &str)> = Vec::new();
            if let Some(vs) = self.viol.get(k) {
                for v in vs {
                    if seen.contains(&(v.pk, v.ck)) {
                        continue;
                    }
                    seen.push((v.pk, v.ck));
                    println!(
                        "  [{k}] VIOLATION {} ({}, {}, {}) -> {} ({}, {}, {})",
                        v.pk, v.pm.0, v.pm.1, v.pm.2, v.ck, v.cm.0, v.cm.1, v.cm.2
                    );
                    if seen.len() >= limit {
                        break;
                    }
                }
            }
        }
    }

    pub fn print_unhandled(&self, top: usize) {
        if self.stats.unhandled.is_empty() {
            return;
        }
        println!("unhandled (top {top}):");
        for (k, n) in self.stats.unhandled.most_common(top) {
            println!("    {k}: {n}");
        }
    }

    pub fn print_coverage(&self) {
        println!("coverage counters:");
        if self.stats.cov.is_empty() {
            println!("    NONE");
        }
        for (k, v) in &self.stats.cov {
            println!("    {k}: {v}");
        }
        println!("max run depth reached: {}", self.max_depth);
    }
}
