//! The nine measures.
//!
//! Port of `genchain_model_v2.py` lines 663-1145.

use std::collections::HashSet;
use std::rc::Rc;

use crate::ctx::{Ctx, Weight};
use crate::deriv::{DId, FamId, SkelId};
use crate::elem::Elem;
use crate::err::Res;
use crate::value::*;

#[derive(Clone, Debug)]
pub enum State {
    GC(Vec<Elem>),
    F(Vec<Elem>, DId),
    FG(Vec<Elem>, ValId, Rc<Vec<DId>>, Rc<Decl>),
}

impl State {
    pub fn kind(&self) -> &'static str {
        match self {
            State::GC(_) => "GC",
            State::F(_, _) => "F",
            State::FG(_, _, _, _) => "FG",
        }
    }
    pub fn chain(&self) -> &[Elem] {
        match self {
            State::GC(c) | State::F(c, _) | State::FG(c, _, _, _) => c,
        }
    }
}

/// A measure value: the lexicographic triple `(comp₁, comp₂, comp₃)`.
pub type M = (u32, u32, u32);

impl Ctx {
    /// `_decl_mass`: `comp₂` and `comp₃`, which no candidate for `comp₁`
    /// changes.  Python lines 674-683.
    pub(crate) fn decl_mass(&mut self, st: &State) -> (u32, u32) {
        let chain = st.chain();
        let mut decl: u32 = chain.iter().map(|e| self.edecl_size(e)).sum();
        let mut mass: u32 = chain.iter().map(|e| self.emass(e)).sum();
        match st {
            State::GC(_) => {}
            State::F(_, d) => mass += self.dsize(*d),
            State::FG(_, sigma, qbar, td) => {
                decl += self.vals.size_of(*sigma);
                mass += self.occ_w(*sigma, &Weight::Qbar(qbar, td));
            }
        }
        (decl, mass)
    }

    /// `_extra_promo` — Python lines 686-690.
    fn extra_promo(&self, st: &State) -> u32 {
        match st {
            State::GC(_) => 0,
            State::F(_, d) => self.npromo(*d),
            State::FG(_, _, qbar, _) => qbar.iter().map(|&q| self.npromo(q)).sum(),
        }
    }

    /// `measure_pol` — the `npromoAt` **sum** over the chain. Python 693-704.
    ///
    /// ⚠ This mirrors Lean's `GenChain.measure = (c.npromoAt, c.decl, c.mass)`
    /// (`SubtypeTMeasure.lean:986`), which is live and used throughout the step
    /// lemmas — but it is **not** the key `composeFuel` is ordered by. That key
    /// is `(c.comp₁, c.decl, c.mass)`, read off the `≤ nᵢ` fuel hypotheses in
    /// `composeFuel`'s signature, and `comp₁` is `DerivSkel.card c.nodes` — a
    /// *set* size, which is what `measure_union`/`measure_ustamp` compute.
    ///
    /// Both Lean declarations are live and their first components differ, so
    /// this docstring previously calling `measure_pol` "the measure currently
    /// in Lean" was wrong in a way no test could see. `lean_facts.rs` now
    /// carries both keys and `tests/lean_facts.rs` asserts they still disagree.
    pub fn measure_pol(&mut self, st: &State) -> Res<M> {
        let mut n = self.extra_promo(st);
        for e in st.chain() {
            // ⚠⚠ **`Gen.flip` is transparent to every measure.**  Lean:
            // `nodes | .flip g => g.nodes`, and likewise `npromo`, `npromoAt`,
            // `realSize`, `declSize`, `mass`, `baseCharge`, `IsPromotion` —
            // only `flipCount` counts the wrapper.  The model skipped flipped
            // elements entirely (§205's recorded divergence), so once §40 gave
            // the splice real flips the promise half contributed **no nodes**:
            // `union` gained 114 violations and `occ` stopped being refuted.
            match crate::shapes::unflip(e) {
                Elem::B(s) => n += self.sv_npromo(*s),
                Elem::S(b) => {
                    let cpol = b.cpol;
                    for j in 0..self.fam(b.pbar).len() {
                        let p = self.fam(b.pbar)[j];
                        n += self.sv_npromo_at(p, cpol);
                    }
                }
                Elem::F(_) => unreachable!("unflip removes every Gen.flip"),
                Elem::O(_, _) => {}
                Elem::D(_, _, _) => {}
            }
        }
        let (d, m) = self.decl_mass(st);
        Ok((n, d, m))
    }

    /// `measure_occ` — **Option A of §49**.  Python lines 707-722.
    pub fn measure_occ(&mut self, st: &State) -> Res<M> {
        let mut n = self.extra_promo(st);
        for e in st.chain() {
            // ⚠⚠ **`Gen.flip` is transparent to every measure.**  Lean:
            // `nodes | .flip g => g.nodes`, and likewise `npromo`, `npromoAt`,
            // `realSize`, `declSize`, `mass`, `baseCharge`, `IsPromotion` —
            // only `flipCount` counts the wrapper.  The model skipped flipped
            // elements entirely (§205's recorded divergence), so once §40 gave
            // the splice real flips the promise half contributed **no nodes**:
            // `union` gained 114 violations and `occ` stopped being refuted.
            match crate::shapes::unflip(e) {
                Elem::B(s) => n += self.sv_npromo(*s),
                Elem::S(b) => {
                    let (sigma, pbar, pol, td) = (b.sigma, b.pbar, b.cpol, b.td.clone());
                    for (j, &nm) in td.tyvars.iter().enumerate() {
                        let o = self.occ_pol(nm, sigma, COV)?;
                        let Some(o) = o else { continue };
                        if j >= self.fam(pbar).len() {
                            continue;
                        }
                        let p = self.fam(pbar)[j];
                        n += self.sv_npromo_at(p, vcompose(pol, o));
                    }
                }
                Elem::F(_) => unreachable!("unflip removes every Gen.flip"),
                Elem::O(_, _) => {}
                Elem::D(_, _, _) => {}
            }
        }
        let (d, m) = self.decl_mass(st);
        Ok((n, d, m))
    }

    /// `measure_fam`: `comp₁` charged once per distinct premise family (§32.4).
    /// Python lines 725-748.
    pub fn measure_fam(&mut self, st: &State) -> Res<M> {
        let chain = st.chain();
        let mut fams: Vec<FamId> = Vec::new();
        for e in chain {
            // ⚠⚠ **`Gen.flip` is transparent to every measure** (`GEN_FLIP_CLAUSES`,
            // asserted by `every_gen_measure_is_flip_transparent`): Lean's
            // `npromo | .flip g => g.npromo`.  These three family measures were
            // the last raw matches left in this module — a flipped block
            // contributed no family charge and a flipped base was never checked
            // for liveness.  Inert at present budgets (fg/main/blocks violation
            // counts are unchanged) but the same latent defect as §205's.
            if let Elem::S(b) = crate::shapes::unflip(e) {
                if !fams.contains(&b.pbar) {
                    fams.push(b.pbar);
                }
            }
        }
        let mut n = self.extra_promo(st);
        let mut live: HashSet<DId> = HashSet::new();
        for &fid in &fams {
            for j in 0..self.fam(fid).len() {
                let p = self.fam(fid)[j];
                n += self.sv_npromo(p);
            }
            if let Some(ns) = self.fam_nodes.get(&fid) {
                live.extend(ns.iter().copied());
            }
        }
        for e in chain {
            if let Elem::B(s) = crate::shapes::unflip(e) {
                if !self.sv_halves(*s).iter().all(|d| live.contains(d)) {
                    n += self.sv_npromo(*s);
                }
            }
        }
        let (d, m) = self.decl_mass(st);
        Ok((n, d, m))
    }

    /// `measure_famg`: the **ghost** variant of §32.4.  Python lines 751-765.
    pub fn measure_famg(&mut self, st: &State) -> Res<M> {
        let chain = st.chain();
        let mut fams: Vec<FamId> = Vec::new();
        for e in chain {
            // ⚠⚠ **`Gen.flip` is transparent to every measure** (`GEN_FLIP_CLAUSES`,
            // asserted by `every_gen_measure_is_flip_transparent`): Lean's
            // `npromo | .flip g => g.npromo`.  These three family measures were
            // the last raw matches left in this module — a flipped block
            // contributed no family charge and a flipped base was never checked
            // for liveness.  Inert at present budgets (fg/main/blocks violation
            // counts are unchanged) but the same latent defect as §205's.
            if let Elem::S(b) = crate::shapes::unflip(e) {
                if !fams.contains(&b.pbar) {
                    fams.push(b.pbar);
                }
            }
        }
        let mut n = self.extra_promo(st);
        for &fid in &fams {
            for j in 0..self.fam(fid).len() {
                let p = self.fam(fid)[j];
                n += self.sv_npromo(p);
            }
        }
        for e in chain {
            if let Elem::B(s) = crate::shapes::unflip(e) {
                if !self
                    .sv_halves(*s)
                    .iter()
                    .all(|d| self.family_nodes.contains(d))
                {
                    n += self.sv_npromo(*s);
                }
            }
        }
        let (d, m) = self.decl_mass(st);
        Ok((n, d, m))
    }

    /// `measure_union`: **the ground truth** — the size of the *union* of the
    /// ADT-unfolding nodes the state can still reach.  Python lines 768-793.
    pub fn measure_union(&mut self, st: &State) -> Res<M> {
        let mut acc: HashSet<DId> = HashSet::new();
        match st {
            State::GC(_) => {}
            State::F(_, d) => self.nodes(*d, &mut acc),
            State::FG(_, _, qbar, _) => {
                for &q in qbar.iter() {
                    self.nodes(q, &mut acc);
                }
            }
        }
        for e in st.chain() {
            // ⚠⚠ **`Gen.flip` is transparent to every measure.**  Lean:
            // `nodes | .flip g => g.nodes`, and likewise `npromo`, `npromoAt`,
            // `realSize`, `declSize`, `mass`, `baseCharge`, `IsPromotion` —
            // only `flipCount` counts the wrapper.  The model skipped flipped
            // elements entirely (§205's recorded divergence), so once §40 gave
            // the splice real flips the promise half contributed **no nodes**:
            // `union` gained 114 violations and `occ` stopped being refuted.
            match crate::shapes::unflip(e) {
                Elem::B(s) => self.sv_nodes(*s, &mut acc),
                Elem::S(b) => {
                    // `Root.ofV` keeps **every** derivation the premise carries
                    // for **every** parameter, and no polarity is read at all.
                    for j in 0..self.fam(b.pbar).len() {
                        let p = self.fam(b.pbar)[j];
                        self.sv_nodes(p, &mut acc);
                    }
                }
                Elem::F(_) => unreachable!("unflip removes every Gen.flip"),
                Elem::O(_, _) => {}
                Elem::D(_, _, _) => {}
            }
        }
        let n = acc.len() as u32;
        let (d, m) = self.decl_mass(st);
        Ok((n, d, m))
    }

    /// `measure_ghost`: **ghost families** (§32.8).  Python lines 796-825.
    ///
    /// Python scans **all** of `FAM_NODES` looking for a family holding one of
    /// the chain's derivations.  That is `O(#families ever created)` per call,
    /// which is where its runtime goes.  The port keeps a reverse index
    /// `DId -> [FamId]`, maintained in `tag_family`, and the result is
    /// *identical*: a family is charged iff some held id is in its node set.
    pub fn measure_ghost(&mut self, st: &State) -> Res<M> {
        let chain = st.chain();
        let mut held: Vec<DId> = Vec::new();
        for e in chain {
            if let Elem::B(s) = crate::shapes::unflip(e) {
                held.extend(self.sv_halves(*s));
            }
        }
        let mut charged: Vec<FamId> = Vec::new();
        for e in chain {
            // ⚠⚠ **`Gen.flip` is transparent to every measure** (`GEN_FLIP_CLAUSES`,
            // asserted by `every_gen_measure_is_flip_transparent`): Lean's
            // `npromo | .flip g => g.npromo`.  These three family measures were
            // the last raw matches left in this module — a flipped block
            // contributed no family charge and a flipped base was never checked
            // for liveness.  Inert at present budgets (fg/main/blocks violation
            // counts are unchanged) but the same latent defect as §205's.
            if let Elem::S(b) = crate::shapes::unflip(e) {
                if !charged.contains(&b.pbar) {
                    charged.push(b.pbar);
                }
            }
        }
        for h in &held {
            if let Some(fs) = self.node_fams.get(h) {
                for &fid in fs {
                    if !charged.contains(&fid) {
                        charged.push(fid);
                    }
                }
            }
        }
        let mut n = self.extra_promo(st);
        let mut live: HashSet<DId> = HashSet::new();
        for &fid in &charged {
            for j in 0..self.fam(fid).len() {
                let p = self.fam(fid)[j];
                n += self.sv_npromo(p);
            }
            if let Some(ns) = self.fam_nodes.get(&fid) {
                live.extend(ns.iter().copied());
            }
        }
        for e in chain {
            if let Elem::B(s) = crate::shapes::unflip(e) {
                if !self.sv_halves(*s).iter().all(|d| live.contains(d)) {
                    n += self.sv_npromo(*s);
                }
            }
        }
        let (d, m) = self.decl_mass(st);
        Ok((n, d, m))
    }

    /// `measure_state`: the encoding that is actually implementable in Lean.
    /// Python lines 831-857.
    pub fn measure_state(&mut self, st: &State) -> Res<M> {
        let chain = st.chain();
        let mut charged: Vec<FamId> = Vec::new();
        for e in chain {
            // ⚠⚠ **`Gen.flip` is transparent to every measure.**  Lean:
            // `nodes | .flip g => g.nodes`, and likewise `npromo`, `npromoAt`,
            // `realSize`, `declSize`, `mass`, `baseCharge`, `IsPromotion` —
            // only `flipCount` counts the wrapper.  The model skipped flipped
            // elements entirely (§205's recorded divergence), so once §40 gave
            // the splice real flips the promise half contributed **no nodes**:
            // `union` gained 114 violations and `occ` stopped being refuted.
            match crate::shapes::unflip(e) {
                Elem::S(b) => {
                    if !charged.contains(&b.pbar) {
                        charged.push(b.pbar);
                    }
                }
                Elem::B(s) => {
                    if let Some(&fid) = self.handed.get(s) {
                        if !charged.contains(&fid) {
                            charged.push(fid);
                        }
                    }
                }
                Elem::F(_) => unreachable!("unflip removes every Gen.flip"),
                Elem::O(_, _) => {}
                Elem::D(_, _, _) => {}
            }
        }
        let mut n = self.extra_promo(st);
        for &fid in &charged {
            for j in 0..self.fam(fid).len() {
                let p = self.fam(fid)[j];
                n += self.sv_npromo(p);
            }
        }
        for e in chain {
            let Elem::B(s) = e else { continue };
            if let Some(&fid) = self.handed.get(s) {
                if charged.contains(&fid) {
                    continue; // covered by its family's charge
                }
            }
            n += self.sv_npromo(*s);
        }
        let (d, m) = self.decl_mass(st);
        Ok((n, d, m))
    }

    /// `measure_chainsum`: §18.5 of `report-trans-proof-agent.md`.
    /// Python lines 860-880.
    pub fn measure_chainsum(&mut self, st: &State) -> Res<M> {
        let mut n = self.extra_promo(st);
        for e in st.chain() {
            // ⚠⚠ **`Gen.flip` is transparent to every measure.**  Lean:
            // `nodes | .flip g => g.nodes`, and likewise `npromo`, `npromoAt`,
            // `realSize`, `declSize`, `mass`, `baseCharge`, `IsPromotion` —
            // only `flipCount` counts the wrapper.  The model skipped flipped
            // elements entirely (§205's recorded divergence), so once §40 gave
            // the splice real flips the promise half contributed **no nodes**:
            // `union` gained 114 violations and `occ` stopped being refuted.
            match crate::shapes::unflip(e) {
                Elem::B(s) => n += self.sv_npromo(*s),
                Elem::S(b) => {
                    for j in 0..self.fam(b.pbar).len() {
                        let p = self.fam(b.pbar)[j];
                        n += self.sv_npromo(p);
                    }
                }
                Elem::F(_) => unreachable!("unflip removes every Gen.flip"),
                Elem::O(_, _) => {}
                Elem::D(_, _, _) => {}
            }
        }
        let (d, m) = self.decl_mass(st);
        Ok((n, d, m))
    }

    /// `measure_ustamp`: `measure_union` with **Lean's** node identity —
    /// structural *and* stamped.
    ///
    /// ⚠ Neither `union` nor `ustruct` is Lean's `comp₁`. Lean's
    /// `DerivSkel.sub` carries the birth stamp as part of the skeleton
    /// (`SubtypeT.consAdt` and `.adtStruct` both take `(s : Nat)`), so
    /// `DerivSkel.card` distinguishes two structurally identical unfoldings
    /// born at different times. `union` uses allocation identity and is finer;
    /// `ustruct` drops the stamp and is coarser. This one matches, and it is
    /// added rather than substituted so that no previously reported number
    /// changes: `MEASURES` keeps indices 0-8, and this is index 9.
    pub fn measure_ustamp(&mut self, st: &State) -> Res<M> {
        let mut acc: HashSet<(crate::deriv::SkelId, i64)> = HashSet::new();
        match st {
            State::GC(_) => {}
            State::F(_, d) => self.snodes_stamped(*d, &mut acc),
            State::FG(_, _, qbar, _) => {
                for &q in qbar.clone().iter() {
                    self.snodes_stamped(q, &mut acc);
                }
            }
        }
        let chain: Vec<Elem> = st.chain().to_vec();
        for e in &chain {
            match crate::shapes::unflip(e) {
                Elem::B(s) => self.sv_snodes_stamped(*s, &mut acc),
                Elem::S(b) => {
                    for j in 0..self.fam(b.pbar).len() {
                        let p = self.fam(b.pbar)[j];
                        self.sv_snodes_stamped(p, &mut acc);
                    }
                }
                Elem::F(_) => unreachable!("unflip removes every Gen.flip"),
                Elem::O(_, _) => {}
                Elem::D(_, _, _) => {}
            }
        }
        let n = acc.len() as u32;
        let (d, m) = self.decl_mass(st);
        Ok((n, d, m))
    }

    /// `measure_ustruct`: `measure_union` with **structural** node identity.
    /// Python lines 1128-1145.
    pub fn measure_ustruct(&mut self, st: &State) -> Res<M> {
        let mut acc: HashSet<SkelId> = HashSet::new();
        match st {
            State::GC(_) => {}
            State::F(_, d) => self.snodes(*d, &mut acc),
            State::FG(_, _, qbar, _) => {
                for &q in qbar.clone().iter() {
                    self.snodes(q, &mut acc);
                }
            }
        }
        let chain: Vec<Elem> = st.chain().to_vec();
        for e in &chain {
            // ⚠⚠ **`Gen.flip` is transparent to every measure.**  Lean:
            // `nodes | .flip g => g.nodes`, and likewise `npromo`, `npromoAt`,
            // `realSize`, `declSize`, `mass`, `baseCharge`, `IsPromotion` —
            // only `flipCount` counts the wrapper.  The model skipped flipped
            // elements entirely (§205's recorded divergence), so once §40 gave
            // the splice real flips the promise half contributed **no nodes**:
            // `union` gained 114 violations and `occ` stopped being refuted.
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
        }
        let n = acc.len() as u32;
        let (d, m) = self.decl_mass(st);
        Ok((n, d, m))
    }

    /// §9 — the object-identity node set `measure_union` counts, returned as a
    /// set (not just its size), so the field-case lemma predicate can be
    /// checked.  Replicates `measure_union`'s collection exactly.
    pub fn union_node_set(&mut self, st: &State) -> HashSet<DId> {
        let mut acc: HashSet<DId> = HashSet::new();
        match st {
            State::GC(_) => {}
            State::F(_, d) => self.nodes(*d, &mut acc),
            State::FG(_, _, qbar, _) => {
                for &q in qbar.clone().iter() {
                    self.nodes(q, &mut acc);
                }
            }
        }
        let chain: Vec<Elem> = st.chain().to_vec();
        for e in &chain {
            // ⚠⚠ **`Gen.flip` is transparent to every measure.**  Lean:
            // `nodes | .flip g => g.nodes`, and likewise `npromo`, `npromoAt`,
            // `realSize`, `declSize`, `mass`, `baseCharge`, `IsPromotion` —
            // only `flipCount` counts the wrapper.  The model skipped flipped
            // elements entirely (§205's recorded divergence), so once §40 gave
            // the splice real flips the promise half contributed **no nodes**:
            // `union` gained 114 violations and `occ` stopped being refuted.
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
        }
        acc
    }

    /// A one-line, demos-style description of a derivation node, for witnesses.
    pub fn fmt_dnode(&self, d: DId) -> String {
        let n = self.d(d);
        let a = n.a.map(|v| self.fmt_val(v)).unwrap_or_else(|| "None".into());
        let b = n.b.map(|v| self.fmt_val(v)).unwrap_or_else(|| "None".into());
        format!("{:?} {} -> {}", n.rule, a, b)
    }

    /// `MEASURES` in Python's insertion order.
    pub fn measure(&mut self, name: &str, st: &State) -> Res<M> {
        match name {
            "pol" => self.measure_pol(st),
            "occ" => self.measure_occ(st),
            "fam" => self.measure_fam(st),
            "chainsum" => self.measure_chainsum(st),
            "state" => self.measure_state(st),
            "famg" => self.measure_famg(st),
            "ghost" => self.measure_ghost(st),
            "union" => self.measure_union(st),
            "ustruct" => self.measure_ustruct(st),
            "ustamp" => self.measure_ustamp(st),
            _ => unreachable!("unknown measure {name}"),
        }
    }
}
