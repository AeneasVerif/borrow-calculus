//! The model context: every arena and every global the Python model keeps at
//! module level, in one struct.
//!
//! Python's globals (`ALIVE`, `DECLS`, `FAMILIES`, `FAM_NODES`,
//! `FAMILY_NODES`, `HANDED`, `STATS`, `VIOL`, `TOTAL`) are process-lifetime and
//! **never cleared**, except `DECLS` which every generator clears.  The arenas
//! here are likewise never reset: recycling a `DId` would make `measure_famg`
//! suppress an element it should charge, because `FAMILY_NODES` outlives every
//! trial.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;

use crate::deriv::*;
use crate::err::{Err, Res};
use crate::value::*;

/// An **insertion-ordered** counter, matching `collections.Counter`.
///
/// `Counter.most_common` sorts by count with a *stable* sort, so ties come out
/// in insertion order.  `STATS["unhandled"]` is the only counter Python prints
/// that way; every other one is printed through `sorted(...)`, for which a
/// `BTreeMap` on the formatted key is equivalent.
#[derive(Default)]
pub struct Counter {
    pub items: Vec<(String, u64)>,
    idx: HashMap<String, usize>,
}

impl Counter {
    pub fn bump(&mut self, k: String) {
        match self.idx.get(&k) {
            Some(&i) => self.items[i].1 += 1,
            None => {
                self.idx.insert(k.clone(), self.items.len());
                self.items.push((k, 1));
            }
        }
    }
    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }
    /// `Counter.most_common(n)`.
    pub fn most_common(&self, n: usize) -> Vec<(&String, u64)> {
        let mut v: Vec<(&String, u64)> = self.items.iter().map(|(k, c)| (k, *c)).collect();
        // `sort_by_key` is stable, so ties keep insertion order — which is
        // exactly what `Counter.most_common` does.
        v.sort_by_key(|x| std::cmp::Reverse(x.1));
        v.into_iter().take(n).collect()
    }
}

#[derive(Default)]
pub struct Stats {
    pub unhandled: Counter,
    pub kinds: BTreeMap<String, u64>,
    pub aborts: BTreeMap<String, u64>,
    pub flip: BTreeMap<String, u64>,
    pub decl: BTreeMap<String, u64>,
    pub born: BTreeMap<String, u64>,
    pub skipped: BTreeMap<String, u64>,
    pub skipreason: BTreeMap<String, u64>,
    pub blockdesc: BTreeMap<String, u64>,
    /// §4 coverage counters — not in the Python.
    pub cov: BTreeMap<String, u64>,
    /// §65.4 twin probe: `states`, `differ`, `delta{u-s}` buckets.
    pub twin: BTreeMap<String, u64>,
    /// §65.5 `comp₁` load-bearingness probe.
    pub comp1: BTreeMap<String, u64>,
    /// §9 — the exact field-case lemma predicate: `card_lt_card_of_subset`'s
    /// two hypotheses (H1) new ⊆ old and (H2) consumed node's skeleton gone.
    pub hcheck: BTreeMap<String, u64>,
}

pub fn bump(m: &mut BTreeMap<String, u64>, k: impl Into<String>) {
    *m.entry(k.into()).or_insert(0) += 1;
}

/// `(state kind, union's triple, ustruct's triple)` for the first state at
/// which object identity and structural identity disagree.
pub type UnionUstructExample = Option<(&'static str, (u32, u32, u32), (u32, u32, u32))>;

/// One recorded violation: `(parent kind, parent measure, child kind, child measure)`.
#[derive(Clone, Debug)]
pub struct Viol {
    pub pk: &'static str,
    pub pm: (u32, u32, u32),
    pub ck: &'static str,
    pub cm: (u32, u32, u32),
}

/// The nine scored measures.
///
/// ⚠ `ustamp` (`measure_ustamp`) is deliberately **not** here. It is Lean's own
/// node identity — structural *and* stamped — and adding it to this array would
/// require re-pinning the per-measure expected-value tables in `validate.rs`
/// (`D48`, `DSAND`, `DHAND`, all `[_; 9]`), i.e. changing published numbers.
/// That is a reviewed decision, not a refactor. `ustamp` is reachable through
/// `Ctx::measure_ustamp` and is exercised by `tests/lean_facts.rs`, which
/// quantifies how far `ustruct` sits from Lean.
pub const MEASURES: [&str; 9] = [
    "pol", "occ", "fam", "chainsum", "state", "famg", "ghost", "union", "ustruct",
];

pub struct Ctx {
    // arenas
    pub vals: ValArena,
    pub names: Names,
    pub ds: Vec<DNode>,
    pub svs: Vec<SvNode>,
    pub fams: Vec<Vec<SvId>>,
    pub skels: HashMap<Skel, SkelId>,
    pub sv_skels: HashMap<SvSkel, SkelId>,
    pub skel_count: SkelId,

    // `DECLS`
    pub decls: Decls,

    // the family bookkeeping globals
    pub families: HashSet<FamId>,
    pub family_nodes: HashSet<DId>,
    pub fam_nodes: HashMap<FamId, HashSet<DId>>,
    /// `HANDED`: `id(sv) -> id(the family it was handed out of)`.
    pub handed: HashMap<SvId, FamId>,
    /// Reverse index of `fam_nodes`, so that `measure_ghost` does not have to
    /// scan every family ever created.  Exactly equivalent — see its docstring.
    pub node_fams: HashMap<DId, Vec<FamId>>,

    // driver state
    pub stats: Stats,
    /// §77 — the measure-shape scorer's counters (`src/shapes.rs`).
    pub sh: crate::shapes::ShapeStats,
    pub viol: HashMap<&'static str, Vec<Viol>>,
    pub total: u64,
    /// Deepest `run` recursion actually reached, for the coverage report.
    pub max_depth: u32,
    /// The `run` depth currently being explored, so a coverage hit can record
    /// the depth at which search first reached it.
    pub cur_depth: u32,
    /// For each §4 coverage key, the first `run` depth it was reached at.
    pub cov_depth: BTreeMap<String, u32>,
    /// The first state where `measure_union` and `measure_ustruct` disagree.
    pub union_ustruct_example: UnionUstructExample,
    /// §65.4 sample twins `(state kind, union comp₁, ustruct comp₁)`.
    pub twins: Vec<(&'static str, u32, u32)>,
    /// §65.5 sample drops lost to twin collapse
    /// `(parent, child, (union₀,union₁), (ustruct₀,ustruct₁))`.
    pub losses: Vec<(&'static str, &'static str, (u32, u32), (u32, u32))>,
    /// §65.5 sample transitions where the structural `comp₁` failed to pay when
    /// nothing else could `(parent, child, (u₀,u₁), (s₀,s₁), (decl₀,decl₁), (mass₀,mass₁))`.
    pub payfail: Vec<(
        &'static str,
        &'static str,
        (u32, u32),
        (u32, u32),
        (u32, u32),
        (u32, u32),
    )>,
    /// §9 — turn on the H1/H2 field-case lemma check (off for the standard
    /// drivers, so their output stays `pyrng`-exact with the Python; on for the
    /// `coverage` subcommand).
    pub hcheck: bool,
    /// §9 — dumped witness states for any H1/H2 violation (expected empty).
    pub hwitness: Vec<String>,
    /// §16 — detailed dumps of **load-bearing** extremal-witness violations
    /// (the decisive ones): the surviving maximal node and the consumed nodes
    /// with their skeleton sizes, for hand-checking against the calculus.
    pub extremal_lb: Vec<String>,
    /// §17 — detailed dumps of load-bearing **max-within-C** violations (a
    /// maximal *consumed* node's skeleton survives), with the pass-through vs
    /// built classification, for hand-checking.
    pub cmax_lb: Vec<String>,
    /// §18 — detailed dumps of load-bearing pairwise-(a) violations: a maximal
    /// consumed node whose skeleton also sits in a *distinct* chain element.
    pub pairwise_lb: Vec<String>,
    /// §19 — sample field-transition sharing cases, with tail behaviour, to
    /// characterise the correlation "sharing ⟹ tail drops".
    pub field_share_wit: Vec<String>,
    /// §21 — sample FIELD transitions where a candidate duplication-insensitive
    /// tail FAILS to strictly drop, for hand-checking (the decisive refutations).
    pub tail_wit: Vec<String>,
    /// §18 — a couple of general (any-state) pairwise-violation witnesses.
    pub pairwise_state_wit: Vec<String>,
    /// §26.7 (Route 1 invariant) — witnesses where an `S`/`D` element's premise
    /// family carries a node structurally equal to a base-header HEAD node held
    /// by another chain element.
    pub route1_wit: Vec<String>,
    /// §30.4 (candidate S★) — witnesses of field transitions where a
    /// tail-growing element (promotion / declSub) is present yet the structural
    /// `comp₁` fails to strictly drop.
    pub s_star_wit: Vec<String>,
    /// §30.4 — one full hand-verification dump for the first promotion-present
    /// S★ violation.
    pub s_star_detail: Vec<String>,
    /// §26.7 — one full recursive dump (chain + shared derivation trees) for
    /// hand-verification of the first violation found.
    pub route1_detail: Vec<String>,
    /// §81 INV-D — witnesses of `.cons`-endpoint reachable chains that hold a
    /// promotion (the decisive INV-D failure case).
    pub invd_wit: Vec<String>,
    /// §88 Q-COCREATE — witnesses of promotions created into an
    /// `AllAdtHeaded ∧ .cons`-ended child chain, per site.
    pub cocreate_wit: Vec<String>,
    /// §91 Q-NOWRAP — witnesses of shape-wrapped-ADT `.subst`/`.declSub` births.
    pub nowrap_wit: Vec<String>,
    /// §10 — sample laundering-`declSub` states reached by the `fgx` search,
    /// to show the shape is legal (born from a `cons` declared type).
    pub declsub_witness: Vec<String>,
    /// The `run` depth cap; Python hard-codes 40 (`genchain_model_v2.py:2436`).
    pub depth_cap: u32,
    /// Drive the generators with the bit-exact CPython `random.Random` instead
    /// of the crate's xorshift, so a run can be compared draw-for-draw with
    /// `genchain_model_v2.py`.  See `report-rust-model-agent.md` §5.
    pub use_pyrng: bool,
    /// ⚠⚠ **§45: the last `children` call returned a *normalisation* rewrite.**
    ///
    /// `composeFuel` runs `GenChain.normaliseFullFlip` as a plain `match`
    /// scrutinee, **not** as a `rec` call: verified at source — 17 recursive
    /// closures, one normalisation call, and `decreasing_by` is exactly 17
    /// `fuelLt` goals with none for the normalisation.  So Lean has **no
    /// measure obligation** on a normalisation step, and a model that scores
    /// one manufactures walls that Lean never has to climb.
    ///
    /// `pushFlip?` is the first normalisation rewrite that provably *cannot*
    /// decrease the composition measure — its own subtype gives
    /// `npromoAt` equal, `declSize` equal, `mass ≤`, and only `flipCount <`.
    pub norm_step: bool,
    /// The family the most recent `hand_out` drew from, for the §4 coverage
    /// counter "hand-out of the LAST family element".
    pub last_handout_fam: Option<FamId>,

    /// **Which chain ENDS the last `lean_arm` call actually consulted.**
    /// Bit 0 = the head (`chain[0]`), bit 1 = the tail (`chain[len-1]`); a scan
    /// over every element sets both.
    ///
    /// ⚠ Instrumentation for `arm_of_consults_the_ends_lean_reads`, which
    /// compares this against the generated `CHAIN_VIEW_READS` tag. It exists
    /// because defects M4, M5 and M8 were all "the model tests one end where
    /// Lean reads the other (or both)", and no check could see that as long as
    /// the model never said which end it had looked at.
    pub arm_ends: u8,

    /// **⚠ COUNTERFACTUAL: suppress step 1's `Gen.asMutBorrowF?`.**
    ///
    /// Step 1 has **landed** in shipped `Step/Loans.lean`, so the model now
    /// mirrors it **unconditionally** — `asMutBorrowB? → asMutBorrowF? →
    /// asMutBorrow?` reads through one `Gen.flip` down to a `base`.
    ///
    /// ⚠⚠ This flag runs the model as it was **before** step 1, purely to
    /// measure what the edit actually bought. Default `false` = shipped
    /// behaviour; `--pre-step1` turns the counterfactual on.
    pub simulate_pre_step1_mutborrow: bool,

    /// **⚠⚠ DEFECT D2 — `composeMutBorrow` over-claims `mutBorrowDeadRight`.**
    ///
    /// `lean_arm`'s `mb_ok` and `gc_has_elem_view` both accept an element whose
    /// rule is `Subtype-MutableBorrow-Dead-Right` as readable by the mutable-
    /// borrow family.  Read at source, `SubtypeVT.descMutBorrow?`
    /// (`Step/Loans.lean:1172-1256`) cases the derivation and has an arm for
    /// `| mutBorrow …` at each of the three variances and `| _ => exact none`
    /// otherwise — so a `mutBorrowDeadRight` element is **not** read by
    /// `Gen.asMutBorrow?`, and `GenChain.asMutBorrow?` (a uniform walk) declines
    /// any chain containing one.
    ///
    /// The mirror view `SubtypeVT.descShrBorrow?` (`:1780`) is the same shape
    /// and the model does **not** accept `shrBorrowDeadRight` there, so the two
    /// families were already inconsistent with each other.
    ///
    /// Over-claiming service **hides** decline-set members, which is the one
    /// direction this model's documented bias does not cover — so the strict
    /// reading is available, but **opt-in**: turning it on by default would move
    /// every historic residue number in the reports.
    pub strict_mutborrow_dead_right: bool,

    // cached name ids
    pub n_a0: NameId,
    pub n_a1: NameId,
    pub n_b0: NameId,
    pub n_x: NameId,
}

impl Default for Ctx {
    fn default() -> Self {
        Self::new()
    }
}

impl Ctx {
    pub fn new() -> Ctx {
        let mut names = Names::default();
        let n_a0 = names.id("a0");
        let n_a1 = names.id("a1");
        let n_b0 = names.id("b0");
        let n_x = names.id("X");
        Ctx {
            vals: ValArena::default(),
            names,
            ds: Vec::new(),
            svs: Vec::new(),
            fams: Vec::new(),
            skels: HashMap::new(),
            sv_skels: HashMap::new(),
            skel_count: 0,
            decls: Decls::default(),
            sh: crate::shapes::ShapeStats::default(),
            families: HashSet::new(),
            family_nodes: HashSet::new(),
            fam_nodes: HashMap::new(),
            handed: HashMap::new(),
            node_fams: HashMap::new(),
            stats: Stats::default(),
            viol: HashMap::new(),
            total: 0,
            max_depth: 0,
            cur_depth: 0,
            cov_depth: BTreeMap::new(),
            union_ustruct_example: None,
            twins: Vec::new(),
            losses: Vec::new(),
            payfail: Vec::new(),
            hcheck: false,
            hwitness: Vec::new(),
            extremal_lb: Vec::new(),
            cmax_lb: Vec::new(),
            pairwise_lb: Vec::new(),
            pairwise_state_wit: Vec::new(),
            route1_wit: Vec::new(),
            route1_detail: Vec::new(),
            invd_wit: Vec::new(),
            cocreate_wit: Vec::new(),
            nowrap_wit: Vec::new(),
            s_star_wit: Vec::new(),
            s_star_detail: Vec::new(),
            field_share_wit: Vec::new(),
            tail_wit: Vec::new(),
            declsub_witness: Vec::new(),
            depth_cap: 40,
            use_pyrng: false,
            norm_step: false,
            last_handout_fam: None,
            arm_ends: 0,
            simulate_pre_step1_mutborrow: false,
            strict_mutborrow_dead_right: false,
            n_a0,
            n_a1,
            n_b0,
            n_x,
        }
    }

    // -- value constructors --------------------------------------------------

    pub fn lit(&mut self) -> ValId {
        self.vals.intern(Val::Lit)
    }
    pub fn var(&mut self, n: NameId) -> ValId {
        self.vals.intern(Val::Var(n))
    }
    pub fn vbox(&mut self, a: ValId) -> ValId {
        self.vals.intern(Val::Box(a))
    }
    pub fn bot(&mut self, a: ValId) -> ValId {
        self.vals.intern(Val::Bot(a))
    }
    pub fn mutl(&mut self, a: ValId) -> ValId {
        self.vals.intern(Val::MutL(a))
    }
    pub fn shrl(&mut self, a: ValId) -> ValId {
        self.vals.intern(Val::ShrL(a))
    }
    pub fn shrb(&mut self, a: ValId) -> ValId {
        self.vals.intern(Val::ShrB(a))
    }
    pub fn mutb(&mut self, p: ValId, c: ValId) -> ValId {
        self.vals.intern(Val::MutB(p, c))
    }
    pub fn tuple(&mut self, xs: Vec<ValId>) -> ValId {
        self.vals.intern(Val::Tuple(xs))
    }
    pub fn adt(&mut self, t: NameId, xs: Vec<ValId>) -> ValId {
        self.vals.intern(Val::Adt(t, xs))
    }
    pub fn cons(&mut self, t: NameId, n: usize, xs: Vec<ValId>, fs: Vec<ValId>) -> ValId {
        self.vals.intern(Val::Cons(t, n, xs, fs))
    }
    /// Rebuild `(tag, content)` for the one-argument shapes.
    pub fn wrap1(&mut self, t: Tag, a: ValId) -> ValId {
        match t {
            Tag::Box => self.vbox(a),
            Tag::MutL => self.mutl(a),
            Tag::ShrL => self.shrl(a),
            Tag::ShrB => self.shrb(a),
            Tag::Bot => self.bot(a),
            _ => unreachable!("wrap1"),
        }
    }

    // -- `Value.substDecl` — Python lines 147-165 ---------------------------

    pub fn subst_decl(&mut self, td: &Decl, s: &[ValId], v: ValId) -> ValId {
        match self.vals.get(v).clone() {
            Val::Lit => v,
            Val::Var(nm) => match td.tyvar_index(nm) {
                Some(j) if j < s.len() => s[j],
                _ => v,
            },
            Val::Tuple(xs) => {
                let ys: Vec<ValId> = xs.iter().map(|&x| self.subst_decl(td, s, x)).collect();
                self.tuple(ys)
            }
            Val::MutB(p, c) => {
                let p2 = self.subst_decl(td, s, p);
                let c2 = self.subst_decl(td, s, c);
                self.mutb(p2, c2)
            }
            Val::Box(a) => {
                let a2 = self.subst_decl(td, s, a);
                self.vbox(a2)
            }
            Val::Bot(a) => {
                let a2 = self.subst_decl(td, s, a);
                self.bot(a2)
            }
            Val::MutL(a) => {
                let a2 = self.subst_decl(td, s, a);
                self.mutl(a2)
            }
            Val::ShrL(a) => {
                let a2 = self.subst_decl(td, s, a);
                self.shrl(a2)
            }
            Val::ShrB(a) => {
                let a2 = self.subst_decl(td, s, a);
                self.shrb(a2)
            }
            Val::Adt(t, xs) => {
                let ys: Vec<ValId> = xs.iter().map(|&x| self.subst_decl(td, s, x)).collect();
                self.adt(t, ys)
            }
            Val::Cons(t, n, xs, fs) => {
                let ys: Vec<ValId> = xs.iter().map(|&x| self.subst_decl(td, s, x)).collect();
                let gs: Vec<ValId> = fs.iter().map(|&x| self.subst_decl(td, s, x)).collect();
                self.cons(t, n, ys, gs)
            }
        }
    }

    // -- `occ_pol` — Python lines 168-203 -----------------------------------

    /// The join of the polarities at which `name` occurs in `sigma`, when
    /// `sigma` is read at polarity `p`; `None` when it does not occur.
    ///
    /// Note `WfVariance-Bottom` has **no** premise, so an occurrence under a
    /// `⊥` contributes nothing (Python's docstring at line 172).
    pub fn occ_pol(&self, name: NameId, sigma: ValId, p: i8) -> Res<Option<i8>> {
        Ok(match self.vals.get(sigma) {
            Val::Var(n) => {
                if *n == name {
                    Some(p)
                } else {
                    None
                }
            }
            Val::Lit => None,
            Val::Bot(_) => None,
            Val::Box(a) | Val::MutL(a) | Val::ShrL(a) | Val::ShrB(a) => {
                self.occ_pol(name, *a, p)?
            }
            Val::Tuple(xs) => {
                let mut acc = None;
                for &x in xs {
                    acc = vjoin(acc, self.occ_pol(name, x, p)?);
                }
                acc
            }
            Val::MutB(pr, cu) => vjoin(
                self.occ_pol(name, *pr, vrev(p))?,
                self.occ_pol(name, *cu, p)?,
            ),
            Val::Adt(t, xs) => {
                let ud = self.decls.get(*t)?.clone();
                let mut acc = None;
                for (j, &x) in xs.iter().enumerate() {
                    let v = ud.variance(j)?;
                    acc = vjoin(acc, self.occ_pol(name, x, vcompose(p, v))?);
                }
                acc
            }
            Val::Cons(t, _, xs, fs) => {
                // Python builds `("adt", sigma[1], sigma[3])` and recurses; the
                // ADT arm needs a `ValId`, so replicate the arm inline rather
                // than interning (which would need `&mut self`).
                let ud = self.decls.get(*t)?.clone();
                let mut acc = None;
                for (j, &x) in xs.iter().enumerate() {
                    let v = ud.variance(j)?;
                    acc = vjoin(acc, self.occ_pol(name, x, vcompose(p, v))?);
                }
                for &x in fs {
                    acc = vjoin(acc, self.occ_pol(name, x, p)?);
                }
                acc
            }
        })
    }

    // -- `Value.declOccW` — Python lines 206-224 ----------------------------

    /// `occW(sigma, weight)`: the premise mass a declared type can still
    /// consume, charged once per **occurrence** of a type variable.
    pub fn occ_w(&self, sigma: ValId, w: &Weight) -> u32 {
        match self.vals.get(sigma) {
            Val::Var(n) => self.weight_of(w, *n),
            Val::Lit => 0,
            Val::Box(a) | Val::Bot(a) | Val::MutL(a) | Val::ShrL(a) | Val::ShrB(a) => {
                self.occ_w(*a, w)
            }
            Val::Tuple(xs) => xs.iter().map(|&x| self.occ_w(x, w)).sum(),
            Val::MutB(p, c) => self.occ_w(*p, w) + self.occ_w(*c, w),
            Val::Adt(_, xs) => xs.iter().map(|&x| self.occ_w(x, w)).sum(),
            Val::Cons(_, _, xs, fs) => {
                xs.iter().map(|&x| self.occ_w(x, w)).sum::<u32>()
                    + fs.iter().map(|&x| self.occ_w(x, w)).sum::<u32>()
            }
        }
    }

    fn weight_of(&self, w: &Weight, nm: NameId) -> u32 {
        match w {
            // `_pbar_weight` — Python lines 621-628
            Weight::Pbar(f, td) => match td.tyvar_index(nm) {
                Some(j) => self.fam(*f).get(j).map_or(0, |&p| self.sv_size(p)),
                None => 0,
            },
            // `_qbar_weight` — Python lines 631-638
            Weight::Qbar(q, td) => match td.tyvar_index(nm) {
                Some(j) => q.get(j).map_or(0, |&d| self.dsize(d)),
                None => 0,
            },
        }
    }

    // -- `field_types` / `infer_variances` — Python lines 279-306 ------------

    pub fn field_types(&mut self, t: NameId, n: usize, s: &[ValId]) -> Res<Vec<ValId>> {
        let td = self.decls.get(t)?.clone();
        let ctor = crate::err::idx(&td.ctors, n, "field_types: ctor")?.clone();
        Ok(ctor.iter().map(|&f| self.subst_decl(&td, s, f)).collect())
    }

    /// `infer_variances` — the join of the polarities at which each parameter
    /// occurs in the constructor field types, read at `covariant`; `covariant`
    /// for an absent parameter.
    pub fn infer_variances(&self, td: &Decl) -> Res<Vec<i8>> {
        let mut out = Vec::with_capacity(td.tyvars.len());
        for &name in &td.tyvars {
            let mut acc = None;
            for ctor in &td.ctors {
                for &f in ctor {
                    acc = vjoin(acc, self.occ_pol(name, f, COV)?);
                }
            }
            out.push(acc.unwrap_or(COV));
        }
        Ok(out)
    }

    /// Create a declaration, infer its variances and install it in `DECLS`.
    ///
    /// Python writes `DECLS[n] = d; d.variances = infer_variances(d)` (and
    /// sometimes the two in the other order).  No declaration in the model ever
    /// refers to itself — `random_decl_type` chooses `U` from `list(DECLS)`
    /// *before* the new declaration is inserted — so the two orders agree, and
    /// the `RefCell` here makes the difference unobservable in any case.
    pub fn install(
        &mut self,
        name: NameId,
        tyvars: Vec<NameId>,
        ctors: Vec<Vec<ValId>>,
    ) -> Res<Rc<Decl>> {
        let n = tyvars.len();
        let d = Decl::new(name, tyvars, vec![COV; n], ctors);
        self.decls.insert(d.clone());
        let vs = self.infer_variances(&d)?;
        *d.variances.borrow_mut() = vs;
        Ok(d)
    }

    /// Bump a §4 coverage counter and record the depth of the first hit.
    pub fn cov_hit(&mut self, key: &str) {
        bump(&mut self.stats.cov, key);
        let d = self.cur_depth;
        self.cov_depth.entry(key.to_string()).or_insert(d);
    }

    pub fn note(&mut self, kind: &str, key: String) {
        self.stats.unhandled.bump(format!("('{kind}', {key})"));
    }
}

/// The two `Value.declOccW` weightings.
pub enum Weight<'a> {
    Pbar(FamId, &'a Decl),
    Qbar(&'a [DId], &'a Decl),
}

/// `Err` re-export convenience for modules that only need the constructor.
pub fn unhandled<T>(s: impl Into<String>) -> Res<T> {
    Err(Err::Unhandled(s.into()))
}
