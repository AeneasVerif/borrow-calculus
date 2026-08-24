//! §77 — the `F`-side block birth, the splices, and the measure *shapes*.
//!
//! Port of the `§77` section of `genchain_model_v2.py` (`chain_decl_mass`,
//! `fsize`, `SHAPES`, `tkind`, `score`, `gate_steps`, `walk`, `place_struct`,
//! `place_gate`, `place_mutborrow`, `_wild`, `main_shapes`).
//!
//! §76.4 of `reports/report-nodes-gate-agent.md` records that the model reports
//! zero violations while performing **zero `F`-side block births**, so it is
//! evidence neither for nor against the reordering §75.5 landed.  Everything
//! here exists to remove that blindness.

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::ctx::{bump, Ctx, Weight};
use crate::deriv::{DId, Head, Kid, Rule, SvId};
use crate::elem::{block, Elem};
use crate::err::{Err, Res};
use crate::measure::State;
use crate::rng::Rng;
use crate::value::*;

/// The measure shapes, in the Python module's insertion order.
pub const SHAPE_NAMES: [&str; 16] = [
    "lo",
    "hi",
    "mid",
    "sum",
    "massfirst",
    "gctop",
    "gctoplo",
    "bd_lo",
    "bd_hi",
    "bd_gctop",
    "bdc_lo",
    "bdc_hi",
    "bdm_hi",
    "bdu_hi",
    "bdu_lo",
    "const",
];

pub fn shape_names() -> &'static [&'static str] {
    &SHAPE_NAMES
}

pub type Sh = [u32; 5];

fn fmt_sh(s: Sh) -> String {
    format!("({}, {}, {}, {}, {})", s[0], s[1], s[2], s[3], s[4])
}

fn pybool(b: bool) -> &'static str {
    if b {
        "True"
    } else {
        "False"
    }
}

pub type Gr = [u32; 7];
pub type Ch = [u32; 9];
pub type Ch8 = [u32; 8];

fn fmt_ch8(s: Ch8) -> String {
    format!(
        "({}, {}, {}, {}, {}, {}, {}, {})",
        s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]
    )
}

fn fmt_ch(s: Ch) -> String {
    format!(
        "({}, {}, {}, {}, {}, {}, {}, {}, {})",
        s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7], s[8]
    )
}

/// The frozen `GC` triple, plus whether it came from a **genuine gate entry**.
/// Only a real one carries evidence; a seeded one is a lower bound and makes
/// every splice test spuriously hard — which is what makes it a usable negative
/// control.
#[derive(Clone, Copy, Debug, Default)]
pub struct Frozen {
    pub c1: u32,
    pub decl: u32,
    pub mass: u32,
    /// Whether the triple came from a **genuine gate entry**.
    pub real: bool,
    /// `bdecl` — the one-declaration-deep birth budget (§29.10).
    pub bd: u32,
    pub len: u32,
    pub cs: u32,
    /// `bdc` — the budget summed per element over the declaration closure.
    pub bdc: u32,
    /// `bdm` — the same, maxed rather than summed.
    pub bdm: u32,
    /// `bdu` — the same, counted as a **set** over the whole chain.
    pub bdu: u32,
}

fn fmt_gr(s: Gr) -> String {
    format!(
        "({}, {}, {}, {}, {}, {}, {})",
        s[0], s[1], s[2], s[3], s[4], s[5], s[6]
    )
}

#[derive(Default)]
pub struct ShapeStats {
    pub fire: BTreeMap<String, u64>,
    pub c1: BTreeMap<String, BTreeMap<String, u64>>,
    pub viol: BTreeMap<String, BTreeMap<String, u64>>,
    pub ex: BTreeMap<(String, String), Vec<(Sh, Sh)>>,
    pub gex: BTreeMap<(String, String), Vec<(Gr, Gr)>>,
    pub cex: BTreeMap<(String, String), Vec<(Ch, Ch)>>,
    pub c8ex: BTreeMap<(String, String), Vec<(Ch8, Ch8)>>,
    /// §78 `splice_iff`, bucketed `real|seeded / afterbirth|nobirth / driver`.
    pub splice: BTreeMap<String, BTreeMap<String, u64>>,
    pub sex: BTreeMap<String, Vec<(Frozen, (u32, u32, u32))>>,
    pub wall: BTreeMap<String, u64>,
    pub wallex: Vec<String>,
    /// §36 — birth stamps: `id(node) -> stamp`, reset per entry chain.
    pub stamp: std::collections::HashMap<DId, u32>,
    pub stampq: BTreeMap<String, u64>,
    pub fresh: BTreeMap<String, BTreeMap<String, u64>>,
    pub freshex: Vec<String>,
    pub cgate: BTreeMap<String, u64>,
    pub cgatex: Vec<String>,
    /// §39 — can the field case consume a node from a duplicated family?
    pub consume: BTreeMap<String, u64>,
    pub consumex: Vec<String>,
    /// §40 — which `composeFuel` arm claims a spliced chain.
    pub arms: BTreeMap<String, u64>,
    pub armsx: Vec<String>,
    /// §50 — link 3: `Fresh` of the field chain (d) needs.
    pub dfield: BTreeMap<String, u64>,
    /// **GLOBAL COVERAGE — the fall-through residue enumeration.**
    /// Fixed key set (hard-capped at 400); `residuex` hard-capped at 8.
    pub residue: BTreeMap<String, u64>,
    pub residuex: Vec<String>,
    pub lever: BTreeMap<String, BTreeMap<String, u64>>,
    pub margin: BTreeMap<String, Vec<(i64, i64, u32)>>,
    pub driver: String,
    pub skip: BTreeMap<String, u64>,
}

impl Ctx {
    /// `chain_decl_mass` — the **chain's own** `(GenChain.decl, GenChain.mass)`.
    ///
    /// `decl_mass` folds an `F` state's carried derivation into the mass; that
    /// sum *is* the pre-§75 third component, so it cannot be used when
    /// `ForgettableT.size` is to be ranked in a component of its own.
    pub fn chain_decl_mass(&mut self, st: &State) -> (u32, u32) {
        let chain = st.chain();
        let mut decl: u32 = chain.iter().map(|e| self.edecl_size(e)).sum();
        let mut mass: u32 = chain.iter().map(|e| self.emass(e)).sum();
        if let State::FG(_, sigma, qbar, td) = st {
            decl += self.vals.size_of(*sigma);
            mass += self.occ_w(*sigma, &Weight::Qbar(qbar, td));
        }
        (decl, mass)
    }

    /// `fsize` — `ForgettableT.size`, the quantity §75.5 gave a component of its
    /// own.
    ///
    /// ⚠ A `GC` state carries **no** forgettability derivation, so the only
    /// honest padding of `GenChain.measure` in that slot is `0`.  That is
    /// precisely `SpliceMeasure.gateStep_FLt_false` (§76.2a): `0 < hf.size`
    /// always, so the slot *rises* at every `GC → F` step whose `comp₁` ties.
    pub fn fsize(&self, st: &State) -> u32 {
        match st {
            State::GC(_) => 0,
            State::F(_, d) => self.dsize(*d),
            // `FGen`'s target.  ⚠ Lean has no `FGen` recursion yet (§76.5), so
            // this padding is the model's own choice and the `FG` rows are
            // reported separately.
            State::FG(_, _, qbar, _) => 1 + qbar.iter().map(|&q| self.dsize(q)).sum::<u32>(),
        }
    }

    /// The declaration names occurring in a value or declared type.
    fn decls_in(&self, v: ValId, acc: &mut std::collections::BTreeSet<NameId>) {
        match self.vals.get(v).clone() {
            Val::Adt(t, xs) => {
                acc.insert(t);
                for x in xs {
                    self.decls_in(x, acc);
                }
            }
            Val::Cons(t, _, xs, fs) => {
                acc.insert(t);
                for x in xs.into_iter().chain(fs) {
                    self.decls_in(x, acc);
                }
            }
            Val::Tuple(xs) => {
                for x in xs {
                    self.decls_in(x, acc);
                }
            }
            Val::MutB(a, b) => {
                self.decls_in(a, acc);
                self.decls_in(b, acc);
            }
            Val::Box(a) | Val::Bot(a) | Val::MutL(a) | Val::ShrL(a) | Val::ShrB(a) => {
                self.decls_in(a, acc)
            }
            _ => {}
        }
    }

    /// The declarations reachable from `names`, **transitively through their own
    /// constructor field types**.  §29.10's charge read one declaration deep, so
    /// descending an ADT header into a type argument moved to an *unrelated*
    /// declaration and the charge jumped; closing the reachability makes it
    /// monotone.
    fn decl_closure(
        &mut self,
        names: &std::collections::BTreeSet<NameId>,
    ) -> std::collections::BTreeSet<NameId> {
        let mut seen = std::collections::BTreeSet::new();
        let mut work: Vec<NameId> = names.iter().copied().collect();
        while let Some(n) = work.pop() {
            if seen.contains(&n) || !self.decls.contains(n) {
                continue;
            }
            seen.insert(n);
            let d = self.decls.get(n).unwrap().clone();
            for ctor in &d.ctors {
                for &f in ctor {
                    let mut acc = std::collections::BTreeSet::new();
                    self.decls_in(f, &mut acc);
                    work.extend(acc);
                }
            }
        }
        seen
    }

    fn budget_of_closure(&mut self, cl: &std::collections::BTreeSet<NameId>) -> u32 {
        let mut tot = 0;
        for &n in cl {
            let d = self.decls.get(n).unwrap().clone();
            for ctor in &d.ctors {
                for &f in ctor {
                    tot += self.vals.size_of(f);
                }
            }
        }
        tot
    }

    /// The declaration names an element's endpoints and declared type mention.
    ///
    /// ⚠ A block must be read at its **endpoints**, not at its declared type
    /// alone: `Gen.subst`'s ends are `σ.substDecl T_d αs τs`, so declarations
    /// arriving through the *instantiation* are reachable from it and
    /// `Gen.handOut?` materialises exactly those.
    fn decls_of_elem(&mut self, e: &Elem) -> std::collections::BTreeSet<NameId> {
        let mut vals: Vec<Option<ValId>> = Vec::new();
        match e {
            Elem::B(s) => {
                vals.push(self.sv_left(*s));
                vals.push(self.sv_right(*s));
            }
            Elem::S(b) => {
                vals.push(Some(b.sigma));
                vals.push(self.left_end(e));
                vals.push(self.right_end(e));
            }
            Elem::F(_) => {}
            Elem::O(_, _) => {}
            Elem::D(a, b, _) => {
                vals.push(Some(*a));
                vals.push(Some(*b));
            }
        }
        let mut acc = std::collections::BTreeSet::new();
        for v in vals.into_iter().flatten() {
            self.decls_in(v, &mut acc);
        }
        acc
    }

    fn budget_of_elem(&mut self, e: &Elem) -> u32 {
        let acc = self.decls_of_elem(e);
        let cl = self.decl_closure(&acc);
        self.budget_of_closure(&cl)
    }

    /// `comp₂` as `decl` plus the per-element closure budget, **summed**.
    pub fn chain_bdc_mass(&mut self, st: &State) -> (u32, u32) {
        let (d, m) = self.chain_decl_mass(st);
        let es = st.chain().to_vec();
        let extra: u32 = es.iter().map(|e| self.budget_of_elem(e)).sum();
        (d + extra, m)
    }

    /// …**maxed** rather than summed.  The `F → GC` splice hands back
    /// `curs ++ [base] ++ proms` — the whole `F` chain's descendants twice — so a
    /// sum roughly doubles across it; a max does not.
    pub fn chain_bdmax_mass(&mut self, st: &State) -> (u32, u32) {
        let (d, m) = self.chain_decl_mass(st);
        let es = st.chain().to_vec();
        let mx = es.iter().map(|e| self.budget_of_elem(e)).max().unwrap_or(0);
        (d + mx, m)
    }

    /// …counted as a **SET over the whole chain**: a declaration reachable from
    /// two elements is charged once, exactly as `GenChain.comp₁` counts a node
    /// once.  The splice's two sides have the same closure as the borrow they
    /// came from, so the duplication is free.
    pub fn chain_bdu_mass(&mut self, st: &State) -> (u32, u32) {
        let (d, m) = self.chain_decl_mass(st);
        let es = st.chain().to_vec();
        let mut acc = std::collections::BTreeSet::new();
        for e in &es {
            acc.extend(self.decls_of_elem(e));
        }
        let cl = self.decl_closure(&acc);
        (d + self.budget_of_closure(&cl), m)
    }

    /// `_bdecl_of_base` — a `base` element charged for the declared field types
    /// it can give birth to.  Not a re-ordering but a different `comp₂`: §75.2's
    /// refutation of `lo` is that `GenChain.decl` goes `0 → sizeOf σ` because
    /// `Gen.declSize` charges a `base` element **nothing**.
    fn bdecl_of_base(&mut self, e: &Elem) -> u32 {
        // ⚠ `Gen.declSize` is flip-transparent (`| .flip g => g.declSize`,
        // `GEN_FLIP_CLAUSES`), so a flipped base is charged exactly as the bare
        // one.  The raw match charged it 0.  Found by `tests/flip_binding.rs`,
        // not by reading — a sixth instance of the front/end-family class.
        let Elem::B(s) = unflip(e) else { return 0 };
        for v in [self.sv_left(*s), self.sv_right(*s)] {
            let Some(v) = v else { continue };
            let (t, n) = match self.vals.get(v).clone() {
                Val::Adt(t, _) => (t, 0usize),
                Val::Cons(t, n, _, _) => (t, n),
                _ => continue,
            };
            let Ok(td) = self.decls.get(t).cloned() else {
                continue;
            };
            if n < td.ctors.len() {
                return 1 + td.ctors[n].iter().map(|&f| self.vals.size_of(f)).sum::<u32>();
            }
        }
        0
    }

    fn chain_bdecl_mass(&mut self, st: &State) -> (u32, u32) {
        let (d, m) = self.chain_decl_mass(st);
        let extra: u32 = st
            .chain()
            .to_vec()
            .iter()
            .map(|e| self.bdecl_of_base(e))
            .sum();
        (d + extra, m)
    }

    /// One shape, by name.  The order on every one of them is plain
    /// lexicographic — `FLt` is lexicographic on four `Nat`s and `MLt` on three,
    /// so tuple comparison is literal.
    pub fn shape(&mut self, name: &str, st: &State, c1: u32) -> Sh {
        let isgc = matches!(st, State::GC(_));
        let f = self.fsize(st);
        match name {
            // **Pre-§75**: `(comp₁, decl, mass + size)` — `ForgettableT.size`
            // *below* `GenChain.decl`.  `SpliceMeasure.gateStep_MLt_old` orders
            // the gate step with this; `StructArmNodes.MLt_fails_of_tie`
            // refutes it at block birth.
            "lo" => {
                let (d, m) = self.chain_decl_mass(st);
                [c1, d, m + f, 0, 0]
            }
            // **§75.5, what `ForgetBack.lean` carries now.**
            "hi" => {
                let (d, m) = self.chain_decl_mass(st);
                [c1, f, d, m, 0]
            }
            "mid" => {
                let (d, m) = self.chain_decl_mass(st);
                [c1, d, f, m, 0]
            }
            "sum" => {
                let (d, m) = self.chain_decl_mass(st);
                [c1, d + f, m, 0, 0]
            }
            "massfirst" => {
                let (d, m) = self.chain_decl_mass(st);
                [c1, m + f, d, 0, 0]
            }
            // **A fifth component.**  §76.2(a) kills `hi` at the gate because a
            // `GC` state must pad the size slot with `0` and `0 < hf.size`.  The
            // padding is a *choice*: rank the `GC` side **above** every `F`
            // state in that slot.  In Lean that is `Option Nat` with `none`
            // maximal, or one extra `Nat` that is `1` on `GC` and `0` on `F`.
            "gctop" => {
                let (d, m) = self.chain_decl_mass(st);
                [c1, if isgc { 1 } else { 0 }, f, d, m]
            }
            "gctoplo" => {
                let (d, m) = self.chain_decl_mass(st);
                [c1, if isgc { 1 } else { 0 }, d, m + f, 0]
            }
            "bd_lo" => {
                let (d, m) = self.chain_bdecl_mass(st);
                [c1, d, m + f, 0, 0]
            }
            "bd_hi" => {
                let (d, m) = self.chain_bdecl_mass(st);
                [c1, f, d, m, 0]
            }
            "bd_gctop" => {
                let (d, m) = self.chain_bdecl_mass(st);
                [c1, if isgc { 1 } else { 0 }, f, d, m]
            }
            "bdc_lo" => {
                let (d, m) = self.chain_bdc_mass(st);
                [c1, d, m + f, 0, 0]
            }
            "bdc_hi" => {
                let (d, m) = self.chain_bdc_mass(st);
                [c1, f, d, m, 0]
            }
            "bdm_hi" => {
                let (d, m) = self.chain_bdmax_mass(st);
                [c1, f, d, m, 0]
            }
            "bdu_hi" => {
                let (d, m) = self.chain_bdu_mass(st);
                [c1, f, d, m, 0]
            }
            "bdu_lo" => {
                let (d, m) = self.chain_bdu_mass(st);
                [c1, d, m + f, 0, 0]
            }
            // **Negative control for the scorer itself** (§65.5): a constant is
            // never strictly less than itself, so this must report exactly as
            // many violations as there are firings, in every class.
            "const" => [0, 0, 0, 0, 0],
            _ => unreachable!("shape {name}"),
        }
    }

    fn nblocks(st: &State) -> usize {
        // ⚠ **A second site of the same bug** (§42.3): a `Gen.flip` over a
        // `Gen.subst` is still a block — `Gen.declSize | .flip g => g.declSize`
        // — so counting `Elem::S` without unflipping under-counts blocks on
        // exactly the chains the splice produces, and `tkind` then fails to
        // classify a block birth.
        st.chain()
            .iter()
            .filter(|e| matches!(unflip(e), Elem::S(_)))
            .count()
    }

    /// `gc_triple` — `(c.comp₁, c.decl, c.mass)`, the `GC` phase's triple, which
    /// §78's grading **freezes** at the moment the `F` phase is entered.
    pub fn gc_triple(&mut self, st: &State, c1: u32, real: bool) -> Frozen {
        let (d, m) = self.chain_decl_mass(st);
        let (bd, _) = self.chain_bdecl_mass(st);
        let (bdc, _) = self.chain_bdc_mass(st);
        let (bdm, _) = self.chain_bdmax_mass(st);
        let (bdu, _) = self.chain_bdu_mass(st);
        Frozen {
            c1,
            decl: d,
            mass: m,
            real,
            bd,
            len: st.chain().len() as u32,
            cs: self.measure_chainsum(st).unwrap_or((0, 0, 0)).0,
            bdc,
            bdm,
            bdu,
        }
    }

    /// **§78's phase grading** (`ForgetBack.lean:245`, landed by the Lean agent
    /// during this session):
    ///
    /// ```text
    /// Ψ(GC c)       = (c.comp₁, c.decl, c.mass, 1, 0,       0,      0     )
    /// Ψ(F X (c,hf)) = (X₁,      X₂,     X₃,     0, hf.size, c.decl, c.mass)
    /// ```
    ///
    /// with `X` the `GC` triple **frozen** at gate entry.  This is `gctop`'s
    /// phase flag with the `GC` triple hoisted *above* it and held constant
    /// through the whole `F` phase, so the `F → GC` splice is charged against
    /// `X` rather than against the `F` state's own chain — exactly the
    /// comparison `gctop` fails.  Plain lexicographic order on the seven
    /// components is the grading: `GC → F` ties the first three and drops the
    /// flag (`gateStep_free`), `F → F` ties the first four and pays with
    /// `hf.size`, and `F → GC` reduces to `MLt (k.comp₁, k.decl, k.mass) X`
    /// (`splice_iff`).
    ///
    /// ⚠ When the walk starts *at* an `F` state (the placed `struct` / `mutb`
    /// controls) there is no gate entry to read `X` from, so it is seeded with
    /// the root state's own triple.  A real `X` comes from a `GC` chain that
    /// contains this one plus the gate element, so the seed is a lower bound and
    /// the `F → GC` test is thereby made **harder**, not easier.
    pub fn grade(&mut self, st: &State, c1: u32, frozen: Option<Frozen>) -> Gr {
        let (d, m) = self.chain_decl_mass(st);
        if matches!(st, State::GC(_)) {
            return [c1, d, m, 1, 0, 0, 0];
        }
        let x = frozen.unwrap_or(Frozen { c1, decl: d, mass: m, ..Default::default() });
        [x.c1, x.decl, x.mass, 0, self.fsize(st), d, m]
    }

    /// **§78's grading with `comp₂` = the set-counted declaration budget.**
    pub fn grade_bdu(&mut self, st: &State, c1: u32, frozen: Option<Frozen>) -> Gr {
        let (d, m) = self.chain_bdu_mass(st);
        if matches!(st, State::GC(_)) {
            return [c1, d, m, 1, 0, 0, 0];
        }
        let x = frozen.unwrap_or(Frozen { c1, bdu: d, mass: m, ..Default::default() });
        [x.c1, x.bdu, x.mass, 0, self.fsize(st), d, m]
    }

    /// §78's grading with `comp₂` = the per-element summed closure budget.
    pub fn grade_bdc(&mut self, st: &State, c1: u32, frozen: Option<Frozen>) -> Gr {
        let (d, m) = self.chain_bdc_mass(st);
        if matches!(st, State::GC(_)) {
            return [c1, d, m, 1, 0, 0, 0];
        }
        let x = frozen.unwrap_or(Frozen { c1, bdc: d, mass: m, ..Default::default() });
        [x.c1, x.bdc, x.mass, 0, self.fsize(st), d, m]
    }

    /// …with the **maxed** budget.
    pub fn grade_bdm(&mut self, st: &State, c1: u32, frozen: Option<Frozen>) -> Gr {
        let (d, m) = self.chain_bdmax_mass(st);
        if matches!(st, State::GC(_)) {
            return [c1, d, m, 1, 0, 0, 0];
        }
        let x = frozen.unwrap_or(Frozen { c1, bdm: d, mass: m, ..Default::default() });
        [x.c1, x.bdm, x.mass, 0, self.fsize(st), d, m]
    }

    /// **Repair (c): merge `F` and `FG` into ONE phase — no sub-digit at all.**
    ///
    /// ```text
    /// key(GC c)        = (c₁, decl, mass, 1, 0,  0,    0,    0   )
    /// key(F/FG X c hb) = (X₁, X₂,   X₃,   0, c₁, size, decl, mass)
    /// ```
    ///
    /// ⚠ **This is the key §29.7 should have used.**  §78's module comment writes
    /// `Ψ(F X (c,hf)) = (X₁, X₂, X₃, 0, hf.size, c.decl, c.mass)`, omitting
    /// `ForgetState.comp₁`; `ForgetRec` and `FLt` carry it and §7.1's nine-wide
    /// key has it.  `grade` was built from the comment and is missing it.
    pub fn merged(&mut self, st: &State, c1: u32, frozen: Option<Frozen>) -> Ch8 {
        let (d, m) = self.chain_decl_mass(st);
        if matches!(st, State::GC(_)) {
            return [c1, d, m, 1, 0, 0, 0, 0];
        }
        let x = frozen.unwrap_or(Frozen { c1, decl: d, mass: m, ..Default::default() });
        [x.c1, x.decl, x.mass, 0, c1, self.fsize(st), d, m]
    }

    /// **Both repairs at once**: the merged phase on the set-counted budget.
    pub fn merged_bdu(&mut self, st: &State, c1: u32, frozen: Option<Frozen>) -> Ch8 {
        let (d, m) = self.chain_bdu_mass(st);
        if matches!(st, State::GC(_)) {
            return [c1, d, m, 1, 0, 0, 0, 0];
        }
        let x = frozen.unwrap_or(Frozen { c1, bdu: d, mass: m, ..Default::default() });
        [x.c1, x.bdu, x.mass, 0, c1, self.fsize(st), d, m]
    }

    /// **§7.1 of `Scratch/ChosenPhase.lean`** — the `GC` prefix, the `GC`/`F`
    /// digit, then a *second* digit inside `F` separating the normal sub-phase
    /// from the **chosen** one, which pins `comp₁` and `hf.size` to `0` and runs
    /// on the chain's `(decl, mass)` alone:
    ///
    /// ```text
    /// key(GC c)      = (c₁, decl, mass, 1, 0, 0,  0,        0,    0   )
    /// key(F  X c hb) = (X₁, X₂,   X₃,   0, 1, c₁, dsize hb, decl, mass)
    /// key(FG X c hb) = (X₁, X₂,   X₃,   0, 0, 0,  0,        decl, mass)
    /// ```
    ///
    /// The model's `FG` state is the chosen sub-phase: it is entered when the
    /// carried derivation stops being a child of the one the phase began with,
    /// which is exactly `children_F`'s `F → FG` edge.
    pub fn chosen(&mut self, st: &State, c1: u32, frozen: Option<Frozen>) -> Ch {
        let (d, m) = self.chain_decl_mass(st);
        if matches!(st, State::GC(_)) {
            return [c1, d, m, 1, 0, 0, 0, 0, 0];
        }
        let x = frozen.unwrap_or(Frozen { c1, decl: d, mass: m, ..Default::default() });
        if matches!(st, State::FG(_, _, _, _)) {
            return [x.c1, x.decl, x.mass, 0, 0, 0, 0, d, m];
        }
        [x.c1, x.decl, x.mass, 0, 1, c1, self.fsize(st), d, m]
    }

    /// **§78's `splice_iff`, and §78.3's free case, jointly** — the one number
    /// the landed `forgetMutBorrow` arm depends on.
    ///
    /// At an `F → GC` (or `FG → GC`) splice the obligation is
    /// `MLt (k.comp₁, k.decl, k.mass) gc.X`, and
    /// `FrozenGC.splice_free_of_decl_lt` (`ForgetBack.lean:1314`) discharges it
    /// with **no `mass` comparison at all** whenever `k.comp₁ ≤ X₁` and
    /// `k.decl < X₂`.  §79.3 asks whether the free case and the hard case share
    /// a trigger; both sides are bucketed and crossed here.
    fn splice_probe(&mut self, st: &State, k: &State, kc1: u32, x: Option<Frozen>) {
        let (kd, km) = self.chain_decl_mass(k);
        let x = x.unwrap_or_else(|| Frozen {
            c1: kc1,
            decl: kd,
            mass: km,
            ..Default::default()
        });
        let real = if x.real { "real" } else { "seeded" };
        let ok = (kc1, kd, km) < (x.c1, x.decl, x.mass);
        let born = Self::nblocks(st) > 0;
        let free = kc1 <= x.c1 && kd < x.decl;
        let tag = format!(
            "{real}/{}/{}",
            if born { "afterbirth" } else { "nobirth" },
            self.sh.driver
        );
        let dump: Option<String> = if ok && born && x.real && self.sh.driver != "bsplcF" {
            // §47: two ordered cases out of 83 063 — degenerate exclusion, or a
            // genuine route?  Two is few enough to dump individually.
            let nblk = st.chain().iter().filter(|e| matches!(unflip(e), Elem::S(_))).count();
            let nflip = k.chain().iter().filter(|e| matches!(e, Elem::F(_))).count();
            let fams: Vec<usize> = st
                .chain()
                .iter()
                .filter_map(|e| match unflip(e) {
                    Elem::S(b) => Some(self.fam(b.pbar).len()),
                    _ => None,
                })
                .collect();
            let heads: Vec<&str> = k.chain().iter().map(|e| self.ehead(e).py()).collect();
            Some(format!(
                "ORDERED-AFTERBIRTH driver={} |st|={} |k|={} nblk={} nflip={} fams={:?} kc1={} kd={} km={} X=({},{},{}) free={} heads={:?}",
                self.sh.driver, st.chain().len(), k.chain().len(), nblk, nflip, fams,
                kc1, kd, km, x.c1, x.decl, x.mass, free, heads
            ))
        } else {
            None
        };
        let c = self.sh.splice.entry(tag.clone()).or_default();
        bump(c, "fired");
        // §7.1 counter 3: does the splice occur from an `FG` state as well?
        bump(c, format!("parent {}", st.kind()));
        bump(c, if ok { "ORDERED" } else { "VIOLATION" });

        bump(
            c,
            format!(
                "comp1 {}",
                if kc1 < x.c1 {
                    "<"
                } else if kc1 == x.c1 {
                    "="
                } else {
                    ">"
                }
            ),
        );
        let rel = if kd < x.decl {
            "k.decl<X2"
        } else if kd == x.decl {
            "k.decl=X2"
        } else {
            "k.decl>X2"
        };
        bump(c, format!("{rel} & {}", if ok { "ORD" } else { "VIOL" }));
        // Python writes `C["free case applies"] += 1 if free else 0`, which
        // creates the key even at zero; match that so the two diff exactly.
        *c.entry("free case applies".to_string()).or_insert(0) += u64::from(free);
        if let Some(d) = dump {
            eprintln!("{d}");
        }
        let c = self.sh.splice.entry(tag.clone()).or_default();

        // ⚠ §77.5 attributes the hard case to `mass`.  Recording `mass`
        // separately decides whether that is what actually fails.
        bump(
            c,
            format!(
                "k.mass {}",
                if km < x.mass {
                    "<X3"
                } else if km == x.mass {
                    "=X3"
                } else {
                    ">X3"
                }
            ),
        );
        if free && !ok {
            bump(c, "!! FREE BUT UNORDERED (impossible)");
        }
        if ok && !free {
            bump(c, "ordered the HARD way (mass)");
        }
        if x.real {
            self.lever_probe(st, k, kc1, kd, km, x, born);
        }
        let _ = self.fresh_probe(st, k, x, born);
        if !ok {
            let e = self.sh.sex.entry(tag).or_default();
            if e.len() < 3 {
                e.push((x, (kc1, kd, km)));
            }
        }
    }

    /// `tkind` — the transition class, for coverage reporting.
    ///
    /// `target swap` is the class the model has that Lean's `forgetDispatch`
    /// does not: `children_F`'s `FORGET_RIGHT` / `mutLoanRight` peels *discard*
    /// the carried derivation and take a fresh one out of the chain's **last**
    /// element, so `ForgettableT.size` can **rise**.  Lean's `forgetFront` reads
    /// the chain's **head** and returns without recursing, so it has no measure
    /// obligation at all (§96.2).
    pub fn tkind(&self, st: &State, child: &State) -> String {
        let (a, b) = (st.kind(), child.kind());
        if Self::nblocks(child) > Self::nblocks(st) {
            return format!("{a}->{b} block birth");
        }
        if a != "GC" && b != "GC" && self.fsize(child) > self.fsize(st) {
            return format!("{a}->{b} target swap");
        }
        format!("{a}->{b}")
    }

    /// `score` — score one transition under every shape.
    ///
    /// `comp₁` is `measure_ustruct`'s — `DerivSkel.card` with *structural* node
    /// identity, which is what Lean computes (§65.4).  `ForgetState.comp₁` is
    /// the same union over the chain **and** the carried derivation, which
    /// `measure_ustruct` already takes.
    pub fn score(
        &mut self,
        st: &State,
        child: &State,
        kind: Option<&str>,
        fz: Option<Frozen>,
        fzc: Option<Frozen>,
        gparent: Option<&State>,
    ) -> Res<()> {
        let mp = self.measure_ustruct(st)?.0;
        let mc = self.measure_ustruct(child)?.0;
        let k = match kind {
            Some(s) => s.to_string(),
            None => self.tkind(st, child),
        };
        bump(&mut self.sh.fire, k.clone());
        let c1k = if mc < mp {
            "drops"
        } else if mc == mp {
            "ties"
        } else {
            "RISES"
        };
        let e = self.sh.c1.entry(k.clone()).or_default();
        bump(e, c1k);
        let up = self.measure_union(st)?.0;
        let uc = self.measure_union(child)?.0;
        if up != mp || uc != mc {
            let e = self.sh.c1.entry(k.clone()).or_default();
            bump(e, "union!=ustruct");
        }
        for name in shape_names() {
            let b = self.shape(name, st, mp);
            let a = self.shape(name, child, mc);
            if a >= b {
                let e = self.sh.viol.entry(name.to_string()).or_default();
                bump(e, k.clone());
                let ex = self
                    .sh
                    .ex
                    .entry((name.to_string(), k.clone()))
                    .or_default();
                if ex.len() < 2 {
                    ex.push((b, a));
                }
            }
        }
        let gp = gparent.unwrap_or(st).clone();
        let gpm = self.measure_ustruct(&gp)?.0;
        let gb = self.grade(&gp, gpm, fz);
        let ga = self.grade(child, mc, fzc);
        if ga >= gb {
            let e = self.sh.viol.entry("grade".to_string()).or_default();
            bump(e, k.clone());
            let ex = self
                .sh
                .gex
                .entry(("grade".to_string(), k.clone()))
                .or_default();
            if ex.len() < 2 {
                ex.push((gb, ga));
            }
        }
        for (nm, isg) in [("grade_bdc", 0u8), ("grade_bdm", 1), ("grade_bdu", 2)] {
            let (b, a) = match isg {
                0 => (self.grade_bdc(&gp, gpm, fz), self.grade_bdc(child, mc, fzc)),
                1 => (self.grade_bdm(&gp, gpm, fz), self.grade_bdm(child, mc, fzc)),
                _ => (self.grade_bdu(&gp, gpm, fz), self.grade_bdu(child, mc, fzc)),
            };
            if a >= b {
                let e = self.sh.viol.entry(nm.to_string()).or_default();
                bump(e, k.clone());
                let ex = self.sh.gex.entry((nm.to_string(), k.clone())).or_default();
                if ex.len() < 2 {
                    ex.push((b, a));
                }
            }
        }
        for (nm, isu) in [("merged", false), ("merged_bdu", true)] {
            let (b, a) = if isu {
                (self.merged_bdu(&gp, gpm, fz), self.merged_bdu(child, mc, fzc))
            } else {
                (self.merged(&gp, gpm, fz), self.merged(child, mc, fzc))
            };
            if a >= b {
                let e = self.sh.viol.entry(nm.to_string()).or_default();
                bump(e, k.clone());
                let ex = self.sh.c8ex.entry((nm.to_string(), k.clone())).or_default();
                if ex.len() < 2 {
                    ex.push((b, a));
                }
            }
        }
        let cb = self.chosen(&gp, gpm, fz);
        let ca = self.chosen(child, mc, fzc);
        if ca >= cb {
            let e = self.sh.viol.entry("chosen".to_string()).or_default();
            bump(e, k.clone());
            let ex = self.sh.cex.entry(("chosen".to_string(), k)).or_default();
            if ex.len() < 2 {
                ex.push((cb, ca));
            }
        }
        if !matches!(st, State::GC(_)) && matches!(child, State::GC(_)) {
            self.splice_probe(st, child, mc, fz);
        }
        Ok(())
    }

    /// **Question 2c: is there a quantity that DOES drop across the splice after
    /// a birth?**  §30.4 refutes `mass` and `decl` is what rises.  Each candidate
    /// is a quantity **frozen at gate entry** paired with the quantity the
    /// spliced chain presents.
    #[allow(clippy::too_many_arguments)]
    fn lever_probe(
        &mut self,
        st: &State,
        k: &State,
        kc1: u32,
        kd: u32,
        km: u32,
        x: Frozen,
        born: bool,
    ) {
        let (kbd, _) = self.chain_bdecl_mass(k);
        let (kbdc, _) = self.chain_bdc_mass(k);
        let (kbdm, _) = self.chain_bdmax_mass(k);
        let (kbdu, _) = self.chain_bdu_mass(k);
        let kcs = self.measure_chainsum(k).unwrap_or((0, 0, 0)).0;
        let klen = k.chain().len() as u32;
        let mlt = |a: (u32, u32, u32), b: (u32, u32, u32)| if a < b { (1u32, 0u32) } else { (0, 0) };
        let cands: [(&str, (u32, u32)); 16] = [
            ("decl      X2 > k.decl", (x.decl, kd)),
            ("mass      X3 > k.mass", (x.mass, km)),
            ("decl+mass          ", (x.decl + x.mass, kd + km)),
            ("comp1     X1 > k.c1 ", (x.c1, kc1)),
            ("chainsum           ", (x.cs, kcs)),
            ("chainlen           ", (x.len, klen)),
            ("BDECL     XB > k.decl", (x.bd, kd)),
            ("BDECL     XB > k.bdecl", (x.bd, kbd)),
            ("BDECL+mass         ", (x.bd + x.mass, kd + km)),
            ("BDC       XC > k.decl", (x.bdc, kd)),
            ("BDC       XC > k.bdc ", (x.bdc, kbdc)),
            ("MLt(k, (X1,XB,X3))  ", mlt((kc1, kd, km), (x.c1, x.bd, x.mass))),
            ("MLt(k, (X1,XC,X3))  ", mlt((kc1, kd, km), (x.c1, x.bdc, x.mass))),
            ("MLt(k_bdc,(X1,XC,X3))", mlt((kc1, kbdc, km), (x.c1, x.bdc, x.mass))),
            ("MLt(k_bdm,(X1,XM,X3))", mlt((kc1, kbdm, km), (x.c1, x.bdm, x.mass))),
            ("MLt(k_bdu,(X1,XU,X3))", mlt((kc1, kbdu, km), (x.c1, x.bdu, x.mass))),
        ];
        let tag = if born { "afterbirth" } else { "nobirth" };
        let c = self.sh.lever.entry(tag.to_string()).or_default();
        bump(c, "  transitions");
        for (nm, (a, b)) in cands {
            if b < a {
                bump(c, nm);
            }
        }
        let m = self.sh.margin.entry(tag.to_string()).or_default();
        m.push((
            x.bd as i64 - kd as i64,
            kd as i64 - x.decl as i64,
            Self::nblocks(st) as u32,
        ));
    }

    /// **§32 — is the `[Subtype-Cons, Subtype-Cons-Adt]` wall REACHABLE?**
    ///
    /// `Scratch/ForgetCoverage.lean` §36.2 exhibits a two-element chain running
    /// `.cons → .cons → .adt`, uniform in `Fam.adt`, `Normal`, `NoRefl`,
    /// all-`base`, that no `F`-side guard claims; §36.4 says reachability was
    /// **not** checked.
    ///
    /// ⚠ The claim condition, read off the definitions rather than the prose:
    /// `asUnfoldFront?` and `asAdtStructFront?` are
    /// `match c with | .single g => … | .cons _ _ => none`, and that `.cons` is
    /// the **GenChain constructor** — they refuse every chain of length ≥ 2,
    /// whatever the values (`asAdtStructFront?_cons_eq_none` is stated on
    /// `GenChain.cons g t`).  The only chain-level ADT guard is
    /// `GenChain.asAdtArg?`, which recurses over `.cons g c` but carries
    /// `PLift (a = .adt …) ×' PLift (b = .adt …)`.  So a length-≥2 `Fam.adt`
    /// all-`base` chain is claimed **iff both endpoints are folded ADTs**.
    pub fn wall_probe(&mut self, st: &State) {
        let chain = st.chain().to_vec();
        bump(&mut self.sh.wall, format!("states seen ({})", st.kind()));
        for e in &chain {
            if let Some(r) = self.erule(e) {
                if matches!(r, Rule::Adt | Rule::Cons | Rule::AdtStruct | Rule::ConsAdt) {
                    bump(&mut self.sh.wall, format!("elem rule {}", r.py()));
                }
            }
        }
        // the wall as a **tail**: every contiguous two-element window
        for i in 0..chain.len().saturating_sub(1) {
            let (e, f) = (&chain[i], &chain[i + 1]);
            if e.kind() != 'b' || f.kind() != 'b' {
                continue;
            }
            if self.erule(e) != Some(Rule::Cons) || self.erule(f) != Some(Rule::ConsAdt) {
                continue;
            }
            if self.eshape(e).0 != Some(Tag::Cons) || self.eshape(f).1 != Some(Tag::Adt) {
                continue;
            }
            bump(
                &mut self.sh.wall,
                format!(
                    "WINDOW [cons,consAdt] at i={i} in {} len={}",
                    st.kind(),
                    chain.len()
                ),
            );
            if i == 0 {
                bump(&mut self.sh.wall, "WINDOW is a prefix (no head before it)");
            } else {
                let h = self.erule(&chain[0]);
                let hs = h.map(|r| r.py()).unwrap_or("MIXED");
                bump(&mut self.sh.wall, format!("WINDOW has head rule {hs}"));
                if h.map(|r| r.is_forget_right() || r == Rule::MutLoanRight) == Some(true) {
                    bump(&mut self.sh.wall, "WINDOW HAS A GATE AT THE HEAD");
                }
            }
        }
        if chain.len() < 2 {
            return;
        }
        if !chain.iter().all(|e| e.kind() == 'b') {
            bump(&mut self.sh.wall, "len>=2 not all-base");
            return;
        }
        if !chain.iter().all(|e| self.epol(e) == COV) {
            return;
        }
        let mut heads_ok = true;
        for e in &chain {
            let h = self.ehead(e).py();
            if !matches!(h, "adt" | "cons" | "adtStruct" | "consAdt") {
                heads_ok = false;
            }
        }
        if !heads_ok {
            return;
        }
        let lft = self.eshape(&chain[0]).0;
        let rgt = self.eshape(&chain[chain.len() - 1]).1;
        let ls = lft.map(|t| t.py()).unwrap_or("?");
        let rs = rgt.map(|t| t.py()).unwrap_or("?");
        bump(&mut self.sh.wall, "AllFam.adt all-base len>=2");
        bump(&mut self.sh.wall, format!("  endpoints {ls} -> {rs}"));
        let claimed = lft == Some(Tag::Adt) && rgt == Some(Tag::Adt);
        bump(
            &mut self.sh.wall,
            if claimed {
                "CLAIMED by asAdtArg? (both endpoints .adt)".to_string()
            } else {
                "UNCLAIMED (len>=2, Fam.adt, all-base, an endpoint is not .adt)".to_string()
            },
        );
        if !claimed {
            let d = self.sh.driver.clone();
            bump(
                &mut self.sh.wall,
                format!("  UNCLAIMED endpoints {ls} -> {rs} in {}", st.kind()),
            );
            bump(&mut self.sh.wall, format!("  UNCLAIMED from driver '{d}'"));
        }
        if !(lft == Some(Tag::Cons) && rgt == Some(Tag::Adt)) {
            return;
        }
        let norm = self.normalise_none(&chain);
        bump(
            &mut self.sh.wall,
            format!("** WALL CLASS ({}) len={}", st.kind(), chain.len()),
        );
        bump(&mut self.sh.wall, format!("** WALL CLASS normalised={}", pybool(norm)));
        if chain.len() == 2
            && self.erule(&chain[0]) == Some(Rule::Cons)
            && self.erule(&chain[1]) == Some(Rule::ConsAdt)
        {
            let (l0, r0) = (self.left_end(&chain[0]), self.right_end(&chain[0]));
            let deg = l0 == r0;
            let d = self.sh.driver.clone();
            bump(
                &mut self.sh.wall,
                format!("*** EXACT SHAPE ({}) normalised={}", st.kind(), pybool(norm)),
            );
            bump(
                &mut self.sh.wall,
                format!("*** EXACT SHAPE degenerate(e0 ends equal)={}", pybool(deg)),
            );
            bump(
                &mut self.sh.wall,
                format!("*** EXACT SHAPE from driver '{d}' ({})", st.kind()),
            );
            if self.sh.wallex.len() < 4 {
                let r1 = self.right_end(&chain[1]);
                let f = |c: &mut Ctx, v: Option<ValId>| {
                    v.map(|x| c.fmt_val(x)).unwrap_or_else(|| "None".into())
                };
                let (a, b, cc) = (f(self, l0), f(self, r0), f(self, r1));
                let e = format!(
                    "  WALL INSTANCE: ('{}', {}, {}, {a}, {b}, {cc})",
                    st.kind(),
                    pybool(norm),
                    pybool(deg)
                );
                self.sh.wallex.push(e);
            }
        } else {
            let rs: Vec<String> = chain
                .iter()
                .map(|e| {
                    self.erule(e)
                        .map(|r| format!("'{}'", r.py()))
                        .unwrap_or_else(|| "None".into())
                })
                .collect();
            bump(
                &mut self.sh.wall,
                format!(
                    "   wall class but not the exact shape: ({})",
                    if rs.len() == 1 {
                        format!("{},", rs[0])
                    } else {
                        rs.join(", ")
                    }
                ),
            );
        }
    }

    /// `_normalise(chain, …, keep_one=False) is None` — `Normal ∧ NoRefl`.
    fn normalise_none(&mut self, chain: &[Elem]) -> bool {
        for e in chain {
            if self.hand_out(e).ok().flatten().is_some() {
                return false;
            }
        }
        for e in chain {
            if self.ehead(e).py() == "refl" {
                return false;
            }
        }
        true
    }

    /// `DerivSkel.nodes` **as a list, with multiplicity, in order** — the node
    /// itself first, then the children left to right, which is the order
    /// `SubtypeT.stampAt` numbers them in.
    fn d_nodes_list(&self, d: DId, out: &mut Vec<DId>) {
        if self.d(d).rule.is_unfold() {
            out.push(d);
        }
        for k in self.d(d).kids.clone() {
            match k {
                Kid::D(x) => self.d_nodes_list(x, out),
                Kid::Sv(s) => self.sv_nodes_list(s, out),
            }
        }
    }

    /// `SubtypeVT.nodes`; `.invariant h h'` is `h` then `h'`, which is the order
    /// `SubtypeVT.stampAt` uses (`h.stampAt n`, `h'.stampAt (n + h.npromo)`).
    fn sv_nodes_list(&self, s: SvId, out: &mut Vec<DId>) {
        let n = self.sv(s);
        for d in [n.fwd, n.bwd].into_iter().flatten() {
            self.d_nodes_list(d, out);
        }
    }

    /// `Gen.nodes`: a `base` reports its derivation's, a `subst` block the
    /// concatenation over its premise family (`Gen.fieldBlock_nodes`), a
    /// `declSub` none, and `Gen.flip` its argument's.
    pub fn elem_nodes_list(&self, e: &Elem, out: &mut Vec<DId>) {
        match e {
            Elem::O(g, gp) => {
                self.elem_nodes_list(g, out);
                self.elem_nodes_list(gp, out);
            }
            Elem::F(x) => self.elem_nodes_list(x, out),
            Elem::B(s) => self.sv_nodes_list(*s, out),
            Elem::S(b) => {
                for p in self.fam(b.pbar).to_vec() {
                    self.sv_nodes_list(p, out);
                }
            }
            Elem::D(_, _, _) => {}
        }
    }

    pub fn chain_nodes_list(&self, chain: &[Elem]) -> Vec<DId> {
        let mut out = Vec::new();
        for e in chain {
            self.elem_nodes_list(e, &mut out);
        }
        out
    }

    /// ⚠ `GenChain.Fresh` is about the **chain**, so an `F` state's carried
    /// derivation is not included — matching `FrozenGC.splice?`, which asks
    /// `k.Fresh` of the spliced chain alone.
    pub fn state_nodes_list(&self, st: &State) -> Vec<DId> {
        self.chain_nodes_list(st.chain())
    }

    /// Everything the **entry** stamps, chain first.
    ///
    /// ⚠ Lean stamps the carried forgettability derivation too, at an offset
    /// past the chain: `Forgettable.of_subtype`'s entry is
    /// `(.single (.base (.covariant (h.stampAt 0))))` together with
    /// `hf.stampAt h.npromo` (`SubtypeTTrans.lean:98`).  Omitting it left `hf`'s
    /// nodes unstamped and the `-1` sentinel then collided with itself — 11
    /// spurious `NOT Fresh` in 45 305.
    pub fn state_stampable_nodes(&self, st: &State) -> Vec<DId> {
        let mut out = self.chain_nodes_list(st.chain());
        match st {
            State::F(_, d) => self.d_nodes_list(*d, &mut out),
            State::FG(_, _, qbar, _) => {
                for q in qbar.iter() {
                    self.d_nodes_list(*q, &mut out);
                }
            }
            State::GC(_) => {}
        }
        out
    }

    /// The entry stamping: consecutive integers along the entry chain's `nodes`
    /// list.  ⚠ **Reset per entry**, because Lean stamps each `Subtype.trans`
    /// call's own two inputs from `0` (`SubtypeTTrans.lean:81`).
    ///
    /// `SubtypeT.stamps_skel_stampAt` (`SubtypeTNodes.lean:1168`) proves
    /// `stamps (h.stampAt n).skel.nodes = rng n h.npromo`, so consecutive
    /// numbering along `nodes` *is* `stampAt`.
    pub fn assign_stamps(&mut self, st: &State) {
        self.sh.stamp.clear();
        let mut n = 0u32;
        for d in self.state_stampable_nodes(st) {
            if !self.sh.stamp.contains_key(&d) {
                self.sh.stamp.insert(d, n);
                n += 1;
                bump(&mut self.sh.stampq, "stamps assigned");
            }
        }
    }

    /// `GenChain.stamps` — `nodes.map stamp`, with multiplicity and in order.
    pub fn state_stamps(&self, st: &State) -> Vec<i64> {
        self.state_nodes_list(st)
            .into_iter()
            .map(|d| self.sh.stamp.get(&d).map(|x| *x as i64).unwrap_or(-1))
            .collect()
    }

    /// `GenChain.Fresh c := c.stamps.Nodup` (`SubtypeTNodes.lean:1426`).
    pub fn is_fresh(&self, st: &State) -> bool {
        let ss = self.state_stamps(st);
        let set: std::collections::HashSet<i64> = ss.iter().copied().collect();
        ss.len() == set.len()
    }

    fn chain_stamp_set(&self, chain: &[Elem]) -> std::collections::BTreeSet<i64> {
        self.chain_nodes_list(chain)
            .into_iter()
            .map(|d| self.sh.stamp.get(&d).map(|x| *x as i64).unwrap_or(-1))
            .collect()
    }

    /// **§40.1's `Fresh` conjunct, scored.**  `GenChain.append_fresh_iff` shows
    /// `Fresh` of a splice is a **disjointness** obligation, so it cannot be
    /// assembled from the halves.  `children_F`'s `fmutBorrow` branch builds
    /// `curs ++ [base] ++ proms` with `len curs = len proms = len(parent chain)`.
    fn fresh_probe(&mut self, st: &State, k: &State, x: Frozen, born: bool) -> Res<()> {
        let tag = format!(
            "{}{}",
            if x.real { "real" } else { "seeded" },
            if born { "/afterbirth" } else { "/nobirth" }
        );
        let pf = self.is_fresh(st);
        let ok = self.is_fresh(k);
        let n = st.chain().len();
        let kc = k.chain().to_vec();
        let c = self.sh.fresh.entry(tag.clone()).or_default();
        bump(c, "splices");
        *c.entry("parent chain Fresh".to_string()).or_insert(0) += u64::from(pf);
        bump(c, if ok { "SPLICE Fresh" } else { "SPLICE NOT Fresh" });
        if kc.len() == 2 * n + 1 {
            let a = self.chain_stamp_set(&kc[..n]);
            let b = self.chain_stamp_set(&kc[n + 1..]);
            let inter: Vec<i64> = a.intersection(&b).copied().collect();
            let nblk = st
                .chain()
                .iter()
                .filter(|e| matches!(unflip(e), Elem::S(_)))
                .count();
            let mut fam_has_node = false;
            let mut fam_nodes = std::collections::BTreeSet::new();
            for e in st.chain().to_vec() {
                if let Elem::S(bl) = &e {
                    for p in self.fam(bl.pbar).to_vec() {
                        let mut tmp = Vec::new();
                        self.sv_nodes_list(p, &mut tmp);
                        if !tmp.is_empty() {
                            fam_has_node = true;
                        }
                        for d in tmp {
                            fam_nodes.insert(
                                self.sh.stamp.get(&d).map(|x| *x as i64).unwrap_or(-1),
                            );
                        }
                    }
                }
            }
            let c = self.sh.fresh.entry(tag.clone()).or_default();
            bump(c, "  sandwich shape curs++[x]++proms");
            bump(
                c,
                if inter.is_empty() {
                    "  halves disjoint"
                } else {
                    "  halves share a stamp"
                },
            );
            if inter.is_empty() && !ok {
                bump(c, "  !! NOT Fresh with DISJOINT halves");
            }
            // §37 reading 2: the `Gen.both` splice.  §36.6 speculated that
            // carrying the two borrow sides as one `Gen.both` would leave "one
            // occurrence rather than two"; ⚠ `Gen.nodes (.both g g') =
            // g.nodes ++ g'.nodes` (`SubtypeTNodes.lean:957`) **concatenates**.
            let alt: Vec<Elem> = (0..n)
                .map(|i| bothw(kc[i].clone(), kc[2 * n - i].clone()))
                .collect();
            let aok = self.is_fresh(&State::GC(alt.clone()));
            let mut pushed = Vec::with_capacity(alt.len());
            for e in &alt {
                pushed.push(push_both(self, e)?);
            }
            let pok = self.is_fresh(&State::GC(pushed));
            let c = self.sh.fresh.entry(tag.clone()).or_default();
            bump(
                c,
                if aok { "  BOTH-splice Fresh" } else { "  BOTH-splice NOT Fresh" },
            );
            if aok != ok {
                bump(c, "  !! BOTH-splice differs from append");
            }
            bump(
                c,
                if pok {
                    "  BOTH-splice pushed Fresh"
                } else {
                    "  BOTH-splice pushed NOT Fresh"
                },
            );
            // §38: the ORDERING conjunct under the restructuring.  ⚠
            // `FrozenGC.splice?` is a `dite` whose five conjuncts include
            // `MLt (k.comp₁, k.decl, k.mass) gc.X`, so restructuring `k` makes
            // it a *different* inequality; §141's 79 136/79 136 does not
            // transfer and is re-scored here against the same `X`.
            if x.real {
                let kc1 = self.measure_ustruct(k)?.0;
                let (kd, km) = self.chain_decl_mass(k);
                let altst = State::GC(alt.clone());
                let ac1 = self.measure_ustruct(&altst)?.0;
                let (ad, am) = self.chain_decl_mass(&altst);
                let mk_a = (kc1, kd, km) < (x.c1, x.decl, x.mass);
                let mk_b = (kc1, kd, km) < (x.c1, x.bd, x.mass);
                let ma_a = (ac1, ad, am) < (x.c1, x.decl, x.mass);
                let ma_b = (ac1, ad, am) < (x.c1, x.bd, x.mass);
                let c = self.sh.fresh.entry(tag.clone()).or_default();
                for (nm, v) in [
                    ("MLt append  X ", mk_a),
                    ("MLt append  XB", mk_b),
                    ("MLt BOTH    X ", ma_a),
                    ("MLt BOTH    XB", ma_b),
                    ("JOINT append  Fresh&MLt(XB)", ok && mk_b),
                    ("JOINT BOTH    Fresh&MLt(XB)", aok && ma_b),
                ] {
                    *c.entry(nm.to_string()).or_insert(0) += u64::from(v);
                }
                let rel = |a: u32, b: u32| if a < b { "<" } else if a == b { "=" } else { ">" };
                bump(c, format!("  comp1 both {}", rel(ac1, kc1)));
                bump(c, format!("  decl  both {}", rel(ad, kd)));
                bump(c, format!("  mass  both {}", rel(am, km)));
                if ac1 < kc1 {
                    bump(
                        c,
                        if ok {
                            "  comp1< AND splice Fresh"
                        } else {
                            "  comp1< AND splice NOT Fresh"
                        },
                    );
                }
                if ma_b && !mk_b {
                    bump(c, "  !! BOTH orders where append does not");
                }
                if mk_b && !ma_b {
                    bump(c, "  !! BOTH FAILS where append orders");
                }
                let m = self
                    .sh
                    .margin
                    .entry(format!("both/{}", if born { "afterbirth" } else { "nobirth" }))
                    .or_default();
                m.push((x.bd as i64 - ad as i64, x.bd as i64 - kd as i64, 0));
            }
            let unst = self
                .chain_nodes_list(&kc)
                .into_iter()
                .any(|d| !self.sh.stamp.contains_key(&d));
            let c = self.sh.fresh.entry(tag.clone()).or_default();
            *c.entry("  unstamped node seen (-1)".to_string()).or_insert(0) +=
                u64::from(unst);
            bump(
                c,
                format!("  parent blocks={nblk} familyHasNode={}", pybool(fam_has_node)),
            );
            if !inter.is_empty() {
                bump(c, format!("  |shared| = {}", inter.len()));
                *c.entry("  MECH: parent holds a subst block".to_string())
                    .or_insert(0) += u64::from(nblk > 0);
                let covered = inter.iter().all(|x| fam_nodes.contains(x));
                *c.entry("  MECH: shared == block premise-family nodes".to_string())
                    .or_insert(0) += u64::from(covered);
                if self.sh.freshex.len() < 3 {
                    let shown: Vec<String> =
                        inter.iter().take(6).map(|x| x.to_string()).collect();
                    self.sh.freshex.push(format!(
                        "('{tag}', {}, {}, [{}])",
                        a.len(),
                        b.len(),
                        shown.join(", ")
                    ));
                }
            }
        } else {
            let c = self.sh.fresh.entry(tag).or_default();
            bump(c, format!("  other shape len={} (parent {n})", kc.len()));
        }
        Ok(())
    }

    /// `gate_steps` — **`GenChain.forgetGateBack?`'s one-element hop**
    /// (`ForgetBack.lean:1298`).
    ///
    /// ⚠ §96.2.  The model's own `GC → F` child is `F(chain[:-1], hf)` — the
    /// whole prefix crossed in one `forgetBack` call.  Lean's gate walk crosses
    /// the prefix **one element at a time**: `forgetBack (GenChain.single g)
    /// v.2`.  §76.2's `gateStep_comp₁_le` / `gateStep_MLt_old` are stated about
    /// exactly that pair — `c = .single g` against `.cons g t`.
    pub fn gate_steps(&mut self, st: &State) -> Vec<(State, State)> {
        let State::GC(chain) = st else { return vec![] };
        if chain.len() < 2 {
            return vec![];
        }
        let last = chain[chain.len() - 1].clone();
        let Elem::B(sv) = last else { return vec![] };
        if self.epol(&Elem::B(sv)) != COV {
            return vec![];
        }
        let Some(r) = self.erule(&Elem::B(sv)) else {
            return vec![];
        };
        let fwd = self.sv(sv).fwd;
        let Some(fwd) = fwd else { return vec![] };
        let i = if r.is_forget_right() {
            0
        } else if r == Rule::MutLoanRight {
            1
        } else {
            return vec![];
        };
        let kids = self.d(fwd).kids.clone();
        let Some(Kid::D(hf)) = kids.get(i).cloned() else {
            return vec![];
        };
        let g = chain[chain.len() - 2].clone();
        vec![(
            State::GC(vec![g.clone(), Elem::B(sv)]),
            State::F(vec![g], hf),
        )]
    }

    /// `walk` — the scoring walk.  Identical in shape to `run`, but it scores
    /// the shapes rather than the nine measures and additionally exhibits
    /// `gate_steps`.
    /// The stamps a splice **duplicates** — the intersection of the two halves'
    /// stamp sets, which §206.5 showed is always inside a `Gen.subst` block's
    /// premise family.  Empty when the splice is `Fresh`.
    ///
    /// **⚠⚠ M10 — the four intro/elim views match a DIFFERENT rule at each
    /// variance.** Read at source in `Step/Loans.lean`:
    ///
    /// | view (element level)      | covariant          | contravariant      |
    /// |---------------------------|--------------------|--------------------|
    /// | `descMutLoanSame?`        | `mutLoanSame`      | `mutLoanDeadLeft`  |
    /// | `descShrLoanRight?`       | `shrLoanRight`     | `shrLoanDeadLeft`  |
    /// | `descMutLoanDeadLeft?`    | `mutLoanDeadLeft`  | `mutLoanSame`      |
    /// | `descShrLoanDeadLeft?`    | `shrLoanDeadLeft`  | `shrLoanRight`     |
    ///
    /// and at `invariant` each requires the **covariant** rule on the forward
    /// half and the **contravariant** rule on the backward half
    /// (`| invariant h₀ h₁ => cases h₀ with | ‹cov› … cases h₁ with | ‹con› …`).
    ///
    /// The model hard-coded the covariant rule and gated the whole test on
    /// `pol == COV`, so it reported the `sorry` fall-through on contravariant
    /// and invariant chains that Lean claims — the same species as M4/M8: a
    /// guard written from one case of a Lean `cases`.
    ///
    /// ⚠ This is *why* `COMPOSE_ARM_POLARITY` records these four arms as
    /// `"any"`. The arm really does fire at all three variances; it is the
    /// *rule it reads* that moves.
    fn desc_fires(&self, e: &Elem, cov: Rule, con: Rule) -> bool {
        if !matches!(e, Elem::B(_)) {
            return false;
        }
        match self.epol(e) {
            COV => self.ehead(e) == Head::R(cov),
            CON => self.ehead(e) == Head::R(con),
            _ => {
                let (f, b) = self.ehalf_rules(e);
                f == Some(cov) && b == Some(con)
            }
        }
    }

    /// **`Gen.asMutLoanBlk?`** (`Step/Loans.lean:610`) — the WIDE mutable-loan
    /// element view: `| base h => (Gen.base h).asMutLoan?` and a genuine
    /// `| subst … | mutLoan α₀ σ₀ => some …` arm, so it reads a **block over a
    /// `.mutLoan` declared type**.  (`flip`/`both`/`declSub` decline.)
    fn as_mut_loan_blk_elem(&mut self, e: &Elem) -> bool {
        match e {
            Elem::B(_) => self.ehead(e) == Head::R(Rule::MutLoan),
            Elem::S(b) => self.vals.tag(b.sigma) == Tag::MutL,
            _ => false,
        }
    }

    /// **`GenChain.endReadArm?`** (`Step/Loans.lean:2322`) — R1's folded arm.
    ///
    /// ```text
    /// match p, g, blk with
    /// | .covariant, g, blk =>
    ///     match g.asMutLoanSameLast?, blk.asMutLoanBlk? with
    ///     | some wg, some wb => some …
    ///     | _, _ => none
    /// | .contravariant, _, _ => none
    /// | .invariant,     _, _ => none
    /// ```
    fn end_read_arm(&mut self, g: &Elem, blk: &Elem) -> bool {
        self.epol(g) == COV
            && self.desc_fires(g, Rule::MutLoanSame, Rule::MutLoanDeadLeft)
            && self.as_mut_loan_blk_elem(blk)
    }

    /// **`Gen.asShrLoanBlk?`** (`Step/Loans.lean:964`) — the exact shared mirror
    /// of `as_mut_loan_blk_elem`: `| base h => (Gen.base h).asShrLoan?` plus a
    /// `| subst … | shrLoan α₀ σ₀ => some …` arm, so it reads a **block over a
    /// `.shrLoan` declared type**.  (`flip`/`both`/`declSub` decline.)
    fn as_shr_loan_blk_elem(&mut self, e: &Elem) -> bool {
        match e {
            Elem::B(_) => self.ehead(e) == Head::R(Rule::ShrLoan),
            Elem::S(b) => self.vals.tag(b.sigma) == Tag::ShrL,
            _ => false,
        }
    }

    /// **`GenChain.shrEndReadArm?`** (`Step/Loans.lean:2525`) — the shared twin
    /// of `end_read_arm`, landed together with the fold in `asShrLoanRight?`.
    ///
    /// ```text
    /// match p, g, blk with
    /// | .covariant, g, blk =>
    ///     match g.asShrLoanRightLast?, blk.asShrLoanBlk? with
    ///     | some wg, some wb => some …
    ///     | _, _ => none
    /// | .contravariant, _, _ => none
    /// | .invariant,     _, _ => none
    /// ```
    fn shr_end_read_arm(&mut self, g: &Elem, blk: &Elem) -> bool {
        self.epol(g) == COV
            && self.desc_fires(g, Rule::ShrLoanRight, Rule::ShrLoanDeadLeft)
            && self.as_shr_loan_blk_elem(blk)
    }

    /// **`GenChain.asMutLoanSame?`** (`Step/Loans.lean:2355`), ported **with the
    /// R1 fold**.
    ///
    /// ⛔⛔ **DEFECT D7 — the model predated R1, and that produced a FALSE ZERO.**
    /// The model tested `desc_fires(chain.last, …)`: a pure LAST-ELEMENT read,
    /// which is what the view was *before* R1. Read at source it is now
    ///
    /// ```text
    /// | .cons g t => match t.asMutLoanSame? with
    ///     | none => match t with
    ///               | .single blk => GenChain.endReadArm? g blk   -- ⭐ R1
    ///               | .cons _ _   => none
    ///     | some w => …
    /// ```
    ///
    /// so `[introduction, trailing mutable-loan block]` — the `Hendread`
    /// serve — now **fires**, and the last element is a *block*, which no
    /// last-element rule test can ever see.
    ///
    /// ⚠⚠ `GenChain.asShrLoanRight?` (`:2551`) has **since been folded too** —
    /// see `as_shr_loan_right`. The mutable/shared asymmetry this comment used
    /// to record is GONE, and the generated `CHAIN_VIEW_READS` is what caught
    /// it: the row moved `TAIL → BOTH` on the first regeneration after the
    /// `armViews` repair. See `reports/report-lanerustfix-generator.md` §5.
    pub fn as_mut_loan_same(&mut self, chain: &[Elem]) -> bool {
        if chain.is_empty() {
            return false;
        }
        if chain.len() == 1 {
            self.arm_ends |= ENDS_TAIL;
            let g = chain[0].clone();
            return self.desc_fires(&g, Rule::MutLoanSame, Rule::MutLoanDeadLeft);
        }
        if self.as_mut_loan_same(&chain[1..]) {
            return true;
        }
        // ⭐ R1's second alternative: only when the tail is a SINGLE element.
        if chain.len() != 2 {
            return false;
        }
        self.arm_ends |= ENDS_HEAD;
        let (g, blk) = (chain[0].clone(), chain[1].clone());
        self.end_read_arm(&g, &blk)
    }

    /// **`GenChain.asShrLoanRight?`** (`Step/Loans.lean:2551`) — the shared
    /// twin of `as_mut_loan_same`, as a chain-level recursion.
    ///
    /// ⭐⭐ **THIS FUNCTION USED TO RECORD AN ABSENCE. THE ABSENCE IS GONE.**
    /// It was written when the `cons` arm was the literal `| none => none`,
    /// to make the mutable/shared asymmetry visible to `grep` rather than
    /// merely true by accident. Read at source **now**:
    ///
    /// ```text
    /// | .cons g t => match t.asShrLoanRight? with
    ///                | none   => match t with
    ///                            | .single blk => GenChain.shrEndReadArm? g blk  -- ⭐
    ///                            | .cons _ _   => none
    ///                | some w => …
    /// ```
    ///
    /// — the shared half has been folded exactly like the mutable one, so the
    /// head `g` **is** a scrutinee and the view reads BOTH ends.
    ///
    /// ⛔ The model was stale here in precisely the way **D7** was, and it was
    /// stale *because* the generator was blind: nothing regenerated
    /// `CHAIN_VIEW_READS` while `armViews` was silently emitting `&[]`, so the
    /// `TAIL → BOTH` move sat unreported. That is the whole argument for
    /// owning the generator.
    pub fn as_shr_loan_right(&mut self, chain: &[Elem]) -> bool {
        if chain.is_empty() {
            return false;
        }
        if chain.len() == 1 {
            self.arm_ends |= ENDS_TAIL;
            let g = chain[0].clone();
            return self.desc_fires(&g, Rule::ShrLoanRight, Rule::ShrLoanDeadLeft);
        }
        if self.as_shr_loan_right(&chain[1..]) {
            return true;
        }
        // ⭐ The fold's second alternative: only when the tail is a SINGLE
        // element, mirroring `as_mut_loan_same`.
        if chain.len() != 2 {
            return false;
        }
        self.arm_ends |= ENDS_HEAD;
        let (g, blk) = (chain[0].clone(), chain[1].clone());
        self.shr_end_read_arm(&g, &blk)
    }

    /// The chain's HEAD, recording that this call consulted it.
    fn head_elem(&mut self, chain: &[Elem]) -> Elem {
        self.arm_ends |= ENDS_HEAD;
        chain[0].clone()
    }

    /// The chain's TAIL, recording that this call consulted it.
    fn tail_elem(&mut self, chain: &[Elem]) -> Elem {
        self.arm_ends |= ENDS_TAIL;
        chain[chain.len() - 1].clone()
    }

    /// `Gen.asMutLoanRightLast?` (`MutLoanRight.lean:86`) — read at source, it
    /// is `| base h => h.descMutLoanRight?` and `none` on every other
    /// constructor, and `SubtypeVT.descMutLoanRight?` (`:53`) is `none` on every
    /// rule but `Subtype-MutableLoan-Right` **and at every variance but
    /// `covariant`**.
    fn mlr_last_elem(&mut self, e: &Elem) -> bool {
        matches!(e, Elem::B(_))
            && self.epol(e) == COV
            && self.ehead(e) == Head::R(Rule::MutLoanRight)
    }

    /// `Gen.asMutLoanRightFirst?` (`:598`) — the exact mirror, `none` at every
    /// variance but **`contravariant`** (`SubtypeVT.descMutLoanRightFirst?`,
    /// `:565`).
    fn mlr_first_elem(&mut self, e: &Elem) -> bool {
        matches!(e, Elem::B(_))
            && self.epol(e) == CON
            && self.ehead(e) == Head::R(Rule::MutLoanRight)
    }

    /// `GenChain.asMutLoan?` (`Step/Loans.lean:815`) — every element must be
    /// readable as `Subtype-MutableLoan`. Kept deliberately identical to the
    /// `sub(&heads, &["mutLoan"])` test that decides `composeMutLoan`, so the
    /// two cannot drift apart.
    fn mut_loan_chain(&mut self, chain: &[Elem]) -> bool {
        chain.iter().all(|e| self.ehead(e).py() == "mutLoan")
    }

    /// **`GenChain.asMutLoanRight?`** (`MutLoanRight.lean:213`), ported
    /// faithfully — including §64's "row 3", which the model did not have.
    ///
    /// ```text
    /// | .single g => g.asMutLoanRightLast?
    /// | .cons g t => match t.asMutLoanRight? with
    ///                | some w => …                                -- TAIL
    ///                | none   => match g.asMutLoanRightLast?,      -- ⚠ HEAD
    ///                                  t.asMutLoan? with …
    /// ```
    ///
    /// ⚠⚠ **This is defect M5.** The old model tested only `chain[len-1]`, so
    /// every chain with the gate at the **head** and a structural `mutLoan`
    /// tail was reported as the `sorry` fall-through although Lean claims it.
    /// The second alternative is sound because `Gen.mutLoanRightShift?`
    /// (`:183`) is *total* at covariant. Machine-checked in
    /// `Scratch/Row3.lean`.
    ///
    /// ⚠ Note the recursion: the old test could not see a gate in the middle
    /// either, e.g. `[x, mutLoanRight, mutLoan]`, which Lean claims through the
    /// tail recursion reaching row 3 one step in.
    pub fn as_mut_loan_right(&mut self, chain: &[Elem]) -> bool {
        if chain.is_empty() {
            return false;
        }
        if chain.len() == 1 {
            let e = chain[0].clone();
            self.arm_ends |= ENDS_HEAD | ENDS_TAIL;
            return self.mlr_last_elem(&e);
        }
        if self.as_mut_loan_right(&chain[1..]) {
            return true;
        }
        let g = self.head_elem(chain);
        self.arm_ends |= ENDS_TAIL;
        self.mlr_last_elem(&g) && self.mut_loan_chain(&chain[1..])
    }

    /// **`GenChain.asMutLoanRight?` run on the FORWARD halves** —
    /// `InvSplit.GenChain.covHalfS w.1`, the guard of `composeMutLoanRightInv`.
    ///
    /// ⚠⚠ Not the same test as `as_mut_loan_right`. At `invariant`, an element
    /// carries two independent derivations, and `covHalfS` projects out the
    /// **forward** one — so the rule to read is `ehalf_rules(e).0`, never
    /// `ehead`, which collapses to `Head::Mixed` whenever the halves differ
    /// (they nearly always do, since they run in opposite directions). This is
    /// D5's species, and reading `ehead` here would make the arm unreachable.
    ///
    /// The projected chain is covariant by construction, so no `epol` test
    /// appears below; the caller checks the *original* chain is invariant.
    fn mlr_last_fwd(&mut self, e: &Elem) -> bool {
        matches!(e, Elem::B(_)) && self.ehalf_rules(e).0 == Some(Rule::MutLoanRight)
    }

    /// `GenChain.asMutLoan?` on the forward halves. See `mlr_last_fwd`.
    fn mut_loan_chain_fwd(&mut self, chain: &[Elem]) -> bool {
        chain
            .iter()
            .all(|e| self.ehalf_rules(e).0 == Some(Rule::MutLoan))
    }

    /// `as_mut_loan_right`, including §64's row 3, over the forward halves.
    fn as_mut_loan_right_fwd(&mut self, chain: &[Elem]) -> bool {
        if chain.is_empty() {
            return false;
        }
        if chain.len() == 1 {
            let e = chain[0].clone();
            self.arm_ends |= ENDS_HEAD | ENDS_TAIL;
            return self.mlr_last_fwd(&e);
        }
        if self.as_mut_loan_right_fwd(&chain[1..]) {
            return true;
        }
        let g = self.head_elem(chain);
        self.arm_ends |= ENDS_TAIL;
        self.mlr_last_fwd(&g) && self.mut_loan_chain_fwd(&chain[1..])
    }

    /// **`GenChain.asMutLoanRightFirstScan?`** (`MutLoanRight.lean:696`) — the
    /// guard `composeMutLoanRightContra` **actually** calls.
    ///
    /// ⛔⛔ **DEFECT D6, and it is the most expensive one in this file's
    /// history.** The model implemented `GenChain.asMutLoanRightFirst?`
    /// (`:631`), a pure HEAD read that does not recurse — and that is what the
    /// generated `COMPOSE_ARM_POLARITY` still records for arm 14
    /// (`lean_facts.rs:227`: `mutLoanRightForgetFrontWalk?`,
    /// `asMutLoanRightFirst?`). But `composeMutLoanRightContra`
    /// (`SubtypeTCompose.lean:1665, 1670`) calls the **`…Scan…` variants**,
    /// which are *different functions*:
    ///
    /// ```text
    /// asMutLoanRightFirstScan?
    ///   | .single g => g.asMutLoanRightFirst?
    ///   | .cons g t => match g.asMutLoanRightFirst? with
    ///       | some w => …
    ///       | none   => match g.asMutLoanB?, asMutLoanRightFirstScan? t with
    ///                   | some wg, some wt => mutLoanRightFirstShift? …
    ///           -- ⚠⚠ "THE NEW ARM: the gate is deeper in the chain."
    /// ```
    ///
    /// and `Gen.mutLoanRightFirstShift?` (`:679`) is **total at
    /// contravariant** (`| contravariant => exact some ⟨…⟩`), so the scan
    /// succeeds whenever the structural condition does.
    ///
    /// So arm 14 fires on a contravariant chain whose gate is at **any**
    /// position, provided every element **before** it reads as a structural
    /// `mutLoan`. This is the exact contravariant mirror of M5/§64-row-3, which
    /// was fixed for the covariant twin and never for this one.
    ///
    /// ⚠ The forgettability half `GenChain.mutLoanRightForgetFrontScanWalk?`
    /// (`SubtypeTCompose.lean:1625`) is modelled as satisfied: on `.cons g t`
    /// with `g.asMutLoanRightFirst? = none` it simply recurses into `t`, so it
    /// answers `some` whenever *any* element is `asMutLoanRightFirst?`-readable
    /// — which the structural scan already requires. The residual
    /// `forgetFrontWalkOr?` obligation in its `some w` branch is not modelled,
    /// exactly as `mutLoanRightForgetOr?` is not modelled for arm 13.
    pub fn as_mut_loan_right_first(&mut self, chain: &[Elem]) -> bool {
        if chain.is_empty() {
            return false;
        }
        let g = self.head_elem(chain);
        if self.mlr_first_elem(&g) {
            return true;
        }
        if chain.len() == 1 {
            return false;
        }
        // `g.asMutLoanB?` — the flip-transparent structural mutLoan read.
        if self.ehead(unflip1(&g)).py() != "mutLoan" {
            return false;
        }
        self.arm_ends |= ENDS_TAIL;
        self.as_mut_loan_right_first(&chain[1..])
    }


    /// **Which `composeFuel` arm claims this chain**, in *Lean's* order
    /// (`SubtypeTCompose.lean`, `composeFuel`, read at source):
    ///
    /// ```text
    /// normaliseFullFlip → Box → Tuple → Adt → **Field** → MutLoan → ShrLoan
    /// → MutBorrow → ShrBorrow → MutLoanSame → ShrLoanRight → MutLoanDeadLeft
    /// → ShrLoanDeadLeft → MutLoanRight → MutLoanRightContra → ForgetGate
    /// → ForgetGateContra → ForgetGateInv → **MutLoanRightInv** → LoanCancel
    /// → `sorry`
    /// ```
    ///
    /// ⛔⛔ **KNOWN MODEL DEFECT — FLAGGED, NOT FIXED (comment-only pass).**
    /// The list above is Lean's **nineteen**-way order.  This docstring
    /// previously listed only eighteen arms, omitting `composeMutLoanRightInv`,
    /// **and the function body below still implements the eighteen-way order.**
    /// So `lean_arm` cannot return `"MutLoanRightInv"`, and any chain Lean
    /// claims there is mis-attributed here.
    /// ⚠ `lean_facts.rs::COMPOSE_ARMS` is stale in exactly the same way (18
    /// entries), so the cross-checks **cannot catch this**: the generated table
    /// agrees with the model because both are behind Lean.  Regenerate with
    /// `make lean-rust` and re-derive the body.
    ///
    /// ⚠⚠ **This is not the order `children_gc` tries.**  `children_gc` peels a
    /// right-introduction / forget gate off the last element and a `…DeadLeft`
    /// off the first *before* it looks at the head set — the gate and end-keyed
    /// arms ahead of arms 1-4.  The head-set guards are mutually exclusive so the
    /// model's answers were not wrong where those decide, but they are **not**
    /// exclusive with the end-keyed arms, and this question is exactly about
    /// which family claims a spliced chain.
    ///
    /// ⚠⚠ **The ADT family reads *through* `Gen.flip`; the others do not.**
    /// `Gen.asAdtField?` is `| .flip g => (asAdtField? g).map AdtFieldsG.flip`
    /// (`Step/Fields.lean:2238`) and `asAdtArg?` likewise (§33), whereas
    /// `asMutLoan?` and friends carry a bare `| flip _ => none`.  Testing the
    /// ADT arms against `ehead` (which answers `"FLIP"`) made the model refuse
    /// where Lean accepts.
    ///
    /// ⚠ Records into `Ctx::arm_ends` which chain ENDS it consulted before
    /// answering; `arm_of_consults_the_ends_lean_reads` compares that against
    /// the generated `CHAIN_VIEW_READS`.
    pub fn lean_arm(&mut self, chain: &[Elem]) -> Res<String> {
        self.arm_ends = 0;
        if chain.len() <= 1 {
            return Ok("single (Gen.denote)".into());
        }
        if self.normalise_push(chain, true)?.is_some() {
            return Ok("normaliseFullFlip".into());
        }
        // ⚠ A scan over every element consults **both** ends by construction.
        self.arm_ends |= ENDS_HEAD | ENDS_TAIL;
        let heads: std::collections::BTreeSet<&'static str> =
            chain.iter().map(|e| self.ehead(e).py()).collect();
        // ⚠⚠ **M9 — one `Gen.flip` peeled, for the five families that see
        // through one.** Read at source:
        //
        // * `GenChain.asBox?` → `Gen.asBoxB?` → `Gen.asBoxF?`, whose first
        //   clause is `| .flip g₀ => match g₀.asBox? …` (`Step/Shapes.lean:346`).
        //   `asTupleB? → asTupleF?`, `asMutLoanB? → asMutLoanF?`,
        //   `asShrLoanB? → asShrLoanF?` and `asShrBorrowB? → asShrBorrowF?`
        //   are the same shape.
        // * ⚠ **`asMutBorrowB?` is the exception**: it falls to
        //   `Gen.asMutBorrow?` directly (`Step/Loans.lean`), whose `flip` arm is
        //   a bare `| flip _ => exact none`. So mutBorrow is the one family that
        //   does **not** see through a flip, and it keeps the raw `heads`.
        //
        // The model used raw `ehead` for all six, and `ehead` answers `"FLIP"`
        // on a flipped element — so a chain of flipped boxes was reported as
        // the `sorry` fall-through although `composeBox` claims it. This was
        // the dominant term in the measured residue.
        let fheads: std::collections::BTreeSet<&'static str> =
            chain.iter().map(|e| self.ehead(unflip1(e)).py()).collect();
        let aheads: std::collections::BTreeSet<&'static str> =
            chain.iter().map(|e| self.ehead(unflip(e)).py()).collect();
        let sub = |hs: &std::collections::BTreeSet<&'static str>, ok: &[&str]| {
            hs.iter().all(|h| ok.contains(h))
        };
        if sub(&fheads, &["box"]) {
            return Ok("composeBox".into());
        }
        if sub(&fheads, &["tuple"]) {
            return Ok("composeTuple".into());
        }
        let _ = &aheads;
        // ⚠⚠ D4: per-half at `invariant`. See `adt_family_elem`.
        let adt_ok = chain
            .iter()
            .map(|e| e.clone())
            .collect::<Vec<_>>()
            .into_iter()
            .all(|e| self.adt_family_elem(&e));
        if adt_ok {
            let lc = self.eshape(&chain[0]).0.map(|t| t.py()) == Some("cons");
            let rc = self.eshape(&chain[chain.len() - 1]).1.map(|t| t.py()) == Some("cons");
            return Ok(if lc || rc {
                "*** composeField".into()
            } else {
                "composeAdt".into()
            });
        }
        if sub(&fheads, &["mutLoan"]) {
            return Ok("composeMutLoan".into());
        }
        if sub(&fheads, &["shrLoan"]) {
            return Ok("composeShrLoan".into());
        }
        // ⚠⚠ **`composeMutBorrow`, ported at the layer Lean actually reads.**
        //
        // Step 1 landed `Gen.asMutBorrowF?` in shipped `Step/Loans.lean`, so the
        // routing is now `asMutBorrowB? → asMutBorrowF? → asMutBorrow?`
        // (`GEN_B_DELEGATES`). Reading the stack at source:
        //
        //   asMutBorrowB? | .both g₀ g₁ => …        | g => g.asMutBorrowF?
        //   asMutBorrowF? | .flip g₀ => g₀.asMutBorrow?  | g => g.asMutBorrow?
        //   asMutBorrow?  | .base h => …   subst/declSub/flip/both => none
        //
        // ⚠⚠ **There is NO `Gen.asMutBorrowBlk?`** — `asMutLoanBlk?`,
        // `asShrLoanBlk?` and `asShrBorrowBlk?` all exist, the mutable-borrow
        // one does not. So the narrow view has **no block arm**, and therefore:
        //
        //   * `base`         mutBorrow ⇒ READ
        //   * `flip(base)`   mutBorrow ⇒ READ  ← this is what step 1 added
        //   * `subst` block            ⇒ NOT read, flipped or not
        //
        // ⚠ The model used `heads` (raw `ehead`), and `ehead` of a `Gen.subst`
        // answers the rule of its DECLARED type — so a mutBorrow **block** was
        // being treated as readable, which Lean never does. That over-claim
        // HIDES residue, the one direction this model's known bias does not
        // cover.
        let mb_ok = chain.iter().all(|e| {
            let e = e.clone();
            let inner = match &e {
                // step 1: one flip is now seen through …
                // ⚠ `--pre-step1` suppresses exactly this, to measure the edit.
                Elem::F(x) if !self.simulate_pre_step1_mutborrow => x.as_ref().clone(),
                other => other.clone(),
            };
            // … but only down to a `base`; the narrow view has no block arm.
            if !matches!(inner, Elem::B(_)) {
                return false;
            }
            // ⚠⚠ D2: `descMutBorrow?` reads `| mutBorrow …` ONLY. See
            // `Ctx::strict_mutborrow_dead_right`.
            if self.strict_mutborrow_dead_right {
                return self.ehead(&inner).py() == "mutBorrow";
            }
            matches!(self.ehead(&inner).py(), "mutBorrow" | "mutBorrowDeadRight")
        });
        if mb_ok {
            return Ok("composeMutBorrow".into());
        }
        if sub(&fheads, &["shrBorrow"]) {
            return Ok("composeShrBorrow".into());
        }
        // ⚠ From here on the arms are keyed on a chain END, not on a scan.
        // `arm_ends` is cleared **before each guard**, so on return it holds
        // exactly the ends the *deciding* guard consulted — not the union over
        // every guard tried on the way. That is what makes
        // `arm_of_consults_the_ends_lean_reads` a statement about one arm.
        self.arm_ends = 0;
        let last = self.tail_elem(chain);
        let last = &last;
        // `composeMutLoanSame` / `composeShrLoanRight` are `"any"` polarity in
        // `COMPOSE_ARM_POLARITY`, and `desc_fires` explains why: the arm fires
        // at every variance, reading a *different rule* at each.
        // ⚠⚠ D7: `GenChain.asMutLoanSame?` is NOT a last-element test any more —
        // R1 folded `GenChain.endReadArm?` into its `cons`/`none` branch.
        if self.as_mut_loan_same(chain) {
            return Ok("composeMutLoanSame".into());
        }
        // ⚠ Routed through the chain-level recursion so the ABSENCE of R1's
        // fold on this side is represented in the model, not merely true of it.
        let _ = last;
        if self.as_shr_loan_right(chain) {
            return Ok("composeShrLoanRight".into());
        }
        self.arm_ends = 0;
        // ⚠⚠ **M4 and M5 — `composeMutLoanRight` / `composeMutLoanRightContra`.**
        //
        // Both used to be decided by a test on `chain[len-1]` alone. Read at
        // source, neither Lean view is a last-element test:
        //
        // * `GenChain.asMutLoanRightFirst?` (`MutLoanRight.lean:631`) matches
        //   `| .cons g t => match g.asMutLoanRightFirst?` — the **HEAD**, and
        //   it does not recurse at all. Testing it at the last element (M4)
        //   misreported every head-gated contravariant chain as fall-through.
        // * `GenChain.asMutLoanRight?` (`:213`) reads **BOTH ends**: its `cons`
        //   arm first recurses into the tail, and *on failure* falls to §64's
        //   "row 3" — `match g.asMutLoanRightLast?, t.asMutLoan?` — which gates
        //   at the **HEAD** with a structural `mutLoan` tail (M5). It is sound
        //   because `Gen.mutLoanRightShift?` (`:183`) is total at covariant
        //   (`| covariant => exact some ⟨⟨Ctx.Le.kill_le hlc⟩, …⟩`).
        //
        // Machine-checked in `Scratch/Row3.lean` (8 theorems, `sorryAx`-free).
        //
        // ⚠ The asymmetry runs the OPPOSITE way to the project's belief:
        // **covariant** is the polarity already wired for a head-positioned
        // gate; contravariant and invariant are not (`mutLoanRightShift?` is
        // literally `none` there, `Row3.mutLoanRightShift?_none_contra/_inv`).
        if self.as_mut_loan_right(chain) {
            return Ok("composeMutLoanRight".into());
        }
        self.arm_ends = 0;
        if self.as_mut_loan_right_first(chain) {
            return Ok("composeMutLoanRightContra".into());
        }
        // The three forget-gate arms are one arm per polarity in Lean.
        //
        // ⚠ Previously this whole branch sat inside `if pol == COV`, so
        // a contravariant or invariant gated chain did not merely go
        // *unnamed* — it fell through and was reported as
        // `FALLBACK (the sorry)`, which is a different arm. Splitting
        // by polarity fixes a misreport, not just a missing label.
        //
        // ⚠⚠ **M8 — the contravariant twin reads the HEAD, not the last
        // element.** `composeForgetGateContra` (`SubtypeTCompose.lean:1693`)
        // calls `GenChain.forgetGateFrontWalk?`, whose chain view
        // `GenChain.forgetGateFront?` (`ForgetBack.lean:1737`) is
        // `| .cons g t => match g.asForgetGateFirst?` — the head, no recursion.
        // This is M4's exact species at a different arm, and it was still live
        // here. The covariant and invariant arms genuinely do read the last
        // element (`GenChain.forgetGateBack?`, `:1730`/`:1732`).
        {
            self.arm_ends = 0;
            let last = self.tail_elem(chain);
            if let Elem::B(_) = last {
                let pol = self.epol(&last);
                if pol != CON {
                    // ⚠ D5: at `invariant` the gate is read on the FORWARD half
                    // (`w.1.covHalf`), so `ehalf_rules(.).0`, not `ehead`.
                    let lf = if pol == COV {
                        match self.ehead(&last) {
                            Head::R(r) => Some(r),
                            _ => None,
                        }
                    } else {
                        self.ehalf_rules(&last).0
                    };
                    if let Some(r) = lf {
                        if r.is_forget_right() {
                            if pol == COV {
                                // `composeForgetGate` → `forgetGateBackOr?` reads
                                // the chain's LAST element only.
                                return Ok("composeForgetGate".into());
                            }
                            // ⚠⚠ **`composeForgetGateInv` reads BOTH ends.**
                            // `SubtypeTCompose.lean:1719-1755` runs
                            // `forgetGateBack?` on `w.1.covHalf` (the original
                            // TAIL) *and* `w.1.reverse.covHalf` (the original
                            // HEAD) and requires `| some v, some v'`, so it
                            // serves an invariant chain only when BOTH ends are
                            // forget-gated. The generated `CHAIN_VIEW_READS`
                            // records `GenChain.forgetGateBack?` = `BOTH`.
                            // Reading only the last element here over-claimed
                            // every tail-only-gated invariant chain — a defect
                            // that was invisible while `armViews` recorded the
                            // arm's guard as `&[]` (RustGen/ToRust.lean:337).
                            let first = self.head_elem(chain);
                            if let Elem::B(_) = first {
                                if self.epol(&first) != CON {
                                    // ⚠⚠ **D5 — the two ends are read on
                                    // DIFFERENT HALVES.**  `composeForgetGateInv`
                                    // runs `forgetGateBack?` on `w.1.covHalf`
                                    // (the FORWARD halves, whose last element is
                                    // the chain's last) and on
                                    // `w.1.reverse.covHalf` (the BACKWARD halves
                                    // reversed, whose last element is the chain's
                                    // FIRST).  So it needs
                                    //   last.fwd  is a gate  ∧  first.bwd is a gate
                                    // and the two rules need NOT be equal.
                                    // `ehead` answers `Head::Mixed` whenever they
                                    // differ, so the old test silently required
                                    // fwd = bwd on both ends — which is nearly
                                    // never true of a real invariant element
                                    // (its two halves run in opposite
                                    // directions).  Same species as D4.
                                    let (_, fb) = self.ehalf_rules(&first);
                                    if fb.is_some_and(|r| r.is_forget_right()) {
                                        return Ok("composeForgetGateInv".into());
                                    }
                                }
                            }
                        }
                    }
                }
            }
            self.arm_ends = 0;
            let first = self.head_elem(chain);
            if let Elem::B(_) = first {
                if self.epol(&first) == CON {
                    if let Head::R(r) = self.ehead(&first) {
                        if r.is_forget_right() {
                            return Ok("composeForgetGateContra".into());
                        }
                    }
                }
            }
        }
        // ⭐⭐ **THE NINETEENTH ARM — `composeMutLoanRightInv`.**
        //
        // `SubtypeTCompose.lean:1804`, dispatched between `composeForgetGateInv`
        // and `composeLoanCancel`. ⛔ It was **absent from `COMPOSE_ARMS`
        // entirely** while the facts file was stale, so no model run to date
        // could see the territory it serves: `Hinvgate`'s second server.
        //
        //     cases p | covariant => none | contravariant => none
        //     | invariant =>
        //         forgetGateBack? … w.1.reverse.covHalf hwb        -- FIRST.bwd
        //         mutLoanRightForgetOr? … (covHalfS w.1)           -- not modelled
        //         asMutLoanRight?       … (covHalfS w.1)           -- FORWARD halves
        //
        // Two facts the 18-arm model could not state:
        //
        // * it reads the chain's **first** element's BACKWARD half as a forget
        //   gate — the same half `composeForgetGateInv` reads there (D5) — but
        //   it does NOT require the last element's forward half to be a gate.
        //   That is exactly the complement `composeForgetGateInv` declines on,
        //   which is why it sits immediately after it;
        // * on the forward halves it wants `asMutLoanRight?`, i.e. a mutable-loan
        //   **gate** plus a structural `mutLoan` run (§64 row 3 included), NOT a
        //   forget gate. So `Hinvgate` is served at its second server by a
        //   `mutLoanRight` chain, not by a second forget-gated end.
        //
        // ⚠ The `mutLoanRightForgetOr?` half is modelled as satisfied, exactly
        // as it is for arm 13 (`as_mut_loan_right`).
        self.arm_ends = 0;
        {
            let first = self.head_elem(chain);
            if let Elem::B(_) = first {
                if self.epol(&first) == INV {
                    let (_, fb) = self.ehalf_rules(&first);
                    if fb.is_some_and(|r| r.is_forget_right())
                        && self.as_mut_loan_right_fwd(chain)
                    {
                        return Ok("composeMutLoanRightInv".into());
                    }
                }
            }
        }
        self.arm_ends = 0;
        let first = self.head_elem(chain);
        // Lean has two distinct `…DeadLeft` arms, keyed by the rule at the
        // chain's left end, not one family — and each, like the two above, reads
        // a different rule at each variance (`desc_fires`).
        if self.desc_fires(&first, Rule::MutLoanDeadLeft, Rule::MutLoanSame) {
            return Ok("composeMutLoanDeadLeft".into());
        }
        if self.desc_fires(&first, Rule::ShrLoanDeadLeft, Rule::ShrLoanRight) {
            return Ok("composeShrLoanDeadLeft".into());
        }
        // `GenChain.asLoanCancelBlk?` is a PAIR view (`CHAIN_VIEW_WINDOW`:
        // `WINDOW2`), keyed on neither end — and it consults `Gen.pairStep?`,
        // which is `cancel?` ∪ **`pairRewriteStep?`**. The model had only the
        // first half, so every commuting conversion (`shrLoanRight × shrLoan`,
        // `mutLoanSame × mutLoan`, …) was reported as a fall-through.
        self.arm_ends = ENDS_HEAD | ENDS_TAIL;
        // ⚠⚠ D3: `pairContractBlk? = pairContract? ∪ contractShrBlk?`, and
        // `pair_contract_fires` is the missing first half.
        if self.peel_middle_loan(chain)?.is_some()
            || self.pair_step_fires(chain)
            || self.pair_contract_fires(chain)
        {
            return Ok("composeLoanCancel".into());
        }
        Ok("FALLBACK (the `sorry`)".into())
    }

    /// **§40 — does a spliced chain ever reach `composeField`?**
    pub fn arm_probe(
        &mut self,
        st: &State,
        taint: Option<&std::collections::BTreeSet<i64>>,
    ) -> Res<()> {
        let Some(t) = taint else { return Ok(()) };
        let State::GC(ch) = st else { return Ok(()) };
        let ch = ch.clone();
        bump(&mut self.sh.arms, "A. GC states downstream of a splice");
        if !t.is_empty() {
            bump(&mut self.sh.arms, "B. ... downstream of a NOT-Fresh splice");
        }
        let nf = ch.iter().filter(|e| matches!(e, Elem::F(_))).count();
        bump(
            &mut self.sh.arms,
            if nf > 0 {
                "C. ... carrying a SURVIVING Gen.flip"
            } else {
                "C. ... flip-free"
            },
        );
        let arm = self.lean_arm(&ch)?;
        bump(&mut self.sh.arms, format!("  arm: {arm}"));
        if nf > 0 {
            bump(
                &mut self.sh.arms,
                format!("    (with a surviving flip) arm: {arm}"),
            );
        }
        if arm.starts_with("***") {
            bump(&mut self.sh.arms, "  *** REACHES composeField");
            bump(
                &mut self.sh.arms,
                if nf > 0 {
                    "    ... and a flip survives (disjuncts 2,3 are False)"
                } else {
                    "    ... flip-free"
                },
            );
            if self.sh.armsx.len() < 3 {
                let mut tv: Vec<i64> = t.iter().copied().collect();
                tv.truncate(3);
                self.sh.armsx.push(format!("({}, {}, {:?})", ch.len(), nf, tv));
            }
        }
        Ok(())
    }

    /// **`Gen.pairStep?` at the DISPATCH layer** — `cancel?` ∪
    /// `pairRewriteStep?`, over adjacent pairs.
    ///
    /// ⚠⚠ Separate from `peel_middle_loan` on purpose. That function is a
    /// **state transition** used by `children_gc` to build the walk, and
    /// widening it would move the state space and every historic number with
    /// it. This is a **read-only guard** for `composeLoanCancel`, which is what
    /// `GenChain.asLoanCancelBlk?` actually consults.
    ///
    /// ⚠ Keeping the two in step matters: `gc_pair_moves` scores
    /// `NoStranded*`, and while only *it* knew about `pairRewrite?` the probe
    /// reported 80 spurious "genuine counterexamples" — chains whose pair Lean
    /// both MOVES and CLAIMS, scored as moved by one predicate and unclaimed by
    /// the other.
    pub fn pair_step_fires(&mut self, chain: &[Elem]) -> bool {
        for i in 0..chain.len().saturating_sub(1) {
            let (g, h) = (chain[i].clone(), chain[i + 1].clone());
            if self.gc_pair_moves(&g, &h) {
                return true;
            }
        }
        false
    }

    /// **⚠⚠ DEFECT D3 — `Gen.pairContract?`'s TWO BORROW-MIRROR ROWS.**
    ///
    /// `composeLoanCancel` guards on `GenChain.asLoanCancelBlk?`
    /// (`COMPOSE_ARM_POLARITY`), and that view tries, at **every** adjacent pair,
    ///
    /// ```text
    /// g.pairStep?  ∪  g.pairContractBlk?   where
    /// pairContractBlk? = pairContract? ∪ contractShrBlk?
    /// ```
    ///
    /// (`Step/BlockCancel.lean:209-258`).  The model had `contractShrBlk?`
    /// (the *block* arm) and `cancel?`/`pairRewriteStep?`, but **not**
    /// `SubtypeT.pairContract?` (`Step/Loans.lean:3188-3230`), whose two rows are
    ///
    /// ```text
    /// [ shrBorrowDeadRight , shrBorrow ]  ⇝  shrBorrowDeadRight at the outer α
    /// [ mutBorrowDeadRight , mutBorrow ]  ⇝  mutBorrowDeadRight at the outer α
    /// ```
    ///
    /// rebuilt by `LftDead.leDead` from the congruence's own `LftGe`.  These are
    /// *contractions*, not rewrites — the pair collapses to one element — which
    /// is why they are not rows of `SubtypeT.pairRewrite?` and so are absent
    /// from the generated `PAIR_REWRITE_ROWS`.  Reading only that table is how
    /// the gap survived.
    ///
    /// ⚠ Polarity, from `SubtypeVT.pairContract?` (`:3242`): covariant reads the
    /// pair **forwards**, contravariant reads it **swapped**
    /// (`SubtypeT.pairContract? hD hwb h₀ g₀`). ⭐⭐ **The invariant branch LANDED**
    /// (`Step/Loans.lean:3539`) and requires BOTH directions to contract; this
    /// model previously mirrored the old `| invariant _ _ => exact none`.
    ///
    /// ⚠ `base` × `base` only (`Gen.pairContract?`, `:3288`).
    ///
    /// ⚠⚠ Deliberately **not** folded into `peel_middle_loan`: that function is
    /// a *state transition* driving `children_gc`, and widening it would move
    /// the walk's state space and every historic number with it.  This is a
    /// read-only dispatch guard, like `pair_step_fires`.
    pub fn pair_contract_fires(&mut self, chain: &[Elem]) -> bool {
        for i in 0..chain.len().saturating_sub(1) {
            let (g, h) = (chain[i].clone(), chain[i + 1].clone());
            if !(matches!(g, Elem::B(_)) && matches!(h, Elem::B(_))) {
                continue;
            }
            let (pg, ph) = (self.epol(&g), self.epol(&h));
            if pg != ph {
                continue;
            }
            let (rg, rh) = match (self.ehead(&g), self.ehead(&h)) {
                (Head::R(a), Head::R(b)) => (a, b),
                _ => continue,
            };
            // The two dead-right contraction rows, read at a given orientation.
            let row = |l: Rule, r: Rule| {
                (l == Rule::ShrBorrowDeadRight && r == Rule::ShrBorrow)
                    || (l == Rule::MutBorrowDeadRight && r == Rule::MutBorrow)
            };
            if pg == COV {
                if row(rg, rh) {
                    return true;
                }
            } else if pg == CON {
                if row(rh, rg) {
                    return true;
                }
            } else {
                // ⭐⭐ **`| invariant g₀ g₁ =>` — LANDED IN LEAN**
                // (`Step/Loans.lean:3539`). It was `exact none` when this model
                // was written, and the model said so. The branch now requires
                // **BOTH directions** to contract:
                //
                //   match SubtypeT.pairContract? hD hwa g₀ h₀,
                //         SubtypeT.pairContract? hD … h₁ g₁ with
                //   | some r₀, some r₁ => some ⟨.invariant r₀.elem r₁.elem, …⟩
                //
                // ⇒ the FORWARD pair `(g₀, h₀)` read as covariant, AND the
                // BACKWARD pair `(h₁, g₁)` read **swapped**, as `contravariant`
                // does. One direction alone "could not honestly be packaged as
                // `.invariant`" — which is exactly the unsoundness §55 warned
                // a copied covariant branch would inherit.
                let (fg, bg) = self.ehalf_rules(&g);
                let (fh, bh) = self.ehalf_rules(&h);
                let (Some(fg), Some(bg), Some(fh), Some(bh)) = (fg, bg, fh, bh) else {
                    continue;
                };
                if row(fg, fh) && row(bh, bg) {
                    return true;
                }
            }
        }
        false
    }

    /// **⚠⚠ DEFECT D4 — the ADT family reads the two INVARIANT HALVES
    /// SEPARATELY, and they may carry DIFFERENT rules.**
    ///
    /// `SubtypeVT.adtHeader?` (`Step/Adt.lean:157-224`) is
    ///
    /// ```text
    /// | _, .covariant h₀     => h₀.adtHeader?
    /// | _, .contravariant h₀ => h₀.adtHeader?
    /// | _, .invariant h₀ h₁  => match h₀.adtHeader?, h₁.adtHeader? with
    ///                           | some w, some v => …   | _, _ => none
    /// ```
    ///
    /// and `SubtypeT.adtHeader?` (`:99-138`) accepts **all four** ADT-family
    /// rules — `adt`, `cons`, `consAdt`, `adtStruct` — so at `invariant` the
    /// forward half may be `adtStruct` (`adt ≤ cons`) while the backward half is
    /// `consAdt` (`cons ≤ adt`).  That is not an exotic pairing: it is the
    /// *only* way an invariant `adt`/`cons` element can exist, because the two
    /// halves run in opposite directions between an `adt` and a `cons`.
    ///
    /// The model tested `ehead(unflip(e))`, and `ehead` collapses a two-rule
    /// invariant element to `Head::Mixed` (`elem.rs:145`).  `"MIXED"` is in no
    /// rule list, so **every** invariant `adtStruct`/`consAdt` element was
    /// reported as the `sorry` fall-through although `composeAdt` claims it.
    ///
    /// ⚠⚠ This is the defect the generated `COMPOSE_ARM_POLARITY` **could not**
    /// have caught: `composeAdt`'s row is `&[]` (`RustGen/ToRust.lean:334`
    /// keeps only `.as…?`/`…Front?`/`…orget…?` constants, and `composeAdt`'s
    /// body names `composeHeader`, not the views), so the cross-check on this
    /// arm is vacuous.
    ///
    /// `Gen.asAdtHeader?` is `Rec1` in `flip` (`GEN_FLIP_CLAUSES`), hence the
    /// full `unflip`.
    pub fn adt_family_elem(&mut self, e: &Elem) -> bool {
        let u = unflip(e).clone();
        let is_adt = |r: Rule| {
            matches!(r, Rule::Adt | Rule::Cons | Rule::AdtStruct | Rule::ConsAdt)
        };
        if let Elem::B(_) = u {
            let (f, b) = self.ehalf_rules(&u);
            return match self.epol(&u) {
                p if p == COV => f.is_some_and(is_adt),
                p if p == CON => b.is_some_and(is_adt),
                _ => f.is_some_and(is_adt) && b.is_some_and(is_adt),
            };
        }
        // `subst` reads through `σ.adtArgs?` (adt or cons declared type);
        // `declSub`, `flip` (already peeled) and `both` keep the old test.
        matches!(
            self.ehead(&u).py(),
            "adt" | "cons" | "adtStruct" | "consAdt"
        )
    }

    /// **GLOBAL COVERAGE — the element classes of the coverage skeleton.**
    ///
    /// Mirrors `Scratch/GlobalCoverage.lean`: `Gen.IsIntro` (`:187`) is
    /// `asMutLoanSameLast?` or `asShrLoanRightLast?` — an *end-read* rule;
    /// `Gen.IsElim` (`:191`) is `asMutLoanDeadLeftFirst?` or
    /// `asShrLoanDeadLeftFirst?` — a *first-read* rule.  ⚠ `MutLoanRight` is
    /// deliberately **not** an introduction here: in Lean it is `Gen.IsGated`
    /// (`:281`).
    /// **`Gen.IsIntro`** (`GlobalCoverage.lean:187`) —
    /// `asMutLoanSameLast?.isSome ∨ asShrLoanRightLast?.isSome`.
    ///
    /// ⚠⚠ **WITH the contravariant swap.** The old port tested the raw rule
    /// name (`r == MutLoanSame || r == ShrLoanRight`), which is the *covariant*
    /// reading only. At contravariant those views read `mutLoanDeadLeft` /
    /// `shrLoanDeadLeft` (`DESC_POLARITY_RULES`), so a polarity-blind test
    /// mis-scores `NoStrandedIntro` on every contravariant chain — and the
    /// contravariant chains are the entire §B residue.
    pub fn gc_is_intro(&mut self, e: &Elem) -> bool {
        self.desc_fires(e, Rule::MutLoanSame, Rule::MutLoanDeadLeft)
            || self.desc_fires(e, Rule::ShrLoanRight, Rule::ShrLoanDeadLeft)
    }

    /// **`Gen.IsElim`** (`:191`) — the mirror, and it swaps the other way.
    pub fn gc_is_elim(&mut self, e: &Elem) -> bool {
        self.desc_fires(e, Rule::MutLoanDeadLeft, Rule::MutLoanSame)
            || self.desc_fires(e, Rule::ShrLoanDeadLeft, Rule::ShrLoanRight)
    }

    /// `Gen.PairMoves` (`:195`): `peel_middle_loan` on the two-element chain,
    /// which is exactly `Gen.pairStep?`/`pairContract?`'s guard.
    pub fn gc_pair_moves(&mut self, g: &Elem, h: &Elem) -> bool {
        // (i) the cancellation / contraction half, incl. `Gen.pairContractBlk?`
        if matches!(self.peel_middle_loan(&[g.clone(), h.clone()]), Ok(Some(_))) {
            return true;
        }
        // (ii) ⚠⚠ **the COMMUTING-CONVERSION half — `SubtypeT.pairRewrite?`.**
        //
        // `Gen.pairStep?` is `cancel? ∪ pairRewriteStep?`, and the model only
        // had the first. So pairs Lean *moves* — `shrLoanRight × shrLoan`,
        // `mutLoanSame × mutLoan` — were counted as **stranded**, inflating the
        // pair-step work queue. Rows come from the generated
        // `PAIR_REWRITE_ROWS`, never transcribed.
        //
        // ⚠ `pairRewriteStep?` is **base × base** only (`subst`, `declSub`,
        // `flip`, `both` all `exact none`).
        if !(matches!(g, Elem::B(_)) && matches!(h, Elem::B(_))) {
            return false;
        }
        let (pg, ph) = (self.epol(g), self.epol(h));
        if pg != ph {
            return false;
        }
        let (rg, rh) = match (self.ehead(g), self.ehead(h)) {
            (Head::R(a), Head::R(b)) => (a.py(), b.py()),
            _ => return false,
        };
        // ⚠⚠ **The contravariant swap governs the ROW LOOKUP.**
        // `SubtypeVT.pairRewrite?`'s contravariant branch is literally
        // `h₀.pairRewrite? g₀` (`Step/Loans.lean:2869`) — arguments reversed.
        let (l, r) = match pg {
            p if p == COV => (rg, rh),
            p if p == CON => (rh, rg),
            // ⚠ invariant needs BOTH halves to rewrite; not modelled, so
            // answered `false`. Under-claiming a *move* OVER-reports stranding,
            // so this is the conservative direction for a work queue.
            _ => return false,
        };
        crate::lean_facts::PAIR_REWRITE_ROWS
            .iter()
            .any(|(a, b)| *a == l && *b == r)
    }

    /// `GenChain.NoStrandedIntro` (`:228`).
    pub fn gc_no_stranded_intro(&mut self, chain: &[Elem]) -> bool {
        for i in 0..chain.len().saturating_sub(1) {
            let (g, h) = (chain[i].clone(), chain[i + 1].clone());
            if self.gc_is_intro(&g) && !self.gc_is_intro(&h) && !self.gc_pair_moves(&g, &h) {
                return false;
            }
        }
        true
    }

    /// `GenChain.NoStrandedElim` (`:236`) — the mirror.
    pub fn gc_no_stranded_elim(&mut self, chain: &[Elem]) -> bool {
        for i in 0..chain.len().saturating_sub(1) {
            let (g, h) = (chain[i].clone(), chain[i + 1].clone());
            if self.gc_is_elim(&h) && !self.gc_is_elim(&g) && !self.gc_pair_moves(&g, &h) {
                return false;
            }
        }
        true
    }

    /// **⚠⚠ Lean's normalisation is `flip`/`both`-TRANSPARENT.**
    ///
    /// `Gen.handOut?` (`Step/Normalise.lean:244`) has explicit `| .flip g₀` and
    /// `| .both g₀ g₁` arms, and `Gen.isRefl?` likewise. A chain Lean would
    /// normalise is never dispatched on, so it is **not** residue; counting it
    /// as residue inflates every fall-through number taken from `lean_arm`.
    ///
    /// ⚠ The model's own `hand_out` (`step.rs:96`) already recurses through
    /// `flip`/`both`, so `handout_deep` only adds the recursion for the *refl*
    /// half. Deliberately **instrumentation only**: it touches neither
    /// `normalise` nor `children_gc`, so no historic number moves.
    pub fn lean_norm_fires(&mut self, chain: &[Elem]) -> Res<bool> {
        for e in chain {
            if self.hand_out(&e.clone())?.is_some() {
                return Ok(true);
            }
            // ⚠ Shared with `normalise` since M2 was fixed at source: the two
            // must not be able to drift apart, which is what let the model's
            // normalisation and this instrumentation disagree in the first
            // place.
            if self.is_refl_deep(&e.clone()) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// **`Gen.HasElemView`** (`Scratch/GlobalCoverage.lean:199`), ported
    /// faithfully — **all fourteen element views**, each with its own flip
    /// behaviour and its own polarity.
    ///
    /// ⚠⚠ **The previous port was one line, `ehead(unflip1(e))` resolves to a
    /// rule, and it was wrong in both directions.**
    ///
    /// * It **over-claimed** on a flipped `mutBorrow`: `unflip1` peels the flip
    ///   and finds `mutBorrow`, but `asMutBorrowB?` is the one family that does
    ///   **not** read through a flip (M9/`GEN_B_DELEGATES`), and no other view
    ///   reads a mutable borrow. Lean says such an element is read by nothing,
    ///   so `AllElemView` **fails** — which is precisely the hypothesis the
    ///   coverage theorem assumes. Those chains are not "residue the antecedent
    ///   excludes"; they are **counterexamples to the antecedent**.
    /// * It ignored the **polarity swap**: at contravariant a `mutLoanSame`
    ///   element is not read by `asMutLoanSameLast?` — it is read by
    ///   `asMutLoanDeadLeftFirst?` (`DESC_POLARITY_RULES`). Collapsing the two
    ///   loses which view fires and mis-scores `IsIntro`/`IsElim`.
    ///
    /// The fourteen, in Lean's order:
    pub fn gc_has_elem_view(&mut self, e: &Elem) -> bool {
        // `Gen.both` is read when BOTH halves are (`| .both g₀ g₁ => match …,
        // … | some w, some v => …`).
        if let Elem::O(g0, g1) = e {
            let (g0, g1) = (g0.as_ref().clone(), g1.as_ref().clone());
            return self.gc_has_elem_view(&g0) && self.gc_has_elem_view(&g1);
        }
        // 1-2, 4-5, 7: the five flip-transparent `…B?` families — one flip
        // peeled, because `asXB?` falls through to a `…F?` view.
        let one = self.ehead(unflip1(e)).py();
        if matches!(one, "box" | "tuple" | "mutLoan" | "shrLoan" | "shrBorrow") {
            return true;
        }
        // 6: ⚠⚠ `asMutBorrowB? → asMutBorrowF? → asMutBorrow?` since step 1.
        // The narrow view reads `base` only and has **no block arm** — there is
        // no `Gen.asMutBorrowBlk?`. So a mutable borrow is read exactly when it
        // is a `base`, or (new in step 1) a `flip` of one. A `Gen.subst` block
        // over a `.mutBorrow` declared type is read by NOTHING.
        //
        // ⚠ Kept in lockstep with `lean_arm`'s `mb_ok`: the two had to agree,
        // and when only one was corrected the probe reported 11 spurious
        // "genuine counterexamples" that were really this inconsistency.
        {
            let inner = match e {
                Elem::F(x) => x.as_ref().clone(),
                other => other.clone(),
            };
            let mb_names: &[&str] = if self.strict_mutborrow_dead_right {
                &["mutBorrow"]
            } else {
                &["mutBorrow", "mutBorrowDeadRight"]
            };
            if matches!(inner, Elem::B(_)) && mb_names.contains(&self.ehead(&inner).py()) {
                return true;
            }
        }
        // 3: `asAdtHeader?` is `Rec1` (`GEN_FLIP_CLAUSES`) — recursive in
        // `flip`, so every level is peeled.  ⚠⚠ D4: and at `invariant` the two
        // halves are read separately and may carry different rules.
        if self.adt_family_elem(e) {
            return true;
        }
        // 8-11: the intro/elim views, WITH the contravariant swap.
        if self.desc_fires(e, Rule::MutLoanSame, Rule::MutLoanDeadLeft)
            || self.desc_fires(e, Rule::ShrLoanRight, Rule::ShrLoanDeadLeft)
            || self.desc_fires(e, Rule::MutLoanDeadLeft, Rule::MutLoanSame)
            || self.desc_fires(e, Rule::ShrLoanDeadLeft, Rule::ShrLoanRight)
        {
            return true;
        }
        // 12: `asMutLoanRightLast?` — covariant-only.
        if self.mlr_last_elem(e) {
            return true;
        }
        // 13-14: `asForgetGate?` is covariant-only, `asForgetGateFirst?`
        // contravariant-only. ⚠ So an INVARIANT forget-gate element is read by
        // neither, and `AllElemView` fails on it.
        if matches!(e, Elem::B(_)) {
            let pol = self.epol(e);
            if let Head::R(r) = self.ehead(e) {
                if r.is_forget_right() && (pol == COV || pol == CON) {
                    return true;
                }
            }
        }
        false
    }

    /// ⚠ Routed through `gc_has_elem_view` rather than repeating its body: the
    /// two had already drifted once.
    pub fn gc_all_elem_view(&mut self, chain: &[Elem]) -> bool {
        chain.iter().all(|e| {
            let e = e.clone();
            self.gc_has_elem_view(&e)
        })
    }

    /// **GLOBAL COVERAGE — the residue probe** (ported from `bc-snap-cov`,
    /// which is where the "30 → 14" figure came from; it is brought here so the
    /// number is reproducible in the repository).
    ///
    /// For every `GC` chain the walk visits: does `lean_arm` claim it, and do
    /// the coverage hypotheses hold? The 2×2 is the whole measurement.
    ///
    /// * `FALLBACK ∧ hypothesis holds` ⇒ **residue survives**.
    /// * `FALLBACK ∧ hypothesis fails` ⇒ excluded, which is what we want.
    /// * `arm fires ∧ hypothesis holds` ⇒ the **non-vacuity** control.
    ///
    /// ⚠ Streaming: fixed key set, `residuex` hard-capped at 8. No unbounded
    /// collection — this model has twice exhausted the machine that way.
    pub fn residue_probe(&mut self, st: &State) -> Res<()> {
        let State::GC(chain) = st else { return Ok(()) };
        let chain = chain.clone();
        if chain.len() <= 1 {
            return Ok(());
        }
        bump(&mut self.sh.residue, "A. GC chains classified");
        // ⚠⚠ **The M2 decomposition.** `lean_norm_fires` is Lean's normalisation
        // (flip/both-transparent throughout); `normalise_push` is the model's,
        // and it is what `lean_arm` itself consults. Cross-tabulating the two
        // is the only way to answer whether fixing the model's normalisation at
        // source makes the instrumentation helper redundant, or whether they
        // compose — so it is measured rather than assumed.
        let lean_norm = self.lean_norm_fires(&chain)?;
        let model_norm = self.normalise_push(&chain, true)?.is_some();
        bump(
            &mut self.sh.residue,
            match (model_norm, lean_norm) {
                (true, true) => "A2. norm: model AND Lean both normalise (agree)",
                (false, false) => "A2. norm: neither normalises (agree)",
                (false, true) => "A2. ⚠⚠ norm: LEAN normalises, model does NOT (M2 divergence)",
                (true, false) => "A2. ⚠ norm: model normalises, Lean does NOT (over-normalising)",
            },
        );
        // ⚠⚠ **Gate on the UNION, and on the model's own normalisation.**
        //
        // Since M2 was fixed at source, `normalise_push` (= `pushFlips` +
        // flip/both-transparent `handOut?` + `isRefl?`) is the faithful mirror
        // of `normaliseFullFlip`, and it is what `lean_arm` itself consults.
        // `lean_norm_fires` models only the `handOut?`/`isRefl?` half — it has
        // no `pushFlips` — so it is now strictly WEAKER, and the 159 chains in
        // the "model normalises, Lean does not" bucket are exactly the ones it
        // cannot see, not a model defect.
        //
        // The union is taken so that neither direction can silently hand a
        // normalised chain to the dispatch, and the cross-tab above is kept as
        // the regression check: the `LEAN normalises, model does NOT` bucket
        // must stay empty.
        if lean_norm || model_norm {
            bump(
                &mut self.sh.residue,
                "A'. ... but normalisation fires before dispatch (NOT dispatched)",
            );
            return Ok(());
        }
        bump(
            &mut self.sh.residue,
            "A''. ... normalisation-stable in LEAN's sense",
        );
        // ⚠⚠⚠ **§4 — does `[introduction, block]` actually OCCUR?**
        //
        // `NoStrandedIntro (cons g (single h))` unfolds to
        // `IsIntro g → IsIntro h ∨ PairMoves g h`. A block is invisible to both
        // introduction views (`block_not_isIntro`, proved `rfl` in Lean), so
        // `IsIntro h` is automatically false and a FAILURE witness needs only
        // `IsIntro g ∧ ¬PairMoves g h`.
        //
        // ⚠ In Lean the combination is **not free**: `Gen.subst`'s conclusion is
        // `Gen … (σ.substDecl T_d αs τs) (σ.substDecl T_d αs' τs')`
        // (`SubtypeTGen.lean:155`), so a block to the right of an introduction
        // FORCES that introduction's right endpoint to be a substituted declared
        // type — and `mutLoanSame` introduces a `mutLoan`, so the declared type's
        // substitution must itself be a `mutLoan`. `cases g` fails there, which
        // is why this is expensive in Lean and cheap here.
        //
        // ⚠⚠ **Fidelity caveat, measured rather than assumed.** The model's
        // block carries the endpoint constraint faithfully — `left_end` is
        // `subst_decl(td, ts, sigma)` and `right_end` `subst_decl(td, ts2,
        // sigma)`, i.e. one `σ`/`T_d` with two argument lists — BUT both are
        // `Option`, and `check_composable` skips the equality when either side
        // is `None`. A pair counted while unconstrained proves nothing about
        // Lean, so the two are counted **separately**.
        // ⚠⚠ **Non-vacuity controls.** A zero count means nothing unless the
        // ingredients are present in the dispatched population: blocks must
        // occur, introductions must occur, eliminations must occur, and pairs
        // must be examined. Counted unconditionally so a vacuous zero is
        // visible as a vacuous zero.
        bump(&mut self.sh.residue, "P0. dispatched chains scanned for pairs");
        let mut has_blk = false;
        let mut has_intro = false;
        let mut has_elim = false;
        for e in &chain {
            let e = e.clone();
            if matches!(e, Elem::S(_)) {
                has_blk = true;
            }
            if self.gc_is_intro(&e) {
                has_intro = true;
            }
            if self.gc_is_elim(&e) {
                has_elim = true;
            }
        }
        if has_blk {
            bump(&mut self.sh.residue, "P0a.   ... containing >=1 Gen.subst BLOCK");
        }
        if has_intro {
            bump(&mut self.sh.residue, "P0b.   ... containing >=1 INTRODUCTION");
        }
        if has_elim {
            bump(&mut self.sh.residue, "P0c.   ... containing >=1 ELIMINATION");
        }
        // ⚠⚠ **Is the model MORE permissive than Lean here?** If a block's
        // endpoints are `None`, `check_composable` never pins them, so the
        // generator could place a block beside anything. A zero count under a
        // PERMISSIVE encoding is much stronger evidence than a zero count that
        // merely reflects the model being unable to express the pair.
        for e in &chain {
            if let Elem::S(b) = e {
                let e = e.clone();
                // ⚠⚠⚠ **Can the generator express the witness at all?**
                // `Value.substDecl` is head-preserving on every constructor
                // except `.var` (`BC/Declarations.lean:206-228`), so a block's
                // endpoint is a loan by either of TWO routes:
                //   route 1: σ := .mutLoan …  — the head survives verbatim
                //   route 2: σ := .var a      — the loan arrives through the
                //                               INSTANTIATION τs, not the decl
                // ⚠ Route 2 is the one an argument from "the declaration holds
                // no loans" would miss, so both are counted, and the DECLARED
                // type is counted separately from the SUBSTITUTED endpoint.
                let sig = self.vals.tag(b.sigma).py();
                bump(
                    &mut self.sh.residue,
                    format!("P0i. block DECLARED type sigma = {sig}"),
                );
                let le = self.left_end(&e);
                let endt = le.map(|v| self.vals.tag(v).py()).unwrap_or("None");
                bump(
                    &mut self.sh.residue,
                    format!("P0j. block SUBSTITUTED endpoint = {endt}"),
                );
                if endt == "mutl" || endt == "shrl" {
                    bump(
                        &mut self.sh.residue,
                        format!(
                            "P0k. ⚠ block endpoint IS A LOAN (witness-capable) via sigma={sig}"
                        ),
                    );
                }
                let pinned = self.left_end(&e).is_some() && self.right_end(&e).is_some();
                bump(
                    &mut self.sh.residue,
                    if pinned {
                        "P0g. blocks with BOTH endpoints pinned (model as strict as Lean)"
                    } else {
                        "P0h. blocks with an UNPINNED endpoint (model MORE permissive than Lean)"
                    },
                );
            }
        }
        if has_blk && has_intro {
            bump(&mut self.sh.residue, "P0d.   ... containing BOTH a block and an intro");
        }
        if has_blk && has_elim {
            bump(&mut self.sh.residue, "P0e.   ... containing BOTH a block and an elim");
        }
        // ⚠⚠ **What does a block ever sit NEXT TO?** If route 1's endpoint is
        // expressible (it is — blocks with `mutLoan` endpoints are abundant)
        // yet `[introduction, block]` is still absent, the explanation is not
        // the endpoint constraint. This census names the actual neighbours.
        for i in 0..chain.len().saturating_sub(1) {
            let (g, h) = (chain[i].clone(), chain[i + 1].clone());
            if matches!(h, Elem::S(_)) {
                let r = self.ehead(unflip(&g)).py();
                bump(&mut self.sh.residue, format!("P0l. [X, block] with X = {r}"));
            }
            if matches!(g, Elem::S(_)) {
                let r = self.ehead(unflip(&h)).py();
                bump(&mut self.sh.residue, format!("P0m. [block, X] with X = {r}"));
            }
        }
        // ⚠⚠ **Name the ACTUAL stranding neighbour.** W2a/W2b say 37+42
        // chains fail `NoStranded*`, yet `[intro, block]` never occurs — so the
        // stranding is by some other `X`. This says which, and it is what step 2
        // must actually widen against.
        for i in 0..chain.len().saturating_sub(1) {
            let (g, h) = (chain[i].clone(), chain[i + 1].clone());
            // ⚠⚠⚠ **G3 — COMPOSABILITY. Adjacency in the model is not
            // adjacency in Lean.** `GenChain.cons` requires the left element's
            // RIGHT endpoint to BE the right element's LEFT endpoint, as a type
            // index. The census counted adjacency without checking it, and the
            // walk's own `check_composable` (`driver.rs:13`) *skips* the test
            // when either endpoint is unknown — so untypeable pairs were being
            // reported as strandings.
            //
            // ⚠ `[mutLoanSame, shrLoan]` is the case that exposed this:
            // `mutLoanSame` ends at a `.mutLoan`, a `shrLoan` comparison begins
            // at a `.shrLoan`, so the pair **cannot exist**.
            let composable = match (self.right_end(&g), self.left_end(&h)) {
                (Some(x), Some(y)) => x == y,
                // endpoint unknown: the model cannot tell, so it is not counted
                // as a stranding — but it IS counted, separately, so the size
                // of the blind spot stays visible.
                _ => {
                    bump(
                        &mut self.sh.residue,
                        "P5. pair with an UNKNOWN endpoint (composability untested)",
                    );
                    false
                }
            };
            if composable && self.gc_is_intro(&g) && !self.gc_is_intro(&h)
                && !self.gc_pair_moves(&g, &h)
            {
                let r = self.ehead(unflip(&h)).py();
                let k = elem_kind(&h);
                bump(
                    &mut self.sh.residue,
                    format!("P3. STRANDED INTRO: right neighbour = {r} ({k})"),
                );
            }
            if composable && self.gc_is_elim(&h) && !self.gc_is_elim(&g)
                && !self.gc_pair_moves(&g, &h)
            {
                let r = self.ehead(unflip(&g)).py();
                let k = elem_kind(&g);
                bump(
                    &mut self.sh.residue,
                    format!("P4. STRANDED ELIM: left neighbour = {r} ({k})"),
                );
            }
        }
        for i in 0..chain.len().saturating_sub(1) {
            bump(&mut self.sh.residue, "P0f. adjacent pairs examined");
            let (g, h) = (chain[i].clone(), chain[i + 1].clone());
            let g_intro = self.gc_is_intro(&g);
            let h_elim = self.gc_is_elim(&h);
            let g_blk = matches!(g, Elem::S(_));
            let h_blk = matches!(h, Elem::S(_));
            if !(g_intro && h_blk) && !(g_blk && h_elim) {
                continue;
            }
            // Was the shared endpoint actually pinned on both sides?
            let constrained = self.right_end(&g).is_some() && self.left_end(&h).is_some();
            let moves = self.gc_pair_moves(&g, &h);
            let kind = if g_intro && h_blk {
                "P1. [introduction, block]"
            } else {
                "P2. [block, elimination]"
            };
            bump(&mut self.sh.residue, kind.to_string());
            bump(
                &mut self.sh.residue,
                format!(
                    "{kind} : endpoint {} , PairMoves {}",
                    if constrained { "CONSTRAINED" } else { "unconstrained(None)" },
                    if moves { "holds" } else { "FAILS" }
                ),
            );
            // ⚠ The actual `NoStranded*` failure witness: constrained AND no move.
            if constrained && !moves && self.sh.residue.len() < 400 {
                let blk = if g_intro { &h } else { &g };
                let ty = if let Elem::S(b) = blk {
                    self.vals.tag(b.sigma).py()
                } else {
                    "?"
                };
                let pol = self.epol(&g);
                let polname = match pol {
                    p if p == COV => "cov",
                    p if p == CON => "con",
                    _ => "inv",
                };
                bump(
                    &mut self.sh.residue,
                    format!("{kind} ⛔ WITNESS: declared type {ty} @ {polname}"),
                );
            }
        }
        let arm = self.lean_arm(&chain)?;
        let fell = arm.starts_with("FALLBACK");
        let nsi = self.gc_no_stranded_intro(&chain);
        let nse = self.gc_no_stranded_elim(&chain);
        let aev = self.gc_all_elem_view(&chain);
        // ⚠ `composeFuel` takes `hr : c.Reachable`, and
        // `NoDeclSub.reachable_allUses_noDeclSub_uncond` says a reachable chain
        // holds no `Gen.declSub`. The walk has no `Reachable` filter, so this
        // stands in for it, in its own bucket so its contribution is visible.
        let nodeclsub = !chain.iter().any(|e| matches!(unflip(e), Elem::D(..)));
        let hyp = nsi && nse && aev && nodeclsub;
        bump(
            &mut self.sh.residue,
            if fell {
                "B. ... FALLBACK (the `sorry`)"
            } else {
                "B'. ... claimed by a dispatch arm"
            },
        );
        bump(
            &mut self.sh.residue,
            match (fell, hyp) {
                (true, true) => "C. *** FALLBACK **and** hypothesis HOLDS — RESIDUE SURVIVES",
                (true, false) => "C. FALLBACK and hypothesis FAILS — excluded (good)",
                (false, true) => "C. arm fires and hypothesis holds — NON-VACUITY control",
                (false, false) => "C. arm fires but hypothesis fails — over-restriction",
            },
        );
        // ⚠⚠⚠ **THE THREE-WAY SPLIT — the project's work queue.**
        //
        // `GenChain.globalCoverage` takes `hev : AllElemView`,
        // `hsi : NoStrandedIntro`, `hse : NoStrandedElim`, and **nothing in the
        // tree discharges them**. They are not lemmas awaiting proof, they are
        // *completeness properties of the dispatch* — so a fall-through that
        // violates one is not noise the antecedent excludes, it is a
        // **counterexample to the antecedent**, and it names which layer owns
        // the repair.
        //
        //   AllElemView fails            -> step 1, the ELEMENT-VIEW layer
        //   a pair is stranded           -> step 2, the PAIR-STEP layer
        //   all three hold, no arm fires -> ⛔ genuine counterexample (§319)
        if fell {
            bump(
                &mut self.sh.residue,
                if !aev {
                    "W1. WORK QUEUE -> step 1 (element-view layer): AllElemView FAILS"
                } else if !(nsi && nse) {
                    "W2. WORK QUEUE -> step 2 (pair-step layer): a PAIR is stranded"
                } else {
                    "W3. ⛔ AllElemView AND NoStranded* BOTH HOLD, no arm fires — GENUINE COUNTEREXAMPLE"
                },
            );
            // which stranding, so step 2 knows what it owns
            if aev && !(nsi && nse) {
                bump(
                    &mut self.sh.residue,
                    match (nsi, nse) {
                        (false, true) => "W2a.   ... NoStrandedIntro fails ([introduction, block])",
                        (true, false) => "W2b.   ... NoStrandedElim fails (the mirror)",
                        _ => "W2c.   ... BOTH NoStranded* fail",
                    },
                );
            }
            if aev && nsi && nse {
                let hs: Vec<&str> = chain.iter().map(|e| self.ehead(unflip(e)).py()).collect();
                let pol = self.epol(&chain[0]);
                let polname = match pol {
                    p if p == COV => "cov",
                    p if p == CON => "con",
                    _ => "inv",
                };
                bump(
                    &mut self.sh.residue,
                    format!("W3a.   ⛔ counterexample shape: {} @ {polname}", hs.join("+")),
                );
            }
        }
        if fell {
            bump(
                &mut self.sh.residue,
                if nsi {
                    "D. FALLBACK with NoStrandedIntro HOLDING"
                } else {
                    "D. FALLBACK with NoStrandedIntro failing"
                },
            );
            bump(
                &mut self.sh.residue,
                if nse {
                    "E. FALLBACK with NoStrandedElim HOLDING"
                } else {
                    "E. FALLBACK with NoStrandedElim failing"
                },
            );
            bump(
                &mut self.sh.residue,
                if aev {
                    "E2. FALLBACK with AllElemView HOLDING"
                } else {
                    "E2. FALLBACK with AllElemView failing (excluded by hypothesis 1)"
                },
            );
            bump(
                &mut self.sh.residue,
                if nodeclsub {
                    "E3. FALLBACK with NO declSub (Reachable permits it)"
                } else {
                    "E3. FALLBACK holding a declSub (excluded by Reachable/NoDeclSub)"
                },
            );
        }
        // **Bounded breakdown of the surviving residue.** Key set capped at 400.
        if fell && hyp && self.sh.residue.len() < 400 {
            let kinds: Vec<&str> = chain.iter().map(|e| elem_kind(e)).collect();
            bump(
                &mut self.sh.residue,
                format!("F. survivor kinds: {}", kinds.join("+")),
            );
            let hs: Vec<&str> = chain.iter().map(|e| self.ehead(unflip(e)).py()).collect();
            bump(
                &mut self.sh.residue,
                format!("G. survivor rules (all flips peeled): {}", hs.join("+")),
            );
            // ⚠ Shape ALONE is not enough to decide whether a row is a genuine
            // Lean gap: the four intro/elim views read a different rule at each
            // polarity (`DESC_POLARITY_RULES`), so `shrLoanDeadLeft+…` is
            // claimed at covariant and declined at contravariant. Reporting the
            // pair is what makes each row checkable against Lean by `rfl`.
            let pol = self.epol(&chain[0]);
            let polname = match pol {
                p if p == COV => "cov",
                p if p == CON => "con",
                _ => "inv",
            };
            bump(
                &mut self.sh.residue,
                format!("G2. survivor rules @ polarity: {} @ {polname}", hs.join("+")),
            );
        }
        // ⚠ **Where is the gated element?** `Gen.IsGated` is `MutLoanRight` or a
        // forget gate (`GlobalCoverage.lean:281`).
        if fell && hyp {
            let first = chain[0].clone();
            let last = chain[chain.len() - 1].clone();
            let gf = match self.ehead(unflip1(&first)) {
                Head::R(r) => r.is_forget_right() || r == Rule::MutLoanRight,
                _ => false,
            };
            let gl = match self.ehead(unflip1(&last)) {
                Head::R(r) => r.is_forget_right() || r == Rule::MutLoanRight,
                _ => false,
            };
            bump(
                &mut self.sh.residue,
                match (gf, gl) {
                    (true, false) => "H. survivor: GATED AT HEAD ONLY",
                    (false, true) => "H. survivor: gated at tail only",
                    (true, true) => "H. survivor: gated at both ends",
                    (false, false) => "H. survivor: NOT gated at either end",
                },
            );
            let pol = self.epol(&first);
            bump(
                &mut self.sh.residue,
                format!("I. survivor polarity of head: {pol}"),
            );
        }
        if fell && hyp && self.sh.residuex.len() < 8 {
            let heads: Vec<&str> = chain.iter().map(|e| self.ehead(e).py()).collect();
            let kinds: Vec<&str> = chain.iter().map(|e| elem_kind(e)).collect();
            let pols: Vec<i8> = chain.iter().map(|e| self.epol(e)).collect();
            self.sh.residuex.push(format!(
                "len={} heads={heads:?} kinds={kinds:?} pols={pols:?}",
                chain.len()
            ));
        }
        Ok(())
    }

    /// **§50 — link 3: is a field chain carrying an introduction next to a
    /// block `Fresh`?**
    ///
    /// `composeFuel` demands `Fresh` of the chain it dispatches on, and
    /// `GenChain.Fresh c := (stamps c.nodes).Nodup` (`SubtypeTNodes.lean:1426`).
    /// If (d)'s configuration cannot be `Fresh`, the obstruction is correct but
    /// **vacuous** — about a chain the dispatch never sees.
    ///
    /// ⚠ Scored on the **field chain itself**, at the moment `children_adt`
    /// builds it, not on an analogue.  §36's biconditional came from
    /// `Forgettable-MutableBorrow` descending into *both* borrow sides and
    /// concatenating; this is a different construction and is established here
    /// rather than transferred.
    pub fn dfield_probe(&mut self, chain: &[Elem]) {
        bump(&mut self.sh.dfield, "A. field chains built");
        let is_intro = |me: &Self, e: &Elem| match me.ehead(unflip(e)) {
            Head::R(r) => r == Rule::MutLoanSame || r == Rule::ShrLoanRight,
            _ => false,
        };
        let is_blk = |e: &Elem| matches!(unflip(e), Elem::S(_));
        let nintro = chain.iter().filter(|e| is_intro(self, e)).count();
        let nblk = chain.iter().filter(|e| is_blk(e)).count();
        if nintro > 0 {
            bump(&mut self.sh.dfield, "B. ... holding an introduction");
        }
        if nblk > 0 {
            bump(&mut self.sh.dfield, "C. ... holding a Gen.subst block");
        }
        // adjacency — the shape (d) exhibits
        let mut adj = false;
        for w in chain.windows(2) {
            if (is_intro(self, &w[0]) && is_blk(&w[1]))
                || (is_blk(&w[0]) && is_intro(self, &w[1]))
            {
                adj = true;
            }
        }
        if !adj {
            return;
        }
        bump(
            &mut self.sh.dfield,
            "D. *** intro ADJACENT to a block (the (d) shape)",
        );
        let st = State::GC(chain.to_vec());
        let fresh = self.is_fresh(&st);
        bump(
            &mut self.sh.dfield,
            if fresh {
                "   ... and it IS Fresh"
            } else {
                "   ... and it is NOT Fresh"
            },
        );
        // §36's mechanism, tested rather than transferred: does the block's
        // premise family carry an ADT-unfolding node?
        let mut famnodes = 0usize;
        for e in chain {
            if let Elem::S(b) = unflip(e) {
                for j in 0..self.fam(b.pbar).len() {
                    let p = self.fam(b.pbar)[j];
                    let mut v = Vec::new();
                    self.sv_nodes_list(p, &mut v);
                    famnodes += v.len();
                }
            }
        }
        bump(
            &mut self.sh.dfield,
            format!(
                "   MECH: block family carries nodes={} fresh={}",
                famnodes > 0,
                fresh
            ),
        );
    }

    pub fn splice_taint(
        &self,
        st: &State,
        k: &State,
    ) -> std::collections::BTreeSet<i64> {
        let n = st.chain().len();
        let kc = k.chain();
        if kc.len() != 2 * n + 1 {
            return std::collections::BTreeSet::new();
        }
        let a = self.chain_stamp_set(&kc[..n]);
        let b = self.chain_stamp_set(&kc[n + 1..]);
        a.intersection(&b).copied().collect()
    }

    /// **§39 — can the field case consume a node from a duplicated premise
    /// family?**
    ///
    /// `GenChain.comp₁_lt_of_fresh` unfolds `Fresh` at exactly one place — the
    /// field case's strict `comp₁` drop — and `Nodup` does exactly one job
    /// there: it supplies `x ∉ l`.  §206's duplication is of a premise
    /// **family**, and it bites exactly when that family carries ADT-unfolding
    /// nodes, which is what the field case consumes.  The two populations may
    /// coincide.
    ///
    /// ⚠ **Occurrence identity, not value equality.**  `consumed` is a
    /// *multiset* difference keyed on `DId`, the model's object identity, which
    /// is what `chain_nodes_list` preserves and what `Gen.nodes` produces.
    ///
    /// ⚠ **Re-aimed.**  The first cut gated on `"block birth" in kind`, the
    /// *wrong event*: a block birth is `field` returning a **block**, whereas
    /// `comp₁_lt_of_fresh`'s site is `children_adt` consuming an **unfolding
    /// node**, and on a `cons`-ended chain `field` returns a `base`.  Gating on
    /// a label of my own choosing would have produced a zero from a stratum
    /// that cannot contain the event at all.  `state_nodes_list` emits only
    /// rules in `UNFOLD`, so `consumed ≠ ∅` **is** the consumption.
    pub fn consume_probe(
        &mut self,
        st: &State,
        child: &State,
        kind: &str,
        taint: Option<&std::collections::BTreeSet<i64>>,
    ) -> Res<()> {
        let mut p: BTreeMap<DId, i64> = BTreeMap::new();
        for d in self.state_nodes_list(st) {
            *p.entry(d).or_insert(0) += 1;
        }
        for d in self.state_nodes_list(child) {
            if let Some(v) = p.get_mut(&d) {
                *v -= 1;
            }
        }
        let consumed: Vec<DId> = p
            .into_iter()
            .filter(|(_, v)| *v > 0)
            .map(|(k, _)| k)
            .collect();
        bump(&mut self.sh.consume, "A. transitions examined");
        if let Some(t) = taint {
            bump(&mut self.sh.consume, "B. ... downstream of a splice");
            if !t.is_empty() {
                bump(
                    &mut self.sh.consume,
                    "C. ... downstream of a NOT-Fresh splice",
                );
            }
        }
        if consumed.is_empty() {
            return Ok(());
        }
        bump(
            &mut self.sh.consume,
            "D. consumption sites (>=1 unfolding node consumed)",
        );
        bump(&mut self.sh.consume, format!("  site kind: {kind}"));
        let c1p = self.measure_ustruct(st)?.0;
        let c1c = self.measure_ustruct(child)?.0;
        bump(
            &mut self.sh.consume,
            if c1c < c1p {
                "  comp1 dropped"
            } else {
                "  comp1 did NOT drop"
            },
        );
        let mult = |me: &Self, st: &State| -> BTreeMap<i64, u64> {
            let mut m: BTreeMap<i64, u64> = BTreeMap::new();
            for d in me.state_nodes_list(st) {
                *m.entry(me.sh.stamp.get(&d).map(|x| *x as i64).unwrap_or(-1))
                    .or_insert(0) += 1;
            }
            m
        };
        let taint = match taint {
            None => {
                bump(&mut self.sh.consume, "  NOT downstream of a splice");
                return Ok(());
            }
            Some(t) => t,
        };
        bump(&mut self.sh.consume, "  downstream of a splice");
        if taint.is_empty() {
            bump(&mut self.sh.consume, "    downstream of a FRESH splice");
            // **Negative control.**  Downstream of a *Fresh* splice nothing is
            // duplicated, so no consumption there may ever be of a duplicate.
            let m = mult(self, st);
            let bad = consumed.iter().any(|d| {
                m[&self.sh.stamp.get(d).map(|x| *x as i64).unwrap_or(-1)] > 1
            });
            if bad {
                bump(
                    &mut self.sh.consume,
                    "    !!! CTRL VIOLATION: dup under a Fresh splice",
                );
            }
            return Ok(());
        }
        bump(
            &mut self.sh.consume,
            "    downstream of a NOT-Fresh splice",
        );
        let stamps: std::collections::BTreeSet<i64> = consumed
            .iter()
            .map(|d| self.sh.stamp.get(d).map(|x| *x as i64).unwrap_or(-1))
            .collect();
        let hit: Vec<i64> = stamps.intersection(taint).copied().collect();
        if hit.is_empty() {
            bump(
                &mut self.sh.consume,
                "    consumed stamp NOT in the duplicated family",
            );
            return Ok(());
        }
        bump(&mut self.sh.consume, "    *** CONSUMES A DUPLICATED STAMP");
        bump(&mut self.sh.consume, format!("      via {kind}"));
        let dn = self.sh.driver.clone();
        bump(&mut self.sh.consume, format!("      from driver '{dn}'"));
        bump(
            &mut self.sh.consume,
            if c1c < c1p {
                "      and comp1 dropped anyway"
            } else {
                "      and comp1 did NOT drop"
            },
        );
        // **Positive control on the duplication itself.**  A stamp in `taint`
        // should occur at least *twice* in the parent's node list — that is
        // what makes it a duplicate rather than merely a shared name.
        let m = mult(self, st);
        bump(
            &mut self.sh.consume,
            format!(
                "      CTRL parent multiplicity of consumed dup = {}",
                m[&hit[0]]
            ),
        );
        if self.sh.consumex.len() < 3 {
            let e = format!("('{kind}', {hit:?}, {c1p}, {c1c})");
            self.sh.consumex.push(e);
        }
        Ok(())
    }

    pub fn walk(&mut self, st: &State, depth: u32, frozen: Option<Frozen>) -> Res<()> {
        self.walk_t(st, depth, frozen, None)
    }

    pub fn walk_t(
        &mut self,
        st: &State,
        depth: u32,
        frozen: Option<Frozen>,
        taint: Option<std::collections::BTreeSet<i64>>,
    ) -> Res<()> {
        if depth > 40 {
            return Err(Err::Recursion);
        }
        self.check_composable(st)?;
        if depth == 0 {
            self.assign_stamps(st);
            bump(&mut self.sh.stampq, "entry chains stamped");
            let f = self.is_fresh(st);
            *self
                .sh
                .stampq
                .entry("entry chain Fresh".to_string())
                .or_insert(0) += u64::from(f);
            let ss = self.state_stamps(st);
            let consec: Vec<i64> = (0..ss.len() as i64).collect();
            *self
                .sh
                .stampq
                .entry("entry stamps = rng 0 npromo (stamps_skel_stampAt)".to_string())
                .or_insert(0) += u64::from(ss == consec);
            *self
                .sh
                .stampq
                .entry("entry chains with >=1 node".to_string())
                .or_insert(0) += u64::from(!ss.is_empty());
        }
        self.wall_probe(st);
        for (parent, child) in self.gate_steps(st) {
            if self.check_composable(&parent).is_err() || self.check_composable(&child).is_err() {
                bump(&mut self.sh.skip, "gate");
                continue;
            }
            // ⚠ `X` is `composeFuel`'s **entry** chain, not the gate suffix:
            // `SubtypeTCompose.lean:1668` builds `⟨(c.comp₁, c.decl, c.mass), rec⟩`
            // from the chain `composeMutBorrow` was called on and threads that
            // one `gc` through every hop of `forgetGateBack?`.  Scoring the
            // shapes against the two-element suffix is still right — that is
            // what `gateStep_*` states — but the frozen triple, and the graded
            // keys that read it, belong to the whole chain.
            let c1 = self.measure_ustruct(st)?.0;
            let x = self.gc_triple(st, c1, true);
            let stc = st.clone();
            self.score(
                &parent,
                &child,
                Some("GC->F gate (1-elem)"),
                None,
                Some(x),
                Some(&stc),
            )?;
        }
        for child in self.children(st)? {
            if let Err(e) = self.check_composable(&child) {
                bump(
                    &mut self.sh.skip,
                    format!("('{}', '{}', {:?})", st.kind(), child.kind(), e),
                );
                continue;
            }
            // entering the `F` phase freezes the `GC` triple; a `GC → GC` step
            // has no frozen prefix at all
            let fzc = if matches!(st, State::GC(_)) {
                if matches!(child, State::GC(_)) {
                    None
                } else {
                    let c1 = self.measure_ustruct(st)?.0;
                    Some(self.gc_triple(st, c1, true))
                }
            } else {
                frozen
            };
            self.score(st, &child, None, frozen, fzc, None)?;
            // a splice hands the duplicated stamps down to its whole subtree
            let t2 = if !matches!(st, State::GC(_)) && matches!(child, State::GC(_)) {
                Some(self.splice_taint(st, &child))
            } else {
                taint.clone()
            };
            let t2r = t2.clone();
            let _ = self.arm_probe(&child, t2r.as_ref());
            // GLOBAL COVERAGE — pure instrumentation, errors swallowed exactly
            // as `arm_probe`'s are.
            if self.residue_probe(&child).is_err() {
                bump(&mut self.sh.residue, "probe raised (ignored)");
            }
            let k = self.tkind(st, &child);
            // ⚠ **Pure instrumentation, and it must stay that way.**  The first
            // cut propagated `measure_ustruct`'s error out of the probe;
            // `drive_shapes` counted the trial as aborted and `shapes 4000 5`
            // silently lost 887 transitions.  Exactly §29's failure mode.
            if self.consume_probe(st, &child, &k, taint.as_ref()).is_err() {
                bump(&mut self.sh.consume, "probe raised (ignored)");
            }
            self.walk_t(&child, depth + 1, fzc, t2)?;
        }
        Ok(())
    }

    // --- the deliberately-placed positive controls (§64.6) ------------------

    /// `place_struct` — **`forgetStructFront`, placed** (`ForgetBack.lean:678`).
    ///
    /// A **one-element** chain at `Subtype-Adt` between two instantiations of
    /// the same folded ADT, carrying `Forgettable-Struct` at its right end.
    /// Its child is `Gen.fieldBlock` — a `Gen.subst` over the `k`-th declared
    /// field type with the header's own type-argument premises — carrying the
    /// target's `k`-th field forgettability, a *child* of the one carried and
    /// therefore strictly smaller in `ForgettableT.size`.
    ///
    /// ⚠ **No generator in this project has ever built a `Forgettable-Struct`.**
    /// `gen_forget` answers `fadt` at a folded ADT and `fcons` at a constructor
    /// value; `trans_measure_model2.gen_forget` (which `genchain_model.py` and
    /// `probe_fblock.py` use) does the same.  That is the other half of §76.4's
    /// blindness, and it is why placement rather than search is the only route.
    pub fn place_struct(&mut self, rng: &mut Rng, depth: i32) -> Res<Option<State>> {
        let t = *rng.choice(&self.decls.order.clone());
        let td = self.decls.get(t)?.clone();
        if td.ctors.len() != 1 || td.ctors[0].is_empty() {
            return Ok(None);
        }
        let (mut taus, mut taus2, mut ps) = (Vec::new(), Vec::new(), Vec::new());
        for j in 0..td.tyvars.len() {
            let x = self.random_type(rng, depth - 1)?;
            let vj = td.variances.borrow()[j];
            let (p, y) = self.arg_premise(rng, x, vj, depth - 1, true)?;
            taus.push(x);
            taus2.push(y);
            ps.push(Kid::Sv(p));
        }
        let a = self.adt(t, taus.clone());
        let b = self.adt(t, taus2.clone());
        let hdr = self.mk_d(Rule::Adt, Some(a), Some(b), ps);
        let fts = self.field_types(t, 0, &taus2)?;
        let mut ks = Vec::with_capacity(fts.len());
        for f in fts {
            let k = self.gen_forget(rng, f)?;
            ks.push(Kid::D(k));
        }
        let hf = self.mk_d(Rule::FStruct, Some(b), None, ks);
        let sv = self.mk_sv(COV, Some(hdr), None)?;
        Ok(Some(State::F(vec![Elem::B(sv)], hf)))
    }

    /// `place_gate` — **`GenChain.forgetGateBack?`, placed**: a two-element `GC`
    /// chain `cons g (single gate)` whose last element is one of the three bare
    /// forgettability rules `SubtypeVT.asForgetGate?` recognises.
    pub fn place_gate(&mut self, rng: &mut Rng, depth: i32) -> Res<Option<State>> {
        let v = self.random_type(rng, depth)?;
        let (d0, w) = self.grow(rng, v, depth)?;
        let which = *rng.choice(&[0u8, 1, 2]);
        let gate = match which {
            0 => {
                let bt = self.bot(w);
                let k = self.gen_forget(rng, w)?;
                self.mk_d(Rule::Bot, Some(w), Some(bt), vec![Kid::D(k)])
            }
            1 => {
                let mb = self.mutb(w, w);
                let k = self.gen_forget(rng, w)?;
                self.mk_d(Rule::MutBorrowDeadRight, Some(w), Some(mb), vec![Kid::D(k)])
            }
            _ => {
                let sb = self.shrb(w);
                let k = self.gen_forget(rng, w)?;
                self.mk_d(Rule::ShrBorrowDeadRight, Some(w), Some(sb), vec![Kid::D(k)])
            }
        };
        let s0 = self.mk_sv(COV, Some(d0), None)?;
        let s1 = self.mk_sv(COV, Some(gate), None)?;
        Ok(Some(State::GC(vec![Elem::B(s0), Elem::B(s1)])))
    }

    /// `place_mutborrow` — **the `F → GC` splice, placed**.
    ///
    /// ⚠ §96.2.  `forgetDispatch` (`ForgetBack.lean:1162`) has **twelve** arms
    /// and not one of them is a mutable-borrow arm, so **the current Lean
    /// development performs no `F → GC` step at all**.  This models the
    /// *intended* system (§25.4) and is reported as such.
    pub fn place_mutborrow(&mut self, rng: &mut Rng, depth: i32) -> Res<Option<State>> {
        let d = depth.max(2) - 1;
        let c0 = self.random_type(rng, d)?;
        let (dc, c1) = self.grow(rng, c0, d)?;
        let a = self.mutb(c1, c0);
        let b = self.mutb(c1, c1);
        let r0 = self.d0(Rule::Refl, Some(c1), Some(c1));
        let el = self.mk_d(Rule::MutBorrow, Some(a), Some(b), vec![Kid::D(r0), Kid::D(dc)]);
        let r1 = self.d0(Rule::Refl, Some(c1), Some(c1));
        let g = self.gen_forget(rng, c1)?;
        let hf = self.mk_d(Rule::FMutBorrow, Some(b), None, vec![Kid::D(r1), Kid::D(g)]);
        let sv = self.mk_sv(COV, Some(el), None)?;
        Ok(Some(State::F(vec![Elem::B(sv)], hf)))
    }

    /// `place_splice` — **the `F → GC` splice reached through a genuine gate**: a
    /// two-element `GC` chain whose first element is `Subtype-MutableBorrow` and
    /// whose second is a `Subtype-Bot` gate, so `forgetGateBack?` enters the `F`
    /// phase with a **real** frozen `X` and the `Forgettable-MutableBorrow` it
    /// hands down then splices back to `GC`.
    ///
    /// ⚠ Without this the only `F → GC` steps with a real `X` are the incidental
    /// ones the `gate`/`wild` drivers stumble on (29 in 60 × 3), and §78's whole
    /// residue is that one comparison.  `place_mutborrow` fires it 403 times but
    /// starts *at* the `F` state, so its `X` is seeded from the root and every
    /// verdict there is an artefact of the seed.
    pub fn place_splice(&mut self, rng: &mut Rng, depth: i32) -> Res<Option<State>> {
        let d = depth.max(2) - 1;
        let c0 = self.random_type(rng, d)?;
        let (dc, c1) = self.grow(rng, c0, d)?;
        let a = self.mutb(c1, c0);
        let b = self.mutb(c1, c1);
        let r0 = self.d0(Rule::Refl, Some(c1), Some(c1));
        let el = self.mk_d(Rule::MutBorrow, Some(a), Some(b), vec![Kid::D(r0), Kid::D(dc)]);
        let bt = self.bot(b);
        let k = self.gen_forget(rng, b)?;
        let gate = self.mk_d(Rule::Bot, Some(b), Some(bt), vec![Kid::D(k)]);
        let s0 = self.mk_sv(COV, Some(el), None)?;
        let s1 = self.mk_sv(COV, Some(gate), None)?;
        Ok(Some(State::GC(vec![Elem::B(s0), Elem::B(s1)])))
    }

    /// `_birth_decl` — a declaration whose unique constructor has a
    /// **mutable-borrow** field, so `forgetStructFront`'s block birth lands on a
    /// `Forgettable-MutableBorrow` and the very next `F` step is the `F → GC`
    /// splice.  Both sides of the borrow are the same declared type, so the
    /// rule's subtyping premise is reflexivity at every instantiation.
    fn birth_decl(&mut self, rng: &mut Rng, depth: i32) -> Res<Rc<Decl>> {
        let a0 = self.names.id("a0");
        let inner = self.random_decl_type(rng, &[a0], (depth - 2).max(1))?;
        let f = self.mutb(inner, inner);
        let t = self.names.id("Tbs");
        self.install(t, vec![a0], vec![vec![f]])
    }

    /// **The configuration §39 needs, placed** — a splice whose duplicated
    /// premise family carries ADT-unfolding nodes, positioned so the descent can
    /// still reach a field case afterwards.
    ///
    /// ⚠ Ordinary search reaches the event too (314 of 734), but not through the
    /// route this driver takes, and the reason is a generator limitation worth
    /// recording on the audit: `random_decl_type` emits
    /// `var/lit/box/tuple/mutb/mutl/shrl/adt` and **never a `cons`-shaped
    /// declared type**, so a block's endpoints are never `.cons` and
    /// `children_adt`'s field route (which needs `left_cons or right_cons`)
    /// never fires on a block-bearing chain.
    ///
    /// The placement instead routes through `Gen.handOut?`: the declared field
    /// type is `mutb (var a0) (var a0)`, so `a0` is **invariant**
    /// (`WfVariance-MutBorrow` reads the promise at the reversed polarity), its
    /// premise is the `cons`/`adt` invariant partner pair — a
    /// `Subtype-Cons-Adt` forward and a `Subtype-Adt-Struct` backward, **two**
    /// unfolding nodes — and after the splice each side is a block over a
    /// *variable*, which `Gen.handOut?` materialises into a `base` element whose
    /// root **is** one of those nodes.
    pub fn place_consume(&mut self, rng: &mut Rng, depth: i32) -> Res<Option<State>> {
        let lit = self.lit();
        let tz = self.names.id("Tz");
        self.install(tz, vec![], vec![vec![lit]])?;
        let a0 = self.names.id("a0");
        let va0 = self.var(a0);
        let f = self.mutb(va0, va0);
        let t = self.names.id("Tbs");
        let td = self.install(t, vec![a0], vec![vec![f]])?;
        if td.variances.borrow()[0] != INV {
            return Ok(None);
        }
        let fz = self.field_types(tz, 0, &[])?;
        let x = self.cons(tz, 0, vec![], fz);
        let (p, y) = self.arg_premise(rng, x, INV, (depth - 1).max(1), true)?;
        let a = self.adt(t, vec![x]);
        let b = self.adt(t, vec![y]);
        let hdr = self.mk_d(Rule::Adt, Some(a), Some(b), vec![Kid::Sv(p)]);
        let fts = self.field_types(t, 0, &[y])?;
        let mut ks = Vec::with_capacity(fts.len());
        for fv in fts {
            let k = self.gen_forget(rng, fv)?;
            ks.push(Kid::D(k));
        }
        let fs = self.mk_d(Rule::FStruct, Some(b), None, ks);
        let bt = self.bot(b);
        let gate = self.mk_d(Rule::Bot, Some(b), Some(bt), vec![Kid::D(fs)]);
        let s0 = self.mk_sv(COV, Some(hdr), None)?;
        let s1 = self.mk_sv(COV, Some(gate), None)?;
        Ok(Some(State::GC(vec![Elem::B(s0), Elem::B(s1)])))
    }

    /// `_birth_front` — the `Subtype-Adt` element and the gate at its right end.
    ///
    /// ⚠ The gate's forgettability premise is built as a **`Forgettable-Struct`**
    /// rather than through `gen_forget`, which only ever answers `fadt` (§29.1).
    /// `Subtype-Bot`'s premise is any `ForgettableT` of its left end, and
    /// `Forgettable-Struct` is one of the two rules concluding at a folded ADT.
    fn birth_front(
        &mut self,
        rng: &mut Rng,
        depth: i32,
        td: &Rc<Decl>,
    ) -> Res<(DId, DId, Vec<ValId>, Vec<ValId>)> {
        let t = td.name;
        let x = self.random_type(rng, (depth - 1).max(1))?;
        let v0 = td.variances.borrow()[0];
        let (p, y) = self.arg_premise(rng, x, v0, (depth - 1).max(1), true)?;
        let a = self.adt(t, vec![x]);
        let b = self.adt(t, vec![y]);
        let hdr = self.mk_d(Rule::Adt, Some(a), Some(b), vec![Kid::Sv(p)]);
        let fts = self.field_types(t, 0, &[y])?;
        let mut ks = Vec::with_capacity(fts.len());
        for f in fts {
            let k = self.gen_forget(rng, f)?;
            ks.push(Kid::D(k));
        }
        let fs = self.mk_d(Rule::FStruct, Some(b), None, ks);
        let bt = self.bot(b);
        let gate = self.mk_d(Rule::Bot, Some(b), Some(bt), vec![Kid::D(fs)]);
        Ok((hdr, gate, vec![x], vec![y]))
    }

    /// **⚠ THE CONFIGURATION §78's 20 181/20 181 NEVER CONTAINED**: an `F → GC`
    /// splice reached, through a real gate, **after an `F`-side block birth**.
    ///
    /// `place_splice` enters the `F` phase on a `Subtype-MutableBorrow` element
    /// and splices immediately, so its chain never holds a block and its `mass`
    /// is never the inflated one.  §77.5 says block birth is *precisely* what
    /// raises the `F` chain's mass against the frozen `X`, so that driver cannot
    /// see the hard case.  Entry chain is two elements, so `X₂ = 0`.
    pub fn place_bsplice(&mut self, rng: &mut Rng, depth: i32) -> Res<Option<State>> {
        let td = self.birth_decl(rng, depth)?;
        let (hdr, gate, _, _) = self.birth_front(rng, depth, &td)?;
        let s0 = self.mk_sv(COV, Some(hdr), None)?;
        let s1 = self.mk_sv(COV, Some(gate), None)?;
        Ok(Some(State::GC(vec![Elem::B(s0), Elem::B(s1)])))
    }

    /// `place_bsplice` with a **block in the entry chain**, so the frozen
    /// `X₂ = GenChain.decl` is positive — the case
    /// `FrozenGC.splice_free_of_decl_lt` is about, which with `X₂ = 0` has an
    /// unsatisfiable hypothesis.
    pub fn place_bsplice_decl_x(&mut self, rng: &mut Rng, depth: i32) -> Res<Option<State>> {
        let td = self.birth_decl(rng, depth)?;
        let (hdr, gate, taus, _) = self.birth_front(rng, depth, &td)?;
        let a0 = self.names.id("a0");
        let va0 = self.var(a0);
        let sigma = self.adt(td.name, vec![va0]);
        let tent = self.names.id("Tent");
        let ent = self.install(tent, vec![a0], vec![vec![sigma]])?;
        let x0 = self.random_type(rng, (depth - 2).max(1))?;
        let v0 = ent.variances.borrow()[0];
        let (p0, _) = self.arg_premise(rng, x0, v0, (depth - 2).max(1), true)?;
        let fam = self.mk_fam(vec![p0]);
        let blk = block(
            sigma,
            fam,
            COV,
            ent,
            Some(Rc::new(vec![x0])),
            Some(Rc::new(taus)),
            None,
        );
        let s0 = self.mk_sv(COV, Some(hdr), None)?;
        let s1 = self.mk_sv(COV, Some(gate), None)?;
        Ok(Some(State::GC(vec![blk, Elem::B(s0), Elem::B(s1)])))
    }

    /// **Can `FrozenGC.splice_free_of_decl_lt` fire at all?**
    ///
    /// §78.3's free case discharges the splice with no `mass` comparison
    /// whenever `k.comp₁ ≤ X₁` and `k.decl < X₂`, and §79.3 hopes the free case
    /// and the hard case share a trigger.  `place_bsplice`/`..._decl_x` show
    /// they do **not**, and the reason is structural: the spliced chain has
    /// **one element more** than the entry chain (the newborn block) and each
    /// element pays at least as much, so `k.decl > X₂` identically.
    ///
    /// This driver breaks that tie deliberately, which is the only way to learn
    /// whether the free case is live at all: the entry chain carries `n` blocks
    /// over a **two-parameter** declared ADT (`size_of = 3` each, so `X₂ = 3n`)
    /// while the field the birth lands on is a mutable borrow of two literals
    /// (`k.decl = 2` per element, so `k.decl = 2n + 2`).  For `n > 2` the free
    /// case's hypothesis holds.
    ///
    /// ⚠ Orderability is not reachability.
    pub fn place_bsplice_free(&mut self, rng: &mut Rng, depth: i32) -> Res<Option<State>> {
        let (a0, a1) = (self.names.id("a0"), self.names.id("a1"));
        let lit = self.lit();
        let f = self.mutb(lit, lit);
        let t = self.names.id("Tbs");
        let td = self.install(t, vec![a0, a1], vec![vec![f]])?;
        let (va0, va1) = (self.var(a0), self.var(a1));
        let sigma = self.adt(t, vec![va0, va1]);
        let tent = self.names.id("Tent");
        let ent = self.install(tent, vec![a0, a1], vec![vec![sigma]])?;
        let n = rng.randint(3, 5);
        let mut args: Vec<Vec<ValId>> = Vec::with_capacity(n + 1);
        for _ in 0..=n {
            let mut row = Vec::with_capacity(td.tyvars.len());
            for _ in 0..td.tyvars.len() {
                row.push(self.random_type(rng, (depth - 2).max(1))?);
            }
            args.push(row);
        }
        let mut chain: Vec<Elem> = Vec::with_capacity(n + 2);
        for i in 0..n {
            let mut ps = Vec::with_capacity(args[i].len());
            for &a in &args[i] {
                let r = self.d0(Rule::Refl, Some(a), Some(a));
                ps.push(self.mk_sv(COV, Some(r), None)?);
            }
            let fam = self.mk_fam(ps);
            chain.push(block(
                sigma,
                fam,
                COV,
                ent.clone(),
                Some(Rc::new(args[i].clone())),
                Some(Rc::new(args[i + 1].clone())),
                None,
            ));
        }
        // structure-preserving moves, as `birth_front` uses: an arbitrary pair
        // of random types is related by no rule and `grow_to` refuses it
        let x = args[n].clone();
        let (mut y, mut ps) = (Vec::new(), Vec::new());
        for j in 0..x.len() {
            let vj = td.variances.borrow()[j];
            let (p, yj) = self.arg_premise(rng, x[j], vj, (depth - 2).max(1), true)?;
            y.push(yj);
            ps.push(Kid::Sv(p));
        }
        let a = self.adt(t, x);
        let b = self.adt(t, y.clone());
        let hdr = self.mk_d(Rule::Adt, Some(a), Some(b), ps);
        let fts = self.field_types(t, 0, &y)?;
        let mut ks = Vec::with_capacity(fts.len());
        for fv in fts {
            let k = self.gen_forget(rng, fv)?;
            ks.push(Kid::D(k));
        }
        let fsd = self.mk_d(Rule::FStruct, Some(b), None, ks);
        let bt = self.bot(b);
        let gate = self.mk_d(Rule::Bot, Some(b), Some(bt), vec![Kid::D(fsd)]);
        let s0 = self.mk_sv(COV, Some(hdr), None)?;
        let s1 = self.mk_sv(COV, Some(gate), None)?;
        chain.push(Elem::B(s0));
        chain.push(Elem::B(s1));
        Ok(Some(State::GC(chain)))
    }

    /// The two elements of §36.2's chain, built by the ordinary generator.
    fn wall_pieces(&mut self, rng: &mut Rng, depth: i32) -> Res<Option<(DId, DId, ValId)>> {
        let t = *rng.choice(&self.decls.order.clone());
        let td = self.decls.get(t)?.clone();
        if td.ctors.len() != 1 || td.ctors[0].is_empty() {
            return Ok(None);
        }
        let x = self.random_type(rng, (depth - 1).max(1))?;
        let (xs, ys) = if td.tyvars.is_empty() {
            (vec![], vec![])
        } else {
            let v0 = td.variances.borrow()[0];
            let (_p, y) = self.arg_premise(rng, x, v0, (depth - 1).max(1), true)?;
            (vec![x], vec![y])
        };
        let f0 = self.field_types(t, 0, &xs)?;
        let f1 = self.field_types(t, 0, &ys)?;
        let c0 = self.cons(t, 0, xs, f0);
        let c1 = self.cons(t, 0, ys.clone(), f1);
        let a1 = self.adt(t, ys);
        let e0 = self.grow_to(rng, c0, c1, (depth - 1).max(1))?;
        let e1 = self.grow_to(rng, c1, a1, (depth - 1).max(1))?;
        if self.d(e0).rule != Rule::Cons || self.d(e1).rule != Rule::ConsAdt {
            return Ok(None);
        }
        Ok(Some((e0, e1, a1)))
    }

    /// **§36.2's chain, placed as a `GC` chain** — positive control for the wall
    /// detector.  If this does not make the counters fire, a zero from search
    /// means nothing (§29's lesson).
    pub fn place_wall(&mut self, rng: &mut Rng, depth: i32) -> Res<Option<State>> {
        let Some((e0, e1, _)) = self.wall_pieces(rng, depth)? else {
            return Ok(None);
        };
        let s0 = self.mk_sv(COV, Some(e0), None)?;
        let s1 = self.mk_sv(COV, Some(e1), None)?;
        Ok(Some(State::GC(vec![Elem::B(s0), Elem::B(s1)])))
    }

    /// **§36.2's chain, placed as an `F` state** — i.e. handed to `forgetBack`.
    /// This is the experiment §36.4 says was not done: not "does the shape
    /// exist" but "what happens when the `F`-side dispatch is given one".
    pub fn place_wall_f(&mut self, rng: &mut Rng, depth: i32) -> Res<Option<State>> {
        let Some((e0, e1, a1)) = self.wall_pieces(rng, depth)? else {
            return Ok(None);
        };
        let hb = self.gen_forget(rng, a1)?;
        let s0 = self.mk_sv(COV, Some(e0), None)?;
        let s1 = self.mk_sv(COV, Some(e1), None)?;
        Ok(Some(State::F(vec![Elem::B(s0), Elem::B(s1)], hb)))
    }

    /// **§36.2's chain with a GATE behind it** — the only covariant route by
    /// which a chain can reach `forgetBack` at all.
    ///
    /// `GenChain.forgetGateBack?` and `GenChain.mutLoanRightForget?` both call
    /// `forgetBack (GenChain.single g)` — **one element at a time**.  The model's
    /// own `children_GC` gate branch hands over the *whole* prefix at once, which
    /// is the coarse reading flagged in §29.3.
    pub fn place_wall_gate(&mut self, rng: &mut Rng, depth: i32) -> Res<Option<State>> {
        let Some((e0, e1, a1)) = self.wall_pieces(rng, depth)? else {
            return Ok(None);
        };
        let bt = self.bot(a1);
        let k = self.gen_forget(rng, a1)?;
        let gate = self.mk_d(Rule::Bot, Some(a1), Some(bt), vec![Kid::D(k)]);
        let s0 = self.mk_sv(COV, Some(e0), None)?;
        let s1 = self.mk_sv(COV, Some(e1), None)?;
        let s2 = self.mk_sv(COV, Some(gate), None)?;
        Ok(Some(State::GC(vec![Elem::B(s0), Elem::B(s1), Elem::B(s2)])))
    }

    /// `_wild` — the ordinary `main` entry state, so the splices in the wild are
    /// scored too.
    pub fn place_wild(&mut self, rng: &mut Rng, depth: i32) -> Res<Option<State>> {
        let b = self.random_type(rng, depth)?;
        let (h0, _) = self.shrink(rng, b, depth)?;
        let (h1, _) = self.grow(rng, b, depth)?;
        let s0 = self.mk_sv(COV, Some(h0), None)?;
        let s1 = self.mk_sv(COV, Some(h1), None)?;
        Ok(Some(State::GC(vec![Elem::B(s0), Elem::B(s1)])))
    }

    /// Run one driver, returning `(completed, aborted, coverage delta)`.
    ///
    /// The delta is what makes the attribution honest: it separates the
    /// transitions a **deliberate placement** produced from the ones **search**
    /// produced, which is the whole content of §76.4's complaint.
    pub fn drive_shapes(
        &mut self,
        which: u8,
        trials: usize,
        depth: i32,
        seeds: &[u64],
        stress: bool,
    ) -> (u64, u64, BTreeMap<String, u64>, BTreeMap<String, u64>) {
        self.sh.driver = [
            "struct", "gate", "mutb", "splice", "bsplice", "bsplcX", "bsplcF", "wall", "wallF", "wallG",
            "wild", "consume",
        ][which as usize]
            .to_string();
        let before = self.sh.fire.clone();
        let gbefore = self.sh.viol.get("grade").cloned().unwrap_or_default();
        let (mut ok, mut bad) = (0u64, 0u64);
        for &seed in seeds {
            let mut rng = if self.use_pyrng {
                Rng::py(seed)
            } else {
                Rng::new(seed)
            };
            for _ in 0..trials {
                let r = (|| -> Res<bool> {
                    self.make_decls(&mut rng, 4, 2, stress)?;
                    let st = match which {
                        0 => self.place_struct(&mut rng, depth)?,
                        1 => self.place_gate(&mut rng, depth)?,
                        2 => self.place_mutborrow(&mut rng, depth)?,
                        3 => self.place_splice(&mut rng, depth)?,
                        4 => self.place_bsplice(&mut rng, depth)?,
                        5 => self.place_bsplice_decl_x(&mut rng, depth)?,
                        6 => self.place_bsplice_free(&mut rng, depth)?,
                        7 => self.place_wall(&mut rng, depth)?,
                        8 => self.place_wall_f(&mut rng, depth)?,
                        9 => self.place_wall_gate(&mut rng, depth)?,
                        11 => self.place_consume(&mut rng, depth)?,
                        _ => self.place_wild(&mut rng, depth)?,
                    };
                    let Some(st) = st else { return Ok(false) };
                    let fz = if matches!(st, State::GC(_)) {
                        None
                    } else {
                        let c1 = self.measure_ustruct(&st)?.0;
                        Some(self.gc_triple(&st, c1, false))
                    };
                    self.walk(&st, 0, fz)?;
                    Ok(true)
                })();

                match r {
                    Ok(true) => ok += 1,
                    Ok(false) => {}
                    Err(_) => bad += 1,
                }
            }
        }
        let mut delta = BTreeMap::new();
        for (k, v) in &self.sh.fire {
            let d = v - before.get(k).copied().unwrap_or(0);
            if d > 0 {
                delta.insert(k.clone(), d);
            }
        }
        let mut gd = BTreeMap::new();
        if let Some(g) = self.sh.viol.get("grade") {
            for (k, v) in g {
                let d = v - gbefore.get(k).copied().unwrap_or(0);
                if d > 0 {
                    gd.insert(k.clone(), d);
                }
            }
        }
        (ok, bad, delta, gd)
    }

    /// `main_shapes`.  **Coverage before counts** (§65.5): every firing count is
    /// printed before any violation count, and a shape's row for a transition
    /// class that never fired carries no evidence about that class.
    pub fn main_shapes(&mut self, trials: usize, depth: i32, seeds: &[u64], stress: bool) {
        let names = [
            "struct", "gate", "mutb", "splice", "bsplice", "bsplcX", "bsplcF", "wall", "wallF", "wallG",
            "wild",
        ];
        let mut runs = Vec::new();
        for (i, nm) in names.iter().enumerate() {
            let (ok, bad, delta, gd) = self.drive_shapes(i as u8, trials, depth, seeds, stress);
            runs.push((*nm, ok, bad, delta, gd));
        }
        for (nm, ok, bad, delta, gd) in &runs {
            println!("driver {nm:7}: completed={ok} aborted={bad}");
            let keys = [
                "F->F block birth",
                "F->GC block birth",
                "GC->GC block birth",
                "GC->F gate (1-elem)",
                "GC->F",
                "F->GC",
            ];
            let row = keys
                .iter()
                .map(|k| format!("{k}={}", delta.get(*k).copied().unwrap_or(0)))
                .collect::<Vec<_>>()
                .join(", ");
            println!("         {row}");
            let g = gd
                .iter()
                .map(|(k, v)| format!("{k}={v}"))
                .collect::<Vec<_>>()
                .join(", ");
            let g = if g.is_empty() { "(none)".to_string() } else { g };
            println!("         grade viol: {g}");
        }
        self.print_counter("blocks born (declared-type shape): ", &self.stats.born);
        println!("--- COVERAGE (transitions scored, per class) ---");
        for (k, v) in &self.sh.fire {
            let c1 = self
                .sh
                .c1
                .get(k)
                .map(|m| {
                    m.iter()
                        .map(|(a, b)| format!("{a}={b}"))
                        .collect::<Vec<_>>()
                        .join(", ")
                })
                .unwrap_or_default();
            println!("  {k:24}: {v:6}   comp1: {c1}");
        }
        println!("--- VIOLATIONS (per shape, per class) ---");
        let mut all: Vec<String> = shape_names().iter().map(|s| s.to_string()).collect();
        for n in [
            "grade",
            "grade_bdc",
            "grade_bdm",
            "grade_bdu",
            "merged",
            "merged_bdu",
            "chosen",
        ] {
            all.push(n.to_string());
        }
        for name in &all {
            let empty = BTreeMap::new();
            let m = self.sh.viol.get(name).unwrap_or(&empty);
            let tot: u64 = m.values().sum();
            let rows = m
                .iter()
                .map(|(k, v)| format!("{k}={v}"))
                .collect::<Vec<_>>()
                .join(", ");
            let rows = if rows.is_empty() {
                "(none)".to_string()
            } else {
                rows
            };
            println!("  {name:9} total={tot:6}   {rows}");
        }
        println!("--- §78 splice_iff: F->GC / FG->GC, joint with the free case ---");
        for (tag, m) in &self.sh.splice {
            let row = m
                .iter()
                .map(|(k, v)| format!("{k}={v}"))
                .collect::<Vec<_>>()
                .join(", ");
            println!("  {tag:26}: {row}");
        }
        println!("--- §36: birth stamps and the `Fresh` conjunct ---");
        for (k, v) in &self.sh.stampq {
            println!("  {k}: {v}");
        }
        for (tag, m) in &self.sh.fresh {
            let row = m
                .iter()
                .map(|(k, v)| format!("{k}={v}"))
                .collect::<Vec<_>>()
                .join(", ");
            println!("  {tag:18}: {row}");
        }
        for e in &self.sh.freshex {
            println!("  FRESH EXAMPLE: {e}");
        }
        println!("--- §32: the [Subtype-Cons, Subtype-Cons-Adt] wall ---");
        for (k, v) in &self.sh.wall {
            println!("  {k}: {v}");
        }
        for e in &self.sh.wallex {
            println!("{e}");
        }
        println!("--- Q2: candidate LEVERS, frozen at gate entry (real X only) ---");
        for (tag, m) in &self.sh.lever {
            let n = m.get("  transitions").copied().unwrap_or(0);
            println!("  {tag} ({n} transitions):");
            for (nm, v) in m {
                if nm.starts_with("  ") {
                    continue;
                }
                let mark = if *v == n && n > 0 {
                    "  <-- DROPS EVERY TIME"
                } else {
                    ""
                };
                println!("      {nm}: {v}/{n}{mark}");
            }
        }
        for (tag, ms) in &self.sh.margin {
            if ms.is_empty() {
                continue;
            }
            let bmin = ms.iter().map(|x| x.0).min().unwrap();
            let dmin = ms.iter().map(|x| x.1).min().unwrap();
            let dmax = ms.iter().map(|x| x.1).max().unwrap();
            let mut per: Vec<(u32, i64)> = ms.iter().map(|x| (x.2, x.1)).collect();
            per.sort();
            per.dedup();
            let shown: Vec<String> = per
                .iter()
                .take(8)
                .map(|(a, b)| format!("({a}, {b})"))
                .collect();
            println!(
                "  margins[{tag}]: min(XB - k.decl)={bmin}, k.decl-X2 in [{dmin},{dmax}], (#subst elems, k.decl-X2) seen = [{}]",
                shown.join(", ")
            );
        }
        println!("--- EXAMPLES ---");
        let mut lines: Vec<(String, String)> = Vec::new();
        for ((name, k), exs) in &self.sh.ex {
            if let Some((b, a)) = exs.first() {
                lines.push((
                    format!("{name}\u{1}{k}"),
                    format!("  [{name}] {k}: {} -> {}", fmt_sh(*b), fmt_sh(*a)),
                ));
            }
        }
        for ((name, k), exs) in &self.sh.c8ex {
            if let Some((b, a)) = exs.first() {
                lines.push((
                    format!("{name}\u{1}{k}"),
                    format!("  [{name}] {k}: {} -> {}", fmt_ch8(*b), fmt_ch8(*a)),
                ));
            }
        }
        for ((name, k), exs) in &self.sh.cex {
            if let Some((b, a)) = exs.first() {
                lines.push((
                    format!("{name}\u{1}{k}"),
                    format!("  [{name}] {k}: {} -> {}", fmt_ch(*b), fmt_ch(*a)),
                ));
            }
        }
        for (tag, exs) in &self.sh.sex {
            if let Some((x, k)) = exs.first() {
                lines.push((
                    format!("splice\u{1}{tag}"),
                    format!(
                        "  [splice] {tag}: ({}, {}, {}, {}) -> ({}, {}, {})",
                        x.c1,
                        x.decl,
                        x.mass,
                        if x.real { "True" } else { "False" },
                        k.0,
                        k.1,
                        k.2
                    ),
                ));
            }
        }
        for ((name, k), exs) in &self.sh.gex {
            if let Some((b, a)) = exs.first() {
                lines.push((
                    format!("{name}\u{1}{k}"),
                    format!("  [{name}] {k}: {} -> {}", fmt_gr(*b), fmt_gr(*a)),
                ));
            }
        }
        lines.sort();
        for (_, l) in lines {
            println!("{l}");
        }
    }
}

// ---------------------------------------------------------------------------
// §33 — contravariant chain-level gates (`forgetGateFront?`)
// ---------------------------------------------------------------------------

/// `Gen.flip e`.
pub fn flipw(e: Elem) -> Elem {
    Elem::F(Rc::new(e))
}

/// **One** `Gen.flip` peeled — what `Gen.asBoxF?`, `asTupleF?`, `asMutLoanF?`,
/// `asShrLoanF?`, `asMutBorrowBlkF?` and `asShrBorrowF?` see through (§70).
///
/// ⚠ Distinct from `unflip`, which strips *every* flip. The ADT family
/// (`asAdtField?`, `asAdtArg?`) really is recursive in `flip` and so wants
/// `unflip`; the six shape/loan/borrow families see through exactly one level,
/// because `…F?`'s `.flip g₀` arm calls the **narrow** view on `g₀`.
pub fn unflip1(e: &Elem) -> &Elem {
    match e {
        Elem::F(x) => x,
        _ => e,
    }
}

/// The `Gen` constructor an element is, as a label.
pub fn elem_kind(e: &Elem) -> &'static str {
    match e {
        Elem::F(_) => "flip",
        Elem::O(..) => "both",
        _ => match unflip(e) {
            Elem::B(_) => "base",
            Elem::S(_) => "subst",
            Elem::D(..) => "declSub",
            _ => "?",
        },
    }
}

/// Strip `Gen.flip` wrappers.
pub fn unflip(e: &Elem) -> &Elem {    let mut e = e;
    while let Elem::F(x) = e {
        e = x;
    }
    e
}

/// **`Gen.both g g'`** (`Gen` has exactly five constructors, asked of Lean:
/// `[base, subst, declSub, flip, both]`).  ⚠ The model previously had none:
/// `mk_sv(INV, fwd, bwd)` is `Gen.base (.invariant h₀ h₁)`, the form
/// `Gen.pushFlip?`'s **second** rewrite produces, so residue row R4 was not
/// representable and §36.6's proposal could not be scored.
pub fn bothw(g: Elem, gp: Elem) -> Elem {
    Elem::O(Rc::new(g), Rc::new(gp))
}

/// `Gen.pushFlip?`'s second rewrite:
/// `.both (.base (.covariant h₀)) (.base (.covariant h₁)) ↦ .base (.invariant h₀ h₁)`.
pub fn push_both(c: &mut Ctx, e: &Elem) -> Res<Elem> {
    let Elem::O(g, gp) = e else { return Ok(e.clone()) };
    if let (Elem::B(s0), Elem::B(s1)) = (&**g, &**gp) {
        let (n0, n1) = (c.sv(*s0).clone(), c.sv(*s1).clone());
        if n0.variance == COV && n1.variance == COV {
            return Ok(Elem::B(c.mk_sv(INV, n0.fwd, n1.fwd)?));
        }
    }
    Ok(e.clone())
}

/// `GenChain.reverse` (`SubtypeTGen.lean:438`) — reverse the element order and
/// wrap **every** element in `Gen.flip`.  `reverse`/`reverseAux` are
/// `.single g => .single g.flip` and `.cons g t => reverseAux t (.cons g.flip acc)`,
/// so there is no arm that leaves an element bare.
pub fn chain_reverse(chain: &[Elem]) -> Vec<Elem> {
    chain.iter().rev().cloned().map(flipw).collect()
}

impl Ctx {
    /// **`GenChain.asAdtArg?`** (`Step/Adt.lean:1523`) — the one `F`-side ADT
    /// guard a multi-element chain can satisfy.
    ///
    /// ⚠ It **reads through `Gen.flip`** (its `.flip g` arm at `:1382` recurses
    /// and `AdtArgsG.flip` swaps the endpoints), unlike `asAdtStructFields?` /
    /// `asUnfoldFieldsBlk?` / `asForgetGate?`, each of which has a bare
    /// `| flip _ => none`.  What it demands instead is
    /// `PLift (a = .adt …) ×' PLift (b = .adt …)` per element, so **every**
    /// element's both endpoints must be folded ADTs.
    pub fn as_adt_arg(&mut self, chain: &[Elem]) -> Option<NameId> {
        if chain.is_empty() {
            return None;
        }
        let mut t = None;
        for e in chain {
            let (l, r) = (self.left_end(e), self.right_end(e));
            let (Some(l), Some(r)) = (l, r) else { return None };
            let (Val::Adt(tl, _), Val::Adt(tr, _)) =
                (self.vals.get(l).clone(), self.vals.get(r).clone())
            else {
                return None;
            };
            if tl != tr {
                return None;
            }
            t = Some(tl);
            let b = unflip(e).clone();
            match &b {
                Elem::B(_) => match self.erule(&b) {
                    Some(Rule::Adt) | Some(Rule::Cons) | Some(Rule::AdtStruct)
                    | Some(Rule::ConsAdt) => {}
                    _ => return None,
                },
                Elem::S(blk) => {
                    if self.vals.tag(blk.sigma) != Tag::Adt {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        t
    }

    /// **`GenChain.asAdtField?`** (`Step/Fields.lean:2297`), reproduced — the
    /// **field**-view guard the model did not have.
    ///
    /// ```text
    /// | .single g => g.asAdtField? hD ctor
    /// | .cons g c => match g.asAdtField? hD ctor, c.asAdtField? hD ctor with …
    /// ```
    ///
    /// A plain `cons`-recursion with **no length limit**, over
    /// `Gen.asAdtField?` (`:2224`), which reads through `flip` recursively
    /// (`| .flip g => (Gen.asAdtField? hD ctor g).map AdtFieldsG.flip`) and into
    /// both halves of a `both`.
    ///
    /// ⚠⚠ **Why this is a different guard from `as_adt_arg`, not a synonym.**
    /// `asAdtArg?` carries `PLift (a = .adt …) ×' PLift (b = .adt …)` per
    /// element, so **both endpoints must be folded ADTs**. `asAdtField?` takes
    /// its left endpoint through `Value.HasAdtFields` (`:36`), whose *second*
    /// disjunct is `∃ υs, v = .cons T n αs τs υs` — an **unfolded** constructor
    /// value is admissible. So a chain `as_adt_arg` refuses can still be
    /// claimed here.
    ///
    /// ⚠ And it is distinct again from `asUnfoldFront?` / `asAdtStructFront?`,
    /// whose `| .cons _ _ => none` matches the **`GenChain`** constructor and so
    /// refuse every chain of length ≥ 2. `asAdtField?` has no such clause.
    ///
    /// This is what makes the newly-landed Lean entry point
    /// `GenChain.forgetGateFrontBlockOr?` — which routes through
    /// `GenChain.asAdtField?` — measurable at all. Without it the model has no
    /// field-view guard and can only report "not claimed by `asAdtArg?`", which
    /// is a much weaker statement than the one that was being printed.
    pub fn as_adt_field(&mut self, chain: &[Elem]) -> bool {
        if chain.is_empty() {
            return false;
        }
        chain.iter().all(|e| {
            let e = e.clone();
            self.adt_field_elem(&e)
        })
    }

    /// `Gen.asAdtField?` (`Step/Fields.lean:2224`) at the element level.
    fn adt_field_elem(&mut self, e: &Elem) -> bool {
        match e {
            // `| .flip g => (Gen.asAdtField? hD ctor g).map AdtFieldsG.flip`
            Elem::F(x) => {
                let x = x.as_ref().clone();
                self.adt_field_elem(&x)
            }
            // `| .both g g' => match … , … with | some w, some v => …`
            Elem::O(x, y) => {
                let (x, y) = (x.as_ref().clone(), y.as_ref().clone());
                self.adt_field_elem(&x) && self.adt_field_elem(&y)
            }
            // `| .base h => Gen.baseAdtFields? ctor h`
            Elem::B(_) => {
                let ends_ok = [self.left_end(e), self.right_end(e)].iter().all(|v| {
                    v.map(|v| matches!(self.vals.tag(v), Tag::Adt | Tag::Cons))
                        .unwrap_or(false)
                });
                ends_ok
                    && matches!(
                        self.erule(e),
                        Some(Rule::Adt)
                            | Some(Rule::Cons)
                            | Some(Rule::AdtStruct)
                            | Some(Rule::ConsAdt)
                    )
            }
            // `| .subst … => match σ₀ … | .cons _ m _ _ _ … | .adt _ _ _ …`
            Elem::S(blk) => matches!(self.vals.tag(blk.sigma), Tag::Adt | Tag::Cons),
            // `| .declSub … => Gen.declSubAdtFields? …`
            Elem::D(sc, sp, _) => {
                matches!(self.vals.tag(*sc), Tag::Adt | Tag::Cons)
                    && matches!(self.vals.tag(*sp), Tag::Adt | Tag::Cons)
            }
        }
    }

    /// **`GenChain.forgetGateFront?` (`ForgetBack.lean:1735`), reproduced.**
    ///
    /// A contravariant chain whose head is a forget-gate, whose tail is handed
    /// to `forgetBack` **reversed**.  The tail is chosen so that `t.reverse` is
    /// exactly §36.2's wall: a covariant `[Subtype-Cons, Subtype-Cons-Adt]`
    /// running `.cons → .cons → .adt`.  A contravariant element `x → y` denotes
    /// `SubtypeT y x`, so `e0 : A ≤ M` and `e1 : M ≤ B` are read backwards as
    /// `t = [B → M, M → A]` and `reverse` restores the order, flip-wrapped.
    pub fn place_cgate(&mut self, rng: &mut Rng, depth: i32) -> Res<Option<State>> {
        let Some((e0, e1, b_val)) = self.wall_pieces(rng, depth)? else {
            return Ok(None);
        };
        let s0 = self.mk_sv(CON, None, Some(e1))?; // contravariant  B → M
        let s1 = self.mk_sv(CON, None, Some(e0))?; // contravariant  M → A
        let bt = self.bot(b_val);
        let k = self.gen_forget(rng, b_val)?;
        let gate = self.mk_d(Rule::Bot, Some(b_val), Some(bt), vec![Kid::D(k)]);
        let hf = match self.d(gate).kids[0] {
            Kid::D(x) => x,
            _ => return Err(Err::Bug("cgate: gate premise".into())),
        };
        let t = vec![Elem::B(s0), Elem::B(s1)];
        Ok(Some(State::F(chain_reverse(&t), hf)))
    }

    /// Classify a chain that reached the `F` dispatch through a contravariant
    /// gate.
    pub fn cgate_probe(&mut self, st: &State) {
        let chain = st.chain().to_vec();
        if !matches!(st, State::F(_, _)) || !chain.iter().any(|e| matches!(e, Elem::F(_))) {
            return;
        }
        bump(&mut self.sh.cgate, "F states with a flipped element");
        bump(&mut self.sh.cgate, format!("  chain length {}", chain.len()));
        let nf = chain.iter().filter(|e| matches!(e, Elem::F(_))).count();
        bump(
            &mut self.sh.cgate,
            if nf == chain.len() {
                "  ALL elements flipped"
            } else {
                "  some elements not flipped"
            },
        );
        let ab = chain.iter().all(|e| matches!(e, Elem::B(_)));
        *self
            .sh
            .cgate
            .entry("  all-base (Gen.base)".to_string())
            .or_insert(0) += u64::from(ab);
        let famadt = chain.iter().all(|e| {
            matches!(self.ehead(e).py(), "adt" | "cons" | "adtStruct" | "consAdt")
        });
        *self
            .sh
            .cgate
            .entry("  AllFam Fam.adt".to_string())
            .or_insert(0) += u64::from(famadt);
        let lft = self.eshape(&chain[0]).0;
        let rgt = self.eshape(&chain[chain.len() - 1]).1;
        let ls = lft.map(|t| t.py().to_string()).unwrap_or("None".into());
        let rs = rgt.map(|t| t.py().to_string()).unwrap_or("None".into());
        bump(&mut self.sh.cgate, format!("  endpoints {ls} -> {rs}"));
        // ⚠⚠ **Defect 7 — the label used to overstate what was checked.**
        // This tested `as_adt_arg` alone and printed the result as "UNCLAIMED
        // by every F-side guard". One guard is not every guard, and at the time
        // `as_adt_arg` was the *only* chain-level ADT guard the model had — so
        // the sentence could not have been true even in principle.
        //
        // Both guards are now run and reported separately. `as_adt_field`
        // (`GenChain.asAdtField?`) is the one that makes the newly-landed
        // `GenChain.forgetGateFrontBlockOr?` route measurable: it recurses over
        // `.cons g t` with no length limit and takes its left endpoint through
        // `Value.HasAdtFields`, whose second disjunct admits an **unfolded**
        // `.cons T n αs τs υs` — where `asAdtArg?` needs both endpoints folded.
        //
        // ⚠ Still not "every F-side guard": `asUnfoldFront?` and
        // `asAdtStructFront?` are deliberately absent, because their
        // `| .cons _ _ => none` matches the **`GenChain`** constructor and so
        // refuses every chain of length ≥ 2 — which is all of these. That is
        // now said here rather than implied by a label.
        let by_arg = self.as_adt_arg(&chain).is_some();
        let by_field = self.as_adt_field(&chain);
        bump(
            &mut self.sh.cgate,
            if by_arg {
                "  CLAIMED by asAdtArg?"
            } else {
                "  not claimed by asAdtArg?"
            },
        );
        bump(
            &mut self.sh.cgate,
            if by_field {
                "  CLAIMED by asAdtField?"
            } else {
                "  not claimed by asAdtField?"
            },
        );
        let claimed = by_arg || by_field;
        bump(
            &mut self.sh.cgate,
            if claimed {
                "  claimed by asAdtArg? or asAdtField?"
            } else {
                "  UNCLAIMED by asAdtArg? and asAdtField? \
                 (the two chain-level ADT guards the model has; the two \
                 `…Front?` guards refuse every chain of length >= 2)"
            },
        );
        if chain.len() == 2 {
            let i0 = unflip(&chain[0]).clone();
            let i1 = unflip(&chain[1]).clone();
            if self.erule(&i0) == Some(Rule::Cons)
                && self.erule(&i1) == Some(Rule::ConsAdt)
                && lft == Some(Tag::Cons)
                && rgt == Some(Tag::Adt)
            {
                bump(&mut self.sh.cgate, "  *** IS §36.2's EXACT WALL");
                if self.sh.cgatex.len() < 3 {
                    let (a, m) = (self.left_end(&chain[0]), self.right_end(&chain[0]));
                    let b = self.right_end(&chain[1]);
                    let f = |c: &mut Ctx, v: Option<ValId>| {
                        v.map(|x| c.fmt_val(x)).unwrap_or_else(|| "None".into())
                    };
                    let (a, m, b) = (f(self, a), f(self, m), f(self, b));
                    self.sh.cgatex.push(format!("({a}, {m}, {b})"));
                }
            }
        }
    }

    /// `main_cgate`.
    /// `subtype-trans consume [trials] [depth] [seeds]` — §39.
    ///
    /// ⚠ **A separate subcommand on purpose.**  The `consume` driver is an
    /// additional population, and adding it to `main_shapes`' driver list would
    /// have moved every denominator §36 and §38 were scored against — §194's
    /// `wallG` addition already superseded one number that way.
    pub fn main_consume(&mut self, trials: usize, depth: i32, seeds: &[u64], stress: bool) {
        for which in [0u8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10] {
            self.drive_shapes(which, trials, depth, seeds, stress);
        }
        println!("--- §39: can the field case consume a DUPLICATED stamp? ---");
        for (k, v) in &self.sh.consume {
            println!("  {k}: {v}");
        }
        for e in &self.sh.consumex {
            println!("  CONSUME EXAMPLE: {e}");
        }
        println!("--- §50: link 3 — is (d)'s field chain Fresh? ---");
        for (k, v) in &self.sh.dfield {
            println!("  {k}: {v}");
        }
        println!(
            "--- GLOBAL COVERAGE: does NoStrandedIntro/Elim kill the fall-through residue? ---"
        );
        for (k, v) in &self.sh.residue {
            println!("  {k}: {v}");
        }
        for e in &self.sh.residuex {
            println!("  SURVIVING-RESIDUE WITNESS: {e}");
        }
        println!("--- §40: does a spliced chain reach composeField? ---");
        for (k, v) in &self.sh.arms {
            println!("  {k}: {v}");
        }
        for e in &self.sh.armsx {
            println!("  FIELD EXAMPLE: {e}");
        }
    }

    /// `subtype-trans residue [trials] [depth] [seeds]` — **the `composeFuel`
    /// fall-through enumeration**, and nothing else.
    ///
    /// The same walk `consume` runs, reporting only the residue section, so the
    /// headline number has a command line of its own rather than being buried
    /// in another subcommand's output. Streaming and hard-capped throughout
    /// (`residue_probe`): no `Vec` grows with the state space.
    pub fn main_residue(&mut self, trials: usize, depth: i32, seeds: &[u64]) {
        for which in [0u8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10] {
            self.drive_shapes(which, trials, depth, seeds, false);
        }
        println!(
            "--- GLOBAL COVERAGE: does NoStrandedIntro/Elim kill the fall-through residue? ---"
        );
        for (k, v) in &self.sh.residue {
            println!("  {k}: {v}");
        }
        for e in &self.sh.residuex {
            println!("  SURVIVING-RESIDUE WITNESS: {e}");
        }
    }

    pub fn main_cgate(&mut self, trials: usize, depth: i32, seeds: &[u64]) {
        let (mut ok, mut bad, mut built) = (0u64, 0u64, 0u64);
        let (mut pushed_tot, mut pushed_claimed) = (0u64, 0u64);
        let mut pushed_field = 0u64;
        for &seed in seeds {
            let mut rng = if self.use_pyrng {
                Rng::py(seed)
            } else {
                Rng::new(seed)
            };
            for _ in 0..trials {
                let r = (|| -> Res<bool> {
                    self.make_decls(&mut rng, 4, 2, false)?;
                    let Some(st) = self.place_cgate(&mut rng, depth)? else {
                        return Ok(false);
                    };
                    Ok(true).map(|_| {
                        built += 1;
                        let nf = st
                            .chain()
                            .iter()
                            .filter(|e| matches!(e, Elem::F(_)))
                            .count() as u64;
                        *self
                            .sh
                            .cgate
                            .entry("flip elements emitted".to_string())
                            .or_insert(0) += nf;
                        true
                    })
                    .and_then(|_| {
                        self.check_composable(&st)?;
                        self.cgate_probe(&st);
                        // the same chain with the flips PUSHED — what
                        // `PushFlip.lean` would give if it were wired into the
                        // `F` path
                        let mut pu = Vec::new();
                        for e in st.chain() {
                            let inner = unflip(e).clone();
                            match &inner {
                                Elem::B(s) => {
                                    let h = self.sv_halves(*s);
                                    let sv = self.mk_sv(COV, Some(h[0]), None)?;
                                    pu.push(Elem::B(sv));
                                }
                                _ => pu.push(inner.clone()),
                            }
                        }
                        pushed_tot += 1;
                        if self.as_adt_arg(&pu).is_some() {
                            pushed_claimed += 1;
                        }
                        // ⚠ Defect 7's twin: the line below used to report only
                        // `asAdtArg?` and call the remainder "UNCLAIMED".
                        if self.as_adt_field(&pu) {
                            pushed_field += 1;
                        }
                        match self.walk(&st, 0, None) {
                            Ok(()) => ok += 1,
                            Err(e) => {
                                bad += 1;
                                bump(
                                    &mut self.sh.cgate,
                                    format!("DISPATCH: {}", e.kind()),
                                );
                            }
                        }
                        Ok(true)
                    })
                })();
                let _ = r;
            }
        }
        println!("contravariant gate states BUILT : {built}");
        println!("  walked without Unhandled      : {ok}");
        println!("  refused by the F dispatch     : {bad}");
        println!("--- §33: contravariant chain-level gates (forgetGateFront?) ---");
        for (k, v) in &self.sh.cgate {
            println!("  {k}: {v}");
        }
        println!(
            "  same chains with flips PUSHED : {pushed_tot} built, \
             CLAIMED by asAdtArg? = {pushed_claimed}, by asAdtField? = {pushed_field}, \
             claimed by NEITHER of the two chain-level ADT guards = {}",
            pushed_tot - pushed_claimed.max(pushed_field)
        );
        if !self.stats.unhandled.is_empty() {
            println!("  dispatch refusals (top 5):");
            for (k, n) in self.stats.unhandled.most_common(5) {
                println!("    {k}: {n}");
            }
        }
        for e in self.sh.cgatex.iter().take(1) {
            println!("  INSTANCE endpoints: {e}");
        }
    }
}
