//! Derivations: the `D` and `SV` arenas, `npromo`, `dsize`, `sv_npromo*`,
//! `sv_of_le`, `nodes` (object identity) and `snodes` (structural identity).
//!
//! Port of `genchain_model_v2.py` lines 302-420.

use crate::ctx::Ctx;
use crate::err::{Err, Res};
use crate::value::*;
use std::cell::Cell;
use std::collections::HashSet;

pub type DId = u32;
pub type SvId = u32;
/// The identity of a premise family — Python's `id(pbar)`.
pub type FamId = u32;
/// The identity of a *structural* skeleton — what `canon` builds.
pub type SkelId = u32;

// ---------------------------------------------------------------------------
// Rules
// ---------------------------------------------------------------------------

/// Every rule name the Python model uses, for both `SubtypeT` and
/// `ForgettableT`.  `Head::Mixed` is Python's `"MIXED"` sentinel.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Rule {
    Refl,
    Var,
    Lit,
    Bot,
    Tuple,
    MutBorrow,
    MutLoan,
    ShrLoan,
    ShrBorrow,
    Box,
    Adt,
    Cons,
    AdtStruct,
    ConsAdt,
    MutLoanSame,
    MutLoanRight,
    ShrLoanRight,
    MutLoanDeadLeft,
    ShrLoanDeadLeft,
    MutBorrowDeadRight,
    ShrBorrowDeadRight,
    // forgettability
    FLit,
    FVar,
    FBot,
    FShrBorrow,
    FBox,
    FMutLoan,
    FShrLoan,
    FTuple,
    FMutBorrow,
    FMutBorrowEndable,
    FAdt,
    FCons,
    FStruct,
}

impl Rule {
    pub fn py(self) -> &'static str {
        use Rule::*;
        match self {
            Refl => "refl",
            Var => "var",
            Lit => "lit",
            Bot => "bot",
            Tuple => "tuple",
            MutBorrow => "mutBorrow",
            MutLoan => "mutLoan",
            ShrLoan => "shrLoan",
            ShrBorrow => "shrBorrow",
            Box => "box",
            Adt => "adt",
            Cons => "cons",
            AdtStruct => "adtStruct",
            ConsAdt => "consAdt",
            MutLoanSame => "mutLoanSame",
            MutLoanRight => "mutLoanRight",
            ShrLoanRight => "shrLoanRight",
            MutLoanDeadLeft => "mutLoanDeadLeft",
            ShrLoanDeadLeft => "shrLoanDeadLeft",
            MutBorrowDeadRight => "mutBorrowDeadRight",
            ShrBorrowDeadRight => "shrBorrowDeadRight",
            FLit => "flit",
            FVar => "fvar",
            FBot => "fbot",
            FShrBorrow => "fshrBorrow",
            FBox => "fbox",
            FMutLoan => "fmutLoan",
            FShrLoan => "fshrLoan",
            FTuple => "ftuple",
            FMutBorrow => "fmutBorrow",
            FMutBorrowEndable => "fmutBorrowEndable",
            FAdt => "fadt",
            FCons => "fcons",
            FStruct => "fstruct",
        }
    }

    /// `UNFOLD = ("consAdt", "adtStruct")` — Python line 336.
    #[inline]
    pub fn is_unfold(self) -> bool {
        matches!(self, Rule::ConsAdt | Rule::AdtStruct)
    }

    /// `RIGHT_INTRO` — Python line 445.
    #[inline]
    pub fn is_right_intro(self) -> bool {
        matches!(self, Rule::MutLoanRight | Rule::MutLoanSame | Rule::ShrLoanRight)
    }

    /// `LEFT_ELIM` — Python line 447.
    #[inline]
    pub fn is_left_elim(self) -> bool {
        matches!(self, Rule::MutLoanDeadLeft | Rule::ShrLoanDeadLeft)
    }

    /// `FORGET_RIGHT` — Python line 449.
    #[inline]
    pub fn is_forget_right(self) -> bool {
        matches!(
            self,
            Rule::Bot | Rule::MutBorrowDeadRight | Rule::ShrBorrowDeadRight
        )
    }

    /// `MUTLOAN_RIGHT` — Python line 1163.
    #[inline]
    pub fn is_mutloan_right(self) -> bool {
        matches!(self, Rule::MutLoan | Rule::MutLoanSame | Rule::MutLoanRight)
    }

    /// `SHRLOAN_RIGHT` — Python line 1164.
    #[inline]
    pub fn is_shrloan_right(self) -> bool {
        matches!(self, Rule::ShrLoan | Rule::ShrLoanRight)
    }
}

/// `BLK_RULE` — the structural rule a block over a declared type of each shape
/// denotes.  Python line 439.
pub fn blk_rule(t: Tag) -> Rule {
    match t {
        Tag::Var => Rule::Var,
        Tag::Lit => Rule::Lit,
        Tag::Bot => Rule::Bot,
        Tag::Tuple => Rule::Tuple,
        Tag::MutB => Rule::MutBorrow,
        Tag::MutL => Rule::MutLoan,
        Tag::ShrL => Rule::ShrLoan,
        Tag::ShrB => Rule::ShrBorrow,
        Tag::Box => Rule::Box,
        Tag::Adt => Rule::Adt,
        Tag::Cons => Rule::Cons,
    }
}

/// The head of a chain element — a rule, or Python's `"MIXED"`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Head {
    R(Rule),
    Mixed,
    /// `Gen.flip` — not a `base` to any of the fourteen element views, so every
    /// structural guard declines it (§33).
    Flip,
    /// `Gen.both` — residue row R4.
    Both,
}

impl Head {
    pub fn py(self) -> &'static str {
        match self {
            Head::R(r) => r.py(),
            Head::Mixed => "MIXED",
            Head::Flip => "FLIP",
            Head::Both => "BOTH",
        }
    }
}

// ---------------------------------------------------------------------------
// Nodes
// ---------------------------------------------------------------------------

/// A `D` kid: `SubtypeT`/`ForgettableT` premises are `D`s, except for the `adt`
/// rule, whose type-argument premises are `SV`s (Python's `D.kids` docstring).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kid {
    D(DId),
    Sv(SvId),
}

pub struct DNode {
    pub rule: Rule,
    pub a: Option<ValId>,
    pub b: Option<ValId>,
    pub kids: Vec<Kid>,
    /// Memoised `npromo` and `dsize` — pure functions of an immutable node.
    npromo: Cell<u32>,
    dsize: Cell<u32>,
    /// Memoised `id(d.kids)` viewed as a premise family.  `_field` (Python
    /// line 1276) passes `e[1].fwd.kids` as a `pbar`, and `id(kids)` is stable
    /// for a given node, so all fields of one block birth share one family.
    pub fam: Cell<u32>,
    /// Memoised structural skeleton id (`canon`).
    pub skel: Cell<u32>,
    /// Memoised structural skeleton *size* (§16 extremal probe).
    pub skelsz: Cell<u32>,
}

pub struct SvNode {
    pub variance: i8,
    pub fwd: Option<DId>,
    pub bwd: Option<DId>,
    skel: Cell<u32>,
    skelsz: Cell<u32>,
}

const NONE32: u32 = u32::MAX;

impl Ctx {
    // -- construction --------------------------------------------------------

    /// `D(rule, a, b, kids)`.
    pub fn mk_d(&mut self, rule: Rule, a: Option<ValId>, b: Option<ValId>, kids: Vec<Kid>) -> DId {
        let id = self.ds.len() as DId;
        self.ds.push(DNode {
            rule,
            a,
            b,
            kids,
            npromo: Cell::new(NONE32),
            dsize: Cell::new(NONE32),
            fam: Cell::new(NONE32),
            skel: Cell::new(NONE32),
            skelsz: Cell::new(NONE32),
        });
        id
    }

    pub fn d0(&mut self, rule: Rule, a: Option<ValId>, b: Option<ValId>) -> DId {
        self.mk_d(rule, a, b, vec![])
    }

    /// `SV(variance, fwd, bwd)`, including the `__post_init__` assertions
    /// (Python lines 322-324).
    pub fn mk_sv(&mut self, variance: i8, fwd: Option<DId>, bwd: Option<DId>) -> Res<SvId> {
        if fwd.is_some() != (variance == COV || variance == INV) {
            return Err(Err::Assertion("SV: fwd/variance mismatch"));
        }
        if bwd.is_some() != (variance == CON || variance == INV) {
            return Err(Err::Assertion("SV: bwd/variance mismatch"));
        }
        let id = self.svs.len() as SvId;
        self.svs.push(SvNode {
            variance,
            fwd,
            bwd,
            skel: Cell::new(NONE32),
            skelsz: Cell::new(NONE32),
        });
        Ok(id)
    }

    #[inline]
    pub fn d(&self, id: DId) -> &DNode {
        &self.ds[id as usize]
    }
    #[inline]
    pub fn sv(&self, id: SvId) -> &SvNode {
        &self.svs[id as usize]
    }

    /// The family id of a `D`'s kids list, as `_field` uses it.  All kids must
    /// be `SV`s — Python would raise `AttributeError` in `tag_family` otherwise,
    /// which its drivers do not catch.
    pub fn fam_of_kids(&mut self, d: DId) -> Res<FamId> {
        let cached = self.d(d).fam.get();
        if cached != NONE32 {
            return Ok(cached);
        }
        let mut out = Vec::with_capacity(self.d(d).kids.len());
        for k in &self.ds[d as usize].kids {
            match k {
                Kid::Sv(s) => out.push(*s),
                Kid::D(_) => {
                    return Err(Err::Bug(
                        "fam_of_kids: a D kid used as a premise family".into(),
                    ))
                }
            }
        }
        let f = self.fams.len() as FamId;
        self.fams.push(out);
        self.ds[d as usize].fam.set(f);
        Ok(f)
    }

    /// A fresh premise family from an explicit list — Python's `[premise]`,
    /// `pbar` etc.  Each Python list literal is a distinct object, so each call
    /// makes a distinct `FamId`.
    pub fn mk_fam(&mut self, ps: Vec<SvId>) -> FamId {
        let f = self.fams.len() as FamId;
        self.fams.push(ps);
        f
    }

    #[inline]
    pub fn fam(&self, f: FamId) -> &[SvId] {
        &self.fams[f as usize]
    }

    // -- measures on a derivation -------------------------------------------

    /// `SubtypeT.npromo` / `ForgettableT.npromo` — Python lines 339-345.
    pub fn npromo(&self, d: DId) -> u32 {
        let n = self.d(d).npromo.get();
        if n != NONE32 {
            return n;
        }
        let mut n = u32::from(self.d(d).rule.is_unfold());
        for k in &self.d(d).kids {
            n += match *k {
                Kid::Sv(s) => self.sv_npromo(s),
                Kid::D(x) => self.npromo(x),
            };
        }
        self.d(d).npromo.set(n);
        n
    }

    /// `SubtypeT.size` — Python lines 348-354.
    pub fn dsize(&self, d: DId) -> u32 {
        let n = self.d(d).dsize.get();
        if n != NONE32 {
            return n;
        }
        let mut n = 1;
        for k in &self.d(d).kids {
            n += match *k {
                Kid::Sv(s) => self.sv_size(s),
                Kid::D(x) => self.dsize(x),
            };
        }
        self.d(d).dsize.set(n);
        n
    }

    /// `SubtypeVT.npromo`: **both** halves — Python line 357.
    pub fn sv_npromo(&self, s: SvId) -> u32 {
        let n = self.sv(s);
        n.fwd.map_or(0, |d| self.npromo(d)) + n.bwd.map_or(0, |d| self.npromo(d))
    }

    /// `SubtypeVT.size`: `1 +` the halves — Python line 362.
    pub fn sv_size(&self, s: SvId) -> u32 {
        let n = self.sv(s);
        1 + n.fwd.map_or(0, |d| self.dsize(d)) + n.bwd.map_or(0, |d| self.dsize(d))
    }

    /// §16 — the **structural size of the context-free skeleton** (`DerivSkel`),
    /// the quantity the Lean field case's extremal witness is chosen by.
    ///
    /// Mirrors `DerivSkel`: each skeleton node contributes `1` (its rule tag) +
    /// the structural sizes of **both endpoint `Value`s** (`ValArena::size_of`,
    /// itself a plain constructor-node count) + the sizes of its children's
    /// skeletons, recursively.  It carries **no** `LftCtx`, no `Ctx.Le`, no
    /// proofs — the genchain `DNode`/`SvNode` already carry only
    /// `(rule, a, b, kids)` / `(variance, fwd, bwd)`, so this *is* the
    /// context-free skeleton, and structurally-equal twins get the identical
    /// size.  A proper sub-skeleton is strictly smaller (the domination fact
    /// `DerivSkel.sizeOf_lt_of_mem_children_nodes` rests on), so a maximal node
    /// cannot equal anything strictly inside it.
    ///
    /// ⚠ The unit weights (rule = 1, each value/derivation constructor = 1, no
    /// `Nat`-index magnitudes, no `List`-cons overhead) may differ from Lean's
    /// auto-derived `sizeOf` in *constants*, but the strict-subterm domination —
    /// the only property the witness argument uses — is identical.
    pub fn skel_size(&self, d: DId) -> u32 {
        let n = self.d(d);
        let c = n.skelsz.get();
        if c != NONE32 {
            return c;
        }
        let av = n.a.map_or(0, |v| self.vals.size_of(v));
        let bv = n.b.map_or(0, |v| self.vals.size_of(v));
        let mut s = 1 + av + bv;
        for k in &self.d(d).kids {
            s += match *k {
                Kid::Sv(x) => self.sv_skel_size(x),
                Kid::D(x) => self.skel_size(x),
            };
        }
        self.d(d).skelsz.set(s);
        s
    }

    pub fn sv_skel_size(&self, s: SvId) -> u32 {
        let n = self.sv(s);
        let c = n.skelsz.get();
        if c != NONE32 {
            return c;
        }
        let sz = 1 + n.fwd.map_or(0, |d| self.skel_size(d)) + n.bwd.map_or(0, |d| self.skel_size(d));
        self.sv(s).skelsz.set(sz);
        sz
    }

    /// `SubtypeVT.npromoAt`: the half a block at polarity `p` can use.
    /// Python lines 367-377.
    pub fn sv_npromo_at(&self, s: SvId, p: i8) -> u32 {
        let n = self.sv(s);
        if n.variance == COV {
            return if p == CON {
                0
            } else {
                n.fwd.map_or(0, |d| self.npromo(d))
            };
        }
        if n.variance == CON {
            return if p == COV {
                0
            } else {
                n.bwd.map_or(0, |d| self.npromo(d))
            };
        }
        if p == COV {
            return n.fwd.map_or(0, |d| self.npromo(d));
        }
        if p == CON {
            return n.bwd.map_or(0, |d| self.npromo(d));
        }
        n.fwd.map_or(0, |d| self.npromo(d)) + n.bwd.map_or(0, |d| self.npromo(d))
    }

    /// `SubtypeVT.of_le` — Python lines 380-390.
    pub fn sv_of_le(&mut self, s: SvId, p: i8) -> Res<SvId> {
        let n = self.sv(s);
        let (v, fwd, bwd) = (n.variance, n.fwd, n.bwd);
        if !vle(p, v) {
            return Err(Err::Unhandled(
                "of_le: polarity not subsumed by declared variance".into(),
            ));
        }
        if p == COV {
            return self.mk_sv(COV, fwd, None);
        }
        if p == CON {
            return self.mk_sv(CON, None, bwd);
        }
        self.mk_sv(INV, fwd, bwd)
    }

    /// The derivations present, forward first — `sv_halves`, Python line 468.
    pub fn sv_halves(&self, s: SvId) -> Vec<DId> {
        let n = self.sv(s);
        let mut v = Vec::with_capacity(2);
        if let Some(d) = n.fwd {
            v.push(d);
        }
        if let Some(d) = n.bwd {
            v.push(d);
        }
        v
    }

    /// The element's **left** value — Python lines 473-480.
    pub fn sv_left(&self, s: SvId) -> Option<ValId> {
        let n = self.sv(s);
        match n.fwd {
            Some(d) => self.d(d).a,
            None => n.bwd.and_then(|d| self.d(d).b),
        }
    }

    pub fn sv_right(&self, s: SvId) -> Option<ValId> {
        let n = self.sv(s);
        match n.fwd {
            Some(d) => self.d(d).b,
            None => n.bwd.and_then(|d| self.d(d).a),
        }
    }

    // -- node sets (object identity) ----------------------------------------

    /// `nodes` — the set of ADT-unfolding nodes, by object identity.
    /// Python lines 400-406.
    pub fn nodes(&self, d: DId, acc: &mut HashSet<DId>) {
        if self.d(d).rule.is_unfold() {
            acc.insert(d);
        }
        for k in &self.d(d).kids {
            match *k {
                Kid::Sv(s) => self.sv_nodes(s, acc),
                Kid::D(x) => self.nodes(x, acc),
            }
        }
    }

    pub fn sv_nodes(&self, s: SvId, acc: &mut HashSet<DId>) {
        let n = self.sv(s);
        if let Some(d) = n.fwd {
            self.nodes(d, acc);
        }
        if let Some(d) = n.bwd {
            self.nodes(d, acc);
        }
    }

    /// `_tag_all` — every node of a derivation, not only the unfolding ones.
    /// Python lines 1160-1168.
    pub fn tag_all(&self, d: DId, acc: &mut HashSet<DId>) {
        acc.insert(d);
        for k in &self.d(d).kids {
            match *k {
                Kid::Sv(s) => {
                    let n = self.sv(s);
                    if let Some(x) = n.fwd {
                        self.tag_all(x, acc);
                    }
                    if let Some(x) = n.bwd {
                        self.tag_all(x, acc);
                    }
                }
                Kid::D(x) => self.tag_all(x, acc),
            }
        }
    }

    /// `tag_family` — Python lines 1147-1157.
    pub fn tag_family(&mut self, pbar: FamId) {
        let mut acc: HashSet<DId> = HashSet::new();
        for &p in self.fam(pbar) {
            let n = self.sv(p);
            if let Some(d) = n.fwd {
                self.tag_all(d, &mut acc);
            }
            if let Some(d) = n.bwd {
                self.tag_all(d, &mut acc);
            }
        }
        for &d in &acc {
            let v = self.node_fams.entry(d).or_default();
            if !v.contains(&pbar) {
                v.push(pbar);
            }
        }
        self.fam_nodes.entry(pbar).or_default().extend(acc.iter());
        self.families.insert(pbar);
        self.family_nodes.extend(acc);
    }

    // -- structural identity (`canon` / `snodes`) ---------------------------

    /// `canon` — the **structural** identity of a derivation, interned.
    ///
    /// Python line 1109: `(d.rule, repr(d.a), repr(d.b), tuple(kid canons))`.
    /// Values are hash-consed, so `ValId` equality *is* `repr` equality.  This
    /// is exactly structural equality on `(rule, a, b, children)` and no
    /// coarser — which is what `Classical.decEq` on a first-order Lean skeleton
    /// decides (§64.3, direction 1).
    pub fn canon(&mut self, d: DId) -> SkelId {
        let c = self.ds[d as usize].skel.get();
        if c != NONE32 {
            return c;
        }
        let kids = self.ds[d as usize].kids.clone();
        let mut ks: Vec<SkelKid> = Vec::with_capacity(kids.len());
        for k in kids {
            ks.push(match k {
                Kid::Sv(s) => SkelKid::Sv(self.sv_canon(s)),
                Kid::D(x) => SkelKid::D(self.canon(x)),
            });
        }
        let n = &self.ds[d as usize];
        let key = Skel {
            rule: n.rule,
            a: n.a,
            b: n.b,
            kids: ks,
        };
        let id = match self.skels.get(&key) {
            Some(&i) => i,
            None => {
                let i = self.skel_count;
                self.skel_count += 1;
                self.skels.insert(key, i);
                i
            }
        };
        self.ds[d as usize].skel.set(id);
        id
    }

    pub fn sv_canon(&mut self, s: SvId) -> SkelId {
        let c = self.svs[s as usize].skel.get();
        if c != NONE32 {
            return c;
        }
        let n = self.sv(s);
        let (v, fwd, bwd) = (n.variance, n.fwd, n.bwd);
        let f = fwd.map(|d| self.canon(d));
        let b = bwd.map(|d| self.canon(d));
        let key = SvSkel {
            variance: v,
            fwd: f,
            bwd: b,
        };
        let id = match self.sv_skels.get(&key) {
            Some(&i) => i,
            None => {
                let i = self.skel_count;
                self.skel_count += 1;
                self.sv_skels.insert(key, i);
                i
            }
        };
        self.svs[s as usize].skel.set(id);
        id
    }

    /// `snodes` — `nodes`, collecting *structural* identities.  Python 1122.
    pub fn snodes(&mut self, d: DId, acc: &mut HashSet<SkelId>) {
        if self.d(d).rule.is_unfold() {
            let c = self.canon(d);
            acc.insert(c);
        }
        let kids = self.ds[d as usize].kids.clone();
        for k in kids {
            match k {
                Kid::Sv(s) => self.sv_snodes(s, acc),
                Kid::D(x) => self.snodes(x, acc),
            }
        }
    }

    /// `snodes`, but with **Lean's** node identity: structural *and* stamped.
    ///
    /// Lean's `DerivSkel.sub` carries `tag, stamp, left, right, children` — the
    /// birth stamp is *part of the skeleton*, and `DerivSkel.card` therefore
    /// distinguishes two structurally identical unfoldings born at different
    /// times. `Skel` has no stamp, so `snodes` merges them.
    ///
    /// The two existing node identities bracket Lean's rather than matching it:
    /// `measure_union` uses `DId` (allocation identity, *finer* than Lean),
    /// `measure_ustruct` uses `SkelId` (structural, *coarser* than Lean). This
    /// is the one in between, and it is the one `comp₁` actually is.
    ///
    /// ⚠ A node with no assigned stamp gets `-1`. `assign_stamps` is per entry
    /// chain, so a driver that never calls it makes this identical to
    /// `snodes` — that is a property of the driver, not of the measure.
    pub fn snodes_stamped(&mut self, d: DId, acc: &mut HashSet<(SkelId, i64)>) {
        if self.d(d).rule.is_unfold() {
            let c = self.canon(d);
            let s = self.sh.stamp.get(&d).map(|x| *x as i64).unwrap_or(-1);
            acc.insert((c, s));
        }
        let kids = self.ds[d as usize].kids.clone();
        for k in kids {
            match k {
                Kid::Sv(s) => self.sv_snodes_stamped(s, acc),
                Kid::D(x) => self.snodes_stamped(x, acc),
            }
        }
    }

    pub fn sv_snodes_stamped(&mut self, s: SvId, acc: &mut HashSet<(SkelId, i64)>) {
        let n = self.sv(s);
        let (fwd, bwd) = (n.fwd, n.bwd);
        if let Some(d) = fwd {
            self.snodes_stamped(d, acc);
        }
        if let Some(d) = bwd {
            self.snodes_stamped(d, acc);
        }
    }

    pub fn sv_snodes(&mut self, s: SvId, acc: &mut HashSet<SkelId>) {
        let n = self.sv(s);
        let (fwd, bwd) = (n.fwd, n.bwd);
        if let Some(d) = fwd {
            self.snodes(d, acc);
        }
        if let Some(d) = bwd {
            self.snodes(d, acc);
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum SkelKid {
    D(SkelId),
    Sv(SkelId),
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Skel {
    pub rule: Rule,
    pub a: Option<ValId>,
    pub b: Option<ValId>,
    pub kids: Vec<SkelKid>,
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct SvSkel {
    pub variance: i8,
    pub fwd: Option<SkelId>,
    pub bwd: Option<SkelId>,
}
