//! Chain elements and the operations on them.
//!
//! Port of `genchain_model_v2.py` lines 424-660 (`epol`, `erule`, `ehead`,
//! `eshape`, `_component`, `_desc_variance`, `_sv_desc`, `_mk_sv`, `edesc`,
//! `_sv_kid`, `edecl_size`, `emass`, `block`), 1215-1300 (`eflip`, `_arity`,
//! `_decl_of`, `_header`, `_field`) and 2390-2412 (`_left_end`, `_right_end`).
//!
//! ```text
//!   ("b", sv)                   a real derivation, as a `SubtypeVT`  — `Gen.base`
//!   ("s", sigma, pbar, pol, td, ts, ts2, cpol)   a substitution block
//!   ("d", sc, sp, pol)          the declaration's own `sc ≤ sp`
//! ```

use std::rc::Rc;

use crate::ctx::{bump, Ctx, Weight};
use crate::deriv::*;
use crate::err::{idx, Err, Res};
use crate::value::*;

#[derive(Clone, Debug)]
pub struct SBlock {
    pub sigma: ValId,
    pub pbar: FamId,
    /// The **reading** polarity, `e[3]`.
    pub pol: i8,
    pub td: Rc<Decl>,
    pub ts: Option<Rc<Vec<ValId>>>,
    pub ts2: Option<Rc<Vec<ValId>>>,
    /// The **charge** polarity, `e[7]`.  `Gen.flip` moves `pol` and leaves this
    /// alone (Python line 1226).
    pub cpol: i8,
}

#[derive(Clone, Debug)]
pub enum Elem {
    B(SvId),
    S(Rc<SBlock>),
    /// `("d", sc, sp, pol)`
    D(ValId, ValId, i8),
    /// **`Gen.flip e`** — the same derivation read at the reverse polarity, with
    /// its two endpoints swapped (`("f", e)` in the Python model, §33).
    ///
    /// ⚠ Only the `cgate` subcommand ever builds one.  Every `match` arm added
    /// for it below is therefore unreachable from the cross-checked drivers, and
    /// `crosscheck.sh` plus the explicit historic-number re-run in §34 are what
    /// confirm that separation actually held.
    F(Rc<Elem>),
    /// **`Gen.both g g'`** — `Gen … .covariant a b → Gen … .covariant b a →
    /// Gen … .invariant a b`.  ⚠ Residue row **R4**: the constructor-matching
    /// views cannot see it, while `Gen.base (.invariant h₀ h₁)` — the form
    /// `Gen.pushFlip?`'s second rewrite produces — they can.
    O(Rc<Elem>, Rc<Elem>),
}

impl Elem {
    pub fn kind(&self) -> char {
        match self {
            Elem::B(_) => 'b',
            Elem::S(_) => 's',
            Elem::D(_, _, _) => 'd',
            Elem::F(_) => 'f',
            Elem::O(_, _) => 'o',
        }
    }
}

/// `block(sigma, pbar, pol, td, ts, ts2, cpol)` — Python line 655.
#[allow(clippy::too_many_arguments)]
pub fn block(
    sigma: ValId,
    pbar: FamId,
    pol: i8,
    td: Rc<Decl>,
    ts: Option<Rc<Vec<ValId>>>,
    ts2: Option<Rc<Vec<ValId>>>,
    cpol: Option<i8>,
) -> Elem {
    Elem::S(Rc::new(SBlock {
        sigma,
        pbar,
        pol,
        td,
        ts,
        ts2,
        cpol: cpol.unwrap_or(pol),
    }))
}

impl Ctx {
    /// `epol` — Python line 484.
    pub fn epol(&self, e: &Elem) -> i8 {
        match e {
            Elem::O(_, _) => INV,
            Elem::F(x) => vrev(self.epol(x)),
            Elem::B(s) => self.sv(*s).variance,
            Elem::S(b) => b.pol,
            Elem::D(_, _, p) => *p,
        }
    }

    /// `erule`: the rule at the root of a base element, when both halves agree.
    /// Python lines 488-497.
    pub fn erule(&self, e: &Elem) -> Option<Rule> {
        let Elem::B(s) = e else { return None };
        let n = self.sv(*s);
        match (n.fwd, n.bwd) {
            (Some(a), Some(b)) => {
                let (ra, rb) = (self.d(a).rule, self.d(b).rule);
                if ra == rb {
                    Some(ra)
                } else {
                    None
                }
            }
            (Some(a), None) => Some(self.d(a).rule),
            (None, Some(b)) => Some(self.d(b).rule),
            (None, None) => None,
        }
    }

    /// The rules of an element's two halves (`SvNode.fwd` / `.bwd`) — needed
    /// because Lean's `invariant` branches read the two halves *separately* and
    /// require **different** rules of each, a state `erule` collapses to
    /// `Head::Mixed`.
    pub fn ehalf_rules(&self, e: &Elem) -> (Option<Rule>, Option<Rule>) {
        let Elem::B(s) = e else { return (None, None) };
        let n = self.sv(*s);
        (
            n.fwd.map(|a| self.d(a).rule),
            n.bwd.map(|b| self.d(b).rule),
        )
    }

    /// `ehead` — Python lines 500-512.
    pub fn ehead(&self, e: &Elem) -> Head {
        match e {
            // ⚠ `Gen.fam?` is `| .base h => h.fam? | _ => none`, and eleven of
            // the fourteen element views match on the **constructor**, so a
            // `flip` is not a `base` to any of them.
            Elem::O(_, _) => Head::Both,
            Elem::F(_) => Head::Flip,
            Elem::B(_) => match self.erule(e) {
                Some(r) => Head::R(r),
                None => Head::Mixed,
            },
            Elem::S(b) => Head::R(blk_rule(self.vals.tag(b.sigma))),
            Elem::D(sc, sp, _) => {
                if sc == sp {
                    // `Gen.isRefl?` recognises a `declSub` element as
                    // reflexivity **only** when its two declared types are equal
                    Head::R(Rule::Refl)
                } else if self.vals.tag(*sc) != self.vals.tag(*sp) {
                    Head::Mixed
                } else {
                    Head::R(blk_rule(self.vals.tag(*sc)))
                }
            }
        }
    }

    /// `eshape` — the value shape at each end.  Python lines 515-522.
    pub fn eshape(&self, e: &Elem) -> (Option<Tag>, Option<Tag>) {
        match e {
            Elem::O(g, _) => self.eshape(g),
            Elem::F(x) => {
                let (l, r) = self.eshape(x);
                (r, l)              // `Gen.flip` swaps the endpoints
            }
            Elem::B(s) => (
                self.sv_left(*s).map(|v| self.vals.tag(v)),
                self.sv_right(*s).map(|v| self.vals.tag(v)),
            ),
            Elem::S(b) => {
                let t = self.vals.tag(b.sigma);
                (Some(t), Some(t))
            }
            Elem::D(sc, sp, _) => (Some(self.vals.tag(*sc)), Some(self.vals.tag(*sp))),
        }
    }

    /// `_component`: the `i`-th premise of the structural rule for a declared
    /// type.  Python lines 525-536.
    pub fn component(&self, sigma: ValId, tag: Tag, i: usize) -> Res<ValId> {
        let v = self.vals.get(sigma);
        Ok(match tag {
            Tag::Box | Tag::MutL | Tag::ShrL | Tag::ShrB => match v {
                Val::Box(a) | Val::MutL(a) | Val::ShrL(a) | Val::ShrB(a) | Val::Bot(a) => *a,
                _ => return Err(Err::Bug(format!("component: {:?} is not a wrapper", tag))),
            },
            Tag::Tuple => match v {
                Val::Tuple(xs) => *idx(xs, i, "component: tuple")?,
                _ => return Err(Err::Bug("component: not a tuple".into())),
            },
            Tag::MutB => match v {
                Val::MutB(p, c) => {
                    if i == 0 {
                        *p
                    } else {
                        *c
                    }
                }
                _ => return Err(Err::Bug("component: not a mutb".into())),
            },
            Tag::Adt => match v {
                Val::Adt(_, xs) => *idx(xs, i, "component: adt")?,
                _ => return Err(Err::Bug("component: not an adt".into())),
            },
            _ => return Err(Err::Assertion("component: bad tag")),
        })
    }

    /// `_desc_variance` — **the polarity a premise is read at**, straight from
    /// `WfVariance`.  Python lines 539-557.  The `adt` line is defect 2.
    pub fn desc_variance(&self, adt_name: Option<NameId>, tag: Tag, i: usize) -> Res<i8> {
        if tag == Tag::MutB && i == 0 {
            return Ok(CON);
        }
        if tag == Tag::Adt {
            let n = adt_name.ok_or(Err::Key("DECLS[None]"))?;
            return self.decls.get(n)?.variance(i);
        }
        Ok(COV)
    }

    fn kid_d(&self, d: Option<DId>, i: usize) -> Res<Option<DId>> {
        match d {
            None => Ok(None),
            Some(x) => match idx(&self.d(x).kids, i, "D.kids")? {
                Kid::D(k) => Ok(Some(*k)),
                Kid::Sv(_) => Err(Err::Bug("kid_d: an SV kid where a D was expected".into())),
            },
        }
    }

    fn kid_sv(&self, d: Option<DId>, i: usize) -> Res<Option<SvId>> {
        match d {
            None => Ok(None),
            Some(x) => match idx(&self.d(x).kids, i, "D.kids")? {
                Kid::Sv(k) => Ok(Some(*k)),
                Kid::D(_) => Err(Err::Bug("kid_sv: a D kid where an SV was expected".into())),
            },
        }
    }

    /// `_mk_sv` — Python lines 570-580.
    pub fn mk_sv_desc(&mut self, q: i8, fwd: Option<DId>, bwd: Option<DId>) -> Res<SvId> {
        if q == COV {
            if fwd.is_none() {
                return Err(Err::Unhandled("descent: missing forward half".into()));
            }
            return self.mk_sv(COV, fwd, None);
        }
        if q == CON {
            if bwd.is_none() {
                return Err(Err::Unhandled("descent: missing backward half".into()));
            }
            return self.mk_sv(CON, None, bwd);
        }
        if fwd.is_none() || bwd.is_none() {
            return Err(Err::Unhandled("descent: missing half at invariant".into()));
        }
        self.mk_sv(INV, fwd, bwd)
    }

    /// `_sv_desc` — descend a base element into its `i`-th premise.
    /// Python lines 560-580.
    pub fn sv_desc(&mut self, s: SvId, tag: Tag, i: usize) -> Res<SvId> {
        let n = self.sv(s);
        let (variance, fwd, bwd) = (n.variance, n.fwd, n.bwd);
        if tag == Tag::Adt {
            let left = self
                .sv_left(s)
                .ok_or_else(|| Err::Bug("sv_desc: adt element with no left value".into()))?;
            let name = self.vals.decl_name(left);
            let v = self.desc_variance(name, tag, i)?;
            let q = vcompose(variance, v);
            let kf = self.kid_sv(fwd, i)?;
            let kb = self.kid_sv(bwd, i)?;
            // `kf` compares (left_i, right_i) at `v`; `kb` compares
            // (right_i, left_i).  Python's `A or B` picks `B` when `A` is `None`.
            let f = kf.and_then(|k| self.sv(k).fwd).or(kb.and_then(|k| self.sv(k).bwd));
            let b = kf.and_then(|k| self.sv(k).bwd).or(kb.and_then(|k| self.sv(k).fwd));
            return self.mk_sv_desc(q, f, b);
        }
        let v = self.desc_variance(None, tag, i)?;
        let q = vcompose(variance, v);
        if v == CON {
            // the promise of a mutable borrow: the forward derivation's premise
            // runs backwards, and vice versa
            let f = self.kid_d(bwd, i)?;
            let b = self.kid_d(fwd, i)?;
            return self.mk_sv_desc(q, f, b);
        }
        let f = self.kid_d(fwd, i)?;
        let b = self.kid_d(bwd, i)?;
        self.mk_sv_desc(q, f, b)
    }

    /// `_sv_kid`: the `i`-th premise of a base element, at the element's own
    /// polarity.  Python lines 608-613.
    pub fn sv_kid(&mut self, s: SvId, i: usize) -> Res<SvId> {
        let n = self.sv(s);
        let (variance, fwd, bwd) = (n.variance, n.fwd, n.bwd);
        let f = self.kid_d(fwd, i)?;
        let b = self.kid_d(bwd, i)?;
        self.mk_sv_desc(variance, f, b)
    }

    /// `edesc` — the element's `i`-th premise.  Python lines 583-605.
    pub fn edesc(&mut self, e: &Elem, tag: Tag, i: usize) -> Res<Elem> {
        match e {
            // ⚠ **Descending under a flip.**  The ADT views recurse under a
            // `Gen.flip` and re-wrap (`AdtArgG.flip` / `AdtFieldsG.flip`), so the
            // header descent that follows them must too.  Until §41 this raised
            // `Bug`, which aborted the trial — 32 of `bsplcX`'s 120.
            Elem::F(g) => {
                let inner = self.edesc(g, tag, i)?;
                return Ok(Elem::F(Rc::new(inner)));
            }
            Elem::O(_, _) => return Err(Err::Bug("edesc on Gen.both".into())),
            Elem::B(s) => {
                let s2 = self.sv_desc(*s, tag, i)?;
                Ok(Elem::B(s2))
            }
            Elem::S(b) => {
                let b = b.clone();
                let name = match self.vals.get(b.sigma) {
                    Val::Adt(t, _) => Some(*t),
                    _ => None,
                };
                let v = self.desc_variance(name, tag, i)?;
                let stag = self.vals.tag(b.sigma);
                bump(
                    &mut self.stats.blockdesc,
                    format!("('{}', '{}')", tag.py(), stag.py()),
                );
                if v != COV {
                    // the transition of §48: a block's polarity changes
                    bump(
                        &mut self.stats.flip,
                        format!("('{}', {}, {})", tag.py(), v, b.pol),
                    );
                    self.cov_hit("polarity-changing block descent");
                }
                let c = self.component(b.sigma, tag, i)?;
                Ok(block(
                    c,
                    b.pbar,
                    vcompose(b.pol, v),
                    b.td.clone(),
                    b.ts.clone(),
                    b.ts2.clone(),
                    Some(vcompose(b.cpol, v)),
                ))
            }
            Elem::D(sc, sp, p) => {
                let name = match self.vals.get(*sc) {
                    Val::Adt(t, _) => Some(*t),
                    _ => None,
                };
                let v = self.desc_variance(name, tag, i)?;
                let a = self.component(*sc, tag, i)?;
                let b = self.component(*sp, tag, i)?;
                Ok(Elem::D(a, b, vcompose(*p, v)))
            }
        }
    }

    /// `eflip`: read an element at the reverse polarity — `Gen.flip`.
    /// Python lines 1215-1233.
    pub fn eflip(&mut self, e: &Elem) -> Res<Elem> {
        match e {
            // Python's `eflip` has no flip arm and would raise; the `cgate` path
            // never reaches here because `ehead` answers `FLIP` first.
            Elem::F(_) => return Err(Err::Bug("eflip on Gen.flip".into())),
            Elem::O(_, _) => return Err(Err::Bug("eflip on Gen.both".into())),
            Elem::B(s) => {
                let n = self.sv(*s);
                let (v, fwd, bwd) = (n.variance, n.fwd, n.bwd);
                let s2 = self.mk_sv(vrev(v), bwd, fwd)?;
                Ok(Elem::B(s2))
            }
            Elem::S(b) => {
                // `Gen.flip` is a **wrapper**: only the *reading* polarity is
                // flipped and the **charge** polarity `e[7]` is left alone.
                // The argument lists swap with the endpoints.
                Ok(Elem::S(Rc::new(SBlock {
                    sigma: b.sigma,
                    pbar: b.pbar,
                    pol: vrev(b.pol),
                    td: b.td.clone(),
                    ts: b.ts2.clone(),
                    ts2: b.ts.clone(),
                    cpol: b.cpol,
                })))
            }
            Elem::D(sc, sp, p) => Ok(Elem::D(*sp, *sc, vrev(*p))),
        }
    }

    /// `edecl_size`: `comp₂`'s per-element charge.  Python lines 616-618.
    pub fn edecl_size(&self, e: &Elem) -> u32 {
        match e {
            Elem::O(g, gp) => self.edecl_size(g) + self.edecl_size(gp),
            Elem::F(x) => self.edecl_size(x),
            Elem::B(_) => 0,
            Elem::S(b) => self.vals.size_of(b.sigma),
            Elem::D(sc, sp, _) => self.vals.size_of(*sc) + self.vals.size_of(*sp),
        }
    }

    /// `emass`: `comp₃`'s per-element charge — `Gen.mass`.  Python lines 641-648.
    pub fn emass(&self, e: &Elem) -> u32 {
        match e {
            Elem::O(g, gp) => self.emass(g) + self.emass(gp),
            Elem::F(x) => self.emass(x),
            Elem::B(s) => self.sv_size(*s),
            Elem::S(b) => self.occ_w(b.sigma, &Weight::Pbar(b.pbar, &b.td)),
            Elem::D(_, _, _) => 0,
        }
    }

    /// `_arity` — Python lines 1250-1255.
    pub fn arity(&self, e: &Elem, tag: Tag) -> Res<usize> {
        match e {
            // Python's `arity` has no flip arm and would raise; the `cgate` path
            // never reaches here because `ehead` answers `FLIP` first.
            Elem::F(_) => return Err(Err::Bug("arity on Gen.flip".into())),
            Elem::O(_, _) => return Err(Err::Bug("arity on Gen.both".into())),
            Elem::B(s) => {
                let h = self.sv_halves(*s);
                let d = *idx(&h, 0, "arity: sv_halves")?;
                Ok(self.d(d).kids.len())
            }
            Elem::S(b) => self.val_arity(b.sigma, tag),
            Elem::D(sc, _, _) => self.val_arity(*sc, tag),
        }
    }

    fn val_arity(&self, v: ValId, tag: Tag) -> Res<usize> {
        Ok(match (tag, self.vals.get(v)) {
            (Tag::Tuple, Val::Tuple(xs)) => xs.len(),
            (_, Val::Adt(_, xs)) => xs.len(),
            (_, Val::Cons(_, _, xs, _)) => xs.len(),
            _ => return Err(Err::Bug("arity: unexpected shape".into())),
        })
    }

    /// `_decl_of`: the declaration an ADT chain runs over, and the constructor
    /// index the composite ends at.  Python lines 1258-1273.
    pub fn decl_of(&self, chain: &[Elem]) -> (Option<NameId>, Option<usize>) {
        let mut t: Option<NameId> = None;
        let mut n: Option<usize> = None;
        for e in chain {
            let vals: Vec<Option<ValId>> = match e {
                // ⚠ **The ADT views read *through* `Gen.flip`** — `asAdtArg?`
                // (`Step/Adt.lean:1382`) and `asAdtField?` (`Step/Fields.lean:2238`)
                // both recurse and swap the endpoints — so `decl_of` must too.
                Elem::F(g) => match g.as_ref() {
                    Elem::B(s) => vec![self.sv_right(*s), self.sv_left(*s)],
                    Elem::S(b) => vec![Some(b.sigma)],
                    Elem::D(sc, sp, _) => vec![Some(*sp), Some(*sc)],
                    _ => vec![],
                },
                Elem::O(_, _) => vec![],
                Elem::B(s) => vec![self.sv_left(*s), self.sv_right(*s)],
                Elem::S(b) => vec![Some(b.sigma)],
                Elem::D(sc, sp, _) => vec![Some(*sc), Some(*sp)],
            };
            for v in vals.into_iter().flatten() {
                match self.vals.get(v) {
                    Val::Adt(u, _) => t = Some(*u),
                    Val::Cons(u, k, _, _) => {
                        t = Some(*u);
                        n = Some(*k);
                    }
                    _ => {}
                }
            }
        }
        (t, n)
    }

    /// `_header`: the `adt ≤ adt` derivation every ADT rule carries.
    /// Python lines 1276-1288.
    pub fn header(&mut self, e: &Elem) -> Res<Elem> {
        match e {
            // ⚠ `Gen.asAdtArg?` is `| .flip g => (asAdtArg? g).map AdtArgG.flip`
            // — descend under the flip and re-wrap.  Until §41 this raised, so a
            // flip-carrying chain aborted the whole trial instead of descending,
            // and `bsplcF` fell from 48 000 completed to **0**.
            Elem::F(g) => {
                let inner = self.header(g)?;
                return Ok(Elem::F(Rc::new(inner)));
            }
            Elem::O(_, _) => return Err(Err::Bug("header on Gen.both".into())),
            Elem::B(s) => {
                if self.erule(e) == Some(Rule::Adt) {
                    Ok(e.clone())
                } else {
                    let k = self.sv_kid(*s, 0)?;
                    Ok(Elem::B(k))
                }
            }
            Elem::S(b) => {
                let s = self.fold_of(b.sigma)?;
                Ok(block(
                    s,
                    b.pbar,
                    b.pol,
                    b.td.clone(),
                    b.ts.clone(),
                    b.ts2.clone(),
                    Some(b.cpol),
                ))
            }
            Elem::D(sc, sp, p) => {
                let a = self.fold_of(*sc)?;
                let b = self.fold_of(*sp)?;
                Ok(Elem::D(a, b, *p))
            }
        }
    }

    /// `("adt", v[1], v[3]) if v[0] == "cons" else v`.
    fn fold_of(&mut self, v: ValId) -> Res<ValId> {
        if let Val::Cons(t, _, args, _) = self.vals.get(v).clone() {
            Ok(self.adt(t, args))
        } else {
            Ok(v)
        }
    }

    /// `_field`: the element's contribution to the chain for field `k`.
    /// Python lines 1291-1327.
    pub fn field(&mut self, e: &Elem, td: &Rc<Decl>, n: usize, k: usize) -> Res<Elem> {
        match e {
            // ⚠ `Gen.asAdtField?` is `| .flip g => (asAdtField? g).map AdtFieldsG.flip`
            // (`Step/Fields.lean:2238`) — descend under the flip and re-wrap.
            Elem::F(g) => {
                let inner = self.field(g, td, n, k)?;
                return Ok(Elem::F(Rc::new(inner)));
            }
            Elem::O(_, _) => return Err(Err::Bug("field on Gen.both".into())),
            Elem::B(s) => {
                if self.erule(e) == Some(Rule::Adt) {
                    if self.epol(e) != COV {
                        // a block over a declared *field* type can only be built
                        // at `covariant` (§43)
                        self.note("GC", format!("('field-block', {})", self.epol(e)));
                        return Err(Err::Unhandled(
                            "field block at non-covariant polarity".into(),
                        ));
                    }
                    let fwd = self
                        .sv(*s)
                        .fwd
                        .ok_or_else(|| Err::Bug("field: adt element with no fwd".into()))?;
                    let fam = self.fam_of_kids(fwd)?;
                    self.tag_family(fam);
                    let ctor = idx(&td.ctors, n, "field: ctor")?;
                    let ft = *idx(ctor, k, "field: field")?;
                    bump(&mut self.stats.born, self.vals.tag(ft).py().to_string());
                    self.cov_hit("block birth");
                    let lft = self
                        .sv_left(*s)
                        .ok_or_else(|| Err::Bug("field: no left".into()))?;
                    let rgt = self
                        .sv_right(*s)
                        .ok_or_else(|| Err::Bug("field: no right".into()))?;
                    let ts = self.args_of(lft)?;
                    let ts2 = self.args_of(rgt)?;
                    return Ok(block(
                        ft,
                        fam,
                        COV,
                        td.clone(),
                        Some(Rc::new(ts)),
                        Some(Rc::new(ts2)),
                        None,
                    ));
                }
                let kk = self.sv_kid(*s, k + 1)?;
                Ok(Elem::B(kk))
            }
            Elem::S(b) => {
                let b = b.clone();
                if let Val::Cons(_, _, _, fs) = self.vals.get(b.sigma).clone() {
                    // `WfVariance-Cons` checks the fields at the same polarity
                    let f = *idx(&fs, k, "field: cons field")?;
                    return Ok(block(
                        f,
                        b.pbar,
                        b.pol,
                        b.td.clone(),
                        b.ts.clone(),
                        b.ts2.clone(),
                        Some(b.cpol),
                    ));
                }
                // promotion: the declared field type of the inner declaration,
                // at this block's own arguments; `p.compose covariant = p`
                let (uname, uargs) = match self.vals.get(b.sigma).clone() {
                    Val::Adt(t, xs) => (t, xs),
                    _ => return Err(Err::Bug("field: block sigma is not adt/cons".into())),
                };
                let ud = self.decls.get(uname)?.clone();
                let ctor = idx(&ud.ctors, n, "field: inner ctor")?;
                let ft = *idx(ctor, k, "field: inner field")?;
                let s2 = self.subst_decl(&ud, &uargs, ft);
                self.cov_hit("promotion");
                Ok(block(
                    s2,
                    b.pbar,
                    b.pol,
                    b.td.clone(),
                    b.ts.clone(),
                    b.ts2.clone(),
                    Some(b.cpol),
                ))
            }
            Elem::D(sc, sp, p) => {
                let fc = self.field_of_decl_val(*sc, td, n, k)?;
                let fp = self.field_of_decl_val(*sp, td, n, k)?;
                Ok(Elem::D(fc, fp, *p))
            }
        }
    }

    pub fn field_of_decl_val(&mut self, v: ValId, td: &Rc<Decl>, n: usize, k: usize) -> Res<ValId> {
        match self.vals.get(v).clone() {
            Val::Cons(_, _, _, fs) => Ok(*idx(&fs, k, "field: d cons field")?),
            Val::Adt(t, args) => {
                let ud = self.decls.get(t)?.clone();
                let ctor = idx(&td.ctors, n, "field: d ctor")?;
                let ft = *idx(ctor, k, "field: d field")?;
                Ok(self.subst_decl(&ud, &args, ft))
            }
            _ => Err(Err::Bug("field: declSub end is not adt/cons".into())),
        }
    }

    /// `lft[2] if lft[0] == "adt" else lft[3]` — the argument list of an `adt`
    /// or a `cons`.
    fn args_of(&self, v: ValId) -> Res<Vec<ValId>> {
        match self.vals.get(v) {
            Val::Adt(_, xs) => Ok(xs.clone()),
            Val::Cons(_, _, xs, _) => Ok(xs.clone()),
            _ => Err(Err::Bug("args_of: not adt/cons".into())),
        }
    }

    /// `_left_end` — Python lines 2390-2402.
    pub fn left_end(&mut self, e: &Elem) -> Option<ValId> {
        match e {
            Elem::O(g, _) => {
                let g = g.clone();
                self.left_end(&g)
            }
            Elem::F(x) => {
                let x = x.clone();
                self.right_end(&x)
            }
            Elem::B(s) => self.sv_left(*s),
            Elem::S(b) => {
                let b = b.clone();
                b.ts
                    .as_ref()
                    .map(|ts| self.subst_decl(&b.td, ts, b.sigma))
            }
            Elem::D(_, _, _) => None,
        }
    }

    /// `_right_end` — Python lines 2405-2412.
    pub fn right_end(&mut self, e: &Elem) -> Option<ValId> {
        match e {
            Elem::O(g, _) => {
                let g = g.clone();
                self.right_end(&g)
            }
            Elem::F(x) => {
                let x = x.clone();
                self.left_end(&x)
            }
            Elem::B(s) => self.sv_right(*s),
            Elem::S(b) => {
                let b = b.clone();
                b.ts2
                    .as_ref()
                    .map(|ts| self.subst_decl(&b.td, ts, b.sigma))
            }
            Elem::D(_, _, _) => None,
        }
    }
}
