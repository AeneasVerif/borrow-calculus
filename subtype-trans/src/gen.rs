//! The generator.
//!
//! Port of `genchain_model_v2.py` lines 1533-2000 (`make_decls`,
//! `random_decl_type`, `random_type`, `gen_forget`, `_arg_premise`,
//! `_invariant_partner`, `_move_struct`, `_sv_for`, `grow_to`, `grow`,
//! `_grow_struct`, `shrink`, `_shrink_struct`) and 2287-2360 (`_premise_step`,
//! `_decl_set`, `_block_chain`, `random_block_state`, `random_fg_state`).

use std::rc::Rc;

use crate::ctx::{bump, Ctx};
use crate::deriv::*;
use crate::elem::{block, Elem};
use crate::err::{idx, Err, Res};
use crate::measure::State;
use crate::rng::Rng;
use crate::value::*;

#[derive(Clone, Copy, PartialEq)]
enum DT {
    Var,
    Lit,
    Box,
    Tuple,
    MutB,
    MutL,
    ShrL,
    Adt,
}

/// `random_decl_type`'s choice list — note `"adt"` appears **twice**
/// (Python line 1600).
const DECL_CHOICES: [DT; 9] = [
    DT::Var,
    DT::Lit,
    DT::Box,
    DT::Tuple,
    DT::MutB,
    DT::MutL,
    DT::ShrL,
    DT::Adt,
    DT::Adt,
];

#[derive(Clone, Copy, PartialEq)]
enum VT {
    Lit,
    Box,
    Tuple,
    MutB,
    MutL,
    ShrL,
    ShrB,
    Adt,
    Cons,
}

const TYPE_CHOICES: [VT; 9] = [
    VT::Lit,
    VT::Box,
    VT::Tuple,
    VT::MutB,
    VT::MutL,
    VT::ShrL,
    VT::ShrB,
    VT::Adt,
    VT::Cons,
];

#[derive(Clone, Copy, PartialEq, Debug)]
enum GC {
    Refl,
    Same,
    LoanR,
    ShrLoanR,
    BotR,
    DeadB,
    DeadL,
    Struct,
    BotL,
}

impl Ctx {
    // -----------------------------------------------------------------------
    // Declarations
    // -----------------------------------------------------------------------

    /// `make_decls` — Python lines 1533-1590.
    pub fn make_decls(&mut self, rng: &mut Rng, count: usize, depth: i32, stress: bool) -> Res<()> {
        self.decls.clear();
        if stress {
            self.install_stress()?;
            let names: Vec<NameId> = self.decls.order.clone();
            for n in names {
                let vs = self.decls.get(n)?.variances.borrow().clone();
                for v in vs {
                    bump(&mut self.stats.decl, v.to_string());
                }
            }
            return Ok(());
        }
        for i in 0..count {
            let name = self.names.id(&format!("T{i}"));
            let tvs: Vec<NameId> = if i % 2 == 0 {
                vec![self.n_a0]
            } else {
                vec![self.n_a0, self.n_a1]
            };
            let nctor = rng.randint(1, 2);
            let mut ctor = Vec::with_capacity(nctor);
            for _ in 0..nctor {
                ctor.push(self.random_decl_type(rng, &tvs, depth)?);
            }
            let d = self.install(name, tvs, vec![ctor])?;
            let vs = d.variances.borrow().clone();
            for v in vs {
                bump(&mut self.stats.decl, v.to_string());
            }
        }
        Ok(())
    }

    /// The `stress` configuration of §48: a declaration whose field type is an
    /// ADT with a *contravariant* parameter.  Python lines 1546-1566.
    fn install_stress(&mut self) -> Res<()> {
        let (a0, lit) = (self.n_a0, self.lit());
        let va0 = self.var(a0);
        // `a0` occurs on the promise side of a mutable borrow, so it is
        // contravariant.
        let body = self.mutb(va0, lit);
        let tc = self.names.id("Tc");
        self.install(tc, vec![a0], vec![vec![body]])?;
        // a field type that is an ADT at that contravariant parameter
        let f1 = self.adt(tc, vec![va0]);
        let tw = self.names.id("Tw");
        self.install(tw, vec![a0], vec![vec![f1]])?;
        // and one more layer, so that a chain of `Tw`s can be reached
        let f2 = self.adt(tw, vec![va0]);
        let ts = self.names.id("Ts");
        self.install(ts, vec![a0], vec![vec![f2]])?;
        Ok(())
    }

    /// `random_decl_type` — Python lines 1593-1614.
    pub fn random_decl_type(&mut self, rng: &mut Rng, tvs: &[NameId], depth: i32) -> Res<ValId> {
        if depth <= 0 {
            let n = *rng.choice(tvs);
            return Ok(self.var(n));
        }
        let t = *rng.choice(&DECL_CHOICES);
        match t {
            DT::Var => {
                let n = *rng.choice(tvs);
                Ok(self.var(n))
            }
            DT::Lit => Ok(self.lit()),
            DT::Box | DT::MutL | DT::ShrL => {
                let a = self.random_decl_type(rng, tvs, depth - 1)?;
                Ok(match t {
                    DT::Box => self.vbox(a),
                    DT::MutL => self.mutl(a),
                    _ => self.shrl(a),
                })
            }
            DT::Tuple => {
                let n = rng.randint(1, 2);
                let mut xs = Vec::with_capacity(n);
                for _ in 0..n {
                    xs.push(self.random_decl_type(rng, tvs, depth - 1)?);
                }
                Ok(self.tuple(xs))
            }
            DT::MutB => {
                let p = self.random_decl_type(rng, tvs, depth - 1)?;
                let c = self.random_decl_type(rng, tvs, depth - 1)?;
                Ok(self.mutb(p, c))
            }
            DT::Adt => {
                if self.decls.is_empty() {
                    let n = *rng.choice(tvs);
                    return Ok(self.var(n));
                }
                let u = *rng.choice(&self.decls.order.clone());
                let arity = self.decls.get(u)?.tyvars.len();
                let mut xs = Vec::with_capacity(arity);
                for _ in 0..arity {
                    xs.push(self.random_decl_type(rng, tvs, depth - 1)?);
                }
                Ok(self.adt(u, xs))
            }
        }
    }

    /// `random_type` — Python lines 1617-1634.
    pub fn random_type(&mut self, rng: &mut Rng, depth: i32) -> Res<ValId> {
        if depth <= 0 || self.decls.is_empty() {
            return Ok(self.lit());
        }
        let t = *rng.choice(&TYPE_CHOICES);
        match t {
            VT::Lit => Ok(self.lit()),
            VT::Box | VT::MutL | VT::ShrL | VT::ShrB => {
                let a = self.random_type(rng, depth - 1)?;
                Ok(match t {
                    VT::Box => self.vbox(a),
                    VT::MutL => self.mutl(a),
                    VT::ShrL => self.shrl(a),
                    _ => self.shrb(a),
                })
            }
            VT::Tuple => {
                let n = rng.randint(1, 2);
                let mut xs = Vec::with_capacity(n);
                for _ in 0..n {
                    xs.push(self.random_type(rng, depth - 1)?);
                }
                Ok(self.tuple(xs))
            }
            VT::MutB => {
                let c = self.random_type(rng, depth - 1)?;
                Ok(self.mutb(c, c))
            }
            VT::Adt | VT::Cons => {
                let tn = *rng.choice(&self.decls.order.clone());
                let arity = self.decls.get(tn)?.tyvars.len();
                let mut s = Vec::with_capacity(arity);
                for _ in 0..arity {
                    s.push(self.random_type(rng, depth - 1)?);
                }
                if t == VT::Adt {
                    Ok(self.adt(tn, s))
                } else {
                    let fs = self.field_types(tn, 0, &s)?;
                    Ok(self.cons(tn, 0, s, fs))
                }
            }
        }
    }

    /// `gen_forget` — Python lines 1637-1663.
    pub fn gen_forget(&mut self, rng: &mut Rng, v: ValId) -> Res<DId> {
        Ok(match self.vals.get(v).clone() {
            Val::Lit => self.d0(Rule::FLit, Some(v), None),
            Val::Var(_) => self.d0(Rule::FVar, Some(v), None),
            Val::Bot(_) => self.d0(Rule::FBot, Some(v), None),
            Val::ShrB(_) => self.d0(Rule::FShrBorrow, Some(v), None),
            Val::Box(a) => {
                let k = self.gen_forget(rng, a)?;
                self.mk_d(Rule::FBox, Some(v), None, vec![Kid::D(k)])
            }
            Val::MutL(a) => {
                let k = self.gen_forget(rng, a)?;
                self.mk_d(Rule::FMutLoan, Some(v), None, vec![Kid::D(k)])
            }
            Val::ShrL(a) => {
                let k = self.gen_forget(rng, a)?;
                self.mk_d(Rule::FShrLoan, Some(v), None, vec![Kid::D(k)])
            }
            Val::Tuple(xs) => {
                let mut ks = Vec::with_capacity(xs.len());
                for x in xs {
                    let k = self.gen_forget(rng, x)?;
                    ks.push(Kid::D(k));
                }
                self.mk_d(Rule::FTuple, Some(v), None, ks)
            }
            Val::MutB(p, c) => {
                let a = self.grow_to(rng, c, p, 1)?;
                let b = self.gen_forget(rng, c)?;
                self.mk_d(Rule::FMutBorrow, Some(v), None, vec![Kid::D(a), Kid::D(b)])
            }
            Val::Adt(_, xs) => {
                let mut ks = Vec::with_capacity(xs.len());
                for x in xs {
                    let k = self.gen_forget(rng, x)?;
                    ks.push(Kid::D(k));
                }
                self.mk_d(Rule::FAdt, Some(v), None, ks)
            }
            Val::Cons(_, _, _, fs) => {
                let mut ks = Vec::with_capacity(fs.len());
                for x in fs {
                    let k = self.gen_forget(rng, x)?;
                    ks.push(Kid::D(k));
                }
                self.mk_d(Rule::FCons, Some(v), None, ks)
            }
        })
    }

    /// `_invariant_partner` — Python lines 1697-1703.
    fn invariant_partner(&mut self, x: ValId) -> Res<ValId> {
        match self.vals.get(x).clone() {
            Val::Cons(t, 0, args, _) if self.decls.get(t)?.ctors.len() == 1 => {
                Ok(self.adt(t, args))
            }
            Val::Adt(t, args) if self.decls.get(t)?.ctors.len() == 1 => {
                let fs = self.field_types(t, 0, &args)?;
                Ok(self.cons(t, 0, args, fs))
            }
            _ => Ok(x),
        }
    }

    /// `_move_struct` — Python lines 1706-1714.
    fn move_struct(&mut self, rng: &mut Rng, x: ValId, depth: i32, up: bool) -> Res<(DId, ValId)> {
        if depth <= 0 {
            return Ok((self.d0(Rule::Refl, Some(x), Some(x)), x));
        }
        let y = if rng.unit() < 0.4 {
            self.invariant_partner(x)?
        } else {
            x
        };
        if y == x {
            return Ok((self.d0(Rule::Refl, Some(x), Some(x)), x));
        }
        if up {
            Ok((self.grow_to(rng, x, y, depth)?, y))
        } else {
            Ok((self.grow_to(rng, y, x, depth)?, y))
        }
    }

    /// `_arg_premise` — Python lines 1666-1694.
    pub fn arg_premise(
        &mut self,
        rng: &mut Rng,
        x: ValId,
        variance: i8,
        depth: i32,
        forward: bool,
    ) -> Res<(SvId, ValId)> {
        if variance == INV {
            let y = self.invariant_partner(x)?;
            if y == x {
                let a = self.d0(Rule::Refl, Some(x), Some(x));
                let b = self.d0(Rule::Refl, Some(x), Some(x));
                return Ok((self.mk_sv(INV, Some(a), Some(b))?, x));
            }
            if forward {
                let f = self.grow_to(rng, x, y, depth)?;
                let b = self.grow_to(rng, y, x, depth)?;
                return Ok((self.mk_sv(INV, Some(f), Some(b))?, y));
            }
            let f = self.grow_to(rng, y, x, depth)?;
            let b = self.grow_to(rng, x, y, depth)?;
            return Ok((self.mk_sv(INV, Some(f), Some(b))?, y));
        }
        let up = (variance == COV) == forward;
        let (d, y) = self.move_struct(rng, x, depth, up)?;
        if variance == COV {
            Ok((self.mk_sv(COV, Some(d), None)?, y))
        } else {
            Ok((self.mk_sv(CON, None, Some(d))?, y))
        }
    }

    /// `_sv_for` — Python lines 1717-1727.
    fn sv_for(&mut self, rng: &mut Rng, variance: i8, a: ValId, b: ValId, depth: i32) -> Res<SvId> {
        if variance == COV {
            let d = self.grow_to(rng, a, b, depth)?;
            return self.mk_sv(COV, Some(d), None);
        }
        if variance == CON {
            let d = self.grow_to(rng, b, a, depth)?;
            return self.mk_sv(CON, None, Some(d));
        }
        let f = self.grow_to(rng, a, b, depth)?;
        let g = self.grow_to(rng, b, a, depth)?;
        self.mk_sv(INV, Some(f), Some(g))
    }

    /// `grow_to`: a derivation `a ≤ b`, built structurally when the shapes
    /// allow it.  Python lines 1730-1783.
    pub fn grow_to(&mut self, rng: &mut Rng, a: ValId, b: ValId, depth: i32) -> Res<DId> {
        if a == b {
            return Ok(self.d0(Rule::Refl, Some(a), Some(b)));
        }
        let (va, vb) = (self.vals.get(a).clone(), self.vals.get(b).clone());
        if let (Val::Cons(ta, _, aargs, afs), Val::Adt(tb, bargs)) = (&va, &vb) {
            if ta == tb && aargs == bargs {
                let td = self.decls.get(*ta)?.clone();
                let hdr_a = self.adt(*ta, aargs.clone());
                let mut ps = Vec::with_capacity(aargs.len());
                for j in 0..aargs.len() {
                    let v = td.variance(j)?;
                    let sv = self.sv_for(rng, v, aargs[j], bargs[j], 0)?;
                    ps.push(Kid::Sv(sv));
                }
                let hdr = self.mk_d(Rule::Adt, Some(hdr_a), Some(b), ps);
                let mut kids = vec![Kid::D(hdr)];
                for &x in afs {
                    let r = self.d0(Rule::Refl, Some(x), Some(x));
                    kids.push(Kid::D(r));
                }
                return Ok(self.mk_d(Rule::ConsAdt, Some(a), Some(b), kids));
            }
        }
        if let (Val::Adt(ta, aargs), Val::Cons(tb, 0, bargs, bfs)) = (&va, &vb) {
            if ta == tb && aargs == bargs {
                let td = self.decls.get(*ta)?.clone();
                let hdr_b = self.adt(*tb, bargs.clone());
                let mut ps = Vec::with_capacity(aargs.len());
                for j in 0..aargs.len() {
                    let v = td.variance(j)?;
                    let sv = self.sv_for(rng, v, aargs[j], bargs[j], 0)?;
                    ps.push(Kid::Sv(sv));
                }
                let hdr = self.mk_d(Rule::Adt, Some(a), Some(hdr_b), ps);
                let mut kids = vec![Kid::D(hdr)];
                for &x in bfs {
                    let r = self.d0(Rule::Refl, Some(x), Some(x));
                    kids.push(Kid::D(r));
                }
                return Ok(self.mk_d(Rule::AdtStruct, Some(a), Some(b), kids));
            }
        }
        if va.tag() != vb.tag() {
            return Err(Err::NotComposable("grow_to: shapes do not match"));
        }
        match (&va, &vb) {
            (Val::Box(x), Val::Box(y)) => {
                let k = self.grow_to(rng, *x, *y, depth)?;
                Ok(self.mk_d(Rule::Box, Some(a), Some(b), vec![Kid::D(k)]))
            }
            (Val::MutL(x), Val::MutL(y)) => {
                let k = self.grow_to(rng, *x, *y, depth)?;
                Ok(self.mk_d(Rule::MutLoan, Some(a), Some(b), vec![Kid::D(k)]))
            }
            (Val::ShrL(x), Val::ShrL(y)) => {
                let k = self.grow_to(rng, *x, *y, depth)?;
                Ok(self.mk_d(Rule::ShrLoan, Some(a), Some(b), vec![Kid::D(k)]))
            }
            (Val::ShrB(_), Val::ShrB(_)) => Ok(self.d0(Rule::ShrBorrow, Some(a), Some(b))),
            (Val::Bot(_), Val::Bot(_)) => {
                Err(Err::NotComposable("grow_to: two distinct bottoms"))
            }
            (Val::Tuple(xs), Val::Tuple(ys)) if xs.len() == ys.len() => {
                let (xs, ys) = (xs.clone(), ys.clone());
                let mut kids = Vec::with_capacity(xs.len());
                for i in 0..xs.len() {
                    let k = self.grow_to(rng, xs[i], ys[i], depth)?;
                    kids.push(Kid::D(k));
                }
                Ok(self.mk_d(Rule::Tuple, Some(a), Some(b), kids))
            }
            (Val::MutB(ap, ac), Val::MutB(bp, bc)) => {
                let (ap, ac, bp, bc) = (*ap, *ac, *bp, *bc);
                let k0 = self.grow_to(rng, bp, ap, depth)?;
                let k1 = self.grow_to(rng, ac, bc, depth)?;
                Ok(self.mk_d(
                    Rule::MutBorrow,
                    Some(a),
                    Some(b),
                    vec![Kid::D(k0), Kid::D(k1)],
                ))
            }
            (Val::Adt(ta, aargs), Val::Adt(tb, bargs))
                if ta == tb && aargs.len() == bargs.len() =>
            {
                let td = self.decls.get(*ta)?.clone();
                let (aargs, bargs) = (aargs.clone(), bargs.clone());
                let mut ps = Vec::with_capacity(aargs.len());
                for j in 0..aargs.len() {
                    let v = td.variance(j)?;
                    let sv = self.sv_for(rng, v, aargs[j], bargs[j], depth - 1)?;
                    ps.push(Kid::Sv(sv));
                }
                Ok(self.mk_d(Rule::Adt, Some(a), Some(b), ps))
            }
            (Val::Cons(ta, na, aargs, afs), Val::Cons(tb, nb, bargs, bfs))
                if ta == tb && na == nb =>
            {
                let td = self.decls.get(*ta)?.clone();
                let (aargs, bargs) = (aargs.clone(), bargs.clone());
                let (afs, bfs) = (afs.clone(), bfs.clone());
                let ha = self.adt(*ta, aargs.clone());
                let hb = self.adt(*tb, bargs.clone());
                let mut ps = Vec::with_capacity(aargs.len());
                for j in 0..aargs.len() {
                    let v = td.variance(j)?;
                    let sv = self.sv_for(rng, v, aargs[j], bargs[j], depth - 1)?;
                    ps.push(Kid::Sv(sv));
                }
                let hdr = self.mk_d(Rule::Adt, Some(ha), Some(hb), ps);
                let mut kids = vec![Kid::D(hdr)];
                for i in 0..afs.len().min(bfs.len()) {
                    let k = self.grow_to(rng, afs[i], bfs[i], depth)?;
                    kids.push(Kid::D(k));
                }
                Ok(self.mk_d(Rule::Cons, Some(a), Some(b), kids))
            }
            _ => Err(Err::NotComposable("grow_to: no rule relates these values")),
        }
    }

    /// `grow`: `(d, w)` with `d : v ≤ w`.  Python lines 1786-1820.
    pub fn grow(&mut self, rng: &mut Rng, v: ValId, depth: i32) -> Res<(DId, ValId)> {
        if depth <= 0 {
            return Ok((self.d0(Rule::Refl, Some(v), Some(v)), v));
        }
        let mut choices = vec![GC::Refl, GC::Same, GC::LoanR, GC::ShrLoanR, GC::BotR, GC::DeadB];
        let tag = self.vals.tag(v);
        if matches!(
            tag,
            Tag::Box | Tag::MutL | Tag::ShrL | Tag::Tuple | Tag::MutB | Tag::Adt | Tag::Cons
        ) {
            choices.extend([GC::Struct, GC::Struct, GC::Struct]);
        }
        if matches!(tag, Tag::MutL | Tag::ShrL) {
            choices.push(GC::DeadL);
        }
        let c = *rng.choice(&choices);
        match c {
            GC::Refl => Ok((self.d0(Rule::Refl, Some(v), Some(v)), v)),
            GC::Same => {
                let (d, w) = self.grow(rng, v, depth - 1)?;
                let mw = self.mutl(w);
                Ok((
                    self.mk_d(Rule::MutLoanSame, Some(v), Some(mw), vec![Kid::D(d)]),
                    mw,
                ))
            }
            GC::LoanR => {
                let (d, w) = self.grow(rng, v, depth - 1)?;
                let f = self.gen_forget(rng, v)?;
                let mw = self.mutl(w);
                Ok((
                    self.mk_d(
                        Rule::MutLoanRight,
                        Some(v),
                        Some(mw),
                        vec![Kid::D(d), Kid::D(f)],
                    ),
                    mw,
                ))
            }
            GC::ShrLoanR => {
                let (d, w) = self.grow(rng, v, depth - 1)?;
                let sw = self.shrl(w);
                Ok((
                    self.mk_d(Rule::ShrLoanRight, Some(v), Some(sw), vec![Kid::D(d)]),
                    sw,
                ))
            }
            GC::BotR => {
                let w = self.bot(v);
                let f = self.gen_forget(rng, v)?;
                Ok((
                    self.mk_d(Rule::Bot, Some(v), Some(w), vec![Kid::D(f)]),
                    w,
                ))
            }
            GC::DeadB => {
                let is_mutb = rng.unit() < 0.5;
                let w = if is_mutb { self.mutb(v, v) } else { self.shrb(v) };
                let rule = if is_mutb {
                    Rule::MutBorrowDeadRight
                } else {
                    Rule::ShrBorrowDeadRight
                };
                let f = self.gen_forget(rng, v)?;
                Ok((self.mk_d(rule, Some(v), Some(w), vec![Kid::D(f)]), w))
            }
            GC::DeadL => {
                let inner = self.component(v, tag, 0)?;
                let (d, w) = self.grow(rng, inner, depth - 1)?;
                let rule = if tag == Tag::MutL {
                    Rule::MutLoanDeadLeft
                } else {
                    Rule::ShrLoanDeadLeft
                };
                Ok((self.mk_d(rule, Some(v), Some(w), vec![Kid::D(d)]), w))
            }
            GC::Struct => self.grow_struct(rng, v, depth),
            GC::BotL => unreachable!("botL is a `shrink` choice"),
        }
    }

    /// `_grow_struct` — Python lines 1823-1877.
    fn grow_struct(&mut self, rng: &mut Rng, v: ValId, depth: i32) -> Res<(DId, ValId)> {
        match self.vals.get(v).clone() {
            Val::Box(x) | Val::MutL(x) | Val::ShrL(x) => {
                let tag = self.vals.tag(v);
                let rule = match tag {
                    Tag::Box => Rule::Box,
                    Tag::MutL => Rule::MutLoan,
                    _ => Rule::ShrLoan,
                };
                let (d, w) = self.grow(rng, x, depth - 1)?;
                let ww = self.wrap1(tag, w);
                Ok((self.mk_d(rule, Some(v), Some(ww), vec![Kid::D(d)]), ww))
            }
            Val::Tuple(xs) => {
                let mut ds = Vec::with_capacity(xs.len());
                let mut ws = Vec::with_capacity(xs.len());
                for x in xs {
                    let (d, w) = self.grow(rng, x, depth - 1)?;
                    ds.push(Kid::D(d));
                    ws.push(w);
                }
                let wv = self.tuple(ws);
                Ok((self.mk_d(Rule::Tuple, Some(v), Some(wv), ds), wv))
            }
            Val::MutB(p, c) => {
                let (dp, wp) = self.shrink(rng, p, depth - 1)?;
                let (dc, wc) = self.grow(rng, c, depth - 1)?;
                let w = self.mutb(wp, wc);
                Ok((
                    self.mk_d(
                        Rule::MutBorrow,
                        Some(v),
                        Some(w),
                        vec![Kid::D(dp), Kid::D(dc)],
                    ),
                    w,
                ))
            }
            Val::Adt(t, s) => {
                let td = self.decls.get(t)?.clone();
                let mut s2 = Vec::with_capacity(s.len());
                let mut ps = Vec::with_capacity(s.len());
                for (j, &x) in s.iter().enumerate() {
                    let vv = td.variance(j)?;
                    let (sv, y) = self.arg_premise(rng, x, vv, depth - 1, true)?;
                    s2.push(y);
                    ps.push(Kid::Sv(sv));
                }
                let w = self.adt(t, s2.clone());
                let hdr = self.mk_d(Rule::Adt, Some(v), Some(w), ps);
                if td.ctors.len() == 1 && rng.unit() < 0.5 {
                    // `Subtype-Adt-Struct` computes `τf` at the **left**
                    // arguments and demands `τf[k] ≤ υs[k]`.
                    let left = self.field_types(t, 0, &s)?;
                    let flds = self.field_types(t, 0, &s2)?;
                    let target = self.cons(t, 0, s2.clone(), flds.clone());
                    let mut kids = vec![Kid::D(hdr)];
                    for i in 0..left.len().min(flds.len()) {
                        let k = self.grow_to(rng, left[i], flds[i], depth - 1)?;
                        kids.push(Kid::D(k));
                    }
                    return Ok((
                        self.mk_d(Rule::AdtStruct, Some(v), Some(target), kids),
                        target,
                    ));
                }
                Ok((hdr, w))
            }
            Val::Cons(t, n, s, f) => {
                let td = self.decls.get(t)?.clone();
                let mut s2 = Vec::with_capacity(s.len());
                let mut ps = Vec::with_capacity(s.len());
                for (j, &x) in s.iter().enumerate() {
                    let vv = td.variance(j)?;
                    let (sv, y) = self.arg_premise(rng, x, vv, depth - 1, true)?;
                    s2.push(y);
                    ps.push(Kid::Sv(sv));
                }
                let ha = self.adt(t, s.clone());
                let hb = self.adt(t, s2.clone());
                let hdr = self.mk_d(Rule::Adt, Some(ha), Some(hb), ps);
                let flds = self.field_types(t, n, &s2)?;
                if rng.unit() < 0.5 && flds.len() == f.len() {
                    let target = self.adt(t, s2.clone());
                    let mut kids = vec![Kid::D(hdr)];
                    for i in 0..f.len().min(flds.len()) {
                        let k = self.grow_to(rng, f[i], flds[i], depth - 1)?;
                        kids.push(Kid::D(k));
                    }
                    return Ok((
                        self.mk_d(Rule::ConsAdt, Some(v), Some(target), kids),
                        target,
                    ));
                }
                let target = self.cons(t, n, s2, flds.clone());
                let mut kids = vec![Kid::D(hdr)];
                for i in 0..f.len().min(flds.len()) {
                    let k = self.grow_to(rng, f[i], flds[i], depth - 1)?;
                    kids.push(Kid::D(k));
                }
                Ok((self.mk_d(Rule::Cons, Some(v), Some(target), kids), target))
            }
            _ => Ok((self.d0(Rule::Refl, Some(v), Some(v)), v)),
        }
    }

    /// `shrink`: `(d, u)` with `d : u ≤ v`.  Python lines 1882-1925.
    pub fn shrink(&mut self, rng: &mut Rng, v: ValId, depth: i32) -> Res<(DId, ValId)> {
        if depth <= 0 {
            return Ok((self.d0(Rule::Refl, Some(v), Some(v)), v));
        }
        let mut choices = vec![GC::Refl];
        let tag = self.vals.tag(v);
        if tag == Tag::Bot {
            // `Subtype-Bot` concludes `u ≤ bot τ_b`, so it can only shrink
            // *into* a value that is already a `bot`.
            choices.push(GC::BotL);
        }
        if matches!(
            tag,
            Tag::Box | Tag::MutL | Tag::ShrL | Tag::Tuple | Tag::MutB | Tag::Adt | Tag::Cons
        ) {
            choices.extend([GC::Struct, GC::Struct, GC::Struct]);
        }
        if tag == Tag::MutL {
            choices.extend([GC::Same, GC::LoanR]);
        }
        if tag == Tag::ShrL {
            choices.push(GC::ShrLoanR);
        }
        if matches!(tag, Tag::MutB | Tag::ShrB) {
            choices.push(GC::DeadB);
        }
        let c = *rng.choice(&choices);
        match c {
            GC::Refl => Ok((self.d0(Rule::Refl, Some(v), Some(v)), v)),
            GC::BotL => {
                let u = self.lit();
                let f = self.gen_forget(rng, u)?;
                Ok((self.mk_d(Rule::Bot, Some(u), Some(v), vec![Kid::D(f)]), u))
            }
            GC::Same => {
                let inner = self.component(v, tag, 0)?;
                let (d, u) = self.shrink(rng, inner, depth - 1)?;
                Ok((
                    self.mk_d(Rule::MutLoanSame, Some(u), Some(v), vec![Kid::D(d)]),
                    u,
                ))
            }
            GC::LoanR => {
                let inner = self.component(v, tag, 0)?;
                let (d, u) = self.shrink(rng, inner, depth - 1)?;
                let f = self.gen_forget(rng, u)?;
                Ok((
                    self.mk_d(
                        Rule::MutLoanRight,
                        Some(u),
                        Some(v),
                        vec![Kid::D(d), Kid::D(f)],
                    ),
                    u,
                ))
            }
            GC::ShrLoanR => {
                let inner = self.component(v, tag, 0)?;
                let (d, u) = self.shrink(rng, inner, depth - 1)?;
                Ok((
                    self.mk_d(Rule::ShrLoanRight, Some(u), Some(v), vec![Kid::D(d)]),
                    u,
                ))
            }
            GC::DeadB => {
                let u = self.lit();
                let rule = if tag == Tag::MutB {
                    Rule::MutBorrowDeadRight
                } else {
                    Rule::ShrBorrowDeadRight
                };
                let f = self.gen_forget(rng, u)?;
                Ok((self.mk_d(rule, Some(u), Some(v), vec![Kid::D(f)]), u))
            }
            GC::Struct => self.shrink_struct(rng, v, depth),
            GC::BotR | GC::DeadL => unreachable!("not a `shrink` choice"),
        }
    }

    /// `_shrink_struct` — Python lines 1928-1980.
    fn shrink_struct(&mut self, rng: &mut Rng, v: ValId, depth: i32) -> Res<(DId, ValId)> {
        match self.vals.get(v).clone() {
            Val::Box(x) | Val::MutL(x) | Val::ShrL(x) => {
                let tag = self.vals.tag(v);
                let rule = match tag {
                    Tag::Box => Rule::Box,
                    Tag::MutL => Rule::MutLoan,
                    _ => Rule::ShrLoan,
                };
                let (d, u) = self.shrink(rng, x, depth - 1)?;
                let uu = self.wrap1(tag, u);
                Ok((self.mk_d(rule, Some(uu), Some(v), vec![Kid::D(d)]), uu))
            }
            Val::Tuple(xs) => {
                let mut ds = Vec::with_capacity(xs.len());
                let mut us = Vec::with_capacity(xs.len());
                for x in xs {
                    let (d, u) = self.shrink(rng, x, depth - 1)?;
                    ds.push(Kid::D(d));
                    us.push(u);
                }
                let uv = self.tuple(us);
                Ok((self.mk_d(Rule::Tuple, Some(uv), Some(v), ds), uv))
            }
            Val::MutB(p, c) => {
                let (dp, up) = self.grow(rng, p, depth - 1)?;
                let (dc, uc) = self.shrink(rng, c, depth - 1)?;
                let u = self.mutb(up, uc);
                Ok((
                    self.mk_d(
                        Rule::MutBorrow,
                        Some(u),
                        Some(v),
                        vec![Kid::D(dp), Kid::D(dc)],
                    ),
                    u,
                ))
            }
            Val::Adt(t, s) => {
                let td = self.decls.get(t)?.clone();
                let mut s2 = Vec::with_capacity(s.len());
                let mut ps = Vec::with_capacity(s.len());
                for (j, &x) in s.iter().enumerate() {
                    let vv = td.variance(j)?;
                    let (sv, y) = self.arg_premise(rng, x, vv, depth - 1, false)?;
                    s2.push(y);
                    ps.push(Kid::Sv(sv));
                }
                let ha = self.adt(t, s2.clone());
                let hdr = self.mk_d(Rule::Adt, Some(ha), Some(v), ps);
                if td.ctors.len() == 1 && rng.unit() < 0.5 {
                    let flds = self.field_types(t, 0, &s2)?;
                    let u = self.cons(t, 0, s2.clone(), flds.clone());
                    let tgt = self.field_types(t, 0, &s)?;
                    if flds.len() == tgt.len() {
                        let mut kids = vec![Kid::D(hdr)];
                        for i in 0..flds.len() {
                            let k = self.grow_to(rng, flds[i], tgt[i], depth - 1)?;
                            kids.push(Kid::D(k));
                        }
                        return Ok((self.mk_d(Rule::ConsAdt, Some(u), Some(v), kids), u));
                    }
                }
                Ok((hdr, ha))
            }
            Val::Cons(t, n, s, f) => {
                let td = self.decls.get(t)?.clone();
                let mut s2 = Vec::with_capacity(s.len());
                let mut ps = Vec::with_capacity(s.len());
                for (j, &x) in s.iter().enumerate() {
                    let vv = td.variance(j)?;
                    let (sv, y) = self.arg_premise(rng, x, vv, depth - 1, false)?;
                    s2.push(y);
                    ps.push(Kid::Sv(sv));
                }
                let ha = self.adt(t, s2.clone());
                let hb = self.adt(t, s.clone());
                let hdr = self.mk_d(Rule::Adt, Some(ha), Some(hb), ps);
                if n == 0 && td.ctors.len() == 1 && rng.unit() < 0.5 {
                    let u = self.adt(t, s2.clone());
                    let left = self.field_types(t, 0, &s2)?;
                    let mut kids = vec![Kid::D(hdr)];
                    for i in 0..left.len().min(f.len()) {
                        let k = self.grow_to(rng, left[i], f[i], depth - 1)?;
                        kids.push(Kid::D(k));
                    }
                    return Ok((self.mk_d(Rule::AdtStruct, Some(u), Some(v), kids), u));
                }
                let flds = self.field_types(t, n, &s2)?;
                let u = self.cons(t, n, s2, flds.clone());
                let mut kids = vec![Kid::D(hdr)];
                for i in 0..flds.len().min(f.len()) {
                    let k = self.grow_to(rng, flds[i], f[i], depth - 1)?;
                    kids.push(Kid::D(k));
                }
                Ok((self.mk_d(Rule::Cons, Some(u), Some(v), kids), u))
            }
            _ => Ok((self.d0(Rule::Refl, Some(v), Some(v)), v)),
        }
    }

    // -----------------------------------------------------------------------
    // The block generators — Python lines 2287-2360
    // -----------------------------------------------------------------------

    /// `_premise_step` — draws on the **full** rule set through `grow`/`shrink`.
    fn premise_step(
        &mut self,
        rng: &mut Rng,
        x: ValId,
        variance: i8,
        depth: i32,
    ) -> Res<(SvId, ValId)> {
        if variance == INV {
            let y = self.invariant_partner(x)?;
            if y == x {
                let a = self.d0(Rule::Refl, Some(x), Some(x));
                let b = self.d0(Rule::Refl, Some(x), Some(x));
                return Ok((self.mk_sv(INV, Some(a), Some(b))?, x));
            }
            let f = self.grow_to(rng, x, y, depth)?;
            let g = self.grow_to(rng, y, x, depth)?;
            return Ok((self.mk_sv(INV, Some(f), Some(g))?, y));
        }
        if variance == COV {
            let (d, y) = self.grow(rng, x, depth)?;
            return Ok((self.mk_sv(COV, Some(d), None)?, y));
        }
        let (d, y) = self.shrink(rng, x, depth)?;
        Ok((self.mk_sv(CON, None, Some(d))?, y))
    }

    /// `_decl_set`: a nullary declaration plus three parameterised ones
    /// covering all three variances.  Python lines 2312-2323.
    pub fn decl_set(&mut self) -> Res<()> {
        self.decls.clear();
        let u0 = self.names.id("U0");
        self.install(u0, vec![], vec![vec![]])?;
        let b0 = self.n_b0;
        let vb0 = self.var(b0);
        let lit = self.lit();
        let mb = self.mutb(vb0, lit);
        let tup = self.tuple(vec![vb0, mb]);
        for (i, body) in [vb0, mb, tup].into_iter().enumerate() {
            let n = self.names.id(&format!("U{}", i + 1));
            self.install(n, vec![b0], vec![vec![body]])?;
        }
        Ok(())
    }

    /// `_block_chain`: a **composable** chain of blocks over one declared type.
    /// Python lines 2326-2348.
    pub fn block_chain(
        &mut self,
        rng: &mut Rng,
        sigma: ValId,
        tvs: &[NameId],
        depth: i32,
        length: usize,
    ) -> Res<(Rc<Decl>, Vec<Elem>)> {
        let tb = self.names.id("Tb");
        let td = self.install(tb, tvs.to_vec(), vec![vec![sigma]])?;
        let mut args: Vec<ValId> = Vec::with_capacity(tvs.len());
        for _ in tvs {
            args.push(self.random_type(rng, 1)?);
        }
        let mut elems = Vec::with_capacity(length);
        for _ in 0..length {
            let mut pbar = Vec::with_capacity(tvs.len());
            let mut nxt = Vec::with_capacity(tvs.len());
            for j in 0..tvs.len() {
                let v = td.variance(j)?;
                let x = *idx(&args, j, "block_chain: args")?;
                let (sv, y) = self.premise_step(rng, x, v, depth)?;
                pbar.push(sv);
                nxt.push(y);
            }
            let fam = self.mk_fam(pbar);
            self.tag_family(fam);
            elems.push(block(
                sigma,
                fam,
                COV,
                td.clone(),
                Some(Rc::new(args.clone())),
                Some(Rc::new(nxt.clone())),
                None,
            ));
            args = nxt;
        }
        Ok((td, elems))
    }

    /// `random_block_state` — Python lines 2351-2357.
    pub fn random_block_state(&mut self, rng: &mut Rng, depth: i32) -> Res<State> {
        self.decl_set()?;
        let tvs = vec![self.n_a0, self.n_a1];
        let sigma = self.random_decl_type(rng, &tvs, depth)?;
        let (_, elems) = self.block_chain(rng, sigma, &tvs, depth, 2)?;
        Ok(State::GC(elems))
    }

    /// `random_fg_state` — Python lines 2360-2372.
    pub fn random_fg_state(&mut self, rng: &mut Rng, depth: i32) -> Res<State> {
        self.decl_set()?;
        let tvs = vec![self.n_a0, self.n_a1];
        let p = self.random_decl_type(rng, &tvs, depth)?;
        let c = self.random_decl_type(rng, &tvs, depth)?;
        let sigma = self.mutb(p, c);
        let (td, elems) = self.block_chain(rng, sigma, &tvs, depth, 2)?;
        let mut qbar = Vec::with_capacity(tvs.len());
        for &nm in &tvs {
            let v = self.var(nm);
            qbar.push(self.d0(Rule::FVar, Some(v), None));
        }
        Ok(State::FG(elems, sigma, Rc::new(qbar), td))
    }
}

// ---------------------------------------------------------------------------
// An **extension** to the ported generator — NOT part of the Python model.
// ---------------------------------------------------------------------------
//
// §4.4 asks for a `declSub` element in the "laundering" shape of §59: the two
// declared types differ in foldedness.  A `declSub` is born only in
// `children_FG`'s `mutb` case, as `("d", σ_c, σ_p, COV)` where
// `σ = &mut ρ σ_p σ_c` is the *declared* type of a forgettability block.  So
// the laundering shape needs one of `σ_p`, `σ_c` to be a `cons` — and
// `random_decl_type` (`genchain_model_v2.py:1593`) never produces one.
//
// That is a **generator** limitation, not a budget one, so raising the trial
// count cannot help.  `random_decl_type_ext` adds the missing shape; the model
// itself is untouched, and `WfVariance-Cons` / `Value.substDecl` / `_field`
// all already handle a `cons` declared type, so it is a legal one.

impl Ctx {
    pub fn random_decl_type_ext(
        &mut self,
        rng: &mut Rng,
        tvs: &[NameId],
        depth: i32,
    ) -> Res<ValId> {
        if depth <= 0 {
            let n = *rng.choice(tvs);
            return Ok(self.var(n));
        }
        if rng.unit() < 0.35 && !self.decls.is_empty() {
            let u = *rng.choice(&self.decls.order.clone());
            let arity = self.decls.get(u)?.tyvars.len();
            let mut xs = Vec::with_capacity(arity);
            for _ in 0..arity {
                xs.push(self.random_decl_type_ext(rng, tvs, depth - 1)?);
            }
            let fs = self.field_types(u, 0, &xs)?;
            return Ok(self.cons(u, 0, xs, fs));
        }
        self.random_decl_type(rng, tvs, depth)
    }

    /// `random_fg_state`, but with declared types that may be `cons`.
    pub fn random_fg_state_ext(&mut self, rng: &mut Rng, depth: i32) -> Res<State> {
        self.decl_set()?;
        let tvs = vec![self.n_a0, self.n_a1];
        let p = self.random_decl_type_ext(rng, &tvs, depth)?;
        let c = self.random_decl_type_ext(rng, &tvs, depth)?;
        let sigma = self.mutb(p, c);
        let (td, elems) = self.block_chain(rng, sigma, &tvs, depth, 2)?;
        let mut qbar = Vec::with_capacity(tvs.len());
        for &nm in &tvs {
            let v = self.var(nm);
            qbar.push(self.d0(Rule::FVar, Some(v), None));
        }
        Ok(State::FG(elems, sigma, Rc::new(qbar), td))
    }
}
