//! ce5 prover — `TyVarCtx`, `AdtLftForgettable`, and the three height-bounded
//! judgements `Subtype`, `SharedSubtype`, `Forgettable`.
//! Port of `ce5_prover.py` lines 436-793 (`Subtyping.lean`).
//!
//! Each rule block mirrors one `if` in the Python and returns `true` on the
//! first success; the judgement is existential over rules, so order is
//! immaterial to the boolean and is preserved only for readability.

use std::collections::BTreeSet;
use super::fxhash::FxMap;

use super::compat::compat;
use super::core::*;
use super::decl::{field_types, DeclCtx};
use super::lft::*;

// ---------------------------------------------------------------------------
// TyVarCtx
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Cap {
    Copy,
    Move,
    Forget(bool),
}

#[derive(Clone)]
pub struct TyVarCtx {
    pub names: BTreeSet<Sym>,
    pub constraints: BTreeSet<(Sym, Cap)>,
}

impl TyVarCtx {
    pub fn new(names: BTreeSet<Sym>, constraints: BTreeSet<(Sym, Cap)>) -> TyVarCtx {
        TyVarCtx { names, constraints }
    }
}

/// `TyVarForget`.
pub fn ty_var_forget(delta: &TyVarCtx, name: Sym, inside: bool) -> bool {
    delta.constraints.contains(&(name, Cap::Forget(inside)))
}

/// `opts()^n` as a list of assignments — the existential of `AdtLftForgettable`.
fn product_lft(opts: &[Lft], n: usize) -> Vec<Vec<Lft>> {
    let mut acc: Vec<Vec<Lft>> = vec![vec![]];
    for _ in 0..n {
        let mut next = Vec::with_capacity(acc.len() * opts.len());
        for row in &acc {
            for &o in opts {
                let mut r = row.clone();
                r.push(o);
                next.push(r);
            }
        }
        acc = next;
    }
    acc
}

/// `AdtLftForgettable`.
pub fn adt_lft_forgettable(d: &DeclCtx, g: &LftCtx, t: Sym, als: &[Lft]) -> bool {
    let td = d.lookup(t);
    let cs = &td.lifetime_constraints;
    let cands = opts();
    for als2 in product_lft(&cands, als.len()) {
        if !(0..als.len()).all(|i| lft_comp(g, td.lft_variance(i), als[i], als2[i])) {
            continue;
        }
        if cs
            .iter()
            .all(|&(s, l)| lft_le(g, td.lft_arg(&als2, s), td.lft_arg(&als2, l)))
        {
            return true;
        }
    }
    false
}

// ---------------------------------------------------------------------------
// The prover
// ---------------------------------------------------------------------------

type SubKey = (LftCtx, Val, Val, i64);
type FgKey = (LftCtx, bool, Val, i64);

pub struct Prover<'a> {
    pub d: &'a DeclCtx,
    pub delta: TyVarCtx,
    sub: FxMap<SubKey, bool>,
    shr: FxMap<SubKey, bool>,
    fg: FxMap<FgKey, bool>,
}

impl<'a> Prover<'a> {
    pub fn new(d: &'a DeclCtx, delta: TyVarCtx) -> Prover<'a> {
        Prover {
            d,
            delta,
            sub: FxMap::default(),
            shr: FxMap::default(),
            fg: FxMap::default(),
        }
    }

    // -- Subtype -----------------------------------------------------------
    pub fn subtype(&mut self, g: &LftCtx, a: &Val, b: &Val, k: i64) -> bool {
        if a == b {
            return true; // Subtype-Refl
        }
        if k <= 0 {
            return false;
        }
        let key = (g.clone(), a.clone(), b.clone(), k);
        if let Some(&r) = self.sub.get(&key) {
            return r;
        }
        let r = self.subtype_(g, a, b, k);
        self.sub.insert(key, r);
        r
    }

    fn subtype_(&mut self, g: &LftCtx, a: &Val, b: &Val, k: i64) -> bool {
        let dd = k - 1;
        let (an, bn) = (a.node().clone(), b.node().clone());

        // Subtype-MutableBorrow
        if let (Node::MutBorrow(a1, a2, a3), Node::MutBorrow(b1, b2, b3)) = (&an, &bn) {
            if lft_ge(g, *a1, *b1)
                && self.subtype(g, b2, a2, dd)
                && self.subtype(g, a3, b3, dd)
            {
                return true;
            }
        }
        // Subtype-SharedBorrow
        if let (Node::ShrBorrow(a1, a2), Node::ShrBorrow(b1, b2)) = (&an, &bn) {
            if lft_ge(g, *a1, *b1) && self.shared_subtype(g, a2, b2, dd) {
                return true;
            }
        }
        // Subtype-MutableLoan
        if let (Node::MutLoan(a1, a2), Node::MutLoan(b1, b2)) = (&an, &bn) {
            if lft_le(g, *a1, *b1) && self.subtype(g, a2, b2, dd) {
                return true;
            }
        }
        // Subtype-SharedLoan
        if let (Node::ShrLoan(a1, a2), Node::ShrLoan(b1, b2)) = (&an, &bn) {
            if lft_le(g, *a1, *b1) && self.subtype(g, a2, b2, dd) {
                return true;
            }
        }
        // Subtype-Box
        if let (Node::Boxed(a1), Node::Boxed(b1)) = (&an, &bn) {
            if self.subtype(g, a1, b1, dd) {
                return true;
            }
        }
        // Subtype-Tuple
        if let (Node::Tuple(xs), Node::Tuple(ys)) = (&an, &bn) {
            if xs.len() == ys.len() && xs.iter().zip(ys).all(|(p, q)| self.subtype(g, p, q, dd)) {
                return true;
            }
        }
        // Subtype-Bot
        if let Node::Bot(b1) = &bn {
            if self.forgettable(g, false, a, dd) && compat(self.d, b1, a) {
                return true;
            }
        }
        // Subtype-MutableBorrow-Dead-Right
        if let Node::MutBorrow(b1, b2, b3) = &bn {
            if lft_dead(g, *b1)
                && compat(self.d, b2, b3)
                && compat(self.d, a, b)
                && self.forgettable(g, false, a, dd)
            {
                return true;
            }
        }
        // Subtype-SharedBorrow-Dead-Right
        if let Node::ShrBorrow(b1, _) = &bn {
            if lft_dead(g, *b1) && compat(self.d, a, b) && self.forgettable(g, false, a, dd) {
                return true;
            }
        }
        // Subtype-MutableLoan-Dead-Left
        if let Node::MutLoan(a1, a2) = &an {
            if lft_dead(g, *a1) && self.subtype(g, a2, b, dd) {
                return true;
            }
        }
        // Subtype-SharedLoan-Dead-Left
        if let Node::ShrLoan(a1, a2) = &an {
            if lft_dead(g, *a1) && self.subtype(g, a2, b, dd) {
                return true;
            }
        }
        // Subtype-MutableLoan-Right
        if let Node::MutLoan(b1, b2) = &bn {
            if self.subtype(&g.kill(*b1), a, b2, dd) && self.forgettable(g, true, a, dd) {
                return true;
            }
        }
        // Subtype-MutableLoan-Same
        if let Node::MutLoan(_, b2) = &bn {
            if self.subtype(g, a, b2, dd) {
                return true;
            }
        }
        // Subtype-SharedLoan-Right
        if let Node::ShrLoan(_, b2) = &bn {
            if self.subtype(g, a, b2, dd) {
                return true;
            }
        }
        // Subtype-Adt
        if let (Node::Adt(at, a2, a3), Node::Adt(bt, b2, b3)) = (&an, &bn) {
            if at == bt && a2.len() == b2.len() && a3.len() == b3.len() {
                let td = self.d.lookup(*at);
                let lv: Vec<Var> = (0..a2.len()).map(|i| td.lft_variance(i)).collect();
                let tv: Vec<Var> = (0..a3.len()).map(|j| td.ty_var_variance(j)).collect();
                if (0..a2.len()).all(|i| lft_comp(g, lv[i], a2[i], b2[i]))
                    && (0..a3.len()).all(|j| self.subtype_v(g, tv[j], &a3[j], &b3[j], dd))
                {
                    return true;
                }
            }
        }
        // Subtype-Cons
        if let (Node::Cons(at, an_, a3, a4, a5), Node::Cons(bt, bn_, b3, b4, b5)) = (&an, &bn) {
            if at == bt && an_ == bn_ && a5.len() == b5.len() {
                let aadt = adt(*at, a3.clone(), a4.clone());
                let badt = adt(*bt, b3.clone(), b4.clone());
                if self.subtype(g, &aadt, &badt, dd)
                    && a5.iter().zip(b5).all(|(p, q)| self.subtype(g, p, q, dd))
                {
                    return true;
                }
            }
        }
        // Subtype-Cons-Adt
        if let (Node::Cons(at, an_, a3, a4, a5), Node::Adt(bt, b2, b3)) = (&an, &bn) {
            if at == bt {
                let (t, n) = (*at, *an_);
                if n < self.d.lookup(t).constructors.len() {
                    let tf = field_types(self.d, t, n, b2, b3);
                    if a5.len() == tf.len() {
                        let aadt = adt(t, a3.clone(), a4.clone());
                        if self.subtype(g, &aadt, b, dd)
                            && a5.iter().zip(&tf).all(|(p, q)| self.subtype(g, p, q, dd))
                        {
                            return true;
                        }
                    }
                }
            }
        }
        // Subtype-Adt-Struct
        if let (Node::Adt(at, a2, a3), Node::Cons(bt, bn_, b3, b4, b5)) = (&an, &bn) {
            if at == bt && *bn_ == 0 {
                let t = *at;
                if self.d.lookup(t).constructors.len() == 1 {
                    let tf = field_types(self.d, t, 0, a2, a3);
                    if tf.len() == b5.len() {
                        let badt = adt(t, b3.clone(), b4.clone());
                        if self.subtype(g, a, &badt, dd)
                            && tf.iter().zip(b5).all(|(p, q)| self.subtype(g, p, q, dd))
                        {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    pub fn subtype_v(&mut self, g: &LftCtx, variance: Var, a: &Val, b: &Val, k: i64) -> bool {
        match variance {
            Var::Cov => self.subtype(g, a, b, k),
            Var::Contra => self.subtype(g, b, a, k),
            Var::Inv => self.subtype(g, a, b, k) && self.subtype(g, b, a, k),
        }
    }

    // -- SharedSubtype -----------------------------------------------------
    pub fn shared_subtype(&mut self, g: &LftCtx, a: &Val, b: &Val, k: i64) -> bool {
        if a == b {
            return true; // SharedSubtype-Refl
        }
        if k <= 0 {
            return false;
        }
        let key = (g.clone(), a.clone(), b.clone(), k);
        if let Some(&r) = self.shr.get(&key) {
            return r;
        }
        let r = self.shared_subtype_(g, a, b, k);
        self.shr.insert(key, r);
        r
    }

    fn shared_subtype_(&mut self, g: &LftCtx, a: &Val, b: &Val, k: i64) -> bool {
        let dd = k - 1;
        let (an, bn) = (a.node().clone(), b.node().clone());

        if let (Node::MutBorrow(a1, a2, a3), Node::MutBorrow(b1, b2, b3)) = (&an, &bn) {
            if lft_ge(g, *a1, *b1)
                && compat(self.d, a2, b2)
                && self.shared_subtype(g, a3, b3, dd)
            {
                return true;
            }
        }
        if let (Node::ShrBorrow(a1, a2), Node::ShrBorrow(b1, b2)) = (&an, &bn) {
            if lft_ge(g, *a1, *b1) && self.shared_subtype(g, a2, b2, dd) {
                return true;
            }
        }
        if let (Node::MutLoan(a1, a2), Node::MutLoan(b1, b2)) = (&an, &bn) {
            if lft_le(g, *a1, *b1) && self.shared_subtype(g, a2, b2, dd) {
                return true;
            }
        }
        if let (Node::ShrLoan(_, a2), Node::ShrLoan(_, b2)) = (&an, &bn) {
            if self.shared_subtype(g, a2, b2, dd) {
                return true;
            }
        }
        if let (Node::Boxed(a1), Node::Boxed(b1)) = (&an, &bn) {
            if self.shared_subtype(g, a1, b1, dd) {
                return true;
            }
        }
        if let (Node::Tuple(xs), Node::Tuple(ys)) = (&an, &bn) {
            if xs.len() == ys.len()
                && xs.iter().zip(ys).all(|(p, q)| self.shared_subtype(g, p, q, dd))
            {
                return true;
            }
        }
        if let Node::Bot(b1) = &bn {
            if compat(self.d, a, b1) {
                return true;
            }
        }
        if let Node::MutBorrow(b1, _, _) = &bn {
            if lft_dead(g, *b1) && compat(self.d, a, b) {
                return true;
            }
        }
        if let Node::ShrBorrow(b1, _) = &bn {
            if lft_dead(g, *b1) && compat(self.d, a, b) {
                return true;
            }
        }
        if let Node::MutLoan(a1, a2) = &an {
            if lft_dead(g, *a1) && self.shared_subtype(g, a2, b, dd) {
                return true;
            }
        }
        if let Node::ShrLoan(_, a2) = &an {
            if self.shared_subtype(g, a2, b, dd) {
                return true;
            }
        }
        if let Node::MutLoan(b1, b2) = &bn {
            if self.shared_subtype(&g.kill(*b1), a, b2, dd) {
                return true;
            }
        }
        if let Node::ShrLoan(_, b2) = &bn {
            if self.shared_subtype(g, a, b2, dd) {
                return true;
            }
        }
        if let (Node::Adt(at, a2, a3), Node::Adt(bt, b2, b3)) = (&an, &bn) {
            if at == bt && a2.len() == b2.len() && a3.len() == b3.len() {
                let td = self.d.lookup(*at);
                let lv: Vec<Var> = (0..a2.len()).map(|i| td.lft_variance(i)).collect();
                let tv: Vec<Var> = (0..a3.len()).map(|j| td.ty_var_variance(j)).collect();
                if (0..a2.len()).all(|i| lft_comp(g, lv[i], a2[i], b2[i]))
                    && (0..a3.len()).all(|j| self.shared_subtype_v(g, tv[j], &a3[j], &b3[j], dd))
                {
                    return true;
                }
            }
        }
        if let (Node::Cons(at, an_, a3, a4, a5), Node::Cons(bt, bn_, b3, b4, b5)) = (&an, &bn) {
            if at == bt && an_ == bn_ && a5.len() == b5.len() {
                let aadt = adt(*at, a3.clone(), a4.clone());
                let badt = adt(*bt, b3.clone(), b4.clone());
                if self.shared_subtype(g, &aadt, &badt, dd)
                    && a5.iter().zip(b5).all(|(p, q)| self.shared_subtype(g, p, q, dd))
                {
                    return true;
                }
            }
        }
        if let (Node::Cons(at, an_, a3, a4, a5), Node::Adt(bt, b2, b3)) = (&an, &bn) {
            if at == bt {
                let (t, n) = (*at, *an_);
                if n < self.d.lookup(t).constructors.len() {
                    let tf = field_types(self.d, t, n, b2, b3);
                    if a5.len() == tf.len() {
                        let aadt = adt(t, a3.clone(), a4.clone());
                        if self.shared_subtype(g, &aadt, b, dd)
                            && a5.iter().zip(&tf).all(|(p, q)| self.shared_subtype(g, p, q, dd))
                        {
                            return true;
                        }
                    }
                }
            }
        }
        if let (Node::Adt(at, a2, a3), Node::Cons(bt, bn_, b3, b4, b5)) = (&an, &bn) {
            if at == bt && *bn_ == 0 {
                let t = *at;
                if self.d.lookup(t).constructors.len() == 1 {
                    let tf = field_types(self.d, t, 0, a2, a3);
                    if tf.len() == b5.len() {
                        let badt = adt(t, b3.clone(), b4.clone());
                        if self.shared_subtype(g, a, &badt, dd)
                            && tf.iter().zip(b5).all(|(p, q)| self.shared_subtype(g, p, q, dd))
                        {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    pub fn shared_subtype_v(&mut self, g: &LftCtx, variance: Var, a: &Val, b: &Val, k: i64) -> bool {
        match variance {
            Var::Cov => self.shared_subtype(g, a, b, k),
            Var::Contra => self.shared_subtype(g, b, a, k),
            Var::Inv => self.shared_subtype(g, a, b, k) && self.shared_subtype(g, b, a, k),
        }
    }

    // -- Forgettable -------------------------------------------------------
    pub fn forgettable(&mut self, g: &LftCtx, inside: bool, v: &Val, k: i64) -> bool {
        if k <= 0 {
            return false;
        }
        let key = (g.clone(), inside, v.clone(), k);
        if let Some(&r) = self.fg.get(&key) {
            return r;
        }
        let r = self.forgettable_(g, inside, v, k);
        self.fg.insert(key, r);
        r
    }

    fn forgettable_(&mut self, g: &LftCtx, inside: bool, v: &Val, k: i64) -> bool {
        let dd = k - 1;
        match v.node().clone() {
            Node::Lit(_) => true,        // Forgettable-Literal
            Node::Bot(_) => true,        // Forgettable-Bot
            Node::ShrBorrow(_, _) => true, // Forgettable-SharedBorrow
            Node::Var(a) => {
                for ins2 in [false, true] {
                    if ty_var_forget(&self.delta, a, ins2) && (!ins2 || inside) {
                        return true;
                    }
                }
                false
            }
            Node::Boxed(t) => self.forgettable(g, inside, &t, dd),
            Node::Tuple(xs) => xs.iter().all(|x| self.forgettable(g, inside, x, dd)),
            Node::MutBorrow(a1, a2, a3) => {
                // Forgettable-MutableBorrow
                if self.subtype(&g.kill(a1), &a3, &a2, dd)
                    && self.forgettable(g, true, &a3, dd)
                {
                    return true;
                }
                // Forgettable-MutableBorrow-Endable
                if self.subtype(g, &a3, &a2, dd) {
                    return true;
                }
                false
            }
            Node::MutLoan(a1, a2) | Node::ShrLoan(a1, a2) => {
                self.forgettable(g, inside, &a2, dd) && (inside || lft_dead(g, a1))
            }
            Node::Adt(t, als, ts) => {
                let td = self.d.lookup(t).clone();
                // Forgettable-Adt
                if td.lifetimes.len() == als.len()
                    && td.type_vars.len() == ts.len()
                    && td.forget.is_some()
                {
                    let (cins, cvars) = td.forget.clone().unwrap();
                    if (!cins || inside) && adt_lft_forgettable(self.d, g, t, &als) {
                        let mut ok = true;
                        for j in 0..ts.len() {
                            if j < cvars.len() {
                                if let Some(cv) = cvars[j] {
                                    // `cvars[j]` is the `inside` at which the
                                    // parameter is checked (Python passes it
                                    // straight as the `inside` argument).
                                    if !self.forgettable(g, cv, &ts[j], dd) {
                                        ok = false;
                                        break;
                                    }
                                }
                            }
                        }
                        if ok {
                            return true;
                        }
                    }
                }
                // Forgettable-Struct
                if td.lifetimes.len() == als.len()
                    && td.type_vars.len() == ts.len()
                    && td.constructors.len() == 1
                {
                    let tf = field_types(self.d, t, 0, &als, &ts);
                    if tf.iter().all(|x| self.forgettable(g, inside, x, dd)) {
                        return true;
                    }
                }
                false
            }
            Node::Cons(t, n, als, ts, us) => {
                let td = self.d.lookup(t);
                if td.lifetimes.len() == als.len()
                    && td.type_vars.len() == ts.len()
                    && n < td.constructors.len()
                    && us.len() == td.ctor(n).len()
                {
                    us.iter().all(|x| self.forgettable(g, inside, x, dd))
                } else {
                    false
                }
            }
        }
    }
}
