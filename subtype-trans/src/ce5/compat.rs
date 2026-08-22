//! ce5 compatibility and value well-formedness.
//! Port of `ce5_prover.py` lines 299-460 (`Compatibility.lean`,
//! `WellFormed.lean:21`).

use std::cell::Cell;
use std::collections::HashSet;

use super::core::*;
use super::decl::{field_types, DeclCtx};

thread_local! {
    static COMPAT_EXACT: Cell<bool> = const { Cell::new(false) };
    static COMPAT_EXACT_HEIGHT: Cell<i64> = const { Cell::new(8) };
}

pub fn set_compat_mode(exact: bool, height: i64) {
    COMPAT_EXACT.with(|c| c.set(exact));
    COMPAT_EXACT_HEIGHT.with(|c| c.set(height));
}

/// `layout` — the layout normal form: strip loans/bots/lifetimes, fold `cons`
/// to `adt`.  Complete for `Compat` unconditionally.
pub fn layout(v: &Val) -> Val {
    match v.node() {
        Node::Lit(_) | Node::Var(_) => v.clone(),
        Node::Tuple(xs) => tup(xs.iter().map(layout).collect()),
        Node::MutBorrow(_, p, c) => mb(None, layout(p), layout(c)),
        Node::ShrBorrow(_, t) => sb(None, layout(t)),
        Node::MutLoan(_, t) | Node::ShrLoan(_, t) => layout(t),
        Node::Bot(t) => layout(t),
        Node::Boxed(t) => boxed(layout(t)),
        Node::Adt(t, _, ts) => adt(*t, vec![], ts.iter().map(layout).collect()),
        Node::Cons(t, _, _, ts, _) => adt(*t, vec![], ts.iter().map(layout).collect()),
    }
}

/// `Compat` — dispatches on the global mode (default `layout`).
pub fn compat(d: &DeclCtx, v: &Val, w: &Val) -> bool {
    if COMPAT_EXACT.with(|c| c.get()) {
        let k = COMPAT_EXACT_HEIGHT.with(|c| c.get());
        compat_exact(d, v, w, k)
    } else {
        layout(v) == layout(w)
    }
}

/// `compat_exact` — a height-bounded literal search over the `Compat` rules,
/// including `Compat-Symm` (both directions).
pub fn compat_exact(d: &DeclCtx, v: &Val, w: &Val, k: i64) -> bool {
    if v == w {
        return true;
    }
    if k <= 0 {
        return false;
    }
    let dd = k - 1;
    for (x, y) in [(v, w), (w, v)] {
        match (x.node(), y.node()) {
            (Node::Tuple(xs), Node::Tuple(ys)) if xs.len() == ys.len() => {
                if xs.iter().zip(ys).all(|(p, q)| compat_exact(d, p, q, dd)) {
                    return true;
                }
            }
            (Node::MutBorrow(_, xp, xc), Node::MutBorrow(_, yp, yc)) => {
                if compat_exact(d, xp, yp, dd) && compat_exact(d, xc, yc, dd) {
                    return true;
                }
            }
            (Node::ShrBorrow(_, xt), Node::ShrBorrow(_, yt)) => {
                if compat_exact(d, xt, yt, dd) {
                    return true;
                }
            }
            (Node::Boxed(xt), Node::Boxed(yt)) => {
                if compat_exact(d, xt, yt, dd) {
                    return true;
                }
            }
            _ => {}
        }
        // rules with an unconstrained right-hand side (stripping)
        match x.node() {
            Node::MutLoan(_, xt) | Node::ShrLoan(_, xt) => {
                if compat_exact(d, xt, y, dd) {
                    return true;
                }
            }
            Node::Bot(xt) => {
                if compat_exact(d, xt, y, dd) {
                    return true;
                }
            }
            _ => {}
        }
        match (x.node(), y.node()) {
            (Node::Adt(xt, xals, xts), Node::Adt(yt, yals, yts))
                if xt == yt && xals.len() == yals.len() && xts.len() == yts.len() =>
            {
                if xts.iter().zip(yts).all(|(p, q)| compat_exact(d, p, q, dd)) {
                    return true;
                }
            }
            (Node::Cons(xt, xn, xals, xtts, xus), Node::Adt(yt, yals, yts)) if xt == yt => {
                let (t, n) = (*xt, *xn);
                if n < d.lookup(t).constructors.len() {
                    let tf = field_types(d, t, n, yals, yts);
                    if xus.len() == tf.len() {
                        let xadt = adt(t, xals.clone(), xtts.clone());
                        if compat_exact(d, &xadt, y, dd)
                            && xus.iter().zip(&tf).all(|(p, q)| compat_exact(d, p, q, dd))
                        {
                            return true;
                        }
                    }
                }
            }
            _ => {}
        }
    }
    false
}

/// `Value.WellFormed`.
pub fn well_formed(d: &DeclCtx, delta_names: &HashSet<Sym>, v: &Val) -> bool {
    match v.node() {
        Node::Lit(_) => true,
        Node::Var(a) => delta_names.contains(a),
        Node::Tuple(xs) => xs.iter().all(|x| well_formed(d, delta_names, x)),
        Node::MutBorrow(_, p, c) => {
            compat(d, p, c) && well_formed(d, delta_names, p) && well_formed(d, delta_names, c)
        }
        Node::ShrBorrow(_, t) | Node::MutLoan(_, t) | Node::ShrLoan(_, t) => {
            well_formed(d, delta_names, t)
        }
        Node::Boxed(t) | Node::Bot(t) => well_formed(d, delta_names, t),
        Node::Adt(t, als, ts) => {
            let td = d.lookup(*t);
            d.mem(*t)
                && td.lifetimes.len() == als.len()
                && td.type_vars.len() == ts.len()
                && ts.iter().all(|x| well_formed(d, delta_names, x))
        }
        Node::Cons(t, n, als, ts, us) => {
            let adtv = adt(*t, als.clone(), ts.clone());
            if !well_formed(d, delta_names, &adtv) {
                return false;
            }
            let td = d.lookup(*t);
            if *n >= td.constructors.len() {
                return false;
            }
            let tf = field_types(d, *t, *n, als, ts);
            if tf.len() != us.len() {
                return false;
            }
            if !tf.iter().zip(us).all(|(p, q)| compat(d, p, q)) {
                return false;
            }
            us.iter().all(|x| well_formed(d, delta_names, x))
        }
    }
}
