//! ce5 declaration well-formedness — `TypeDecl.WellFormed` / `DeclCtx.WellFormed`.
//! Port of `reports/ce5_declwf.py` (`DeclWellFormed.lean`) plus the three
//! declaration constructors `ce5_validate` imports from `ce5_search.py`.

use std::collections::{BTreeSet, HashSet};

use super::compat::well_formed;
use super::core::*;
use super::decl::{DeclCtx, TypeDecl};
use super::lft::{lft_le, set_universe, universe, LftCtx};
use super::prover::{Cap, Prover, TyVarCtx};

// -- Value.allLifetimes / typeVars / noEmptyLifetime ------------------------

fn all_lifetimes(v: &Val, acc: &mut HashSet<Sym>) {
    match v.node() {
        Node::Lit(_) | Node::Var(_) => {}
        Node::Tuple(xs) => xs.iter().for_each(|x| all_lifetimes(x, acc)),
        Node::MutBorrow(a, p, c) => {
            if let Some(s) = a {
                acc.insert(*s);
            }
            all_lifetimes(p, acc);
            all_lifetimes(c, acc);
        }
        Node::ShrBorrow(a, t) | Node::MutLoan(a, t) | Node::ShrLoan(a, t) => {
            if let Some(s) = a {
                acc.insert(*s);
            }
            all_lifetimes(t, acc);
        }
        Node::Boxed(t) | Node::Bot(t) => all_lifetimes(t, acc),
        Node::Adt(_, als, ts) => {
            als.iter().flatten().for_each(|s| {
                acc.insert(*s);
            });
            ts.iter().for_each(|x| all_lifetimes(x, acc));
        }
        Node::Cons(_, _, als, ts, us) => {
            als.iter().flatten().for_each(|s| {
                acc.insert(*s);
            });
            ts.iter().chain(us).for_each(|x| all_lifetimes(x, acc));
        }
    }
}

fn val_type_vars(v: &Val, acc: &mut HashSet<Sym>) {
    match v.node() {
        Node::Lit(_) => {}
        Node::Var(a) => {
            acc.insert(*a);
        }
        Node::Tuple(xs) => xs.iter().for_each(|x| val_type_vars(x, acc)),
        Node::MutBorrow(_, p, c) => {
            val_type_vars(p, acc);
            val_type_vars(c, acc);
        }
        Node::ShrBorrow(_, t) | Node::MutLoan(_, t) | Node::ShrLoan(_, t) => val_type_vars(t, acc),
        Node::Boxed(t) | Node::Bot(t) => val_type_vars(t, acc),
        Node::Adt(_, _, ts) => ts.iter().for_each(|x| val_type_vars(x, acc)),
        Node::Cons(_, _, _, ts, us) => ts.iter().chain(us).for_each(|x| val_type_vars(x, acc)),
    }
}

fn no_empty_lifetime(v: &Val) -> bool {
    match v.node() {
        Node::Lit(_) | Node::Var(_) => true,
        Node::Tuple(xs) => xs.iter().all(no_empty_lifetime),
        Node::MutBorrow(a, p, c) => a.is_some() && no_empty_lifetime(p) && no_empty_lifetime(c),
        Node::ShrBorrow(a, t) | Node::MutLoan(a, t) | Node::ShrLoan(a, t) => {
            a.is_some() && no_empty_lifetime(t)
        }
        Node::Boxed(t) | Node::Bot(t) => no_empty_lifetime(t),
        Node::Adt(_, als, ts) => {
            als.iter().all(|x| x.is_some()) && ts.iter().all(no_empty_lifetime)
        }
        Node::Cons(_, _, als, ts, us) => {
            als.iter().all(|x| x.is_some())
                && ts.iter().all(no_empty_lifetime)
                && us.iter().all(no_empty_lifetime)
        }
    }
}

pub type Check = (bool, String);
fn ok() -> Check {
    (true, String::new())
}
fn fail(m: impl Into<String>) -> Check {
    (false, m.into())
}

// -- TypeDecl.Consistent ----------------------------------------------------

fn consistent(td: &TypeDecl) -> Check {
    let bl: HashSet<Sym> = td.lifetimes.iter().map(|x| x.0).collect();
    let bt: HashSet<Sym> = td.type_vars.iter().map(|x| x.0).collect();
    for c in &td.constructors {
        for f in c {
            let mut lfs = HashSet::new();
            all_lifetimes(f, &mut lfs);
            if !lfs.is_subset(&bl) {
                return fail(format!("field lifetime not bound: {}", pp(f)));
            }
            let mut tvs = HashSet::new();
            val_type_vars(f, &mut tvs);
            if !tvs.is_subset(&bt) {
                return fail(format!("field type var not bound: {}", pp(f)));
            }
            if !no_empty_lifetime(f) {
                return fail(format!("empty lifetime in field: {}", pp(f)));
            }
        }
    }
    for (s, l) in &td.lifetime_constraints {
        if !bl.contains(s) || !bl.contains(l) {
            return fail("constraint on unbound lifetime");
        }
    }
    let lset: HashSet<Sym> = td.lifetimes.iter().map(|x| x.0).collect();
    if lset.len() != td.lifetimes.len() {
        return fail("lifetime binders not Nodup");
    }
    let tset: HashSet<Sym> = td.type_vars.iter().map(|x| x.0).collect();
    if tset.len() != td.type_vars.len() {
        return fail("type binders not Nodup");
    }
    if let Some(m) = &td.mov {
        if m.len() != td.type_vars.len() {
            return fail("move clause arity");
        }
    }
    if let Some((_, cvars)) = &td.forget {
        if cvars.len() != td.type_vars.len() {
            return fail("forget clause arity");
        }
    }
    if td.end.len() != td.type_vars.len() {
        return fail("end clause arity");
    }
    ok()
}

// -- WfVariance -------------------------------------------------------------

fn wf_variance(d: &DeclCtx, shared: bool, p: Var, td: &TypeDecl, v: &Val) -> bool {
    match v.node() {
        Node::Lit(_) => true,
        Node::Bot(_) => true,
        Node::Var(a) => td.type_vars.iter().any(|(nm, var)| nm == a && p.le(*var)),
        Node::Tuple(xs) => xs.iter().all(|x| wf_variance(d, shared, p, td, x)),
        Node::MutBorrow(a, tp, tc) => {
            let Some(a) = a else { return false };
            if !td.lifetimes.iter().any(|(nm, var)| nm == a && p.le(*var)) {
                return false;
            }
            if !shared && !wf_variance(d, shared, p.reverse(), td, tp) {
                return false;
            }
            wf_variance(d, shared, p, td, tc)
        }
        Node::ShrBorrow(a, t) => {
            let Some(a) = a else { return false };
            if !td.lifetimes.iter().any(|(nm, var)| nm == a && p.le(*var)) {
                return false;
            }
            wf_variance(d, true, p, td, t)
        }
        Node::MutLoan(a, t) => {
            let Some(a) = a else { return false };
            if !td
                .lifetimes
                .iter()
                .any(|(nm, var)| nm == a && p.reverse().le(*var))
            {
                return false;
            }
            wf_variance(d, shared, p, td, t)
        }
        Node::ShrLoan(a, t) => {
            let mut result = false;
            // WfVariance-SharedLoan-Regular : only at shared = false
            if !shared {
                if let Some(a) = a {
                    if td
                        .lifetimes
                        .iter()
                        .any(|(nm, var)| nm == a && p.reverse().le(*var))
                    {
                        result = wf_variance(d, false, p, td, t);
                    }
                }
            }
            // WfVariance-SharedLoan-Shared : only at shared = true, lifetime free
            if !result && shared {
                result = wf_variance(d, true, p, td, t);
            }
            result
        }
        Node::Boxed(t) => wf_variance(d, shared, p, td, t),
        Node::Adt(u, als, ts) => {
            let ud = d.lookup(*u);
            if als.len() != ud.lifetimes.len() || ts.len() != ud.type_vars.len() {
                return false;
            }
            for i in 0..als.len() {
                let Some(al) = als[i] else { return false };
                let want = p.compose(ud.lft_variance(i));
                if !td.lifetimes.iter().any(|(nm, var)| *nm == al && want.le(*var)) {
                    return false;
                }
            }
            (0..ts.len())
                .all(|j| wf_variance(d, shared, p.compose(ud.ty_var_variance(j)), td, &ts[j]))
        }
        Node::Cons(u, _, als, ts, us) => {
            let adtv = adt(*u, als.clone(), ts.clone());
            if !wf_variance(d, shared, p, td, &adtv) {
                return false;
            }
            us.iter().all(|x| wf_variance(d, shared, p, td, x))
        }
    }
}

fn wf_variance_cond(d: &DeclCtx, td: &TypeDecl) -> Check {
    for c in &td.constructors {
        for f in c {
            if !wf_variance(d, false, Var::Cov, td, f) {
                return fail(format!("WfVariance fails on field {}", pp(f)));
            }
        }
    }
    ok()
}

// -- the contexts induced by a declaration ----------------------------------

pub fn decl_ty_var_ctx(td: &TypeDecl) -> TyVarCtx {
    let names: BTreeSet<Sym> = td.type_vars.iter().map(|x| x.0).collect();
    let mut cons: BTreeSet<(Sym, Cap)> = BTreeSet::new();
    for (i, (nm, _)) in td.type_vars.iter().enumerate() {
        if let Some(m) = &td.mov {
            if m.get(i).copied() == Some(true) {
                cons.insert((*nm, Cap::Move));
            }
        }
        if let Some((_, cvars)) = &td.forget {
            if let Some(Some(ins)) = cvars.get(i) {
                cons.insert((*nm, Cap::Forget(*ins)));
            }
        }
    }
    TyVarCtx::new(names, cons)
}

pub fn decl_lft_ctx(td: &TypeDecl) -> LftCtx {
    let live: BTreeSet<Sym> = td.lifetimes.iter().map(|x| x.0).collect();
    LftCtx::new(live, BTreeSet::new(), td.lifetime_constraints.clone())
}

// -- isMoveable -------------------------------------------------------------

fn is_moveable(d: &DeclCtx, delta: &TyVarCtx, v: &Val) -> bool {
    match v.node() {
        Node::Lit(_) => true,
        Node::Var(a) => delta.constraints.contains(&(*a, Cap::Move)),
        Node::Tuple(xs) => xs.iter().all(|x| is_moveable(d, delta, x)),
        Node::MutBorrow(_, _, _) | Node::ShrBorrow(_, _) | Node::Boxed(_) | Node::Bot(_) => true,
        Node::MutLoan(a, t) | Node::ShrLoan(a, t) => a.is_none() && is_moveable(d, delta, t),
        Node::Adt(t, _, ts) => {
            let td = d.lookup(*t);
            let Some(m) = &td.mov else { return false };
            for (i, t) in ts.iter().enumerate() {
                if m.get(i).copied() == Some(true) && !is_moveable(d, delta, t) {
                    return false;
                }
            }
            true
        }
        Node::Cons(_, _, _, _, us) => us.iter().all(|x| is_moveable(d, delta, x)),
    }
}

fn wf_moveable(d: &DeclCtx, td: &TypeDecl) -> Check {
    if td.mov.is_none() {
        return ok();
    }
    let delta = decl_ty_var_ctx(td);
    for c in &td.constructors {
        for f in c {
            if !is_moveable(d, &delta, f) {
                return fail(format!("field not moveable: {}", pp(f)));
            }
        }
    }
    ok()
}

// -- WfForgettable ----------------------------------------------------------

fn all_decl_lfts(d: &DeclCtx) -> BTreeSet<Sym> {
    let mut s = BTreeSet::new();
    for td in d.types.values() {
        for (nm, _) in &td.lifetimes {
            s.insert(*nm);
        }
        for c in &td.constructors {
            for f in c {
                let mut acc = HashSet::new();
                all_lifetimes(f, &mut acc);
                s.extend(acc);
            }
        }
    }
    s
}

fn wf_forgettable(d: &DeclCtx, td: &TypeDecl) -> Check {
    let height = 12;
    let Some((cins, cvars)) = td.forget.clone() else {
        return ok();
    };
    let delta = decl_ty_var_ctx(td);
    let g = decl_lft_ctx(td);
    let mut uni: BTreeSet<Sym> = td.lifetimes.iter().map(|x| x.0).collect();
    uni.extend(all_decl_lfts(d));
    let uv: Vec<Sym> = uni.into_iter().collect();
    set_universe(&uv);
    let mut p = Prover::new(d, delta);
    for c in &td.constructors {
        for f in c {
            if !p.forgettable(&g, cins, f, height) {
                return fail(format!(
                    "field not Forgettable at inside={}: {}",
                    if cins { "True" } else { "False" },
                    pp(f)
                ));
            }
        }
    }
    for (j, (nm, var)) in td.type_vars.iter().enumerate() {
        if j < cvars.len() && cvars[j].is_some() && *var == Var::Contra {
            return fail(format!(
                "forget clause selects contravariant parameter {}",
                name(*nm)
            ));
        }
    }
    ok()
}

// -- WfEndable --------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn wf_endable(
    d: &DeclCtx,
    delta: &TyVarCtx,
    g: &LftCtx,
    td: &TypeDecl,
    v: &Val,
    p: &mut Prover,
    height: i64,
) -> bool {
    match v.node() {
        Node::Lit(_) => true,
        Node::Var(a) => td.ty_var_endable(*a),
        Node::Tuple(xs) => xs.iter().all(|x| wf_endable(d, delta, g, td, x, p, height)),
        Node::ShrBorrow(_, _) => true,
        Node::Bot(_) => true,
        Node::MutBorrow(a, tp, tc) => {
            p.subtype(&g.kill(*a), tc, tp, height) && wf_endable(d, delta, g, td, tc, p, height)
        }
        Node::Boxed(t) => wf_endable(d, delta, g, td, t, p, height),
        Node::MutLoan(_, t) | Node::ShrLoan(_, t) => wf_endable(d, delta, g, td, t, p, height),
        Node::Adt(_, _, _) | Node::Cons(_, _, _, _, _) => {
            let (u, als, ts, us): (Sym, &Vec<Lft>, &Vec<Val>, Option<&Vec<Val>>) = match v.node() {
                Node::Adt(u, als, ts) => (*u, als, ts, None),
                Node::Cons(u, _, als, ts, us) => (*u, als, ts, Some(us)),
                _ => unreachable!(),
            };
            let ud = d.lookup(u);
            if !d.mem(u) {
                return false;
            }
            for (i, t) in ts.iter().enumerate() {
                if ud.end.get(i).copied() == Some(true)
                    && !wf_endable(d, delta, g, td, t, p, height)
                {
                    return false;
                }
            }
            for (s, l) in &ud.lifetime_constraints {
                if !lft_le(g, ud.lft_arg(als, *s), ud.lft_arg(als, *l)) {
                    return false;
                }
            }
            if let Some((_, cvars)) = &ud.forget {
                for (j, t) in ts.iter().enumerate() {
                    if let Some(Some(cv)) = cvars.get(j) {
                        if !p.forgettable(g, *cv, t, height) {
                            return false;
                        }
                    }
                }
            }
            if let Some(us) = us {
                return us.iter().all(|x| wf_endable(d, delta, g, td, x, p, height));
            }
            true
        }
    }
}

fn wf_lft_constraints(d: &DeclCtx, td: &TypeDecl) -> Check {
    let height = 12;
    let delta = decl_ty_var_ctx(td);
    let g = decl_lft_ctx(td);
    let mut uni: BTreeSet<Sym> = td.lifetimes.iter().map(|x| x.0).collect();
    uni.extend(all_decl_lfts(d));
    let uv: Vec<Sym> = uni.into_iter().collect();
    set_universe(&uv);
    let mut p = Prover::new(d, delta.clone());
    for c in &td.constructors {
        for f in c {
            if !wf_endable(d, &delta, &g, td, f, &mut p, height) {
                return fail(format!("WfEndable fails on field {}", pp(f)));
            }
        }
    }
    ok()
}

fn well_formed_ctors(d: &DeclCtx, td: &TypeDecl) -> Check {
    let names: HashSet<Sym> = td.type_vars.iter().map(|x| x.0).collect();
    for c in &td.constructors {
        for f in c {
            if !well_formed(d, &names, f) {
                return fail(format!("field not Value.WellFormed: {}", pp(f)));
            }
        }
    }
    ok()
}

pub fn decl_well_formed(d: &DeclCtx, t: Sym, verbose: bool) -> bool {
    let td = d.lookup(t).clone();
    let saved = universe();
    let checks = [
        ("Consistent", consistent(&td)),
        ("WellFormedCtors", well_formed_ctors(d, &td)),
        ("WfVarianceCond", wf_variance_cond(d, &td)),
        ("WfMoveable", wf_moveable(d, &td)),
        ("WfForgettable", wf_forgettable(d, &td)),
        ("WfLftConstraints", wf_lft_constraints(d, &td)),
    ];
    set_universe(&saved);
    let mut all = true;
    for (nm, (r, msg)) in &checks {
        if !*r {
            all = false;
            if verbose {
                println!("   {nm}: FAIL -- {msg}");
            }
        } else if verbose {
            println!("   {nm}: ok");
        }
    }
    all
}

// ---------------------------------------------------------------------------
// The three declaration constructors `ce5_validate` imports from `ce5_search`.
// ---------------------------------------------------------------------------

/// `struct T<X^variance> { T<X> }` — recursive, one ctor, one field.
pub fn decl_rec_struct(variance: Var) -> TypeDecl {
    let x = intern("X");
    let t = intern("T");
    TypeDecl {
        type_vars: vec![(x, variance)],
        constructors: vec![vec![adt(t, vec![], vec![var(x)])]],
        end: vec![true],
        ..Default::default()
    }
    .finish()
}

/// `struct T<X^variance> { Box<T<X>> }`.
pub fn decl_rec_box(variance: Var) -> TypeDecl {
    let x = intern("X");
    let t = intern("T");
    TypeDecl {
        type_vars: vec![(x, variance)],
        constructors: vec![vec![boxed(adt(t, vec![], vec![var(x)]))]],
        end: vec![true],
        ..Default::default()
    }
    .finish()
}

/// `struct T<X^variance> { (X,X,X) }` — the one quoted in `Transitivity.lean`.
pub fn decl_triple(variance: Var) -> TypeDecl {
    let x = intern("X");
    TypeDecl {
        type_vars: vec![(x, variance)],
        constructors: vec![vec![tup(vec![var(x), var(x), var(x)])]],
        end: vec![true],
        ..Default::default()
    }
    .finish()
}
