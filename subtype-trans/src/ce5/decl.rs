//! ce5 declarations — `TypeDecl`, `DeclCtx`, `substDecl`, `fieldTypes`.
//! Port of `reths/ce5_prover.py` lines 85-190 (`Declarations.lean`).

use std::collections::BTreeSet;
use std::collections::HashMap;

use super::core::*;

/// Mirrors `BorrowCheck.BC.TypeDecl`.
#[derive(Clone, Default)]
pub struct TypeDecl {
    pub lifetimes: Vec<(Sym, Var)>,
    pub type_vars: Vec<(Sym, Var)>,
    pub constructors: Vec<Vec<Val>>,
    pub mov: Option<Vec<bool>>,
    pub forget: Option<(bool, Vec<Option<bool>>)>,
    pub end: Vec<bool>,
    pub lifetime_constraints: BTreeSet<(Sym, Sym)>,
}

impl TypeDecl {
    /// The Python constructor defaults `end` to all-`True` of `typeVars`' length
    /// when it is not given; this helper applies that default.
    pub fn finish(mut self) -> TypeDecl {
        if self.end.is_empty() && !self.type_vars.is_empty() {
            self.end = vec![true; self.type_vars.len()];
        }
        self
    }

    /// `TypeDecl.ctor`: total, out-of-range → no fields.
    pub fn ctor(&self, n: usize) -> &[Val] {
        self.constructors.get(n).map(|c| c.as_slice()).unwrap_or(&[])
    }

    /// `TypeDecl.lftVariance`: total, default invariant.
    pub fn lft_variance(&self, i: usize) -> Var {
        self.lifetimes.get(i).map(|x| x.1).unwrap_or(Var::Inv)
    }

    /// `TypeDecl.tyVarVariance`.
    pub fn ty_var_variance(&self, j: usize) -> Var {
        self.type_vars.get(j).map(|x| x.1).unwrap_or(Var::Inv)
    }

    /// `TypeDecl.lftArg`: the actual lifetime bound to name `a`, or `None`.
    pub fn lft_arg(&self, als: &[Lft], a: Sym) -> Lft {
        for (i, (nm, _)) in self.lifetimes.iter().enumerate() {
            if *nm == a {
                return als.get(i).copied().unwrap_or(None);
            }
        }
        None
    }

    /// `TypeDecl.tyArg`: the actual type bound to name `a`, or `None`.
    pub fn ty_arg(&self, ts: &[Val], a: Sym) -> Option<Val> {
        for (j, (nm, _)) in self.type_vars.iter().enumerate() {
            if *nm == a {
                return ts.get(j).cloned();
            }
        }
        None
    }

    /// `TypeDecl.tyVarEndable`.
    pub fn ty_var_endable(&self, a: Sym) -> bool {
        for (i, (nm, _)) in self.type_vars.iter().enumerate() {
            if *nm == a {
                return self.end.get(i).copied() == Some(true);
            }
        }
        false
    }
}

pub struct DeclCtx {
    pub types: HashMap<Sym, TypeDecl>,
    pub order: Vec<Sym>,
    default: TypeDecl,
}

impl DeclCtx {
    pub fn new(types: HashMap<Sym, TypeDecl>) -> DeclCtx {
        let order: Vec<Sym> = types.keys().copied().collect();
        DeclCtx {
            types,
            order,
            default: TypeDecl::default(),
        }
    }
    /// Construct with an explicit declaration order (Python dict insertion
    /// order), which `ce5_two_decls.values_for` iterates.
    pub fn ordered(pairs: Vec<(Sym, TypeDecl)>) -> DeclCtx {
        let order: Vec<Sym> = pairs.iter().map(|(s, _)| *s).collect();
        let types: HashMap<Sym, TypeDecl> = pairs.into_iter().collect();
        DeclCtx {
            types,
            order,
            default: TypeDecl::default(),
        }
    }
    pub fn empty() -> DeclCtx {
        DeclCtx::new(HashMap::new())
    }
    pub fn mem(&self, t: Sym) -> bool {
        self.types.contains_key(&t)
    }
    pub fn lookup(&self, t: Sym) -> &TypeDecl {
        self.types.get(&t).unwrap_or(&self.default)
    }
}

/// `Value.substDecl`.
pub fn subst_decl(td: &TypeDecl, als: &[Lft], ts: &[Val], v: &Val) -> Val {
    match v.node() {
        Node::Lit(_) => v.clone(),
        Node::Var(a) => match td.ty_arg(ts, *a) {
            Some(r) => r,
            None => v.clone(),
        },
        Node::Tuple(xs) => tup(xs.iter().map(|x| subst_decl(td, als, ts, x)).collect()),
        Node::MutBorrow(a, tp, tc) => mb(
            a.and_then(|s| td.lft_arg(als, s)),
            subst_decl(td, als, ts, tp),
            subst_decl(td, als, ts, tc),
        ),
        Node::ShrBorrow(a, t) => sb(a.and_then(|s| td.lft_arg(als, s)), subst_decl(td, als, ts, t)),
        Node::MutLoan(a, t) => ml(a.and_then(|s| td.lft_arg(als, s)), subst_decl(td, als, ts, t)),
        Node::ShrLoan(a, t) => sl(a.and_then(|s| td.lft_arg(als, s)), subst_decl(td, als, ts, t)),
        Node::Boxed(t) => boxed(subst_decl(td, als, ts, t)),
        Node::Adt(u, uals, uts) => adt(
            *u,
            uals.iter().map(|b| b.and_then(|s| td.lft_arg(als, s))).collect(),
            uts.iter().map(|x| subst_decl(td, als, ts, x)).collect(),
        ),
        Node::Cons(u, n, uals, uts, uus) => cons(
            *u,
            *n,
            uals.iter().map(|b| b.and_then(|s| td.lft_arg(als, s))).collect(),
            uts.iter().map(|x| subst_decl(td, als, ts, x)).collect(),
            uus.iter().map(|x| subst_decl(td, als, ts, x)).collect(),
        ),
        Node::Bot(t) => bot(subst_decl(td, als, ts, t)),
    }
}

/// `TypeDecl.fieldTypes`.
pub fn field_types(d: &DeclCtx, t: Sym, n: usize, als: &[Lft], ts: &[Val]) -> Vec<Val> {
    let td = d.lookup(t);
    td.ctor(n)
        .iter()
        .map(|f| subst_decl(td, als, ts, f))
        .collect()
}
