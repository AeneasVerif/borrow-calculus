//! Values, the variance algebra, and declarations.
//!
//! Port of `reports/genchain_model_v2.py` lines 60-260 (variance, values,
//! `size_of`, `subst_decl`, `occ_pol`, `occW`) and 262-300 (`Decl`, `DECLS`,
//! `field_types`, `infer_variances`).

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use crate::err::{Err, Res};

// ---------------------------------------------------------------------------
// Variance — `BC/Declarations.lean:20`, Python lines 79-113
// ---------------------------------------------------------------------------

pub const COV: i8 = 1;
pub const CON: i8 = -1;
pub const INV: i8 = 0;

/// **The chain ends a dispatch guard consulted** (`Ctx::arm_ends`).
///
/// ⚠ These exist because every model defect found so far but one has been
/// "the model tests one end where Lean reads the other, or both" (M1-M5, M8).
/// Recording the end makes that class of defect *checkable* rather than
/// discoverable only by someone re-reading the Lean source.
pub const ENDS_HEAD: u8 = 1;
pub const ENDS_TAIL: u8 = 2;

/// `Variance.reverse`.
#[inline]
pub fn vrev(p: i8) -> i8 {
    -p
}

/// `Variance.compose`: entering a `v`-position inside a `p`-position.
#[inline]
pub fn vcompose(p: i8, v: i8) -> i8 {
    if p == COV {
        v
    } else if p == CON {
        vrev(v)
    } else {
        INV
    }
}

/// `Variance.Le`: reflexive, with `invariant` on top.
#[inline]
pub fn vle(a: i8, b: i8) -> bool {
    b == INV || a == b
}

/// Least upper bound in `Variance.Le`.  `None` is the unit (absent).
#[inline]
pub fn vjoin(a: Option<i8>, b: Option<i8>) -> Option<i8> {
    match (a, b) {
        (None, b) => b,
        (a, None) => a,
        (Some(x), Some(y)) => Some(if x == y { x } else { INV }),
    }
}

// ---------------------------------------------------------------------------
// Values — Python lines 116-124
// ---------------------------------------------------------------------------

pub type ValId = u32;
pub type NameId = u32;

/// The value shape tag — Python's `v[0]`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Tag {
    Lit,
    Var,
    Tuple,
    Box,
    Bot,
    MutB,
    ShrB,
    MutL,
    ShrL,
    Adt,
    Cons,
}

impl Tag {
    pub fn py(self) -> &'static str {
        match self {
            Tag::Lit => "lit",
            Tag::Var => "var",
            Tag::Tuple => "tuple",
            Tag::Box => "box",
            Tag::Bot => "bot",
            Tag::MutB => "mutb",
            Tag::ShrB => "shrb",
            Tag::MutL => "mutl",
            Tag::ShrL => "shrl",
            Tag::Adt => "adt",
            Tag::Cons => "cons",
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Val {
    Lit,
    Var(NameId),
    Tuple(Vec<ValId>),
    Box(ValId),
    Bot(ValId),
    /// `('mutb', promise, current)`
    MutB(ValId, ValId),
    ShrB(ValId),
    MutL(ValId),
    ShrL(ValId),
    Adt(NameId, Vec<ValId>),
    /// `('cons', T, n, args, fields)`
    Cons(NameId, usize, Vec<ValId>, Vec<ValId>),
}

impl Val {
    pub fn tag(&self) -> Tag {
        match self {
            Val::Lit => Tag::Lit,
            Val::Var(_) => Tag::Var,
            Val::Tuple(_) => Tag::Tuple,
            Val::Box(_) => Tag::Box,
            Val::Bot(_) => Tag::Bot,
            Val::MutB(_, _) => Tag::MutB,
            Val::ShrB(_) => Tag::ShrB,
            Val::MutL(_) => Tag::MutL,
            Val::ShrL(_) => Tag::ShrL,
            Val::Adt(_, _) => Tag::Adt,
            Val::Cons(_, _, _, _) => Tag::Cons,
        }
    }
}

/// A hash-consing arena for values.
///
/// Python compares value tuples with `==`, never with `is`, so values carry no
/// identity semantics and interning them is faithful.  It makes `canon`'s
/// `repr(d.a)` (Python line 1114) exactly a `ValId` comparison and lets
/// `size_of` be memoised.
#[derive(Default)]
pub struct ValArena {
    pub vals: Vec<Val>,
    map: HashMap<Val, ValId>,
    size: Vec<u32>,
}

impl ValArena {
    pub fn intern(&mut self, v: Val) -> ValId {
        if let Some(&id) = self.map.get(&v) {
            return id;
        }
        // `size_of`, Python lines 129-144
        let s: u32 = 1 + match &v {
            Val::Lit | Val::Var(_) => 0,
            Val::Tuple(xs) => xs.iter().map(|&x| self.size[x as usize]).sum(),
            Val::MutB(a, b) => self.size[*a as usize] + self.size[*b as usize],
            Val::Box(a) | Val::Bot(a) | Val::MutL(a) | Val::ShrL(a) | Val::ShrB(a) => {
                self.size[*a as usize]
            }
            Val::Adt(_, xs) => xs.iter().map(|&x| self.size[x as usize]).sum(),
            Val::Cons(_, _, xs, fs) => {
                xs.iter().map(|&x| self.size[x as usize]).sum::<u32>()
                    + fs.iter().map(|&x| self.size[x as usize]).sum::<u32>()
            }
        };
        // `size_of` for a `var`/`lit` is 1, and the arithmetic above already
        // gives that.  A `Val::Lit`/`Val::Var` has no children.
        let id = self.vals.len() as ValId;
        self.vals.push(v.clone());
        self.size.push(s);
        self.map.insert(v, id);
        id
    }

    #[inline]
    pub fn get(&self, id: ValId) -> &Val {
        &self.vals[id as usize]
    }

    #[inline]
    pub fn tag(&self, id: ValId) -> Tag {
        self.vals[id as usize].tag()
    }

    /// `Value.size` — Python `size_of`, lines 129-144.
    #[inline]
    pub fn size_of(&self, id: ValId) -> u32 {
        self.size[id as usize]
    }

    /// The declaration name of an `adt` or a `cons` — both store it at index 1
    /// of the Python tuple, which is why `_sv_desc` can write `sv_left(s)[1]`
    /// (Python line 522) without knowing which of the two it has.
    pub fn decl_name(&self, id: ValId) -> Option<NameId> {
        match self.get(id) {
            Val::Adt(t, _) | Val::Cons(t, _, _, _) => Some(*t),
            _ => None,
        }
    }
}

// ---------------------------------------------------------------------------
// Declarations — Python lines 262-300
// ---------------------------------------------------------------------------

#[derive(Debug)]
pub struct Decl {
    pub name: NameId,
    pub tyvars: Vec<NameId>,
    /// One per type variable.  `RefCell` because Python mutates the field in
    /// place *after* inserting the declaration into `DECLS`
    /// (e.g. `DECLS["Tc"].variances = infer_variances(DECLS["Tc"])`).
    pub variances: RefCell<Vec<i8>>,
    /// A list of constructors, each a list of declared field types.
    pub ctors: Vec<Vec<ValId>>,
}

impl Decl {
    pub fn new(name: NameId, tyvars: Vec<NameId>, variances: Vec<i8>, ctors: Vec<Vec<ValId>>) -> Rc<Decl> {
        Rc::new(Decl {
            name,
            tyvars,
            variances: RefCell::new(variances),
            ctors,
        })
    }

    #[inline]
    pub fn variance(&self, j: usize) -> Res<i8> {
        self.variances
            .borrow()
            .get(j)
            .copied()
            .ok_or(Err::Index("Decl.variances"))
    }

    pub fn tyvar_index(&self, nm: NameId) -> Option<usize> {
        self.tyvars.iter().position(|&x| x == nm)
    }
}

/// A string interner for declaration and type-variable names.
#[derive(Default)]
pub struct Names {
    pub strs: Vec<String>,
    map: HashMap<String, NameId>,
}

impl Names {
    pub fn id(&mut self, s: &str) -> NameId {
        if let Some(&i) = self.map.get(s) {
            return i;
        }
        let i = self.strs.len() as NameId;
        self.strs.push(s.to_string());
        self.map.insert(s.to_string(), i);
        i
    }
    pub fn str(&self, i: NameId) -> &str {
        &self.strs[i as usize]
    }
}

/// `DECLS`, an *ordered* map — Python dicts preserve insertion order and
/// `rng.choice(list(DECLS))` depends on it.
#[derive(Default)]
pub struct Decls {
    pub order: Vec<NameId>,
    pub map: HashMap<NameId, Rc<Decl>>,
}

impl Decls {
    pub fn clear(&mut self) {
        self.order.clear();
        self.map.clear();
    }
    pub fn insert(&mut self, d: Rc<Decl>) {
        if !self.map.contains_key(&d.name) {
            self.order.push(d.name);
        }
        self.map.insert(d.name, d);
    }
    /// `DECLS[name]`, raising `KeyError` when absent — which the drivers catch.
    pub fn get(&self, n: NameId) -> Res<&Rc<Decl>> {
        self.map.get(&n).ok_or(Err::Key("DECLS"))
    }
    pub fn contains(&self, n: NameId) -> bool {
        self.map.contains_key(&n)
    }
    pub fn is_empty(&self) -> bool {
        self.order.is_empty()
    }
}
