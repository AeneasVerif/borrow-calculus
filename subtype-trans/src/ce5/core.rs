//! ce5 core: interned symbols, variance, the hash-consed `Val`, and the
//! Python-`repr`-faithful printers.
//!
//! Port of the value layer of `reports/ce5_prover.py` (lines 34-83).  Values in
//! the Python are hashable tuples with a string tag; here they are `Rc`-shared
//! nodes with a cached hash, so equality is (pointer or) a hash-guarded
//! structural compare and hashing is O(1) per level — the same asymptotics as
//! CPython's tuple hashing, which the 42.4 M-triple search relies on.

use std::cell::RefCell;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

// ---------------------------------------------------------------------------
// Interned symbols — lifetime names, type-variable names, declaration names and
// literal type names all live in one table.
// ---------------------------------------------------------------------------

pub type Sym = u32;
/// A lifetime option: `None` is the empty lifetime, `Some` a named one.
pub type Lft = Option<Sym>;

#[derive(Default)]
struct Interner {
    names: Vec<Rc<str>>,
    map: std::collections::HashMap<Rc<str>, u32>,
}

thread_local! {
    static SYMS: RefCell<Interner> = RefCell::new(Interner::default());
}

pub fn intern(s: &str) -> Sym {
    SYMS.with(|t| {
        let mut t = t.borrow_mut();
        if let Some(&i) = t.map.get(s) {
            return i;
        }
        let rc: Rc<str> = Rc::from(s);
        let i = t.names.len() as u32;
        t.names.push(rc.clone());
        t.map.insert(rc, i);
        i
    })
}

pub fn name(s: Sym) -> Rc<str> {
    SYMS.with(|t| t.borrow().names[s as usize].clone())
}

fn lft_repr(a: Lft) -> String {
    match a {
        None => "None".to_string(),
        Some(s) => format!("'{}'", name(s)),
    }
}

// ---------------------------------------------------------------------------
// Variance — `Declarations.lean:31/37`, Python lines 55-83.
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Var {
    Cov,
    Contra,
    Inv,
}

impl Var {
    pub fn reverse(self) -> Var {
        match self {
            Var::Cov => Var::Contra,
            Var::Contra => Var::Cov,
            Var::Inv => Var::Inv,
        }
    }
    /// `Variance.Le`: `_ ≤ .invariant`, else equality.
    pub fn le(self, q: Var) -> bool {
        q == Var::Inv || self == q
    }
    /// `Variance.compose`.
    pub fn compose(self, w: Var) -> Var {
        match self {
            Var::Cov => w,
            Var::Contra => w.reverse(),
            Var::Inv => Var::Inv,
        }
    }
    pub fn glyph(self) -> char {
        match self {
            Var::Cov => '+',
            Var::Contra => '-',
            Var::Inv => '=',
        }
    }
}

// ---------------------------------------------------------------------------
// Values.
// ---------------------------------------------------------------------------

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Node {
    Lit(Sym),
    Var(Sym),
    Tuple(Vec<Val>),
    MutBorrow(Lft, Val, Val),
    ShrBorrow(Lft, Val),
    MutLoan(Lft, Val),
    ShrLoan(Lft, Val),
    Boxed(Val),
    Adt(Sym, Vec<Lft>, Vec<Val>),
    Cons(Sym, usize, Vec<Lft>, Vec<Val>, Vec<Val>),
    Bot(Val),
}

pub struct VN {
    h: u64,
    pub n: Node,
}

#[derive(Clone)]
pub struct Val(Rc<VN>);

impl Val {
    fn mk(n: Node) -> Val {
        let mut hs = DefaultHasher::new();
        n.hash(&mut hs);
        Val(Rc::new(VN { h: hs.finish(), n }))
    }
    pub fn node(&self) -> &Node {
        &self.0.n
    }
}

impl Hash for Val {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.0.h);
    }
}

impl PartialEq for Val {
    fn eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0) || (self.0.h == other.0.h && self.0.n == other.0.n)
    }
}

impl Eq for Val {}

// -- constructors, mirroring the Python `Lit`/`Var`/… lambdas -----------------

pub fn lit(t: Sym) -> Val {
    Val::mk(Node::Lit(t))
}
pub fn var(a: Sym) -> Val {
    Val::mk(Node::Var(a))
}
pub fn tup(vs: Vec<Val>) -> Val {
    Val::mk(Node::Tuple(vs))
}
pub fn mb(a: Lft, tp: Val, tc: Val) -> Val {
    Val::mk(Node::MutBorrow(a, tp, tc))
}
pub fn sb(a: Lft, t: Val) -> Val {
    Val::mk(Node::ShrBorrow(a, t))
}
pub fn ml(a: Lft, t: Val) -> Val {
    Val::mk(Node::MutLoan(a, t))
}
pub fn sl(a: Lft, t: Val) -> Val {
    Val::mk(Node::ShrLoan(a, t))
}
pub fn boxed(t: Val) -> Val {
    Val::mk(Node::Boxed(t))
}
pub fn adt(t: Sym, als: Vec<Lft>, ts: Vec<Val>) -> Val {
    Val::mk(Node::Adt(t, als, ts))
}
pub fn cons(t: Sym, n: usize, als: Vec<Lft>, ts: Vec<Val>, us: Vec<Val>) -> Val {
    Val::mk(Node::Cons(t, n, als, ts, us))
}
pub fn bot(t: Val) -> Val {
    Val::mk(Node::Bot(t))
}

// -- convenience string-taking constructors, for the harnesses ----------------

pub fn litn(t: &str) -> Val {
    lit(intern(t))
}
pub fn varn(a: &str) -> Val {
    var(intern(a))
}
pub fn lopt(a: Option<&str>) -> Lft {
    a.map(intern)
}

// ---------------------------------------------------------------------------
// Python-`repr` faithful printing.  Only ever emitted on a failing check (and
// on the one sanity line that prints a `fieldTypes` result), so it must match
// CPython's tuple `repr` exactly — including the trailing comma of a 1-tuple.
// ---------------------------------------------------------------------------

/// `repr(seq)` for a Python tuple: `()`, `(x,)`, `(x, y)`.
pub fn pytuple(items: &[String]) -> String {
    match items.len() {
        0 => "()".to_string(),
        1 => format!("({},)", items[0]),
        _ => format!("({})", items.join(", ")),
    }
}

pub fn repr_val(v: &Val) -> String {
    match v.node() {
        Node::Lit(t) => format!("('lit', '{}')", name(*t)),
        Node::Var(a) => format!("('var', '{}')", name(*a)),
        Node::Tuple(xs) => {
            let r: Vec<String> = xs.iter().map(repr_val).collect();
            format!("('tuple', {})", pytuple(&r))
        }
        Node::MutBorrow(a, p, c) => format!(
            "('mutBorrow', {}, {}, {})",
            lft_repr(*a),
            repr_val(p),
            repr_val(c)
        ),
        Node::ShrBorrow(a, t) => format!("('shrBorrow', {}, {})", lft_repr(*a), repr_val(t)),
        Node::MutLoan(a, t) => format!("('mutLoan', {}, {})", lft_repr(*a), repr_val(t)),
        Node::ShrLoan(a, t) => format!("('shrLoan', {}, {})", lft_repr(*a), repr_val(t)),
        Node::Boxed(t) => format!("('box', {})", repr_val(t)),
        Node::Adt(t, als, ts) => {
            let a: Vec<String> = als.iter().map(|x| lft_repr(*x)).collect();
            let s: Vec<String> = ts.iter().map(repr_val).collect();
            format!("('adt', '{}', {}, {})", name(*t), pytuple(&a), pytuple(&s))
        }
        Node::Cons(t, n, als, ts, us) => {
            let a: Vec<String> = als.iter().map(|x| lft_repr(*x)).collect();
            let s: Vec<String> = ts.iter().map(repr_val).collect();
            let u: Vec<String> = us.iter().map(repr_val).collect();
            format!(
                "('cons', '{}', {}, {}, {}, {})",
                name(*t),
                n,
                pytuple(&a),
                pytuple(&s),
                pytuple(&u)
            )
        }
        Node::Bot(t) => format!("('bot', {})", repr_val(t)),
    }
}

/// A tuple-of-values repr, for the one sanity line that prints `fieldTypes`.
pub fn repr_val_tuple(vs: &[Val]) -> String {
    let r: Vec<String> = vs.iter().map(repr_val).collect();
    pytuple(&r)
}

/// `ce5_prover.pp` — the human pretty-printer, used only inside failure
/// messages (Python lines 795-822).
pub fn pp(v: &Val) -> String {
    match v.node() {
        Node::Lit(t) => name(*t).to_string(),
        Node::Var(a) => name(*a).to_string(),
        Node::Tuple(xs) => {
            let r: Vec<String> = xs.iter().map(pp).collect();
            format!("({})", r.join(", "))
        }
        Node::MutBorrow(a, p, c) => {
            format!("&{} mut {}[{}]", opt_glyph(*a), pp(p), pp(c))
        }
        Node::ShrBorrow(a, t) => format!("&{} {}", opt_glyph(*a), pp(t)),
        Node::MutLoan(a, t) => format!("mutloan({}, {})", opt_glyph(*a), pp(t)),
        Node::ShrLoan(a, t) => format!("shrloan({}, {})", opt_glyph(*a), pp(t)),
        Node::Boxed(t) => format!("Box<{}>", pp(t)),
        Node::Adt(t, als, ts) => {
            let mut args: Vec<String> = als.iter().map(|x| opt_glyph(*x)).collect();
            args.extend(ts.iter().map(pp));
            format!("{}⟨{}⟩", name(*t), args.join(", "))
        }
        Node::Cons(t, n, als, ts, us) => {
            let mut args: Vec<String> = als.iter().map(|x| opt_glyph(*x)).collect();
            args.extend(ts.iter().map(pp));
            let u: Vec<String> = us.iter().map(pp).collect();
            format!("{}.C{}⟨{}⟩({})", name(*t), n, args.join(", "), u.join(", "))
        }
        Node::Bot(t) => format!("⊥<{}>", pp(t)),
    }
}

fn opt_glyph(a: Lft) -> String {
    match a {
        None => "∅".to_string(),
        Some(s) => name(s).to_string(),
    }
}
