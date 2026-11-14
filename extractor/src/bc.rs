//! The BC crate syntax (`lean/BorrowCheck/BC/Syntax/Grammar.lean`): an abstract
//! syntax tree and its printer.
//!
//! Part of the trusted computing base: every node prints as the production of
//! the grammar of the same name, with no simplification.

use std::fmt::Write;

/// A lifetime `'a` (the name, without the tick).
pub type Lft = String;

/// An integer type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IntTy {
    U8,
    U16,
    U32,
    U64,
    U128,
    Usize,
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
}

impl IntTy {
    pub fn name(self) -> &'static str {
        match self {
            IntTy::U8 => "u8",
            IntTy::U16 => "u16",
            IntTy::U32 => "u32",
            IntTy::U64 => "u64",
            IntTy::U128 => "u128",
            IntTy::Usize => "usize",
            IntTy::I8 => "i8",
            IntTy::I16 => "i16",
            IntTy::I32 => "i32",
            IntTy::I64 => "i64",
            IntTy::I128 => "i128",
            IntTy::Isize => "isize",
        }
    }
}

impl std::fmt::Display for IntTy {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.name())
    }
}

/// A binary operator of the grammar.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Shl,
    Shr,
    BitXor,
    BitAnd,
    BitOr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl BinOp {
    pub fn symbol(self) -> &'static str {
        match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Rem => "%",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
            BinOp::BitXor => "^",
            BinOp::BitAnd => "&",
            BinOp::BitOr => "|",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
        }
    }
}

/// The variance of a parameter of a type declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Variance {
    Covariant,
    Contravariant,
    Invariant,
}

impl Variance {
    pub fn symbol(self) -> &'static str {
        match self {
            Variance::Covariant => "+",
            Variance::Contravariant => "-",
            Variance::Invariant => "=",
        }
    }
}

/// A bound of a type variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bound {
    Move,
    Copy,
    Forget,
    Call,
}

impl Bound {
    pub fn name(self) -> &'static str {
        match self {
            Bound::Move => "Move",
            Bound::Copy => "Copy",
            Bound::Forget => "Forget",
            Bound::Call => "Call",
        }
    }
}

/// A type (`bc_ty`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    Bool,
    Int(IntTy),
    /// A type parameter.
    Var(String),
    /// `T<'a…, τ…>`.
    Adt(String, Vec<Lft>, Vec<Ty>),
    /// `Box<τ>`.
    Box(Box<Ty>),
    /// `&'a mut τ`.
    MutRef(Lft, Box<Ty>),
    /// `&'a τ`.
    ShrRef(Lft, Box<Ty>),
    /// `&'a mut (τ_p | τ_c)`.
    MutBorrow(Lft, Box<Ty>, Box<Ty>),
    /// `⊥(τ)`.
    Bot(Box<Ty>),
    /// `(τ₀, τ₁, …)`.
    Tuple(Vec<Ty>),
    /// `for<'x…> fn(τ…) -> τ`, or `(for<'x…> fn(τ…) -> τ where 'a <= 'b, …)`
    /// with constraints.
    FnPtr {
        bound: Vec<Lft>,
        inputs: Vec<Ty>,
        output: Box<Ty>,
        constraints: Vec<(Lft, Lft)>,
    },
}

/// A literal (`bc_lit`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Lit {
    Bool(bool),
    /// An integer literal: its value and its type.
    Int(i128, IntTy),
}

/// A projection of a place.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Proj {
    Deref,
    /// `p.k`: the field `k` of a tuple.
    Field(usize),
    /// `(p as T::C).k` (`ctor = Some C`) or `(p as S).k`: the field `k` of a
    /// constructor.
    ConsField { ty: String, ctor: Option<String>, field: usize },
}

/// A place (`bc_place`): `@out` is the variable `None`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    pub var: Option<String>,
    pub projs: Vec<Proj>,
}

impl Place {
    pub fn var(x: &str) -> Place {
        Place { var: Some(x.to_owned()), projs: vec![] }
    }
    pub fn out() -> Place {
        Place { var: None, projs: vec![] }
    }
    pub fn proj(&self, p: Proj) -> Place {
        let mut q = self.clone();
        q.projs.push(p);
        q
    }
}

/// An operand (`bc_op`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Op {
    Move(Place),
    Copy(Place),
    Lit(Lit),
    Tuple(Vec<Op>),
    /// `T::<τ…>::C(op…)` (`ctor = Some C`) or `S::<τ…>(op…)`: no lifetime
    /// arguments.
    Cons {
        ty: String,
        tys: Vec<Ty>,
        ctor: Option<String>,
        args: Vec<Op>,
    },
}

/// An rvalue (`bc_rv`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rv {
    Op(Op),
    MutBorrow(Place),
    TwoPhaseBorrow(Place),
    ShrBorrow(Place),
    /// `op ⊙ op`.
    BinOp(Op, BinOp, Op),
    Not(Op),
    Neg(Op),
    /// `op as τ_int`.
    Cast(Op, IntTy),
    BoxNew(Op),
    /// `for<'x…> f::<'a…, τ…>`: a pointer to `f`, binding the lifetimes `'x…`.
    FnPtr {
        bound: Vec<Lft>,
        fun: String,
        lfts: Vec<Lft>,
        tys: Vec<Ty>,
    },
}

/// A statement (`bc_stmt`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    Assign(Place, Rv),
    /// `p = f::<'a…, τ…>(op…);`
    Call {
        dest: Place,
        fun: String,
        lfts: Vec<Lft>,
        tys: Vec<Ty>,
        args: Vec<Op>,
    },
    /// `p = (op)::<'a…>(op…);`: a call through the function pointer `op`.
    CallPtr {
        dest: Place,
        fun: Op,
        lfts: Vec<Lft>,
        args: Vec<Op>,
    },
    Abort,
    /// `free p;`
    Free(Place),
    Return,
    Break(usize),
    Continue(usize),
    Nop,
    /// `switch p { lit => {b}, …, _ => {b} }`
    Switch {
        place: Place,
        arms: Vec<(Lit, Block)>,
        otherwise: Option<Block>,
    },
    /// `if p {b} else {b}`
    If(Place, Block, Block),
    /// `match p { T::C => {b}, … }`
    Match {
        place: Place,
        ty: String,
        arms: Vec<(String, Block)>,
    },
    Loop(Block),
}

pub type Block = Vec<Stmt>;

/// A parameter of a type declaration: its variance (`+`, `-`, `=`) and either a
/// lifetime or a type variable with its bounds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TyParam {
    Lft(Variance, Lft),
    Ty(Variance, String, Vec<Bound>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeKind {
    Enum(Vec<Variant>),
    /// A struct with named fields (all names `Some`) or a tuple struct (all
    /// names `None`).
    Struct(Vec<(Option<String>, Ty)>),
    External,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Variant {
    pub name: String,
    pub fields: Vec<(Option<String>, Ty)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeDecl {
    pub name: String,
    pub params: Vec<TyParam>,
    /// `'b <= 'a`: `(b, a)`.
    pub constraints: Vec<(Lft, Lft)>,
    /// `has Move if A: Move and …` (`None`: no `has Move` clause).
    pub has_move: Option<Vec<String>>,
    pub has_copy: Option<Vec<String>>,
    pub kind: TypeKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunDecl {
    pub name: String,
    pub lfts: Vec<Lft>,
    /// The type parameters with their bounds.
    pub tparams: Vec<(String, Vec<Bound>)>,
    pub inputs: Vec<(String, Ty)>,
    pub output: Ty,
    pub constraints: Vec<(Lft, Lft)>,
    /// `None`: an external function.
    pub body: Option<(Vec<(String, Ty)>, Block)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    Type(TypeDecl),
    Fun(FunDecl),
    /// A Lean comment line before an item.
    Comment(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Crate {
    /// The Lean name of the crate (`crate <name> begin … end`).
    pub name: String,
    pub items: Vec<Item>,
}

// ---------------------------------------------------------------------------
// Printer

fn sep<T>(xs: &[T], s: &str, f: impl Fn(&T) -> String) -> String {
    xs.iter().map(f).collect::<Vec<_>>().join(s)
}

fn lft(a: &Lft) -> String {
    format!("'{a}")
}

fn generic_args(lfts: &[Lft], tys: &[Ty]) -> String {
    let mut args: Vec<String> = lfts.iter().map(lft).collect();
    args.extend(tys.iter().map(ty));
    args.join(", ")
}

pub fn ty(t: &Ty) -> String {
    match t {
        Ty::Bool => "bool".to_owned(),
        Ty::Int(i) => i.to_string(),
        Ty::Var(a) => a.clone(),
        Ty::Adt(n, lfts, tys) if lfts.is_empty() && tys.is_empty() => n.clone(),
        Ty::Adt(n, lfts, tys) => format!("{n}<{}>", generic_args(lfts, tys)),
        Ty::Box(t) => format!("Box<{}>", ty(t)),
        Ty::MutRef(a, t) => format!("&{} mut {}", lft(a), ty(t)),
        Ty::ShrRef(a, t) => format!("&{} {}", lft(a), ty(t)),
        Ty::MutBorrow(a, p, c) => format!("&{} mut ({} | {})", lft(a), ty(p), ty(c)),
        Ty::Bot(t) => format!("⊥({})", ty(t)),
        Ty::Tuple(ts) if ts.len() == 1 => format!("({},)", ty(&ts[0])),
        Ty::Tuple(ts) => format!("({})", sep(ts, ", ", ty)),
        Ty::FnPtr { bound, inputs, output, constraints } => {
            let mut s = String::new();
            if !bound.is_empty() {
                write!(s, "for<{}> ", sep(bound, ", ", lft)).unwrap();
            }
            write!(s, "fn({}) -> {}", sep(inputs, ", ", ty), ty(output)).unwrap();
            if constraints.is_empty() {
                s
            } else {
                format!("({s} where {})", sep(constraints, ", ", constraint))
            }
        }
    }
}

fn constraint(c: &(Lft, Lft)) -> String {
    format!("{} <= {}", lft(&c.0), lft(&c.1))
}

fn lit(l: &Lit) -> String {
    match l {
        Lit::Bool(b) => b.to_string(),
        Lit::Int(n, t) if *n < 0 => format!("(-{}{t})", n.unsigned_abs()),
        Lit::Int(n, t) => format!("{n}{t}"),
    }
}

/// A place in a position where the grammar expects `bc_place:max`.
fn place_atom(p: &Place) -> String {
    if p.projs.last() == Some(&Proj::Deref) {
        format!("({})", place(p))
    } else {
        place(p)
    }
}

pub fn place(p: &Place) -> String {
    match p.projs.split_last() {
        None => match &p.var {
            Some(x) => x.clone(),
            None => "@out".to_owned(),
        },
        Some((last, init)) => {
            let q = Place { var: p.var.clone(), projs: init.to_vec() };
            match last {
                Proj::Deref => format!("*{}", place_atom(&q)),
                Proj::Field(k) => format!("{}.{k}", place_atom(&q)),
                Proj::ConsField { ty, ctor, field } => {
                    let c = ctor.as_ref().map(|c| format!("::{c}")).unwrap_or_default();
                    format!("({} as {ty}{c}).{field}", place(&q))
                }
            }
        }
    }
}

fn turbofish(lfts: &[Lft], tys: &[Ty]) -> String {
    if lfts.is_empty() && tys.is_empty() {
        String::new()
    } else {
        format!("::<{}>", generic_args(lfts, tys))
    }
}

pub fn op(o: &Op) -> String {
    match o {
        Op::Move(p) => format!("move {}", place(p)),
        Op::Copy(p) => format!("copy {}", place(p)),
        Op::Lit(l) => lit(l),
        Op::Tuple(os) if os.len() == 1 => format!("({},)", op(&os[0])),
        Op::Tuple(os) => format!("({})", sep(os, ", ", op)),
        Op::Cons { ty, tys, ctor, args } => {
            let mut s = format!("{ty}{}", turbofish(&[], tys));
            if let Some(c) = ctor {
                write!(s, "::{c}").unwrap();
            }
            if !args.is_empty() {
                write!(s, "({})", sep(args, ", ", op)).unwrap();
            }
            s
        }
    }
}

/// An rvalue. The operands of `⊙`, `!`, `-`, `as` need no parentheses: they are
/// operands (`bc_op`), which contain no operator (a negative literal is
/// parenthesized by `lit`).
fn rv(r: &Rv) -> String {
    match r {
        Rv::Op(o) => op(o),
        Rv::MutBorrow(p) => format!("&mut {}", place(p)),
        Rv::TwoPhaseBorrow(p) => format!("&two_phase {}", place(p)),
        Rv::ShrBorrow(p) => format!("&{}", place(p)),
        Rv::BinOp(a, o, b) => format!("{} {} {}", op(a), o.symbol(), op(b)),
        Rv::Not(a) => format!("!{}", op(a)),
        Rv::Neg(a) => format!("-{}", op(a)),
        Rv::Cast(a, t) => format!("{} as {t}", op(a)),
        Rv::BoxNew(a) => format!("Box::new({})", op(a)),
        Rv::FnPtr { bound, fun, lfts, tys } => {
            format!("for<{}> {fun}{}", sep(bound, ", ", lft), turbofish(lfts, tys))
        }
    }
}

fn indent(out: &mut String, n: usize) {
    for _ in 0..n {
        out.push_str("  ");
    }
}

fn block(out: &mut String, b: &Block, n: usize) {
    out.push_str("{\n");
    for s in b {
        stmt(out, s, n + 1);
    }
    indent(out, n);
    out.push('}');
}

fn stmt(out: &mut String, s: &Stmt, n: usize) {
    indent(out, n);
    match s {
        Stmt::Assign(p, r) => writeln!(out, "{} = {};", place(p), rv(r)).unwrap(),
        Stmt::Call { dest, fun, lfts, tys, args } => writeln!(
            out,
            "{} = {fun}{}({});",
            place(dest),
            turbofish(lfts, tys),
            sep(args, ", ", op)
        )
        .unwrap(),
        Stmt::CallPtr { dest, fun, lfts, args } => writeln!(
            out,
            "{} = ({}){}({});",
            place(dest),
            op(fun),
            turbofish(lfts, &[]),
            sep(args, ", ", op)
        )
        .unwrap(),
        Stmt::Abort => out.push_str("abort;\n"),
        Stmt::Free(p) => writeln!(out, "free {};", place(p)).unwrap(),
        Stmt::Return => out.push_str("return;\n"),
        Stmt::Break(0) => out.push_str("break;\n"),
        Stmt::Break(k) => writeln!(out, "break {k};").unwrap(),
        Stmt::Continue(0) => out.push_str("continue;\n"),
        Stmt::Continue(k) => writeln!(out, "continue {k};").unwrap(),
        Stmt::Nop => out.push_str("nop;\n"),
        Stmt::Switch { place: p, arms, otherwise } => {
            writeln!(out, "switch {} {{", place(p)).unwrap();
            for (l, b) in arms {
                indent(out, n + 1);
                write!(out, "{} => ", lit(l)).unwrap();
                block(out, b, n + 1);
                out.push_str(",\n");
            }
            if let Some(b) = otherwise {
                indent(out, n + 1);
                out.push_str("_ => ");
                block(out, b, n + 1);
                out.push_str(",\n");
            }
            indent(out, n);
            out.push_str("}\n");
        }
        Stmt::If(p, b1, b2) => {
            write!(out, "if {} ", place(p)).unwrap();
            block(out, b1, n);
            out.push_str(" else ");
            block(out, b2, n);
            out.push('\n');
        }
        Stmt::Match { place: p, ty, arms } => {
            writeln!(out, "match {} {{", place(p)).unwrap();
            for (c, b) in arms {
                indent(out, n + 1);
                write!(out, "{ty}::{c} => ").unwrap();
                block(out, b, n + 1);
                out.push_str(",\n");
            }
            indent(out, n);
            out.push_str("}\n");
        }
        Stmt::Loop(b) => {
            out.push_str("loop ");
            block(out, b, n);
            out.push('\n');
        }
    }
}

fn bounds(x: &str, bs: &[Bound]) -> String {
    if bs.is_empty() { x.to_owned() } else { format!("{x}: {}", sep(bs, " + ", |b| b.name().to_owned())) }
}

fn has(kw: &str, conds: &Option<Vec<String>>) -> Option<String> {
    conds.as_ref().map(|cs| {
        if cs.is_empty() {
            format!("has {kw}")
        } else {
            format!("has {kw} if {}", sep(cs, " and ", |a| format!("{a}: {kw}")))
        }
    })
}

fn fields(fs: &[(Option<String>, Ty)]) -> String {
    sep(fs, ", ", |(n, t)| match n {
        Some(n) => format!("{n}: {}", ty(t)),
        None => ty(t),
    })
}

fn type_decl(out: &mut String, d: &TypeDecl) {
    let params = if d.params.is_empty() {
        String::new()
    } else {
        format!(
            "<{}>",
            sep(&d.params, ", ", |p| match p {
                TyParam::Lft(v, a) => format!("{}{}", v.symbol(), lft(a)),
                TyParam::Ty(v, a, bs) => format!("{}{}", v.symbol(), bounds(a, bs)),
            })
        )
    };
    let mut clauses = String::new();
    if !d.constraints.is_empty() {
        write!(clauses, " where {}", sep(&d.constraints, ", ", constraint)).unwrap();
    }
    let hs: Vec<String> =
        [has("Move", &d.has_move), has("Copy", &d.has_copy)].into_iter().flatten().collect();
    if !hs.is_empty() {
        write!(clauses, " {}", hs.join(", ")).unwrap();
    }
    indent(out, 1);
    match &d.kind {
        TypeKind::External => writeln!(out, "external type {}{params}{clauses};", d.name).unwrap(),
        TypeKind::Struct(fs) if fs.is_empty() => {
            writeln!(out, "struct {}{params}{clauses};", d.name).unwrap()
        }
        TypeKind::Struct(fs) if fs[0].0.is_none() => {
            writeln!(out, "struct {}{params}({}){clauses};", d.name, fields(fs)).unwrap()
        }
        TypeKind::Struct(fs) => {
            writeln!(out, "struct {}{params}{clauses} {{ {} }}", d.name, fields(fs)).unwrap()
        }
        TypeKind::Enum(vs) => {
            writeln!(out, "enum {}{params}{clauses} {{", d.name).unwrap();
            for v in vs {
                indent(out, 2);
                if v.fields.is_empty() {
                    writeln!(out, "{},", v.name).unwrap();
                } else if v.fields[0].0.is_none() {
                    writeln!(out, "{}({}),", v.name, fields(&v.fields)).unwrap();
                } else {
                    writeln!(out, "{} {{ {} }},", v.name, fields(&v.fields)).unwrap();
                }
            }
            indent(out, 1);
            out.push_str("}\n");
        }
    }
}

fn fun_decl(out: &mut String, f: &FunDecl) {
    let mut params: Vec<String> = f.lfts.iter().map(lft).collect();
    params.extend(f.tparams.iter().map(|(a, bs)| bounds(a, bs)));
    let params = if params.is_empty() { String::new() } else { format!("<{}>", params.join(", ")) };
    let inputs = sep(&f.inputs, ", ", |(x, t)| format!("{x}: {}", ty(t)));
    let mut sig = format!("fn {}{params}({inputs}) -> {}", f.name, ty(&f.output));
    if !f.constraints.is_empty() {
        write!(sig, " where {}", sep(&f.constraints, ", ", constraint)).unwrap();
    }
    indent(out, 1);
    match &f.body {
        None => writeln!(out, "external {sig};").unwrap(),
        Some((locals, body)) => {
            writeln!(out, "{sig} {{").unwrap();
            for (x, t) in locals {
                indent(out, 2);
                writeln!(out, "let {x}: {};", ty(t)).unwrap();
            }
            if !locals.is_empty() {
                out.push('\n');
            }
            for s in body {
                stmt(out, s, 2);
            }
            indent(out, 1);
            out.push_str("}\n");
        }
    }
}

/// Print a crate as a Lean file.
pub fn crate_file(c: &Crate, header: &str) -> String {
    let mut out = String::new();
    out.push_str(header);
    out.push_str("import BorrowCheck.BC.Syntax.Elab\n\n");
    writeln!(out, "crate {} begin", c.name).unwrap();
    for (i, it) in c.items.iter().enumerate() {
        // a blank line between declarations; a comment stays with the next one
        if i > 0 && !matches!(c.items[i - 1], Item::Comment(_)) {
            out.push('\n');
        }
        match it {
            Item::Type(d) => type_decl(&mut out, d),
            Item::Fun(f) => fun_decl(&mut out, f),
            Item::Comment(s) => {
                indent(&mut out, 1);
                writeln!(out, "-- {s}").unwrap()
            }
        }
    }
    out.push_str("end\n");
    out
}
