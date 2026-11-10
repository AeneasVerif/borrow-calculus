//! Translation from Charon's LLBC to the BC crate syntax (`bc.rs`).
//!
//! Part of the trusted computing base: a direct, syntax-directed translation,
//! with no inference. Mapping table (Charon ↦ BC):
//!
//! Crate
//! - Charon's translation errors (Charon drops the items it fails on) and the
//!   local items Charon reports errors on ↦ error.
//! - Roots: every local function with a body (used or not: free functions,
//!   methods of impls, default methods of traits, the bodies and shims of
//!   closures (unsupported: the state of a closure ↦ error), …), except Charon's drop glue (`Destruct::drop_glue`, replaced
//!   by the intrinsic `drop_glue`, below) and the initializers of globals.
//!   Extracted: the roots, the functions they call and the types all of these
//!   mention, transitively, plus every type of the crate.
//! - Never extracted nor checked (a known gap): the initializers of the
//!   crate's `const` and `static` globals, whose values are trusted (Charon
//!   translates their borrows of stack variables imprecisely); they are listed
//!   in a comment of the generated crate (`Not extracted nor checked`), as are
//!   the other local functions not extracted (`Not extracted`): Charon's drop
//!   glue (generated: it drops the fields and calls `Drop::drop`, a root) and
//!   the unused functions without body.
//! - Prelude, always emitted: `enum Result<+T> has Move if T: Move { Ok(T),
//!   Panic }`, the output type of every Rust function (panics and unwinding
//!   return `Panic`); on demand, the intrinsics `drop_glue`, `storage_dead`
//!   and `checked_⊙_τ` (which, like every function, take `'static` first).
//! - Globals: a constant `G : τ` ↦ `external fn G<'static>() -> τ` (evaluated
//!   at compile time: no `Result`), a static ↦ `external fn G<'static>() ->
//!   &'static τ`; an erased lifetime in the type of a global (a promoted
//!   constant) ↦ `'static`; `static mut`, generic globals ↦ error; their
//!   initializers: never extracted (above).
//! - Names: Charon's short name of the item (its last path element, when no
//!   other item has it), or else its path, joined with `__`, the crate's own
//!   name omitted; the names of the prelude are reserved, as are the Lean
//!   tokens (a clashing Rust item gets a `_` suffix; other identifiers that are
//!   tokens are written `«x»`). Name clashes are caught by the well-formedness of the
//!   crate.
//!
//! Types
//! - `bool`, integers ↦ the same; tuples, `Box<τ>` ↦ the same
//! - `&'a mut τ`, `&'a τ` ↦ the same; `T` ↦ `T`; ADT `A<'a…, τ…>` ↦ `A<'a…, τ…>`
//! - lifetimes: a named signature lifetime `'a` ↦ `'a`; the `i`-th unnamed one
//!   ↦ `'_si`; the body lifetime `i` ↦ `'_i`; an erased body lifetime ↦ a
//!   fresh `'_ei`; the `i`-th lifetime bound by the `d`-th enclosing binder ↦
//!   `'_bd_i`; `'static` ↦ `'static`
//! - a function item (zero-sized: the function is in its type) ↦ `()`
//! - `for<'x…> fn(τ…) -> τ` ↦ `(for<'x…> fn(τ…) -> Result<τ> where C)`, `C`
//!   the outlives constraints of the binder, the implied constraints (as for
//!   types, below) of the inputs and output that involve a bound lifetime, and
//!   `'x <= 'static` for every bound `'x` (as for functions); unsafe or
//!   variadic ↦ error; in a type declaration ↦ error (`'static`)
//! - anything else (char, floats, str, arrays, slices, `!`, raw pointers, dyn,
//!   associated types) ↦ error
//!
//! Declarations
//! - type: every type parameter `Forget + Call`; `has Move if` all the type
//!   parameters (Rust: every type is moveable); `has Copy if` the type
//!   parameters bounded by `Copy` in the crate's `impl Copy` for the type (no
//!   such impl: no `has Copy` clause); variances from rustc (bivariant ↦ `+`,
//!   unknown ↦ `=`); constraints: the declared outlives constraints, plus the
//!   implied ones of the fields (`&'a τ`: `'a <= 'r` for every `'r` in `τ`).
//!   A struct without body (opaque) ↦ `external type`.
//! - function: an extra first lifetime `'static`, with `'a <= 'static` for every
//!   other lifetime parameter `'a` (Rust: `'static` outlives every lifetime);
//!   every type parameter `Move + Forget`, plus `Copy` if bounded by `Copy`;
//!   `Destruct` and marker-trait bounds erased; other trait bounds ↦ error;
//!   `T: 'a` (Charon's `types_outlive`: declared, or implied by the signature,
//!   e.g. `T: 'a` for an input `&'a mut T`) erased; constraints: declared and
//!   implied (as for types) by the inputs and output; output `τ` ↦
//!   `Result<τ>`; no body ↦ `external fn` (trusted).
//! - a function without body (`external fn`): `unsafe` (an unsafe function,
//!   intrinsic or foreign item: a call to it or a pointer to it) ↦ error; a
//!   `T: 'a` bound ↦ error.
//!
//! Bodies (`ret` stands for `@out = Result::<τ>::Ok(move _0); return;` and
//! `panic` for `@out = Result::<τ>::Panic; return;`)
//! - locals: `_0` (the Rust return value) and the non-argument locals, named
//!   after the Rust variable when it is a unique, valid identifier, `x_i` or
//!   `_i` otherwise; temporaries `_rk` (call results), `_ck` (conditions),
//!   `_dk` (drop borrows), `_xk` (storage-dead borrows), `_uk` (the `()` of
//!   the `storage_dead` calls, one per body), `_gk` (globals)
//! - places: `*p` ↦ `*p`; field `k` of a tuple ↦ `p.k`, of the variant `C` of an
//!   enum `T` (resp. of a struct `S`) ↦ `(p as T::C).k` (resp. `(p as S).k`);
//!   others ↦ error
//! - operands: `copy p`, `move p`, `true`, `3u32`, `()` ↦ the same; a
//!   constant `G` (an operand or a place) ↦ `move _gk` (resp. `_gk`), a
//!   static `G` (a place) ↦ `*_gk`, with `_gk = G::<'static>();` before the
//!   statement
//! - a function item `f` coerced to a function pointer ↦ `for<'x…> f::<'static,
//!   'a…, τ…>`, the late-bound lifetimes of `f` bound (`'x…`); a function
//!   pointer constant ↦ error
//! - `p = op` ↦ `p = op`; `&p`, `&mut p`, `&two-phase-mut p` ↦ `&p`, `&mut p`,
//!   `&two_phase p`; a unique-immutable borrow (closures) ↦ `&mut p`
//! - `a ⊙ b` (wrapping, or UB on overflow: guarded by an explicit assert),
//!   `!a`, `-a`, `a as τ_int` ↦ the same; `a checked.⊙ b` ↦
//!   `checked_⊙_τ(a, b)`, an intrinsic returning `(τ, bool)`
//! - aggregates: tuple ↦ `(op…)`; struct ↦ `S::<τ…>(op…)`; variant ↦
//!   `E::<τ…>::C(op…)` (the lifetime arguments dropped)
//! - `storage_live`, place mentions, borrow-checker annotations (fake reads,
//!   type ascriptions), `nop` ↦ nothing
//! - `storage_dead x` ↦ `_xk = &mut x; _uk = storage_dead::<'static, '_xk,
//!   τ>(move _xk);`, `τ` the declared type of `x` (its BC type), whether `x`
//!   is initialized or moved out (no initialization analysis), with
//!   `storage_dead<'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> ()` (it cannot
//!   panic): it takes a value it can forget (no live loan into `x`) and gives
//!   back `⊥`. Charon (`--deallocate-all-locals`) also deallocates the
//!   arguments and the locals rustc leaves implicit before the exits
//!   (`return`, `unwind_continue`, `unwind_terminate`): translated alike (the
//!   return condition of BC, every local and input `⊥`, already implies
//!   them); not before the unwinding of an assertion Charon reconstructs
//!   (`assert!(c)`, `if c { panic!() }`: a bare `unwind_continue`, Charon
//!   losing its cleanup, drops included), where the return condition alone
//!   applies
//! - `dest = f::<'a…, τ…>(op…) ↳ unwind` ↦ `_rk = f::<'static, 'a…, τ…>(op…);
//!   match _rk { Result::Ok => { dest = move _rk.0; } Result::Panic => {
//!   unwind } }`; a call through a function pointer `(op)<'a…>(op…)` ↦ the
//!   same with `_rk = (op)::<'a…>(op…);`; a trait method of a known impl ↦ the impl's method;
//!   `Box::new(op)` ↦ `dest = Box::new(op);`; Box's `Drop::drop(move p)`
//!   (deallocating a box whose contents were moved out) ↦ `free *p;`
//! - a defaulted trait method, an unchecked operation (UB on overflow), an
//!   `isize`/`usize` literal out of the 32-bit range ↦ error
//! - `drop p ↳ unwind` ↦ `_dk = &mut p; _rk = drop_glue::<'static, '_dk,
//!   τ>(move _dk); match _rk { … }` with `drop_glue<'a, T>(x: &'a mut (⊥(T) |
//!   T))`; for a struct or a tuple without `Drop` impl, whose drop glue drops
//!   its fields in order, the drops of the fields `p.k` that need dropping (a
//!   `Box`, a type with a `Drop` impl, a type parameter, an external type, or
//!   a type with such a component), each with the same unwinding path
//! - `p = copy q`, `q` a mutable borrow (rustc's `CopyForDeref`, a copy only
//!   used to dereference `q`) ↦ `p = &mut *q`
//! - `assert(op == b) else panic ↳ unwind` ↦ `_ck = op; if _ck {} else {
//!   unwind }` (branches swapped when `b` is false)
//! - `panic ↳ unwind` ↦ `unwind`; `unwind_continue` ↦ `panic`;
//!   `unwind_terminate`, abort on failure of termination ↦ `abort`;
//!   `return` ↦ `ret`; `undefined_behavior` (`unreachable`) ↦ error
//! - `if op {…} else {…}` ↦ `_ck = op; if _ck {…} else {…}`; an integer
//!   switch ↦ `switch` (one arm per literal); a match on the variant of an enum
//!   ↦ `match`, one arm per variant (the `_` arm is copied to the variants it
//!   covers); `loop`, `break i`, `continue i` ↦ the same

use crate::bc;
use crate::errors::{Code, Unsupported};
use charon_lib::ast::*;
use charon_lib::llbc_ast as llbc;
use indexmap::IndexSet;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// The names of the prelude.
const RESULT: &str = "Result";
const DROP_GLUE: &str = "drop_glue";
const STORAGE_DEAD: &str = "storage_dead";

/// The identifier-like tokens of Lean with the crate syntax imported (the
/// values of `Lean.Parser.getTokenTable` after `import
/// BorrowCheck.BC.Syntax.Elab`), and the keywords of the crate syntax: an
/// identifier among them is written `«x»`, which the elaborator reads as `x`.
const TOKENS: &[&str] = &[
    "Box", "Call", "Copy", "Forget", "Move", "PiType", "Prop", "Sort", "StateRefT", "Type",
    "abbrev", "abort", "add_aesop_rules", "add_decl_doc", "alias", "and", "assert_not_exists",
    "assert_not_imported", "assumeInstancesCommuteDummy", "at", "attribute", "axiom", "begin",
    "bif", "binder_predicate", "bool", "break", "builtin_cbv_simproc", "builtin_cbv_simproc_decl",
    "builtin_dsimproc", "builtin_dsimproc_decl", "builtin_grind_propagator", "builtin_initialize",
    "builtin_simproc", "builtin_simproc_decl", "by", "by_elab", "calc", "catch", "cbv_eval",
    "cbv_simproc", "cbv_simproc_decl", "class", "coinductive", "coinductive_fixpoint", "continue",
    "copy", "crate", "dbg_trace", "declare_aesop_rule_sets", "declare_bitwise_int_theorems",
    "declare_bitwise_uint_theorems", "declare_command_config_elab",
    "declare_command_config_elab_legacy", "declare_config_elab", "declare_config_elab_legacy",
    "declare_core_config_elab", "declare_eval_bin", "declare_eval_bin_bitwise",
    "declare_eval_bin_bool_pred", "declare_int_theorems", "declare_simp_like_tactic",
    "declare_sint_simprocs", "declare_syntax_cat", "declare_term_config_elab",
    "declare_uint_simprocs", "declare_uint_theorems", "decreasing_by", "def",
    "def_eval_config_item", "def_wanted", "deprecate", "deprecated_module", "deprecated_syntax",
    "deriving", "do", "docs_to_verso", "dsimproc", "dsimproc_decl", "elab", "elab_rules",
    "elab_stx_quot", "else", "end", "erase_aesop_rules", "eval_prec", "eval_prio", "example",
    "exists", "export", "extend_docs", "extends", "external", "false", "finally", "for", "forall",
    "free", "from", "fun", "generalizing", "grind_annotated", "grind_pattern", "grind_propagator",
    "guard_min_heartbeats", "has", "have", "haveI", "hiding", "i128", "i16", "i32", "i64", "i8",
    "idbg", "if", "import", "in", "include", "include_str", "inductive", "inductive_fixpoint",
    "inferInstanceAs", "infix", "infixl", "infixr", "init_grind_norm", "init_quot", "initialize",
    "initialize_simps_projections", "insert_to_additive_translation", "instance",
    "instance_wanted", "irreducible_def", "isize", "kerodon", "leading_parser", "lemma", "let",
    "letI", "let_delayed", "let_expr", "let_fun", "let_impl_detail", "let_tmp", "library_note",
    "local", "logNamedError", "logNamedErrorAt", "logNamedWarning", "logNamedWarningAt", "loop",
    "macro", "macro_rules", "match", "match_expr", "matches", "max_prec", "meta",
    "mk_iff_of_inductive_prop", "mod_cast", "move", "mut", "mut_loan", "mutual", "namespace",
    "nat_lit", "no_index", "nofun", "nomatch", "noncomputable", "nonrec", "nop",
    "norm_cast_add_elim", "notation", "notation3", "omit", "opaque", "open", "partial",
    "partial_fixpoint", "postfix", "prefix", "private", "proof_wanted", "protected", "public",
    "recommended_spelling", "register_builtin_option", "register_error_explanation",
    "register_grind_attr", "register_hint", "register_label_attr", "register_linter_set",
    "register_option", "register_parser_alias", "register_simp_attr", "register_sym_dsimp",
    "register_sym_simp", "register_sym_simp_attr", "register_tactic_tag", "renaming", "repeat",
    "reprove", "return", "run_cmd", "run_elab", "run_meta", "says", "scoped", "seal", "section",
    "set_library_suggestions", "set_option", "shared_loan", "show", "show_panel_widgets",
    "show_term", "show_term_elab", "simproc", "simproc_decl", "sorry", "stacks", "static",
    "structure", "sudo", "suffices", "switch", "syntax", "tactic_alt", "tactic_extension",
    "tactic_name", "tactic_tag", "termination_by", "test_extern", "then", "theorem",
    "theorem_wanted", "throwError", "throwErrorAt", "throwNamedError", "throwNamedErrorAt", "to",
    "to_additive_name_hint", "to_dual_insert_cast", "to_dual_insert_cast_fun", "to_dual_name_hint",
    "trailing_parser", "true", "try", "two_phase", "u128", "u16", "u32", "u64", "u8", "unif_hint",
    "universe", "unless", "unlock_limits", "unsafe", "unseal", "unset_option", "until", "using",
    "usize", "variable", "variables", "whatsnew", "where", "while", "with", "with_annotate_term",
    "with_weak_namespace", "without_expected_type",
];

/// Whether `s` is made of the characters of an identifier.
fn is_ident_chars(s: &str) -> bool {
    let mut cs = s.chars();
    matches!(cs.next(), Some(c) if c.is_ascii_alphabetic() || c == '_')
        && cs.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// `s` as an identifier: written `«s»` if it is a token.
fn escape(s: &str) -> String {
    if TOKENS.contains(&s) { format!("«{s}»") } else { s.to_owned() }
}

/// A valid identifier for `s`: characters other than ASCII alphanumerics and
/// `_` replaced by `_`, a leading digit prefixed by `_`, a token escaped.
fn sanitize(s: &str) -> String {
    let mut r: String =
        s.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect();
    if r.is_empty() || r.starts_with(|c: char| c.is_ascii_digit()) {
        r.insert(0, '_');
    }
    escape(&r)
}

fn int_ty(t: &IntegerTy) -> bc::IntTy {
    match t {
        IntegerTy::Signed(IntTy::Isize) => bc::IntTy::Isize,
        IntegerTy::Signed(IntTy::I8) => bc::IntTy::I8,
        IntegerTy::Signed(IntTy::I16) => bc::IntTy::I16,
        IntegerTy::Signed(IntTy::I32) => bc::IntTy::I32,
        IntegerTy::Signed(IntTy::I64) => bc::IntTy::I64,
        IntegerTy::Signed(IntTy::I128) => bc::IntTy::I128,
        IntegerTy::Unsigned(UIntTy::Usize) => bc::IntTy::Usize,
        IntegerTy::Unsigned(UIntTy::U8) => bc::IntTy::U8,
        IntegerTy::Unsigned(UIntTy::U16) => bc::IntTy::U16,
        IntegerTy::Unsigned(UIntTy::U32) => bc::IntTy::U32,
        IntegerTy::Unsigned(UIntTy::U64) => bc::IntTy::U64,
        IntegerTy::Unsigned(UIntTy::U128) => bc::IntTy::U128,
    }
}

/// The path of a name, `::`-separated, for messages and comparisons.
pub fn path_string(name: &Name) -> String {
    name.name
        .iter()
        .map(|e| match e {
            PathElem::Ident(s, _) => s.clone(),
            PathElem::Impl(_) => "{impl}".to_owned(),
            PathElem::Builtin(b, _) => format!("{{{b:?}}}"),
            _ => "{?}".to_owned(),
        })
        .collect::<Vec<_>>()
        .join("::")
}

const MARKER_TRAITS: &[&str] = &[
    "core::marker::Sized",
    "core::marker::MetaSized",
    "core::marker::PointeeSized",
    "core::marker::Send",
    "core::marker::Sync",
    "core::marker::Unpin",
    "core::marker::Freeze",
    "core::marker::Tuple",
];
const COPY: &str = "core::marker::Copy";
const DESTRUCT: &str = "core::marker::Destruct";
const DROP: &str = "core::ops::drop::Drop";

fn is_fmt(path: &str) -> bool {
    ["core::fmt", "alloc::fmt", "std::fmt", "std::io::stdio::_print", "std::io::_print"]
        .iter()
        .any(|p| path.starts_with(p))
}

/// The free lifetimes of a BC type. The sets are ordered by first occurrence,
/// which fixes the order of the printed constraints.
fn lfts_of(t: &bc::Ty, out: &mut IndexSet<bc::Lft>) {
    match t {
        bc::Ty::Bool | bc::Ty::Int(_) | bc::Ty::Var(_) => {}
        bc::Ty::Adt(_, ls, ts) => {
            out.extend(ls.iter().cloned());
            ts.iter().for_each(|t| lfts_of(t, out));
        }
        bc::Ty::Box(t) | bc::Ty::Bot(t) => lfts_of(t, out),
        bc::Ty::MutRef(a, t) | bc::Ty::ShrRef(a, t) => {
            out.insert(a.clone());
            lfts_of(t, out)
        }
        bc::Ty::MutBorrow(a, p, c) => {
            out.insert(a.clone());
            lfts_of(p, out);
            lfts_of(c, out)
        }
        bc::Ty::Tuple(ts) => ts.iter().for_each(|t| lfts_of(t, out)),
        // the free lifetimes of a function-pointer type
        bc::Ty::FnPtr { bound, inputs, output, constraints } => {
            let mut rs = IndexSet::new();
            inputs.iter().chain([&**output]).for_each(|t| lfts_of(t, &mut rs));
            rs.extend(constraints.iter().flat_map(|(a, b)| [a.clone(), b.clone()]));
            out.extend(rs.into_iter().filter(|r| !bound.contains(r)));
        }
    }
}

/// The implied constraints of a type: `&'a τ` and `&'a mut τ` require every
/// lifetime `'r` of `τ` to outlive `'a`, that is `'a <= 'r`. A function-pointer
/// type implies nothing about the types it mentions.
fn implied(t: &bc::Ty, out: &mut IndexSet<(bc::Lft, bc::Lft)>) {
    match t {
        bc::Ty::Bool | bc::Ty::Int(_) | bc::Ty::Var(_) | bc::Ty::FnPtr { .. } => {}
        bc::Ty::Adt(_, _, ts) | bc::Ty::Tuple(ts) => ts.iter().for_each(|t| implied(t, out)),
        bc::Ty::Box(t) | bc::Ty::Bot(t) => implied(t, out),
        bc::Ty::MutRef(a, t) | bc::Ty::ShrRef(a, t) => {
            let mut rs = IndexSet::new();
            lfts_of(t, &mut rs);
            out.extend(rs.into_iter().map(|r| (a.clone(), r)));
            implied(t, out)
        }
        bc::Ty::MutBorrow(a, p, c) => {
            let mut rs = IndexSet::new();
            lfts_of(p, &mut rs);
            lfts_of(c, &mut rs);
            out.extend(rs.into_iter().map(|r| (a.clone(), r)));
            implied(p, out);
            implied(c, out)
        }
    }
}

/// The constraints, without the reflexive ones, in order.
fn non_reflexive(cs: IndexSet<(bc::Lft, bc::Lft)>) -> Vec<(bc::Lft, bc::Lft)> {
    cs.into_iter().filter(|c| c.0 != c.1).collect()
}

/// The generic context of the item being translated.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Scope {
    Type,
    Fun,
    Global,
}

pub struct Translator<'k> {
    k: &'k TranslatedCrate,
    pub errors: Vec<Unsupported>,
    /// The Rust path of the item being translated.
    item: String,
    scope: Scope,
    generics: Option<&'k GenericParams>,
    /// The items to translate, found while translating.
    used_types: BTreeSet<TypeDeclId>,
    used_funs: BTreeSet<FunDeclId>,
    /// The intrinsics used: `checked_⊙_τ`, by name, with its operator and type.
    checked: BTreeMap<String, (String, bc::IntTy)>,
    /// Whether a drop calls the intrinsic `drop_glue` (then declared).
    drop_glue: bool,
    /// Whether the intrinsic `storage_dead` is used (then declared).
    storage_dead: bool,
    /// The names of the items, computed once.
    type_names: HashMap<TypeDeclId, String>,
    fun_names: HashMap<FunDeclId, String>,
    /// The `Copy` conditions (type-parameter names) of the types with an `impl Copy`.
    copy_impls: HashMap<TypeDeclId, Vec<String>>,
    /// The types with a `Drop` impl.
    drop_impls: HashSet<TypeDeclId>,
    /// The globals used: their name and the output type of their function.
    globals: BTreeMap<GlobalDeclId, (String, bc::Ty)>,
    /// The calls `_gk = G::<'static>();` reading the globals `G` used by the
    /// statement being translated, emitted before it.
    pending: Vec<bc::Stmt>,
    /// The names of the lifetimes bound by the enclosing function-pointer
    /// types, innermost binder last.
    bound: Vec<Vec<bc::Lft>>,
    /// The number of erased lifetimes named in the current function.
    erased: usize,
}

/// The state of the translation of a body.
struct BodyCx {
    names: Vec<String>,
    /// The BC types of the locals (arguments included), by index.
    local_tys: Vec<bc::Ty>,
    /// The output type, `τ` in `Result<τ>`.
    output: bc::Ty,
    temps: Vec<(String, bc::Ty)>,
    /// The temporary `_uk` receiving the `()` of every `storage_dead` call.
    unit: Option<String>,
}

impl<'k> Translator<'k> {
    pub fn new(k: &'k TranslatedCrate) -> Self {
        let mut t = Translator {
            k,
            errors: vec![],
            item: String::new(),
            scope: Scope::Fun,
            generics: None,
            used_types: BTreeSet::new(),
            used_funs: BTreeSet::new(),
            checked: BTreeMap::new(),
            drop_glue: false,
            storage_dead: false,
            type_names: HashMap::new(),
            fun_names: HashMap::new(),
            copy_impls: HashMap::new(),
            drop_impls: HashSet::new(),
            globals: BTreeMap::new(),
            pending: vec![],
            bound: vec![],
            erased: 0,
        };
        for d in k.type_decls.iter() {
            let n = t.mangle(k.short_names.get(&ItemId::Type(d.def_id)).unwrap_or(&d.item_meta.name));
            t.type_names.insert(d.def_id, n);
        }
        for d in k.fun_decls.iter() {
            let n = t.mangle(k.short_names.get(&ItemId::Fun(d.def_id)).unwrap_or(&d.item_meta.name));
            t.fun_names.insert(d.def_id, n);
        }
        t.copy_impls = t.find_copy_impls();
        t.drop_impls = k
            .trait_impls
            .iter()
            .filter(|im| t.trait_path(im.impl_trait.id) == DROP)
            .filter_map(|im| im.impl_trait.generics.types.iter().next().and_then(|t| t.as_adt_id()))
            .collect();
        t
    }

    fn err<T>(&mut self, code: Code, message: impl Into<String>, placeholder: T) -> T {
        self.errors.push(Unsupported { code, item: self.item.clone(), message: message.into() });
        placeholder
    }

    // -----------------------------------------------------------------------
    // Names

    fn trait_path(&self, id: TraitDeclId) -> String {
        path_string(self.k.item_name(id))
    }

    fn short_ty(&self, t: &Ty) -> String {
        match t.kind() {
            TyKind::Adt(r) => match r.builtin {
                Some(BuiltinAdt::Tuple) => "Tuple".to_owned(),
                Some(BuiltinAdt::Box) => "Box".to_owned(),
                Some(BuiltinAdt::Str) => "str".to_owned(),
                None => match self.k.item_name(r.id).name.last() {
                    Some(PathElem::Ident(s, _)) => s.clone(),
                    _ => "Ty".to_owned(),
                },
            },
            TyKind::Scalar(ScalarTy::Integer(i)) => int_ty(i).to_string(),
            TyKind::Scalar(ScalarTy::Bool) => "bool".to_owned(),
            TyKind::Ref(_, t, _) => format!("Ref_{}", self.short_ty(t)),
            _ => "Ty".to_owned(),
        }
    }

    /// The BC name of an item, from its Rust name (Charon's short name when no
    /// other item has it, else its full path): the elements of the path, the
    /// crate name dropped, each sanitized (an impl block `impl_τ` or
    /// `impl_Trait_for_τ`, a disambiguator `k` as the suffix `_k`), joined with
    /// `__`. A name of the prelude or a Lean token gets a `_` suffix.
    fn mangle(&self, name: &Name) -> String {
        let mut parts = vec![];
        for (i, e) in name.name.iter().enumerate() {
            match e {
                PathElem::Ident(s, _) if i == 0 && *s == self.k.crate_name => {}
                PathElem::Ident(s, d) if d.index() == 0 => parts.push(s.clone()),
                PathElem::Ident(s, d) => parts.push(format!("{s}_{}", d.index())),
                PathElem::Impl(ImplElem::Ty(b)) => {
                    parts.push(format!("impl_{}", self.short_ty(&b.skip_binder)))
                }
                PathElem::Impl(ImplElem::Trait(id)) => match self.k.trait_impls.get(*id) {
                    Some(im) => {
                        let tr = match self.k.item_name(im.impl_trait.id).name.last() {
                            Some(PathElem::Ident(s, _)) => s.clone(),
                            _ => "Trait".to_owned(),
                        };
                        let self_ty = im
                            .impl_trait
                            .generics
                            .types
                            .iter()
                            .next()
                            .map(|t| self.short_ty(t))
                            .unwrap_or_default();
                        parts.push(format!("impl_{tr}_for_{self_ty}"))
                    }
                    None => parts.push("impl".to_owned()),
                },
                // `{promoted_const}`, `{closure}`, …: the name of the element
                PathElem::Builtin(b, d) => {
                    let b = sanitize(&format!("{b:?}"));
                    parts.push(if d.index() == 0 { b } else { format!("{b}_{}", d.index()) })
                }
                _ => parts.push("x".to_owned()),
            }
        }
        // a token is suffixed rather than escaped: the elaborator rejects the
        // reserved type names (`Box`, `u8`, …) even escaped
        let mut n = sanitize(&parts.join("__"));
        if n.starts_with('«') {
            n = format!("{}_", n.trim_start_matches('«').trim_end_matches('»'));
        }
        if n == RESULT || n == DROP_GLUE || n == STORAGE_DEAD || n.starts_with("checked_") {
            format!("{n}_")
        } else {
            n
        }
    }

    fn type_name(&mut self, id: TypeDeclId) -> String {
        self.used_types.insert(id);
        let path = path_string(self.k.item_name(id));
        if is_fmt(&path) {
            self.err(Code::Fmt, format!("type `{path}`"), ())
        }
        self.type_names[&id].clone()
    }

    /// For each type with an `impl Copy` of the crate, the type parameters the
    /// impl requires to be `Copy`. Only impls for `A<T₀, T₁, …>` (distinct type
    /// parameters, in order) are recognized.
    fn find_copy_impls(&self) -> HashMap<TypeDeclId, Vec<String>> {
        let mut r = HashMap::new();
        for im in self.k.trait_impls.iter() {
            if self.trait_path(im.impl_trait.id) != COPY {
                continue;
            }
            let Some(self_ty) = im.impl_trait.generics.types.iter().next() else { continue };
            let TyKind::Adt(tref) = self_ty.kind() else { continue };
            let Some(decl) = self.k.type_decls.get(tref.id) else { continue };
            // the j-th impl type parameter is the i-th parameter of the type
            let mut pos = HashMap::new();
            let mut ok = tref.generics.types.iter().count() == decl.generics.types.iter().count();
            for (i, a) in tref.generics.types.iter().enumerate() {
                match a.kind() {
                    TyKind::TypeVar(DeBruijnVar::Free(j)) if pos.insert(*j, i).is_none() => {}
                    _ => ok = false,
                }
            }
            if !ok {
                continue;
            }
            let params: Vec<&TypeParam> = decl.generics.types.iter().collect();
            let mut conds = vec![];
            for c in im.generics.trait_clauses.iter() {
                if self.trait_path(c.trait_.skip_binder.id) != COPY {
                    continue;
                }
                match c.trait_.skip_binder.generics.types.iter().next().map(|t| t.kind()) {
                    Some(TyKind::TypeVar(DeBruijnVar::Free(j))) if pos.contains_key(j) => {
                        conds.push(sanitize(&params[pos[j]].name))
                    }
                    _ => ok = false,
                }
            }
            if ok {
                r.insert(tref.id, conds);
            }
        }
        r
    }

    // -----------------------------------------------------------------------
    // Types

    fn region(&mut self, r: &Region) -> bc::Lft {
        match r {
            Region::Static if self.scope == Scope::Type => {
                self.err(Code::StaticInType, "'static in a type declaration", "static".to_owned())
            }
            Region::Static => "static".to_owned(),
            Region::Var(DeBruijnVar::Free(id)) => {
                let p = self.generics.and_then(|g| g.regions.get(*id));
                match p.and_then(|p| p.name.clone()) {
                    Some(n) => {
                        let n = n.trim_start_matches('\'').to_owned();
                        if n.starts_with('_') || n == "static" || !is_ident_chars(&n) {
                            self.err(Code::ReservedName, format!("lifetime name '{n}"), n)
                        } else {
                            escape(&n)
                        }
                    }
                    None => format!("_s{}", id.index()),
                }
            }
            Region::Var(DeBruijnVar::Bound(db, id)) => {
                let names = self.bound.len().checked_sub(1 + db.index).map(|i| &self.bound[i]);
                match names.and_then(|ns| ns.get(id.index())) {
                    Some(n) => n.clone(),
                    None => self.err(Code::FnPointer, "lifetime bound by a binder", "x".to_owned()),
                }
            }
            Region::Body(id) => format!("_{}", id.index()),
            // the type of a global (a promoted constant: `&'_ τ`) lives forever
            Region::Erased if self.scope == Scope::Global => "static".to_owned(),
            // a body lifetime Charon does not name: a fresh one
            Region::Erased if self.scope == Scope::Fun => {
                self.erased += 1;
                format!("_e{}", self.erased - 1)
            }
            Region::Erased => self.err(Code::ErasedLifetime, "erased lifetime", "x".to_owned()),
        }
    }

    fn generic_args(&mut self, g: &GenericArgs) -> (Vec<bc::Lft>, Vec<bc::Ty>) {
        if !g.const_generics.is_empty() {
            self.err(Code::ConstGeneric, "const generic argument", ())
        }
        let ls = g.regions.iter().map(|r| self.region(r)).collect();
        let ts = g.types.iter().map(|t| self.ty(t)).collect();
        (ls, ts)
    }

    fn type_var(&mut self, id: TypeVarId) -> String {
        match self.generics.and_then(|g| g.types.get(id)) {
            Some(p) => sanitize(&p.name),
            None => self.err(Code::CharonError, "unknown type variable", "T".to_owned()),
        }
    }

    fn ty(&mut self, t: &Ty) -> bc::Ty {
        match t.kind() {
            TyKind::Scalar(ScalarTy::Bool) => bc::Ty::Bool,
            TyKind::Scalar(ScalarTy::Integer(i)) => bc::Ty::Int(int_ty(i)),
            TyKind::Scalar(ScalarTy::Char) => self.err(Code::Char, "char", bc::Ty::Bool),
            TyKind::Scalar(ScalarTy::Float(_)) => self.err(Code::Float, "float", bc::Ty::Bool),
            TyKind::Adt(r) => match r.builtin {
                Some(BuiltinAdt::Tuple) => {
                    bc::Ty::Tuple(r.generics.types.iter().map(|t| self.ty(t)).collect())
                }
                Some(BuiltinAdt::Box) => match r.generics.types.iter().next() {
                    Some(t) => bc::Ty::Box(Box::new(self.ty(t))),
                    None => self.err(Code::CharonError, "Box without argument", bc::Ty::Bool),
                },
                Some(BuiltinAdt::Str) => self.err(Code::Str, "str", bc::Ty::Bool),
                None => {
                    let n = self.type_name(r.id);
                    let (ls, ts) = self.generic_args(&r.generics);
                    bc::Ty::Adt(n, ls, ts)
                }
            },
            TyKind::Ref(r, t, k) => {
                let a = self.region(r);
                let t = Box::new(self.ty(t));
                match k {
                    RefKind::Mut => bc::Ty::MutRef(a, t),
                    RefKind::Shared => bc::Ty::ShrRef(a, t),
                }
            }
            TyKind::TypeVar(DeBruijnVar::Free(id)) => bc::Ty::Var(self.type_var(*id)),
            TyKind::TypeVar(DeBruijnVar::Bound(..)) => {
                self.err(Code::CharonError, "bound type variable", bc::Ty::Bool)
            }
            TyKind::Array(..) | TyKind::Slice(..) => {
                self.err(Code::ArraySlice, "array or slice type", bc::Ty::Bool)
            }
            TyKind::RawPtr(..) => self.err(Code::RawPointer, "raw pointer type", bc::Ty::Bool),
            // a function item: zero-sized, the function is in its type
            TyKind::FnDef(..) => bc::Ty::Tuple(vec![]),
            TyKind::FnPtr(b) => self.fn_ptr_ty(b),
            TyKind::DynTrait(..) => self.err(Code::DynTrait, "dyn type", bc::Ty::Bool),
            TyKind::Never => self.err(Code::Never, "never type", bc::Ty::Bool),
            TyKind::TraitType(..) => self.err(Code::AssocType, "associated type", bc::Ty::Bool),
            TyKind::Pattern(..) | TyKind::PtrMetadata(..) => {
                self.err(Code::Operation, "pattern or metadata type", bc::Ty::Bool)
            }
            TyKind::Error(e) => self.err(Code::CharonError, e.clone(), bc::Ty::Bool),
        }
    }

    /// The lifetimes bound by a binder: `'_bd_i` (`d` its depth).
    fn bind(&mut self, regions: &IndexVec<RegionId, RegionParam>) -> Vec<bc::Lft> {
        let d = self.bound.len();
        let names: Vec<bc::Lft> = (0..regions.iter().count()).map(|i| format!("_b{d}_{i}")).collect();
        self.bound.push(names.clone());
        names
    }

    /// `for<'x…> fn(τ…) -> τ` ↦ `(for<'x…> fn(τ…) -> Result<τ> where C)`, `C`
    /// the outlives constraints of the binder, the implied constraints of the
    /// inputs and output that involve a bound lifetime, and `'x <= 'static` for
    /// every bound lifetime `'x` (as for function declarations).
    fn fn_ptr_ty(&mut self, b: &RegionBinder<FunSig>) -> bc::Ty {
        let sig = &b.skip_binder;
        if sig.is_unsafe || sig.is_variadic {
            self.err(Code::FnPointer, "unsafe or variadic function pointer", ())
        }
        let bound = self.bind(&b.regions);
        let inputs: Vec<bc::Ty> = sig.inputs.iter().map(|t| self.ty(t)).collect();
        let output = self.ty(&sig.output);
        let mut constraints = IndexSet::new();
        for o in &b.regions_outlive {
            if !o.regions.is_empty() {
                self.err(Code::FnPointer, "higher-ranked outlives constraint", ());
                continue;
            }
            let OutlivesPred(a, r) = &o.skip_binder;
            let (a, r) = (self.region(a), self.region(r));
            constraints.insert((r, a));
        }
        let mut imp = IndexSet::new();
        for t in inputs.iter().chain([&output]) {
            implied(t, &mut imp);
        }
        constraints.extend(imp.into_iter().filter(|(a, r)| bound.contains(a) || bound.contains(r)));
        let st = self.region(&Region::Static);
        constraints.extend(bound.iter().map(|x| (x.clone(), st.clone())));
        self.bound.pop();
        bc::Ty::FnPtr {
            bound,
            inputs,
            output: Box::new(bc::Ty::Adt(RESULT.to_owned(), vec![], vec![output])),
            constraints: non_reflexive(constraints),
        }
    }

    // -----------------------------------------------------------------------
    // Generic parameters

    /// The trait bounds: the type parameters bounded by `Copy`; every other
    /// bound is erased (`Destruct`, marker traits) or an error.
    fn copy_bounds(&mut self, g: &GenericParams) -> HashSet<TypeVarId> {
        let mut copy = HashSet::new();
        for c in g.trait_clauses.iter() {
            let path = self.trait_path(c.trait_.skip_binder.id);
            if path == DESTRUCT || MARKER_TRAITS.contains(&path.as_str()) {
                continue;
            }
            let self_ty = c.trait_.skip_binder.generics.types.iter().next().map(|t| t.kind());
            match self_ty {
                Some(TyKind::TypeVar(DeBruijnVar::Free(j))) if path == COPY => {
                    copy.insert(*j);
                }
                _ => self.err(Code::TraitBound, format!("trait bound `{path}`"), ()),
            }
        }
        if !g.trait_type_constraints.is_empty() {
            self.err(Code::AssocType, "associated type constraint", ())
        }
        if !g.const_generics.is_empty() {
            self.err(Code::ConstGeneric, "const generic parameter", ())
        }
        copy
    }

    /// The declared outlives constraints `'a: 'b` ↦ `'b <= 'a`.
    fn outlives(&mut self, g: &GenericParams) -> IndexSet<(bc::Lft, bc::Lft)> {
        let mut cs = IndexSet::new();
        for b in g.regions_outlive.iter() {
            if !b.regions.is_empty() {
                self.err(Code::FnPointer, "higher-ranked outlives constraint", ());
                continue;
            }
            let OutlivesPred(a, r) = &b.skip_binder;
            let (a, r) = (self.region(a), self.region(r));
            cs.insert((r, a));
        }
        cs
    }

    fn variance(v: &Variance) -> bc::Variance {
        match v {
            Variance::Covariant | Variance::Bivariant => bc::Variance::Covariant,
            Variance::Contravariant => bc::Variance::Contravariant,
            Variance::Invariant | Variance::Unknown => bc::Variance::Invariant,
        }
    }

    // -----------------------------------------------------------------------
    // Type declarations

    fn fields(&mut self, fs: &IndexVec<FieldId, Field>) -> Vec<(Option<String>, bc::Ty)> {
        fs.iter()
            .map(|f| {
                let n = if f.is_positional { None } else { Some(sanitize(&f.name)) };
                (n, self.ty(&f.ty))
            })
            .collect()
    }

    fn type_decl(&mut self, d: &'k TypeDecl) -> Option<bc::TypeDecl> {
        if matches!(d.src, TypeSource::Builtin(_)) {
            return None;
        }
        self.item = path_string(&d.item_meta.name);
        self.scope = Scope::Type;
        self.generics = Some(&d.generics);
        if matches!(d.src, TypeSource::Closure { .. }) {
            return self.err(Code::Closure, "closure type", None);
        }
        if !matches!(d.src, TypeSource::Normal) {
            return self.err(Code::DynTrait, "vtable type", None);
        }
        let g = &d.generics;
        let mut params: Vec<bc::TyParam> = g
            .regions
            .iter()
            .map(|p| {
                let a = self.region(&Region::Var(DeBruijnVar::Free(p.index)));
                bc::TyParam::Lft(Self::variance(&p.variance), a)
            })
            .collect();
        let tvars: Vec<String> = g.types.iter().map(|p| sanitize(&p.name)).collect();
        params.extend(g.types.iter().zip(&tvars).map(|(p, a)| {
            bc::TyParam::Ty(Self::variance(&p.variance), a.clone(), vec![bc::Bound::Forget, bc::Bound::Call])
        }));
        self.copy_bounds(g);
        let mut constraints = self.outlives(g);
        let kind = match &d.kind {
            TypeDeclKind::Struct(fs) => bc::TypeKind::Struct(self.fields(fs)),
            TypeDeclKind::Enum(vs) => bc::TypeKind::Enum(
                vs.iter()
                    .map(|v| bc::Variant { name: sanitize(&v.name), fields: self.fields(&v.fields) })
                    .collect(),
            ),
            TypeDeclKind::Opaque => bc::TypeKind::External,
            TypeDeclKind::Union(_) => return self.err(Code::Union, "union", None),
            TypeDeclKind::Alias(_) => return None,
            TypeDeclKind::Error(e) => return self.err(Code::CharonError, e.clone(), None),
        };
        let field_tys: Vec<&bc::Ty> = match &kind {
            bc::TypeKind::Struct(fs) => fs.iter().map(|f| &f.1).collect(),
            bc::TypeKind::Enum(vs) => vs.iter().flat_map(|v| v.fields.iter().map(|f| &f.1)).collect(),
            bc::TypeKind::External => vec![],
        };
        for t in field_tys {
            implied(t, &mut constraints);
        }
        Some(bc::TypeDecl {
            name: self.type_names[&d.def_id].clone(),
            params,
            constraints: non_reflexive(constraints),
            has_move: Some(tvars.clone()),
            has_copy: self.copy_impls.get(&d.def_id).cloned(),
            kind,
        })
    }

    // -----------------------------------------------------------------------
    // Function declarations

    fn fun_decl(&mut self, d: &'k FunDecl) -> bc::FunDecl {
        self.item = path_string(&d.item_meta.name);
        self.scope = Scope::Fun;
        self.generics = Some(&d.generics);
        self.erased = 0;
        let g = &d.generics;
        let sig_lfts: Vec<bc::Lft> =
            g.regions.iter().map(|p| self.region(&Region::Var(DeBruijnVar::Free(p.index)))).collect();
        let copy = self.copy_bounds(g);
        let tparams = g
            .types
            .iter()
            .map(|p| {
                let mut bs = vec![bc::Bound::Move, bc::Bound::Forget];
                if copy.contains(&p.index) {
                    bs.push(bc::Bound::Copy);
                }
                (sanitize(&p.name), bs)
            })
            .collect();
        let mut constraints = self.outlives(g);
        let sig = &d.signature;
        if sig.is_variadic {
            self.err(Code::Operation, "variadic function", ())
        }
        let input_tys: Vec<bc::Ty> = sig.inputs.iter().map(|t| self.ty(t)).collect();
        let output = self.ty(&sig.output);
        for t in input_tys.iter().chain([&output]) {
            implied(t, &mut constraints);
        }
        constraints.extend(sig_lfts.iter().map(|a| (a.clone(), "static".to_owned())));
        let mut lfts = vec!["static".to_owned()];
        lfts.extend(sig_lfts);
        let result = bc::Ty::Adt(RESULT.to_owned(), vec![], vec![output.clone()]);
        let (inputs, body) = match &d.body {
            Body::Structured(b) => {
                let (names, body) = self.body(b, output, &input_tys);
                let inputs = (1..=b.locals.arg_count).map(|i| names[i].clone()).zip(input_tys).collect();
                (inputs, Some(body))
            }
            // a trusted `external fn`: its signature must state everything
            // its callers rely on
            Body::Opaque | Body::Missing | Body::Extern(_) | Body::Intrinsic { .. } => {
                if sig.is_unsafe {
                    self.err(Code::UnsafeFn, "unsafe function without body", ())
                }
                if !g.types_outlive.is_empty() {
                    self.err(Code::TypeOutlives, "outlives bound on a type (`T: 'a`) of a function without body", ())
                }
                let inputs = (0..input_tys.len()).map(|i| format!("x{i}")).zip(input_tys).collect();
                (inputs, None)
            }
            Body::Unstructured(_) | Body::TargetDispatch(_) => {
                self.err(Code::CharonError, "unstructured body", (vec![], None))
            }
            Body::Error(e) => self.err(Code::CharonError, format!("{e:?}"), (vec![], None)),
        };
        bc::FunDecl {
            name: self.fun_names[&d.def_id].clone(),
            lfts,
            tparams,
            inputs,
            output: result,
            constraints: non_reflexive(constraints),
            body,
        }
    }

    /// The names of the locals: the Rust name when it is a unique valid
    /// identifier not starting with `_` (escaped if it is a token), `name_i` or
    /// `_i` otherwise (`i` the index of the local, `_` appended until the name
    /// is unused). The generated names — the temporaries `_rk`, `_ck`, `_dk`,
    /// `_xk`, `_uk`, `_gk` — are `_`, a letter and digits: no kept Rust name
    /// starts with `_`, and the other names either have a digit after their
    /// leading `_` (`_i`) or contain a second `_` (`name_i`).
    fn local_names(locals: &Locals) -> Vec<String> {
        let mut count: HashMap<&str, usize> = HashMap::new();
        for l in locals.locals.iter() {
            if let Some(n) = &l.name {
                *count.entry(n.as_str()).or_default() += 1;
            }
        }
        let keep = |l: &Local| match &l.name {
            Some(n) if count[n.as_str()] == 1 && is_ident_chars(n) && !n.starts_with('_') => {
                Some(escape(n))
            }
            _ => None,
        };
        let mut used: HashSet<String> = locals.locals.iter().filter_map(keep).collect();
        locals
            .locals
            .iter()
            .map(|l| {
                if l.index.index() == 0 {
                    return "_0".to_owned();
                }
                if let Some(n) = keep(l) {
                    return n;
                }
                let mut n = match &l.name {
                    Some(n) => {
                        let base: String = n
                            .chars()
                            .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
                            .collect();
                        format!("{base}_{}", l.index.index())
                    }
                    None => format!("_{}", l.index.index()),
                };
                while used.contains(&n) {
                    n.push('_');
                }
                used.insert(n.clone());
                escape(&n)
            })
            .collect()
    }

    /// A body, `input_tys` the BC types of its arguments.
    fn body(
        &mut self,
        b: &'k llbc::ExprBody,
        output: bc::Ty,
        input_tys: &[bc::Ty],
    ) -> (Vec<String>, (Vec<(String, bc::Ty)>, bc::Block)) {
        let names = Self::local_names(&b.locals);
        let mut locals = vec![];
        let mut local_tys = vec![];
        for (i, l) in b.locals.locals.iter().enumerate() {
            let t = if i == 0 || i > b.locals.arg_count {
                let t = self.ty(&l.ty);
                locals.push((names[i].clone(), t.clone()));
                t
            } else {
                match input_tys.get(i - 1) {
                    Some(t) => t.clone(),
                    None => self.err(Code::CharonError, "more arguments than inputs", bc::Ty::Bool),
                }
            };
            local_tys.push(t);
        }
        let mut st = BodyCx { names: names.clone(), local_tys, output, temps: vec![], unit: None };
        let body = self.block(&mut st, &b.body);
        locals.extend(st.temps);
        (names, (locals, body))
    }

    // -----------------------------------------------------------------------
    // Places, operands, rvalues

    /// The projection of the field `k` of a value of type `ty`: `.k` for a
    /// tuple, `(… as T::C).k` for a constructor (`v` its variant).
    fn field_proj(&mut self, ty: &Ty, v: Option<VariantId>, k: usize) -> bc::Proj {
        match ty.kind() {
            TyKind::Adt(r) if r.builtin == Some(BuiltinAdt::Tuple) => bc::Proj::Field(k),
            TyKind::Adt(r) if r.builtin.is_none() => {
                let name = self.type_name(r.id);
                let ctor = v.map(|v| match &self.k.type_decls[r.id].kind {
                    TypeDeclKind::Enum(vs) => sanitize(&vs[v].name),
                    _ => String::new(),
                });
                bc::Proj::ConsField { ty: name, ctor, field: k }
            }
            _ => self.err(Code::Operation, format!("field projection of {ty:?}"), bc::Proj::Field(k)),
        }
    }

    fn place(&mut self, st: &mut BodyCx, p: &Place) -> bc::Place {
        match &p.kind {
            PlaceKind::Local(id) => bc::Place::var(&st.names[id.index()]),
            PlaceKind::Projection(q0, e) => {
                let q = self.place(st, q0);
                match e {
                    ProjectionElem::Deref => q.proj(bc::Proj::Deref),
                    ProjectionElem::Field(v, k) => {
                        let p = self.field_proj(&q0.ty, *v, k.index());
                        q.proj(p)
                    }
                    _ => self.err(Code::ArraySlice, "index, subslice or metadata projection", q),
                }
            }
            PlaceKind::Global(g) => match self.global(st, g) {
                Some((t, true)) => bc::Place::var(&t).proj(bc::Proj::Deref),
                Some((t, false)) => bc::Place::var(&t),
                None => bc::Place::var("x"),
            },
        }
    }

    /// The use of a global: `_gk = G::<'static>();` (pending, emitted before the
    /// statement), `G : τ` for a constant (whose value is `_gk`), `G : &'static
    /// τ` for a static (read as `*_gk`). Returns `_gk` and whether `G` is a
    /// static.
    fn global(&mut self, st: &mut BodyCx, g: &GlobalDeclRef) -> Option<(String, bool)> {
        let Some(d) = self.k.global_decls.get(g.id) else {
            return self.err(Code::CharonError, "unknown global", None);
        };
        let n = path_string(&d.item_meta.name);
        let is_static = match d.global_kind {
            GlobalKind::Static { is_mut: true, .. } => {
                return self.err(Code::Global, format!("static mut `{n}`"), None);
            }
            GlobalKind::Static { .. } => true,
            GlobalKind::NamedConst | GlobalKind::AnonConst => false,
            GlobalKind::VTable => return self.err(Code::DynTrait, format!("vtable `{n}`"), None),
        };
        if !g.generics.is_empty() {
            return self.err(Code::Global, format!("generic global `{n}`"), None);
        }
        // the declaration: `external fn G<'static>() -> τ` (resp. `&'static τ`)
        if !self.globals.contains_key(&g.id) {
            let (scope, generics, item) = (self.scope, self.generics, self.item.clone());
            self.scope = Scope::Global;
            self.generics = Some(&d.generics);
            self.item = n.clone();
            let t = self.ty(&d.ty);
            (self.scope, self.generics, self.item) = (scope, generics, item);
            let t = if is_static { bc::Ty::ShrRef("static".to_owned(), Box::new(t)) } else { t };
            let name = self.mangle(&d.item_meta.name);
            self.globals.insert(g.id, (name, t));
        }
        let (name, t) = self.globals[&g.id].clone();
        let tmp = self.temp(st, "g", t);
        self.pending.push(bc::Stmt::Call {
            dest: bc::Place::var(&tmp),
            fun: name,
            lfts: vec!["static".to_owned()],
            tys: vec![],
            args: vec![],
        });
        Some((tmp, is_static))
    }

    fn constant(&mut self, st: &mut BodyCx, c: &ConstantExpr) -> bc::Op {
        let unit = bc::Op::Tuple(vec![]);
        match c.kind() {
            ConstantExprKind::Bool(b) => bc::Op::Lit(bc::Lit::Bool(*b)),
            // Charon evaluates the constants for its (64-bit) host: a `usize` or
            // `isize` value is kept only in the range of every width (32 bits)
            ConstantExprKind::Integer(IntegerValue::Signed(IntTy::Isize, v))
                if i32::try_from(*v).is_err() =>
            {
                self.err(Code::IntLiteral, "isize literal out of the 32-bit range", unit)
            }
            ConstantExprKind::Integer(IntegerValue::Unsigned(UIntTy::Usize, v))
                if u32::try_from(*v).is_err() =>
            {
                self.err(Code::IntLiteral, "usize literal out of the 32-bit range", unit)
            }
            ConstantExprKind::Integer(IntegerValue::Signed(t, v)) => {
                bc::Op::Lit(bc::Lit::Int(*v, int_ty(&IntegerTy::Signed(*t))))
            }
            ConstantExprKind::Integer(IntegerValue::Unsigned(t, v)) => match i128::try_from(*v) {
                Ok(v) => bc::Op::Lit(bc::Lit::Int(v, int_ty(&IntegerTy::Unsigned(*t)))),
                Err(_) => self.err(Code::IntLiteral, "u128 literal out of range", unit),
            },
            ConstantExprKind::Adt(None, fs) if fs.is_empty() && c.ty().is_unit() => unit,
            ConstantExprKind::Char(_) => self.err(Code::Char, "char literal", unit),
            ConstantExprKind::Float(_) => self.err(Code::Float, "float literal", unit),
            ConstantExprKind::Str(_) | ConstantExprKind::ByteStr(_) => {
                self.err(Code::Str, "string literal", unit)
            }
            ConstantExprKind::Array(_) => self.err(Code::ArraySlice, "array constant", unit),
            ConstantExprKind::Global(g) => match self.global(st, g) {
                Some((t, false)) => bc::Op::Move(bc::Place::var(&t)),
                Some((_, true)) => self.err(Code::Global, "static used as a constant", unit),
                None => unit,
            },
            ConstantExprKind::Ref(..) => self.err(Code::Global, format!("reference to a global: {c:?}"), unit),
            // a function item: zero-sized, the function is in its type
            ConstantExprKind::FnDef(_) => unit,
            ConstantExprKind::FnPtr(_) => self.err(Code::FnPointer, "function pointer constant", unit),
            ConstantExprKind::Var(_) => self.err(Code::ConstGeneric, "const generic", unit),
            ConstantExprKind::TraitConst(..) => self.err(Code::TraitBound, "trait constant", unit),
            _ => self.err(Code::Operation, format!("constant {c:?}"), unit),
        }
    }

    fn operand(&mut self, st: &mut BodyCx, o: &Operand) -> bc::Op {
        match o {
            Operand::Copy(p) => bc::Op::Copy(self.place(st, p)),
            Operand::Move(p) => bc::Op::Move(self.place(st, p)),
            Operand::Const(c) => self.constant(st, c),
        }
    }

    fn operands(&mut self, st: &mut BodyCx, os: &[Operand]) -> Vec<bc::Op> {
        os.iter().map(|o| self.operand(st, o)).collect()
    }

    fn int_of(&mut self, t: &Ty) -> bc::IntTy {
        match t.kind() {
            TyKind::Scalar(ScalarTy::Integer(i)) => int_ty(i),
            _ => self.err(Code::Operation, "checked operation on a non-integer", bc::IntTy::U32),
        }
    }

    /// The translation of `dest = rv`.
    fn assign(&mut self, st: &mut BodyCx, dest: bc::Place, rv: &Rvalue) -> bc::Stmt {
        let r = match rv {
            // a copy of a mutable borrow: rustc's `CopyForDeref` (a copy only
            // used to dereference it, which Charon could not fold back), a
            // reborrow
            Rvalue::Use(Operand::Copy(p), _) if matches!(p.ty.kind(), TyKind::Ref(_, _, RefKind::Mut)) => {
                bc::Rv::MutBorrow(self.place(st, p).proj(bc::Proj::Deref))
            }
            Rvalue::Use(o, _) => bc::Rv::Op(self.operand(st, o)),
            Rvalue::Ref { place, kind, .. } => {
                let p = self.place(st, place);
                match kind {
                    BorrowKind::Shared => bc::Rv::ShrBorrow(p),
                    BorrowKind::Mut | BorrowKind::UniqueImmutable => bc::Rv::MutBorrow(p),
                    BorrowKind::TwoPhaseMut => bc::Rv::TwoPhaseBorrow(p),
                    BorrowKind::Shallow => {
                        self.err(Code::Operation, "shallow borrow", bc::Rv::ShrBorrow(p))
                    }
                }
            }
            Rvalue::RawPtr { .. } => {
                return self.err(Code::RawPointer, "raw borrow", bc::Stmt::Nop);
            }
            Rvalue::BinaryOp(op, a, b) => {
                let (oa, ob) = (self.operand(st, a), self.operand(st, b));
                let checked = match op {
                    BinOp::AddChecked => Some("add"),
                    BinOp::SubChecked => Some("sub"),
                    BinOp::MulChecked => Some("mul"),
                    _ => None,
                };
                if let Some(c) = checked {
                    let t = self.int_of(&a.ty());
                    let fun = format!("checked_{c}_{t}");
                    self.checked.insert(fun.clone(), (c.to_owned(), t));
                    return bc::Stmt::Call {
                        dest,
                        fun,
                        lfts: vec!["static".to_owned()],
                        tys: vec![],
                        args: vec![oa, ob],
                    };
                }
                let s = match op {
                    BinOp::BitXor => bc::BinOp::BitXor,
                    BinOp::BitAnd => bc::BinOp::BitAnd,
                    BinOp::BitOr => bc::BinOp::BitOr,
                    BinOp::Eq => bc::BinOp::Eq,
                    BinOp::Lt => bc::BinOp::Lt,
                    BinOp::Le => bc::BinOp::Le,
                    BinOp::Ne => bc::BinOp::Ne,
                    BinOp::Ge => bc::BinOp::Ge,
                    BinOp::Gt => bc::BinOp::Gt,
                    BinOp::Add(m) | BinOp::Sub(m) | BinOp::Mul(m) | BinOp::Div(m) | BinOp::Rem(m)
                    | BinOp::Shl(m) | BinOp::Shr(m)
                        if *m == OverflowMode::Panic =>
                    {
                        return self.err(Code::Operation, "panicking operation", bc::Stmt::Nop);
                    }
                    // UB on overflow (`unchecked_*`): an assumption; division and
                    // remainder are UB only on the cases their explicit asserts exclude
                    BinOp::Add(OverflowMode::UB)
                    | BinOp::Sub(OverflowMode::UB)
                    | BinOp::Mul(OverflowMode::UB)
                    | BinOp::Shl(OverflowMode::UB)
                    | BinOp::Shr(OverflowMode::UB) => {
                        return self.err(Code::Unreachable, "unchecked operation", bc::Stmt::Nop);
                    }
                    BinOp::Add(_) => bc::BinOp::Add,
                    BinOp::Sub(_) => bc::BinOp::Sub,
                    BinOp::Mul(_) => bc::BinOp::Mul,
                    BinOp::Div(_) => bc::BinOp::Div,
                    BinOp::Rem(_) => bc::BinOp::Rem,
                    BinOp::Shl(_) => bc::BinOp::Shl,
                    BinOp::Shr(_) => bc::BinOp::Shr,
                    BinOp::Cmp | BinOp::AddChecked | BinOp::SubChecked | BinOp::MulChecked => {
                        return self.err(Code::Operation, format!("operator {op:?}"), bc::Stmt::Nop);
                    }
                };
                bc::Rv::BinOp(oa, s, ob)
            }
            // a function item (zero-sized: the function is in its type) coerced to
            // a function pointer
            Rvalue::UnaryOp(UnOp::Cast(CastKind::FnDefToFnPtr), a) => match a.ty().kind() {
                TyKind::FnDef(b) => self.fn_ptr_rv(&b.regions, &b.skip_binder),
                _ => return self.err(Code::FnPointer, "cast to a function pointer", bc::Stmt::Nop),
            },
            Rvalue::UnaryOp(op, a) => {
                let oa = self.operand(st, a);
                match op {
                    UnOp::Not => bc::Rv::Not(oa),
                    UnOp::Neg(OverflowMode::Panic) => {
                        return self.err(Code::Operation, "panicking negation", bc::Stmt::Nop);
                    }
                    UnOp::Neg(OverflowMode::UB) => {
                        return self.err(Code::Unreachable, "unchecked negation", bc::Stmt::Nop);
                    }
                    UnOp::Neg(_) => bc::Rv::Neg(oa),
                    UnOp::Cast(CastKind::Scalar(ScalarTy::Integer(i)))
                        if matches!(
                            a.ty().kind(),
                            TyKind::Scalar(ScalarTy::Integer(_) | ScalarTy::Bool)
                        ) =>
                    {
                        bc::Rv::Cast(oa, int_ty(i))
                    }
                    UnOp::Cast(_) => {
                        return self.err(Code::Operation, format!("cast {op:?}"), bc::Stmt::Nop);
                    }
                }
            }
            Rvalue::Aggregate(AggregateKind::Adt(tref, variant, None), os) => {
                let args = self.operands(st, os);
                match tref.builtin {
                    Some(BuiltinAdt::Tuple) => bc::Rv::Op(bc::Op::Tuple(args)),
                    Some(_) => {
                        return self.err(Code::Operation, "builtin aggregate", bc::Stmt::Nop);
                    }
                    None => {
                        let ty = self.type_name(tref.id);
                        // the lifetime arguments are not part of a constructor application
                        if !tref.generics.const_generics.is_empty() {
                            self.err(Code::ConstGeneric, "const generic argument", ())
                        }
                        let tys = tref.generics.types.iter().map(|t| self.ty(t)).collect();
                        let ctor = variant.map(|v| {
                            let d = &self.k.type_decls[tref.id];
                            match &d.kind {
                                TypeDeclKind::Enum(vs) => sanitize(&vs[v].name),
                                _ => String::new(),
                            }
                        });
                        bc::Rv::Op(bc::Op::Cons { ty, tys, ctor, args })
                    }
                }
            }
            Rvalue::Aggregate(AggregateKind::Adt(_, _, Some(_)), _) => {
                return self.err(Code::Union, "union aggregate", bc::Stmt::Nop);
            }
            Rvalue::Aggregate(AggregateKind::Array(..), _)
            | Rvalue::Len(..)
            | Rvalue::Repeat(..) => {
                return self.err(Code::ArraySlice, "array operation", bc::Stmt::Nop);
            }
            Rvalue::Aggregate(AggregateKind::RawPtr(..), _) => {
                return self.err(Code::RawPointer, "raw pointer aggregate", bc::Stmt::Nop);
            }
            _ => return self.err(Code::Operation, format!("rvalue {rv:?}"), bc::Stmt::Nop),
        };
        bc::Stmt::Assign(dest, r)
    }

    // -----------------------------------------------------------------------
    // Statements

    fn temp(&mut self, st: &mut BodyCx, prefix: &str, t: bc::Ty) -> String {
        let n = format!("_{prefix}{}", st.temps.len());
        st.temps.push((n.clone(), t));
        n
    }

    fn result_of(st: &BodyCx) -> bc::Op {
        bc::Op::Cons {
            ty: RESULT.to_owned(),
            tys: vec![st.output.clone()],
            ctor: Some("Ok".to_owned()),
            args: vec![bc::Op::Move(bc::Place::var("_0"))],
        }
    }

    fn ret(st: &BodyCx) -> Vec<bc::Stmt> {
        vec![bc::Stmt::Assign(bc::Place::out(), bc::Rv::Op(Self::result_of(st))), bc::Stmt::Return]
    }

    fn panic(st: &BodyCx) -> Vec<bc::Stmt> {
        let p = bc::Op::Cons {
            ty: RESULT.to_owned(),
            tys: vec![st.output.clone()],
            ctor: Some("Panic".to_owned()),
            args: vec![],
        };
        vec![bc::Stmt::Assign(bc::Place::out(), bc::Rv::Op(p)), bc::Stmt::Return]
    }

    /// An unwinding path: its statements, or `panic` if it is empty.
    fn unwind(&mut self, st: &mut BodyCx, b: &'k llbc::Block) -> bc::Block {
        if b.statements.is_empty() { Self::panic(st) } else { self.block(st, b) }
    }

    /// `_rk = call; match _rk { Ok => { dest = move _rk.0; } Panic => { unwind } }`.
    fn call_result(
        &mut self,
        st: &mut BodyCx,
        call: impl FnOnce(bc::Place) -> bc::Stmt,
        dest: Option<bc::Place>,
        ret_ty: bc::Ty,
        on_unwind: &'k llbc::Block,
        out: &mut bc::Block,
    ) {
        let r = self.temp(st, "r", bc::Ty::Adt(RESULT.to_owned(), vec![], vec![ret_ty]));
        let rp = bc::Place::var(&r);
        out.push(call(rp.clone()));
        let ok = match dest {
            Some(d) => {
                let ok = bc::Proj::ConsField { ty: RESULT.to_owned(), ctor: Some("Ok".to_owned()), field: 0 };
                vec![bc::Stmt::Assign(d, bc::Rv::Op(bc::Op::Move(rp.proj(ok))))]
            }
            None => vec![],
        };
        let unwind = self.unwind(st, on_unwind);
        out.push(bc::Stmt::Match {
            place: rp,
            ty: RESULT.to_owned(),
            arms: vec![("Ok".to_owned(), ok), ("Panic".to_owned(), unwind)],
        });
    }

    /// Whether `f` is `<Box<_> as Drop>::drop`.
    fn is_box_drop(&self, f: &FnPtr) -> bool {
        let id = match &*f.kind {
            FnPtrKind::Fun(id) => Some(*id),
            FnPtrKind::Trait(tref, m) => match &tref.kind {
                TraitRefKind::TraitImpl(iref) => self
                    .k
                    .trait_impls
                    .get(iref.id)
                    .and_then(|im| im.methods.get(*m))
                    .map(|r| r.skip_binder.id),
                _ => None,
            },
        };
        let Some(d) = id.and_then(|id| self.k.fun_decls.get(id)) else { return false };
        matches!(&d.src, FunSource::TraitImpl { trait_ref, .. }
            if self.trait_path(trait_ref.id) == DROP
                && trait_ref.generics.types.iter().next().is_some_and(|t| t.is_box()))
    }

    /// The callee of a call: its name and its generic arguments.
    fn callee(&mut self, f: &FnPtr) -> Option<(FunDeclId, String, Vec<bc::Lft>, Vec<bc::Ty>)> {
        let (id, mut lfts, mut tys) = match &*f.kind {
            FnPtrKind::Fun(id) => (*id, vec![], vec![]),
            FnPtrKind::Trait(tref, m) => match &tref.kind {
                TraitRefKind::TraitImpl(iref) => {
                    let Some(im) = self.k.trait_impls.get(iref.id) else {
                        return self.err(Code::CharonError, "unknown impl", None);
                    };
                    let Some(fref) = im.methods.get(*m) else {
                        return self.err(Code::TraitMethodCall, "method not in impl", None);
                    };
                    // the arguments of a method of the impl are those of the impl,
                    // then those of the method (not so for a defaulted method of
                    // the trait)
                    let own = matches!(
                        self.k.fun_decls.get(fref.skip_binder.id).map(|d| &d.src),
                        Some(FunSource::TraitImpl { impl_ref, reuses_default: false, .. })
                            if impl_ref.id == iref.id
                    );
                    if !own {
                        return self.err(Code::TraitMethodCall, "defaulted trait method", None);
                    }
                    let (ls, ts) = self.generic_args(&iref.generics);
                    (fref.skip_binder.id, ls, ts)
                }
                TraitRefKind::Dyn => return self.err(Code::DynTrait, "dyn method call", None),
                _ => return self.err(Code::TraitMethodCall, "call through a trait bound", None),
            },
        };
        let (ls, ts) = self.generic_args(&f.generics);
        lfts.extend(ls);
        tys.extend(ts);
        let Some(d) = self.k.fun_decls.get(id) else {
            return self.err(Code::CharonError, "unknown function", None);
        };
        let path = path_string(&d.item_meta.name);
        if is_fmt(&path) {
            return self.err(Code::Fmt, format!("call to `{path}`"), None);
        }
        if lfts.len() != d.generics.regions.iter().count()
            || tys.len() != d.generics.types.iter().count()
        {
            return self.err(Code::TraitMethodCall, format!("generic arguments of `{path}`"), None);
        }
        self.used_funs.insert(id);
        let mut all = vec!["static".to_owned()];
        all.extend(lfts);
        Some((id, self.fun_names[&id].clone(), all, tys))
    }

    /// A pointer to the function `f`, whose lifetimes `regions` (late-bound in
    /// Rust) are bound by the pointer type: `for<'x…> f::<'static, 'a…, τ…>`.
    fn fn_ptr_rv(&mut self, regions: &IndexVec<RegionId, RegionParam>, f: &FnPtr) -> bc::Rv {
        let bound = self.bind(regions);
        let c = self.callee(f);
        self.bound.pop();
        match c {
            Some((_, fun, lfts, tys)) => bc::Rv::FnPtr { bound, fun, lfts, tys },
            None => bc::Rv::Op(bc::Op::Tuple(vec![])),
        }
    }

    fn block(&mut self, st: &mut BodyCx, b: &'k llbc::Block) -> bc::Block {
        let mut out = vec![];
        for s in &b.statements {
            self.stmt(st, s, &mut out);
        }
        out
    }

    /// A temporary `_ck` holding the value of a boolean or integer operand.
    fn scrutinee(&mut self, st: &mut BodyCx, o: &Operand, out: &mut bc::Block) -> bc::Place {
        let t = self.ty(&o.ty());
        let c = self.temp(st, "c", t);
        let op = self.operand(st, o);
        out.push(bc::Stmt::Assign(bc::Place::var(&c), bc::Rv::Op(op)));
        bc::Place::var(&c)
    }

    /// Whether a value of type `t` needs dropping (rustc's `needs_drop`,
    /// conservatively: a type parameter does).
    fn needs_drop(&self, t: &Ty, seen: &mut Vec<TypeDeclId>) -> bool {
        match t.kind() {
            TyKind::Adt(r) => match r.builtin {
                Some(BuiltinAdt::Tuple) => r.generics.types.iter().any(|t| self.needs_drop(t, seen)),
                Some(_) => true,
                None => {
                    if self.drop_impls.contains(&r.id) {
                        return true;
                    }
                    if seen.contains(&r.id) {
                        return false;
                    }
                    let Some(d) = self.k.type_decls.get(r.id) else { return true };
                    seen.push(r.id);
                    let fields: Vec<Ty> = match &d.kind {
                        TypeDeclKind::Struct(fs) => fs.iter().map(|f| f.ty.clone()).collect(),
                        TypeDeclKind::Enum(vs) => {
                            vs.iter().flat_map(|v| v.fields.iter().map(|f| f.ty.clone())).collect()
                        }
                        _ => {
                            seen.pop();
                            return true;
                        }
                    };
                    let r = fields
                        .into_iter()
                        .any(|f| self.needs_drop(&f.substitute(&r.generics), seen));
                    seen.pop();
                    r
                }
            },
            TyKind::Scalar(_) | TyKind::Ref(..) | TyKind::Never => false,
            _ => true,
        }
    }

    /// The drop of `place`. The drop glue of a struct or a tuple without `Drop`
    /// impl drops its fields in order: it is decomposed into the drops of the
    /// fields that need dropping. Any other drop calls `drop_glue`.
    fn drop(&mut self, st: &mut BodyCx, place: &Place, on_unwind: &'k llbc::Block, out: &mut bc::Block) {
        let n_fields = match place.ty.kind() {
            TyKind::Adt(r) if r.builtin == Some(BuiltinAdt::Tuple) => Some(r.generics.types.iter().count()),
            TyKind::Adt(r) if r.builtin.is_none() && !self.drop_impls.contains(&r.id) => {
                match self.k.type_decls.get(r.id).map(|d| &d.kind) {
                    Some(TypeDeclKind::Struct(fs)) => Some(fs.iter().count()),
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(n) = n_fields {
            for k in 0..n {
                let elem = ProjectionElem::Field(None, FieldId::new(k));
                // the fields of a tuple are its type arguments (tuples have no
                // declaration with `--no-gen-tuple-structs`)
                let f = match place.ty.kind() {
                    TyKind::Adt(r) if r.builtin == Some(BuiltinAdt::Tuple) => r
                        .generics
                        .types
                        .iter()
                        .nth(k)
                        .map(|t| place.clone().project(elem, t.clone())),
                    _ => place.clone().project_auto_ty(self.k, elem),
                };
                let Some(f) = f else {
                    return self.err(Code::CharonError, "field type", ());
                };
                if self.needs_drop(&f.ty, &mut vec![]) {
                    self.drop(st, &f, on_unwind, out);
                }
            }
            return;
        }
        self.drop_glue = true;
        let t = self.ty(&place.ty);
        // the borrow `_dk` and its lifetime `'_dk`
        let a = format!("_d{}", st.temps.len());
        let d = self.temp(st, "d", bc::Ty::MutRef(a.clone(), Box::new(t.clone())));
        let p = self.place(st, place);
        out.push(bc::Stmt::Assign(bc::Place::var(&d), bc::Rv::MutBorrow(p)));
        let call = |r| bc::Stmt::Call {
            dest: r,
            fun: DROP_GLUE.to_owned(),
            lfts: vec!["static".to_owned(), a],
            tys: vec![t],
            args: vec![bc::Op::Move(bc::Place::var(&d))],
        };
        self.call_result(st, call, None, bc::Ty::Tuple(vec![]), on_unwind, out);
    }

    /// The end of the storage of the local `x` (`StorageDead`), whatever its
    /// state (initialized or moved out): `_xk = &mut x; _uk =
    /// storage_dead::<'static, '_xk, τ>(move _xk);`, `τ` the declared type of
    /// `x`, the borrow `_xk` of lifetime `'_xk`, and `_uk` the temporary of
    /// the `()` of every `storage_dead` call of the body.
    fn storage_dead(&mut self, st: &mut BodyCx, x: LocalId, out: &mut bc::Block) {
        let (Some(n), Some(t)) = (st.names.get(x.index()).cloned(), st.local_tys.get(x.index()).cloned()) else {
            return self.err(Code::CharonError, "unknown local", ());
        };
        self.storage_dead = true;
        let a = format!("_x{}", st.temps.len());
        let b = self.temp(st, "x", bc::Ty::MutRef(a.clone(), Box::new(t.clone())));
        out.push(bc::Stmt::Assign(bc::Place::var(&b), bc::Rv::MutBorrow(bc::Place::var(&n))));
        let u = match st.unit.clone() {
            Some(u) => u,
            None => {
                let u = self.temp(st, "u", bc::Ty::Tuple(vec![]));
                st.unit = Some(u.clone());
                u
            }
        };
        out.push(bc::Stmt::Call {
            dest: bc::Place::var(&u),
            fun: STORAGE_DEAD.to_owned(),
            lfts: vec!["static".to_owned(), a],
            tys: vec![t],
            args: vec![bc::Op::Move(bc::Place::var(&b))],
        });
    }

    /// A statement, preceded by a call `_gk = G::<'static>();` for each global
    /// `G` it uses (a global is an `external fn G<'static>() -> τ`, and `_gk`
    /// replaces `G` in the statement).
    fn stmt(&mut self, st: &mut BodyCx, s: &'k llbc::Statement, out: &mut bc::Block) {
        let pending = std::mem::take(&mut self.pending);
        let mut tr = vec![];
        self.stmt_inner(st, s, &mut tr);
        out.append(&mut self.pending);
        out.append(&mut tr);
        self.pending = pending;
    }

    fn stmt_inner(&mut self, st: &mut BodyCx, s: &'k llbc::Statement, out: &mut bc::Block) {
        use llbc::StatementKind as K;
        match &s.kind {
            K::Assign(p, rv) => {
                let dest = self.place(st, p);
                out.push(self.assign(st, dest, rv));
            }
            K::StorageLive(_) | K::PlaceMention(_) | K::Borrowck(_) | K::Nop => {}
            K::StorageDead(x) => self.storage_dead(st, *x, out),
            K::SetDiscriminant(..) => self.err(Code::Operation, "set discriminant", ()),
            K::Drop { place, on_unwind, .. } => self.drop(st, place, on_unwind, out),
            K::Assert { assert, on_failure, on_unwind } => {
                let c = self.scrutinee(st, &assert.cond, out);
                let fail = match on_failure {
                    AbortKind::Panic(_) => self.unwind(st, on_unwind),
                    AbortKind::UnwindTerminate => vec![bc::Stmt::Abort],
                    AbortKind::UndefinedBehavior => {
                        self.err(Code::Unreachable, "assumption (UB if false)", vec![])
                    }
                };
                let (t, e) = if assert.expected { (vec![], fail) } else { (fail, vec![]) };
                out.push(bc::Stmt::If(c, t, e));
            }
            K::Call { call, on_unwind } => {
                let f = match &call.func {
                    FnOperand::Regular(f) => f,
                    // `dest = (op)::<'a…>(op…)`, through a function pointer
                    FnOperand::Dynamic(fop, regions) => {
                        let dest = self.place(st, &call.dest);
                        let args = self.operands(st, &call.args);
                        let fun = self.operand(st, fop);
                        let lfts = regions.iter().map(|r| self.region(r)).collect();
                        let ret_ty = self.ty(&call.dest.ty);
                        let call = |r| bc::Stmt::CallPtr { dest: r, fun, lfts, args };
                        return self.call_result(st, call, Some(dest), ret_ty, on_unwind, out);
                    }
                };
                let dest = self.place(st, &call.dest);
                let args = self.operands(st, &call.args);
                if let FnPtrKind::Fun(id) = &*f.kind
                    && self.k.fun_decls.get(*id).and_then(|d| d.item_meta.diagnostic_item.as_deref())
                        == Some("box_new")
                    && args.len() == 1
                {
                    out.push(bc::Stmt::Assign(dest, bc::Rv::BoxNew(args[0].clone())));
                    return;
                }
                // Box's `Drop::drop(&mut b)`, the deallocation of a box whose
                // contents were moved out: `free *p` (Eval-Free)
                if self.is_box_drop(f)
                    && let [Operand::Move(p)] = call.args.as_slice()
                {
                    let p = self.place(st, p);
                    out.push(bc::Stmt::Free(p.proj(bc::Proj::Deref)));
                    return;
                }
                let Some((_, fun, lfts, tys)) = self.callee(f) else { return };
                let ret_ty = self.ty(&call.dest.ty);
                let call = |r| bc::Stmt::Call { dest: r, fun, lfts, tys, args };
                self.call_result(st, call, Some(dest), ret_ty, on_unwind, out);
            }
            K::Panic { on_unwind, .. } => out.extend(self.unwind(st, on_unwind)),
            K::UnwindResume => out.extend(Self::panic(st)),
            K::UnwindTerminate => out.push(bc::Stmt::Abort),
            K::Return => out.extend(Self::ret(st)),
            K::UndefinedBehavior => self.err(Code::Unreachable, "unreachable", ()),
            K::InlineAsm { .. } => self.err(Code::InlineAsm, "inline assembly", ()),
            K::Loop(b) => {
                let b = self.block(st, b);
                out.push(bc::Stmt::Loop(b))
            }
            K::Break(i) => out.push(bc::Stmt::Break(*i)),
            K::Continue(i) => out.push(bc::Stmt::Continue(*i)),
            K::Switch { data, branches } => self.switch(st, data, branches, out),
        }
    }

    fn switch(
        &mut self,
        st: &mut BodyCx,
        data: &'k SwitchData,
        branches: &'k IndexVec<BranchId, llbc::Block>,
        out: &mut bc::Block,
    ) {
        match &data.scrutinee {
            SwitchScrutinee::Value(o) => {
                let is_bool = matches!(o.ty().kind(), TyKind::Scalar(ScalarTy::Bool));
                let p = self.scrutinee(st, o, out);
                let mut arms = vec![];
                for (c, bid) in &data.branches {
                    let l = match self.constant(st, c) {
                        bc::Op::Lit(l) => l,
                        _ => self.err(Code::Operation, "switch on a non-literal", bc::Lit::Bool(true)),
                    };
                    let b = self.block(st, &branches[*bid]);
                    arms.push((l, b));
                }
                let otherwise = data.fallback.map(|bid| self.block(st, &branches[bid]));
                if is_bool {
                    let mut t = None;
                    let mut e = None;
                    for (l, b) in arms {
                        match l {
                            bc::Lit::Bool(true) => t = Some(b),
                            _ => e = Some(b),
                        }
                    }
                    let t = t.or_else(|| otherwise.clone()).unwrap_or_default();
                    let e = e.or(otherwise).unwrap_or_default();
                    out.push(bc::Stmt::If(p, t, e));
                } else {
                    out.push(bc::Stmt::Switch { place: p, arms, otherwise });
                }
            }
            SwitchScrutinee::Discriminant(place) => {
                let TyKind::Adt(tref) = place.ty.kind() else {
                    return self.err(Code::Operation, "match on a non-ADT", ());
                };
                let ty = self.type_name(tref.id);
                let TypeDeclKind::Enum(vs) = &self.k.type_decls[tref.id].kind else {
                    return self.err(Code::Operation, "match on a non-enum", ());
                };
                let mut by_variant: HashMap<VariantId, BranchId> = HashMap::new();
                for (c, bid) in &data.branches {
                    let v = match c.kind() {
                        ConstantExprKind::Discriminant(_, v) => Some(*v),
                        ConstantExprKind::Integer(iv) => vs.iter().find(|v| v.discriminant == *iv).map(|v| v.id),
                        _ => None,
                    };
                    match v {
                        Some(v) => {
                            by_variant.insert(v, *bid);
                        }
                        None => self.err(Code::Operation, "unknown match branch", ()),
                    }
                }
                let p = self.place(st, place);
                let mut arms = vec![];
                for v in vs.iter() {
                    let bid = match by_variant.get(&v.id).copied().or(data.fallback) {
                        Some(b) => b,
                        None => return self.err(Code::Operation, "non-exhaustive match", ()),
                    };
                    let b = self.block(st, &branches[bid]);
                    arms.push((sanitize(&v.name), b));
                }
                out.push(bc::Stmt::Match { place: p, ty, arms });
            }
        }
    }

    // -----------------------------------------------------------------------
    // Crate

    /// Charon's drop glue (replaced by the intrinsic `drop_glue`).
    fn is_drop_glue(&self, d: &FunDecl) -> bool {
        matches!(&d.src, FunSource::TraitImpl { trait_ref, .. } if self.trait_path(trait_ref.id) == DESTRUCT)
    }

    /// Whether `d` is a root: a local function with a body, except Charon's
    /// drop glue and the initializers of globals (never extracted).
    fn is_root(&self, d: &FunDecl) -> bool {
        d.item_meta.is_local
            && !self.is_drop_glue(d)
            && !matches!(d.src, FunSource::GlobalInitializer(_))
            && !matches!(d.body, Body::Opaque | Body::Missing | Body::Extern(_) | Body::Intrinsic { .. })
    }

    pub fn translate(mut self, name: &str) -> (bc::Crate, Vec<Unsupported>) {
        let k = self.k;
        // the roots, and every type of the crate
        let mut funs: BTreeSet<FunDeclId> =
            k.fun_decls.iter().filter(|d| self.is_root(d)).map(|d| d.def_id).collect();
        let mut types: BTreeSet<TypeDeclId> =
            k.type_decls.iter().filter(|d| d.item_meta.is_local).map(|d| d.def_id).collect();
        for d in k.type_decls.iter().filter(|d| d.item_meta.is_local && d.item_meta.has_errors) {
            self.item = path_string(&d.item_meta.name);
            self.err(Code::CharonError, "Charon reported errors on this item", ())
        }
        for d in k.fun_decls.iter().filter(|d| d.item_meta.is_local && d.item_meta.has_errors) {
            self.item = path_string(&d.item_meta.name);
            self.err(Code::CharonError, "Charon reported errors on this item", ())
        }
        let mut fun_items = vec![];
        let mut type_items = vec![];
        let mut done_f = HashSet::new();
        let mut done_t = HashSet::new();
        loop {
            let f = funs.iter().find(|f| !done_f.contains(*f)).copied();
            let t = types.iter().find(|t| !done_t.contains(*t)).copied();
            match (f, t) {
                (Some(f), _) => {
                    done_f.insert(f);
                    fun_items.push((f, self.fun_decl(&k.fun_decls[f])));
                }
                (None, Some(t)) => {
                    done_t.insert(t);
                    if let Some(d) = self.type_decl(&k.type_decls[t]) {
                        type_items.push((t, d));
                    }
                }
                (None, None) => break,
            }
            funs.extend(std::mem::take(&mut self.used_funs));
            types.extend(std::mem::take(&mut self.used_types));
        }
        type_items.sort_by_key(|(id, _)| *id);
        fun_items.sort_by_key(|(id, _)| *id);

        let mut items = vec![];
        items.push(bc::Item::Comment("The panic result of every function.".to_owned()));
        items.push(bc::Item::Type(bc::TypeDecl {
            name: RESULT.to_owned(),
            params: vec![bc::TyParam::Ty(
                bc::Variance::Covariant,
                "T".to_owned(),
                vec![bc::Bound::Forget, bc::Bound::Call],
            )],
            constraints: vec![],
            has_move: Some(vec!["T".to_owned()]),
            has_copy: None,
            kind: bc::TypeKind::Enum(vec![
                bc::Variant { name: "Ok".to_owned(), fields: vec![(None, bc::Ty::Var("T".to_owned()))] },
                bc::Variant { name: "Panic".to_owned(), fields: vec![] },
            ]),
        }));
        if self.drop_glue {
            items.push(bc::Item::Comment("The drop glue of a type.".to_owned()));
            let t = bc::Ty::Var("T".to_owned());
            items.push(bc::Item::Fun(bc::FunDecl {
                name: DROP_GLUE.to_owned(),
                lfts: vec!["static".to_owned(), "a".to_owned()],
                tparams: vec![("T".to_owned(), vec![])],
                inputs: vec![(
                    "x".to_owned(),
                    bc::Ty::MutBorrow("a".to_owned(), Box::new(bc::Ty::Bot(Box::new(t.clone()))), Box::new(t)),
                )],
                output: bc::Ty::Adt(RESULT.to_owned(), vec![], vec![bc::Ty::Tuple(vec![])]),
                constraints: vec![("a".to_owned(), "static".to_owned())],
                body: None,
            }));
        }
        if self.storage_dead {
            items.push(bc::Item::Comment(
                "The end of the storage of a local (`StorageDead`), initialized or moved out.".to_owned(),
            ));
            let bot = bc::Ty::Bot(Box::new(bc::Ty::Var("T".to_owned())));
            items.push(bc::Item::Fun(bc::FunDecl {
                name: STORAGE_DEAD.to_owned(),
                lfts: vec!["static".to_owned(), "a".to_owned()],
                tparams: vec![("T".to_owned(), vec![])],
                inputs: vec![("x".to_owned(), bc::Ty::MutBorrow("a".to_owned(), Box::new(bot.clone()), Box::new(bot)))],
                output: bc::Ty::Tuple(vec![]),
                constraints: vec![("a".to_owned(), "static".to_owned())],
                body: None,
            }));
        }
        for (name, (op, t)) in &self.checked {
            items.push(bc::Item::Comment(format!("`{op}` on `{t}`, with the overflow flag.")));
            items.push(bc::Item::Fun(bc::FunDecl {
                name: name.clone(),
                lfts: vec!["static".to_owned()],
                tparams: vec![],
                inputs: vec![("x".to_owned(), bc::Ty::Int(*t)), ("y".to_owned(), bc::Ty::Int(*t))],
                output: bc::Ty::Tuple(vec![bc::Ty::Int(*t), bc::Ty::Bool]),
                constraints: vec![],
                body: None,
            }));
        }
        for (name, t) in self.globals.values() {
            items.push(bc::Item::Fun(bc::FunDecl {
                name: name.clone(),
                lfts: vec!["static".to_owned()],
                tparams: vec![],
                inputs: vec![],
                output: t.clone(),
                constraints: vec![],
                body: None,
            }));
        }
        items.extend(type_items.into_iter().map(|(_, d)| bc::Item::Type(d)));
        items.extend(fun_items.into_iter().map(|(_, d)| bc::Item::Fun(d)));
        // the local functions not extracted, listed: the initializers of
        // globals (a known gap), Charon's drop glue, the unused functions
        // without body
        let (mut inits, mut glue, mut unused) = (vec![], vec![], vec![]);
        for d in k.fun_decls.iter().filter(|d| d.item_meta.is_local && !done_f.contains(&d.def_id)) {
            let list = if matches!(d.src, FunSource::GlobalInitializer(_)) {
                &mut inits
            } else if self.is_drop_glue(d) {
                &mut glue
            } else {
                &mut unused
            };
            list.push(path_string(&d.item_meta.name));
        }
        for (title, list) in [
            ("Not extracted nor checked (initializers of globals)", inits),
            ("Not extracted (Charon's drop glue, replaced by `drop_glue`)", glue),
            ("Not extracted (unused, without body)", unused),
        ] {
            if !list.is_empty() {
                items.push(bc::Item::Comment(format!("{title}: {}", list.join(", "))));
            }
        }
        (bc::Crate { name: name.to_owned(), items }, self.errors)
    }
}
