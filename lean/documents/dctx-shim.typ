// COMPATIBILITY SHIM.
//
// The Typst reference threads the declaration context 𝒟 through every
// judgement that looks declarations up. A few LLBCα judgements do not carry 𝒟
// in Lean because they never consult the declaration context (for instance
// `Value.isMoveable`, whose LLBCα side only inspects the value). For those, the
// document generated from Lean emits the judgement without its leading 𝒟, so we
// re-export the affected helpers with 𝒟 supplied.
//
// DELETE AN ENTRY once the corresponding Lean judgement takes the declaration
// context.

#import "../../doc/helpers.typ"

// `BC.Value.isMoveable` carries ᴰ, the LLBCα `Value.isMoveable` does not, and
// both render through `vmoveable`; supply ᴰ only for the shorter call.
#let vmoveable(..args) = if args.pos().len() >= 3 { helpers.vmoveable(..args) } else { helpers.vmoveable($cal(D)$, ..args) }


// `BC.endLftArgs Γ αs` normalizes dead arguments in the supplied target context.
// Render the ordered list comprehension explicitly, matching the reference's
// pointwise equations in End-Adt, End-Cons, StrongEnd, and EndValue-Adt.
#let endlftargs(gamma, l) = $[
  #helpers.kw("if") thin (#helpers.jlftdead(gamma, $alpha^?$))
    thin #helpers.kw("then") thin emptyset thin #helpers.kw("else") thin alpha^?
  thin #helpers.kw("for") thin alpha^? thin #helpers.kw("in") thin #l
]$

// Type-variable constraints. The reference writes them inline in `TyVar-Copy` /
// `TyVar-Move` / `TyVar-Forget` as `(a : Copy) ∈ Δ.constraints` and has no helper,
// so the constructor `BC.TyVarConstraint.mk` and the three capabilities are
// rendered here.
#let tyvarconstraint(a, c) = $(#a : #c)$
#let tycapcopy = raw("Copy")
#let tycapmove = raw("Move")
#let tycapforget = raw("Forget")

// Function pointers. The reference writes `sig_𝒟(f, α⃗?, τ⃗)` (taking the function
// name), `{∅ ↦ γ}(τ)` with `tsubst`, and "up to lifetimes" in prose; the Lean
// definitions take the declaration, or are named functions.
#let tfnsigdecl(fd, l, t) = $#helpers.kw("sig")_(#fd) (#l, #t)$
// The fields of an instantiated signature, `s.type` and `s.constraints`, and
// `Γ ⊢ C` (every constraint of `C` holds in `Γ`), written inline in the reference.
#let fnsigtype(s) = helpers.dfield(s, "type")
#let fnsigconstraints(s) = helpers.dfield(s, "constraints")
#let lftsatisfies(g, c) = $#g tack.r #c$
#let lsubstempty(g, a) = helpers.tsubst(${emptyset |-> #g}$, a)
#let tsubstempty(g, t) = helpers.tsubst(${emptyset |-> #g}$, t)
#let terase(t) = $#helpers.kw("erase") (#t)$
#let erased-args(fd) = $(#helpers.ov($#helpers.lerased$))_(#helpers.dfield(fd, "lifetimes").#helpers.kw("length"))$

// `BC.Value.endDeadLifetimes Γ τ`: the reference writes the substitution
// `{β ↦ ∅ | Γ ⊢ dead(β)}(τ)` inline in EndValue-FnPtr.
#let tenddead(g, ..args) = {
  let s = ${beta |-> emptyset | #g tack.r #helpers.ldead($beta$)}$
  if args.pos().len() == 0 { s } else { helpers.tsubst(s, args.pos().at(0)) }
}

// `LLBCA.Value.sharedCore` takes 𝒟 (a function pointer's shared core is its
// signature `sig_𝒟(f, α⃗?, τ⃗)`), but the reference writes `sharedCore(v)` and
// leaves 𝒟 implicit: drop the leading 𝒟.
#let psharedcore(..args) = helpers.psharedcore(args.pos().last())

// `BC.Path.Disjoint`. The reference writes `disjoint(π_b, π_l)` inline in
// `ReorgEnd-MutableBorrow-Kill` and friends, with no helper of its own.
#let pdisjoint(a, b) = $#box[#raw("disjoint")$(#a, #b)$]$

// `BC.Value.FnVars 𝒟 τ A`: the equation `fn_vars(𝒟, τ) = A`. The reference
// defines `fn_vars` by equations (doc/BC/15-adt.typ) and has no helper for its graph.
#let jfnvars(dctx, t, a) = $#helpers.pfnvars(dctx, t) = #a$

// `BC.TyVarBinder.mk a variance` / `BC.LftBinder.mk α variance`: a binder of a
// type declaration with its variance, written `a^variance` in the reference
// (doc/BC/15-adt.typ, WfVariance-Var and `lft_variance`).
#let dbinder(x, v) = $#x^#v$

// Integer literals `n : τ_int`. Lean keeps the integer type and the bit vector
// as separate arguments of `BC.Literal.Val.int`, `BC.Literal.arith`,
// `BC.Literal.arithAbort`, `BC.Literal.cmp` and `BC.Literal.toInt`; the
// reference writes the literal.
#let lvint(t, n) = $#n : #t$
#let lvarith(o, t, n, m) = helpers.varith(o, lvint(t, n), lvint(t, m))
#let lvarithabort(o, t, n, m) = helpers.varithabort(o, lvint(t, n), lvint(t, m))
#let lvcmp(o, t, n, m) = helpers.vcmp(o, lvint(t, n), lvint(t, m))
// `to_int` (`BC.Literal.toInt`, `BC.Literal.toIntBool`) is how the
// mechanization makes the reference's informal description of `arith` and
// `cmp` precise; the reference has no formal `to_int` of its own.
#let toint(v) = $#box[#raw("to_int")$(#v)$]$
#let lvtoint(t, n) = toint(lvint(t, n))

// Boolean literals `b : bool`. Lean's `BC.Literal.Val.bool` carries a Lean
// `Bool`; the reference writes the constants `true`, `false` as they are and a
// boolean literal variable `b` as `b : bool`.
#let lvbool(b) = if b == $#helpers.lltrue$ or b == $#helpers.llfalse$ { b } else { $#b : #helpers.tbool$ }
#let lvboolneg(b) = helpers.vboolneg(lvbool(b))
#let lvcmpbool(o, b, b2) = helpers.vcmp(o, lvbool(b), lvbool(b2))
#let lvtointbool(b) = toint(lvbool(b))

// Bitwise operations, integer not/negation, shifts and casts on literals
// (`BC.Literal.bit`, `bitBool`, `intNot`, `neg`, `shift`, `cast`, `castBool`):
// as for `arith` and `cmp`, Lean keeps the integer type and the bit vector of an
// integer literal apart, and splits the boolean cases off.
#let lvbit(o, t, n, m) = helpers.vbit(o, lvint(t, n), lvint(t, m))
#let lvbitbool(o, b, b2) = helpers.vbit(o, lvbool(b), lvbool(b2))
#let lvintnot(t, n) = helpers.vintnot(lvint(t, n))
#let lvneg(t, n) = helpers.vneg(lvint(t, n))
#let lvshift(o, t, n, t2, m) = helpers.vshift(o, lvint(t, n), lvint(t2, m))
#let lvcast(t, t2, n) = helpers.vcast(t, lvint(t2, n))
#let lvcastbool(t, b) = helpers.vcast(t, lvbool(b))
// Integer negation `-op`, written inline in the reference.
#let uminus = $-$
// `BC.Constructor.types`: the types of the fields of a constructor, which the
// reference reads as `T_d.C_n.fields[k]` (`dconsfield`).
#let ctortypes(c) = $#c.#helpers.kw("fields")$

// `PL.EvalRvAbort`: `𝒟, S ⊢ rv ⇓ abort`. The reference writes it with
// `evalabort`, a macro local to doc/PL.typ.
#let plEvalRvAbort(d, s, rv) = $#d, #s tack.r #rv arrow.b.double #helpers.oabort$

// PL program judgements: the Lean program input and returned value are `UInt32`s;
// the reference writes them as typed literals `v : u32`.
#let plProgramInit(d, f, v, se, b) = helpers.plProgramInit(d, f, $(#v : #helpers.tu32)$, se, b)
#let plEvalProgram(d, n, f, v, out) = helpers.plEvalProgram(d, n, f, $#v : #helpers.tu32$, out)
#let plProgramValue(v) = $#v : #helpers.tu32$

// `BC.LftFrozen`: `Γ ⊢ frozen(α)`, written inline in the reference
// (`no_outlive_frozen`, doc/BC/12-reorganization.typ) with `lfrozen`.
#let jlftfrozen(g, a) = $#g tack.r #helpers.lfrozen(a)$

// Substitutions (`BC.Subst`). `BC.TypeDecl.substParams T_d αs τs` and
// `BC.FunDecl.substParams f_d αs τs`: the substitution
// `σ = {T_d.lifetimes[i] ↦ α?_i, T_d.typeVars[j] ↦ τ_j}`, written inline in the
// reference. The lifetimes are mapped to `∅` when the arguments are
// `T_d.emptyLftArgs` (`well_formed`, Op-Cons), and the type variables are
// omitted when there is no type argument (`adt_lft_forgettable`).
#let dsubstparams(decl, ls, ts) = {
  let l = if ls == $#helpers.dlftemptyargs(decl)$ { $emptyset$ } else { math.attach(ls, br: $i$) }
  let lpart = $#helpers.dat(decl, "lifetimes", $i$) |-> #l$
  if ts == $#helpers.nil$ {
    ${#lpart}$
  } else {
    ${#lpart, #helpers.dat(decl, "typeVars", $j$) |-> #math.attach(ts, br: $j$)}$
  }
}
// `BC.TypeDecl.substParamsExists T_d n αs τs γs`: the substitution
// `σ = {T_d.lifetimes[i] ↦ α?_i, T_d.typeVars[j] ↦ τ_j, T_d.C_n.exists[l] ↦ γ_l}`
// (Eval-Match-Adt, the unfolding reorganizations).
#let dsubstparamsexists(decl, n, ls, ts, gs) = ${#helpers.dat(decl, "lifetimes", $i$) |-> #math.attach(ls, br: $i$), #helpers.dat(decl, "typeVars", $j$) |-> #math.attach(ts, br: $j$), #helpers.dconsexistsat(decl, n, $l$) |-> #math.attach(gs, br: $l$)}$
// `BC.Subst.ofRenaming ρ θ`: the substitution `σ` with `σ(α) = ρ(α)` and
// `σ(a) = θ(a)` (the total renaming `σ` of `Eval-Call-Body-*` in LLBCα).
#let substofrenaming(r, t) = ${alpha |-> #r (alpha), a |-> #t (a)}$

// `LLBCA.accumulatedLoanSet Λ vs i`: the loan set `Λ ∪ ⋃_(j < i) loans(vs_j)` of the
// `i`-th step of `subtyped_val_sequence` (doc/Proofs/llbca.typ), which the
// generated Subtype-VirtualMutableLoan-Dead-Left inlines.
#let paccloans(l, vs, i) = $#l union union.big_(j < #i) #helpers.loansOf($#vs _j$)$
