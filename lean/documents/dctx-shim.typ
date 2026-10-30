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

// `BC.Value.InFnVars 𝒟 τ a`: the membership `a ∈ fn_vars(𝒟, τ)`. The reference
// defines `fn_vars` by equations (doc/BC/15-adt.typ) and has no membership helper.
#let jinfnvars(dctx, t, a) = $#a in #helpers.pfnvars(dctx, t)$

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

// `PL.EvalRvAbort`: `𝒟, S ⊢ rv ⇓ abort`. The reference writes it with
// `evalabort`, a macro local to doc/PL.typ.
#let plEvalRvAbort(d, s, rv) = $#d, #s tack.r #rv arrow.b.double #helpers.oabort$

// PL program judgements: the Lean program input and returned value are `UInt32`s;
// the reference writes them as typed literals `v : u32`.
#let plProgramInit(d, f, v, se, b) = helpers.plProgramInit(d, f, $(#v : #helpers.tu32)$, se, b)
#let plEvalProgram(d, n, f, v, out) = helpers.plEvalProgram(d, n, f, $#v : #helpers.tu32$, out)
#let plProgramValue(v) = $#v : #helpers.tu32$

// Extended subtyping (doc/BC/07-extended-subtyping.typ). The reference leaves the
// projection `Γ.ctx` of an extended lifetime context implicit, writes `Γ[exists := X]`
// with `lxwith`, `α^? ∉ Γ.forbidden` and `{α^? ≤ γ_l | l}` inline, and has no helper
// for the instantiation `T_d.C_n.exists[l] ↦ ρ^?` of every existential lifetime.
#let lxctximplicit(g) = g
#let lxwithexists(g, v) = helpers.lxwith(g, "exists", v)
#let pnotforbidden(g, a) = $#a in.not #helpers.lforbidden(g)$
// LLBCα Subtype-SharedLoan: the reference writes `α^? ∉ hidden(v)` inline.
#let pnothidden(v, a) = $#a in.not #helpers.phiddenof(v)$
#let lconstrsle(a, gs) = ${#a <= gamma | gamma in #gs}$
#let dexistsargs(td, n, r) = helpers.ov(r)
// `BC.LftCtx.mk`: a lifetime context written as a record, as in Reorg-Subtype-Exists.
#let lctxrecord(l, f, c) = ${#helpers.kw("live") = #l, #helpers.kw("frozen") = #f,
  #helpers.kw("constraints") = #c}$
// Memberships in sets the reference defines by equations (doc/BC/14-statements.typ,
// doc/BC/15-adt.typ), and the equations `path_mode(…) = m`.
#let jinfnlfts(dctx, t, a) = $#a in #helpers.pfnlfts(dctx, t)$
#let jinsharedloansty(t, projs, r) = $#r in #helpers.psharedloansty(t, projs)$
#let jinsharedloans(o, pi, r) = $#r in #helpers.psharedloans(o, pi)$
#let jpathmodety(g, m, t, projs, m2) = $#helpers.ppathmodety(g, m, t, projs) = #m2$
#let jpathmode(g, o, pi, m) = $#helpers.ppathmode(g, o, pi) = #m$

// LLBCα lifetime contexts (doc/Proofs/llbca.typ, § Lifetime contexts). The operations
// which are not total on well-formed LLBCα lifetime contexts are stated in Lean as
// relations; the reference writes them as equations.
#let llctxrecord(g, l, f, c, h) = $#g = {#helpers.kw("live") = #l, #helpers.kw("frozen") = #f,
  #helpers.kw("constraints") = #c, #helpers.kw("hidden") = #h}$
#let lwithhiddeneq(gr, g, g2) = $#gr = #helpers.lwithhidden(g, g2)$
#let lsubsteq(s, g, g2) = $#helpers.lsubst(s, g) = #g2$
#let lisextendc(g2, g, c) = $#g2 = #helpers.lextendc(g, c)$
#let lisshcclose(g2, g, o, b, v) = $#g2 = #helpers.lshcclose(g, o, b, v)$
// Reorg-RenameHidden: the swap `σ = {η ↦ η', η' ↦ η}`.
#let lswap(a, b) = ${#a |-> #b, #b |-> #a}$

// Multiset sum `⊎_i Y_i` of the budgets of Forgettable-Tuple / Forgettable-Adt: the
// reference writes it inline (`union.plus.big_i Y_i`); the Lean sums a list of multisets.
#let pmsum(ys) = $union.plus.big #ys$
// The sum `⊎_(j ≠ i) Y_j` of the budgets of the siblings of component `i` (HasType-Tuple,
// HasType-Cons), and the update `Γ[consumed := X]`, both written inline in the reference.
#let pmsumexcept(ys, i) = $union.plus.big_(j != #i) (#ys)_j$
#let lxwithconsumed(g, v) = helpers.lxwith(g, "consumed", v)
// The union `⋃_k U_k` of the binding budgets of the fields (HasType-Fold), written inline in
// the reference.
#let pmunion(ys) = $union.big #ys$
// `⋃_j lifetimes_nl(τ_j)` over a list of BC types (`tyLftsUnion`).
#let plftsnlunion(ts) = $union.big #helpers.plftsnl(ts)$
// `bindable(v) = η⃗`: the Lean states the partial function `bindable` as a relation
// (`Value.Bindable v η⃗`), defined only at a dead mutable borrow or an activated reserved loan.
#let pbindableeq(v, etas) = $#helpers.pbindable(v) = #etas$
// `chain_forget(𝒟, Δ, Γ, μ^?, Α, Y, inside, τ)`: the reference writes it with a local macro `cf`.
#let pchainforget(dctx, delta, g, al, a, y, i, t) = $#box[#raw("chain_forget")$(#dctx, #delta, #g, #al, #a, #y, #i, #t)$]$

// `α^? ∈ X` / `α^? ∉ X` for an optional lifetime and a set of lifetimes (`BC.LftOptIn`,
// `BC.LftOptNotIn`), written inline in the reference (shared variance rules).
#let plftoptin(a, x) = $#a in #x$
#let plftoptnotin(a, x) = $#a in.not #x$
