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
#let tycapcallable = raw("Callable")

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

// Polarities of the mixed judgements (`LLBCA.Polarity`): ∘, +Γ_b, ±Γ_b, −Γ_b. The
// reference does not write ∘ (`p: none`).
#let polcirc = $circle.small$
#let polpos(g) = $+#g$
#let polpm(g) = $plus.minus #g$
#let polneg(g) = $-#g$
#let pol-or-none(e) = if e == $#polcirc$ { none } else { e }

// Mixed judgements. The reference passes the set `G` of `⊢_G` as the named argument
// `g:` and the polarity `ε` as the named argument `p:`, and omits them for `⊢_ghost`
// (the instance at `G = Γ.ghosts`) and for `ε = ∘`; the Lean judgements take `G` and
// then `ε` positionally after `Γ`, their instances at `Γ.ghosts` and `ε = ∘` omit both,
// and their instances at `Γ.ghosts` and any `ε` omit `G` only.
#let with-g(f, k, args) = {
  let p = args.pos()
  if p.len() == k + 2 {
    f(..p.slice(0, 3), ..p.slice(5), g: p.at(3), p: pol-or-none(p.at(4)))
  } else if p.len() == k + 1 {
    f(..p.slice(0, 3), ..p.slice(4), p: pol-or-none(p.at(3)))
  } else {
    f(..args)
  }
}
#let jssubmixed(..args) = with-g(helpers.jssubmixed, 5, args)
#let jsubmixed(..args) = with-g(helpers.jsubmixed, 6, args)
#let jforgetmixed(..args) = with-g(helpers.jforgetmixed, 6, args)
#let jforgetv(..args) = with-g(helpers.jforgetv, 6, args)
#let vssubmixed(..args) = with-g(helpers.vssubmixed, 6, args)
#let vsubmixed(..args) = with-g(helpers.vsubmixed, 6, args)
#let phas_type_mixed(..args) = with-g(helpers.phas_type_mixed, 6, args)
