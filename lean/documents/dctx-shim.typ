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
#let tycapforget(inside) = $#raw("Forget")_#inside$

// `BC.Path.Disjoint`. The reference writes `disjoint(π_b, π_l)` inline in
// `ReorgEnd-MutableBorrow-Kill` and friends, with no helper of its own.
#let pdisjoint(a, b) = $#box[#raw("disjoint")$(#a, #b)$]$
