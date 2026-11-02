module

public import BorrowCheck.LLBC.Layout

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # LLBC layout well-formedness

See `doc/Proofs/PL_sim.typ`, section *LLBC layout well-formedness*. Layouts
ignore lifetimes; this is not BC typing. For an LLBC value, `compat(v, τ)` is
`LLBC.Value.Compatible`, and for two types it is `BC.Compat`. -/

/-- `children(v)`: the immediate stored values of `v`. -/
def children : LLBC.Value → List LLBC.Value
  | .tuple vs => vs
  | .adt _ _ _ vs => vs
  | .mutBorrow _ v => [v]
  | .cyclicMutBorrow _ _ v => [v]
  | .shrLoan _ v => [v]
  | .resLoan _ v _ => [v]
  | .cyclicResLoan _ _ v => [v]
  | .box _ v => [v]
  | _ => []

/-- `local_layout_𝒟(v)`: the local layout conditions of `v`. ADT values do not
    record lifetime arguments, so their fields are checked against the field
    types at some lifetime arguments of the declared arity, the existential
    lifetimes of the constructor being instantiated with `∅`. -/
def localLayout (D : BC.DeclCtx) : LLBC.Value → Prop
  | .adt T c τs vs =>
      ∃ T_d, D.types.find? (·.name = T) = some T_d ∧
        τs.length = T_d.typeVars.length ∧ c < T_d.constructors.length ∧
        ∃ αs : List (Option BC.Lifetime), αs.length = T_d.lifetimes.length ∧
          let υs := T_d.fieldTypes c αs τs (T_d.emptyExistsArgs c)
          vs.length = υs.length ∧
            ∀ i (hi : i < vs.length) (hi' : i < υs.length), vs[i].Compatible D υs[i]
  | .cyclicMutBorrow _ τ v =>
      ∃ (α? : Option BC.Lifetime) (τ_p τ_c : BC.Value),
        BC.Compat D τ (.mutBorrow α? τ_p τ_c) ∧
        BC.Compat D τ_p τ_c ∧ v.Compatible D τ_c
  | .resLoan _ v τ => v.Compatible D τ
  | .cyclicResLoan _ τ v => v.Compatible D τ
  | .fnPtr f τs => ∃ f_d, D.HasFunDecl f f_d ∧ τs.length = f_d.typeVars.length
  | _ => True

/-- `layout_wf_𝒟(v)`: `v` has a layout, all its children are well-formed, and
    its local layout conditions hold.

    The reference states this as a recursive definition through `children`. It
    is given here as an inductive predicate with a single rule whose premises
    are the three conjuncts; since every child is a strict subterm, the least
    fixed point coincides with the recursive definition. -/
inductive LayoutWf (D : BC.DeclCtx) : LLBC.Value → Prop where
  | intro : ∀ {v : LLBC.Value},
      (∃ τ, v.layout D = some τ) →
      (∀ w ∈ children v, LayoutWf D w) →
      localLayout D v →
      LayoutWf D v

end BorrowCheck.PL.Sim

end
