module

public import BorrowCheck.LLBCA.Env

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
/-- Structural representation changes, without typing or invariant checks.
    Only ADT exposure, CML future metadata, and SB current types may change.
    All runtime children, including retained values, keep their shape. -/
@[typst "prawcyclicrepr" [true, true] false]
def RawCyclicRepr : Value → Value → Prop
  | .lit l, .lit l' => l' = l
  | .var a v, .var a' v' => a' = a ∧ RawCyclicRepr v v'
  | .tuple vs, .tuple vs' => RawCyclicReprList vs vs'
  | .box v, .box v' => RawCyclicRepr v v'
  | .mutLoan vis ℓ α₀ α τ_f τ_s, .mutLoan vis' ℓ' α'₀ α' τ'_f τ'_s =>
      vis' = vis ∧ ℓ' = ℓ ∧ α'₀ = α₀ ∧ α' = α ∧ τ'_f = τ_f ∧ τ'_s = τ_s
  | .mutBorrow ℓ α₀ α τ_p v, .mutBorrow ℓ' α'₀ α' τ'_p v' =>
      ℓ' = ℓ ∧ α'₀ = α₀ ∧ α' = α ∧ τ'_p = τ_p ∧ RawCyclicRepr v v'
  | .deadMutBorrow α τ_p τ_c v, .deadMutBorrow α' τ'_p τ'_c v' =>
      α' = α ∧ τ'_p = τ_p ∧ τ'_c = τ_c ∧ RawCyclicReprOpt v v'
  | .cyclicMutBorrow ℓ β τ_p τ_c v, .cyclicMutBorrow ℓ' β' τ'_p τ'_c v' =>
      ℓ' = ℓ ∧ β' = β ∧ τ'_p = τ_p ∧ τ'_c = τ_c ∧ RawCyclicRepr v v'
  | .virtualMutLoan α₀ α v τ_f τ_s, .virtualMutLoan α'₀ α' v' τ'_f τ'_s =>
      α'₀ = α₀ ∧ α' = α ∧ τ'_f = τ_f ∧ τ'_s = τ_s ∧ RawCyclicRepr v v'
  | .fakeMutLoan α v, .fakeMutLoan α' v' =>
      α' = α ∧ RawCyclicRepr v v'
  | .shrLoan vis ℓ α v, .shrLoan vis' ℓ' α' v' =>
      vis' = vis ∧ ℓ' = ℓ ∧ α' = α ∧ RawCyclicRepr v v'
  | .shrBorrow ℓ P_b α₀ τ₀ α _, .shrBorrow ℓ' P'_b α'₀ τ'₀ α' _ =>
      ℓ' = ℓ ∧ P'_b = P_b ∧ α'₀ = α₀ ∧ τ'₀ = τ₀ ∧ α' = α
  | .deadShrBorrow α τ v, .deadShrBorrow α' τ' v' =>
      α' = α ∧ τ' = τ ∧ RawCyclicReprOpt v v'
  | .bot v τ, .bot v' τ' =>
      τ' = τ ∧ RawCyclicReprOpt v v'
  | .adt Τ n? q αs τs vs, .adt Τ' n'? q' αs' τs' vs' =>
      Τ' = Τ ∧ n'? = n? ∧ αs' = αs ∧ τs' = τs ∧
      (q' = q ∨ (q = false ∧ q' = true)) ∧ RawCyclicReprList vs vs'
  | .cyclicMutLoan vis ℓ α _ _, .cyclicMutLoan vis' ℓ' α' _ _ =>
      vis' = vis ∧ ℓ' = ℓ ∧ α' = α
  | _, _ => False

def RawCyclicReprList : List Value → List Value → Prop
  | [], [] => True
  | v :: vs, v' :: vs' => RawCyclicRepr v v' ∧ RawCyclicReprList vs vs'
  | _, _ => False

def RawCyclicReprOpt : Option Value → Option Value → Prop
  | none, none => True
  | some v, some v' => RawCyclicRepr v v'
  | _, _ => False
end

end BorrowCheck.LLBCA

end
