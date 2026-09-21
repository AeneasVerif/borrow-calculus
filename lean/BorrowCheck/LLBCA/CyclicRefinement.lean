module

public import BorrowCheck.LLBCA.Env
public import BorrowCheck.BC.Compatibility

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
/-- Compatible annotation changes preserve runtime structure and pointers.
    Future lists may change length and either ADT constructor flag is allowed. -/
@[rules "Compatible annotation changes", "Repr",
  typst "prawcyclicrepr" [true, true, true] false]
inductive RawCyclicRepr (D : BC.DeclCtx) : Value → Value → Prop where
  | lit : ∀ {v v' : Value} {lv : Literal},
      v = .lit lv → v' = .lit lv → RawCyclicRepr D v v'
  | var : ∀ {v v' w w' : Value} {a : String},
      v = .var a w → RawCyclicRepr D w w' →
      v' = .var a w' → RawCyclicRepr D v v'
  | tuple : ∀ {v v' : Value} {vs vs' : List Value},
      v = .tuple vs → RawCyclicReprList D vs vs' →
      v' = .tuple vs' → RawCyclicRepr D v v'
  | box : ∀ {v v' w w' : Value},
      v = .box w → RawCyclicRepr D w w' →
      v' = .box w' → RawCyclicRepr D v v'
  | mutLoan : ∀ {v v' : Value} {vis : Bool} {ℓ : LoanId}
      {α₀ α : Lifetime} {τ_f τ'_f : BC.Value} {τ_s τ'_s : List BC.Value},
      v = .mutLoan vis ℓ α₀ α τ_f τ_s →
      BC.Compat D τ_f τ'_f →
      (∀ τ ∈ τ'_s, BC.Compat D τ'_f τ) →
      v' = .mutLoan vis ℓ α₀ α τ'_f τ'_s →
      RawCyclicRepr D v v'
  | mutBorrow : ∀ {v v' v_c v'_c : Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime} {τ_p τ'_p : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p v_c →
      BC.Compat D τ_p τ'_p → RawCyclicRepr D v_c v'_c →
      v' = .mutBorrow ℓ α₀ α τ'_p v'_c →
      RawCyclicRepr D v v'
  | deadMutBorrow : ∀ {v v' : Value} {w w' : Option Value}
      {α : Option Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Value},
      v = .deadMutBorrow α τ_p τ_c w →
      BC.Compat D τ_p τ'_p → BC.Compat D τ_c τ'_c →
      RawCyclicReprOpt D w w' →
      v' = .deadMutBorrow α τ'_p τ'_c w' →
      RawCyclicRepr D v v'
  | cyclicMutLoan : ∀ {v v' : Value} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime} {τ_f τ'_f : BC.Value} {τ_s τ'_s : List BC.Value},
      v = .cyclicMutLoan vis ℓ α τ_f τ_s →
      BC.Compat D τ_f τ'_f →
      (∀ τ ∈ τ'_s, BC.Compat D τ'_f τ) →
      v' = .cyclicMutLoan vis ℓ α τ'_f τ'_s →
      RawCyclicRepr D v v'
  | cyclicMutBorrow : ∀ {v v' v_c v'_c : Value} {ℓ : LoanId}
      {α : Option Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Value},
      v = .cyclicMutBorrow ℓ α τ_p τ_c v_c →
      BC.Compat D τ_p τ'_p → BC.Compat D τ_c τ'_c →
      RawCyclicRepr D v_c v'_c →
      v' = .cyclicMutBorrow ℓ α τ'_p τ'_c v'_c →
      RawCyclicRepr D v v'
  | virtualMutLoan : ∀ {v v' w w' : Value} {α₀ α : Lifetime}
      {τ_f τ'_f : BC.Value} {τ_s τ'_s : List BC.Value},
      v = .virtualMutLoan α₀ α w τ_f τ_s →
      RawCyclicRepr D w w' → BC.Compat D τ_f τ'_f →
      (∀ τ ∈ τ'_s, BC.Compat D τ'_f τ) →
      v' = .virtualMutLoan α₀ α w' τ'_f τ'_s →
      RawCyclicRepr D v v'
  | fakeMutLoan : ∀ {v v' w w' : Value} {α : Option Lifetime},
      v = .fakeMutLoan α w → RawCyclicRepr D w w' →
      v' = .fakeMutLoan α w' → RawCyclicRepr D v v'
  | shrLoan : ∀ {v v' w w' : Value} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime},
      v = .shrLoan vis ℓ α w → RawCyclicRepr D w w' →
      v' = .shrLoan vis ℓ α w' → RawCyclicRepr D v v'
  | shrBorrow : ∀ {v v' : Value} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {α : Option Lifetime} {τ₀ τ'₀ τ τ' : BC.Value},
      v = .shrBorrow ℓ P α₀ τ₀ α τ →
      BC.Compat D τ₀ τ'₀ → BC.Compat D τ τ' →
      v' = .shrBorrow ℓ P α₀ τ'₀ α τ' →
      RawCyclicRepr D v v'
  | deadShrBorrow : ∀ {v v' : Value} {w w' : Option Value}
      {α : Option Lifetime} {τ τ' : BC.Value},
      v = .deadShrBorrow α τ w →
      BC.Compat D τ τ' → RawCyclicReprOpt D w w' →
      v' = .deadShrBorrow α τ' w' → RawCyclicRepr D v v'
  | adt : ∀ {v v' : Value} {Τ : String} {n : Nat} {cons cons' : Bool}
      {αs : List (Option Lifetime)} {τs τs' : List BC.Value}
      {υs υs' : List Value},
      v = .adt Τ n cons αs τs υs →
      (htypes : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      RawCyclicReprList D υs υs' →
      v' = .adt Τ n cons' αs τs' υs' →
      RawCyclicRepr D v v'
  | bot : ∀ {v v' : Value} {w w' : Option Value} {τ τ' : BC.Value},
      v = .bot w τ → BC.Compat D τ τ' → RawCyclicReprOpt D w w' →
      v' = .bot w' τ' → RawCyclicRepr D v v'

@[rules_ext RawCyclicRepr "Repr" 16,
  typst "prawcyclicrepr" [true, true, true] false]
inductive RawCyclicReprList (D : BC.DeclCtx) : List Value → List Value → Prop where
  | nil : ∀ {vs vs' : List Value},
      vs = [] → vs' = [] → RawCyclicReprList D vs vs'
  | cons : ∀ {vs vs' : List Value} {v v' : Value} {v_s v'_s : List Value},
      vs = v :: v_s → RawCyclicRepr D v v' → RawCyclicReprList D v_s v'_s →
      vs' = v' :: v'_s → RawCyclicReprList D vs vs'

@[rules_ext RawCyclicRepr "Repr" 18,
  typst "prawcyclicrepr" [true, true, true] false]
inductive RawCyclicReprOpt (D : BC.DeclCtx) : Option Value → Option Value → Prop where
  | none : ∀ {v v' : Option Value},
      v = none → v' = none → RawCyclicReprOpt D v v'
  | some : ∀ {v v' : Option Value} {w w' : Value},
      v = some w → RawCyclicRepr D w w' →
      v' = some w' → RawCyclicReprOpt D v v'
end

@[rules_ext RawCyclicRepr "Repr" 20,
  typst "prawcyclicrepr" [true, true, true] false]
inductive RawEnvRepr (D : BC.DeclCtx) : Env → Env → Prop where
  | empty : ∀ {Ω Ω' : Env},
      Ω = ⟨[]⟩ → Ω' = ⟨[]⟩ → RawEnvRepr D Ω Ω'
  | frame : ∀ {Ω Ω' Ω₀ Ω'₀ : Env},
      Ω = Ω₀.pushFrame → RawEnvRepr D Ω₀ Ω'₀ →
      Ω' = Ω'₀.pushFrame → RawEnvRepr D Ω Ω'
  | binding : ∀ {Ω Ω' Ω₀ Ω'₀ : Env} {b : Binder} {v v' : Value},
      Ω = ⟨EnvElem.binding b v :: Ω₀.elems⟩ →
      RawCyclicRepr D v v' → RawEnvRepr D Ω₀ Ω'₀ →
      Ω' = ⟨EnvElem.binding b v' :: Ω'₀.elems⟩ →
      RawEnvRepr D Ω Ω'

attribute [docRule "Literal"] RawCyclicRepr.lit
attribute [docRule "Var"] RawCyclicRepr.var
attribute [docRule "Tuple"] RawCyclicRepr.tuple
attribute [docRule "Box"] RawCyclicRepr.box
attribute [docRule "MutableLoan"] RawCyclicRepr.mutLoan
attribute [docRule "MutableBorrow"] RawCyclicRepr.mutBorrow
attribute [docRule "DeadMutableBorrow"] RawCyclicRepr.deadMutBorrow
attribute [docRule "CyclicMutableLoan"] RawCyclicRepr.cyclicMutLoan
attribute [docRule "CyclicMutableBorrow"] RawCyclicRepr.cyclicMutBorrow
attribute [docRule "VirtualMutableLoan"] RawCyclicRepr.virtualMutLoan
attribute [docRule "FakeMutableLoan"] RawCyclicRepr.fakeMutLoan
attribute [docRule "SharedLoan"] RawCyclicRepr.shrLoan
attribute [docRule "SharedBorrow"] RawCyclicRepr.shrBorrow
attribute [docRule "DeadSharedBorrow"] RawCyclicRepr.deadShrBorrow
attribute [docRule "Adt"] RawCyclicRepr.adt
attribute [docRule "Bottom"] RawCyclicRepr.bot
attribute [docRule "List-Nil"] RawCyclicReprList.nil
attribute [docRule "List-Cons"] RawCyclicReprList.cons
attribute [docRule "None"] RawCyclicReprOpt.none
attribute [docRule "Some"] RawCyclicReprOpt.some
attribute [docRule "Env-Empty"] RawEnvRepr.empty
attribute [docRule "Env-Frame"] RawEnvRepr.frame
attribute [docRule "Env-Binding"] RawEnvRepr.binding

end BorrowCheck.LLBCA

end
