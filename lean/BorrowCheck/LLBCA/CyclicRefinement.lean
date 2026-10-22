module

public import BorrowCheck.LLBCA.Env
public import BorrowCheck.BC.Compatibility

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
/-- Compatible annotation changes, to well-formed annotations, preserve runtime
    structure and pointers.
    Future lists may change length and either ADT constructor flag is allowed.
    The visibility of shared loans may change freely. -/
@[rules "Compatible annotation changes", "EqModComp",
  typst "prawcyclicrepr" [true, true, true, true] false]
inductive EqModComp (D : BC.DeclCtx) (Δ : TyVarCtx) : Value → Value → Prop where
  | lit : ∀ {v v' : Value} {q : Option (SymbolId × Bool)}
      {transparent transparent' : Bool} {lit : BC.Literal.Val},
      v = .lit q ⟨transparent, lit⟩ →
      v' = .lit q ⟨transparent', lit⟩ →
      EqModComp D Δ v v'
  | var : ∀ {v v' w w' : Value} {a : String},
      v = .var a w → EqModComp D Δ w w' →
      v' = .var a w' → EqModComp D Δ v v'
  | tuple : ∀ {v v' : Value} {vs vs' : List Value},
      v = .tuple vs → EqModCompList D Δ vs vs' →
      v' = .tuple vs' → EqModComp D Δ v v'
  | box : ∀ {v v' w w' : Value},
      v = .box w → EqModComp D Δ w w' →
      v' = .box w' → EqModComp D Δ v v'
  | mutLoan : ∀ {v v' : Value} {vis : Bool} {ℓ : LoanId}
      {α₀ α : Lifetime} {τ_f τ'_f : BC.Value} {τ_s τ'_s : List BC.Value},
      v = .mutLoan vis ℓ α₀ α τ_f τ_s →
      BC.Compat D τ_f τ'_f →
      (∀ τ ∈ τ'_s, BC.Compat D τ'_f τ) →
      BC.Value.WellFormed D Δ.toBC τ'_f → (∀ τ ∈ τ'_s, BC.Value.WellFormed D Δ.toBC τ) →
      v' = .mutLoan vis ℓ α₀ α τ'_f τ'_s →
      EqModComp D Δ v v'
  | mutBorrow : ∀ {v v' v_c v'_c : Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p τ'_p : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      BC.Compat D τ_p τ'_p → BC.Value.WellFormed D Δ.toBC τ'_p → EqModComp D Δ v_c v'_c →
      v' = .mutBorrow ℓ α₀ α τ_p_0 τ'_p v'_c →
      EqModComp D Δ v v'
  | deadMutBorrow : ∀ {v v' : Value}
      {α : Option Lifetime} {τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c : BC.Value},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c →
      BC.Compat D τ_p τ'_p → BC.Compat D τ_c τ'_c →
      BC.Value.WellFormed D Δ.toBC τ'_p → BC.Value.WellFormed D Δ.toBC τ'_c →
      v' = .deadMutBorrow α τ_p_0 τ'_p τ_c_0 τ'_c →
      EqModComp D Δ v v'
  | cyclicMutLoan : ∀ {v v' : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f τ'_f : BC.Value} {τ_s τ'_s : List BC.Value},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τ_s →
      BC.Compat D τ_f τ'_f →
      (∀ τ ∈ τ'_s, BC.Compat D τ'_f τ) →
      BC.Value.WellFormed D Δ.toBC τ'_f → (∀ τ ∈ τ'_s, BC.Value.WellFormed D Δ.toBC τ) →
      v' = .cyclicMutLoan vis ℓ Α_c α τ'_f τ'_s →
      EqModComp D Δ v v'
  | cyclicMutBorrow : ∀ {v v' v_c v'_c : Value} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c : BC.Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      BC.Compat D τ_p τ'_p → BC.Compat D τ_c τ'_c →
      BC.Value.WellFormed D Δ.toBC τ'_p → BC.Value.WellFormed D Δ.toBC τ'_c →
      EqModComp D Δ v_c v'_c →
      v' = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ'_p τ_c_0 τ'_c v'_c →
      EqModComp D Δ v v'
  | virtualMutLoan : ∀ {v v' w w' : Value} {α₀ α : Lifetime}
      {τ_f τ'_f : BC.Value} {τ_s τ'_s : List BC.Value},
      v = .virtualMutLoan α₀ α w τ_f τ_s →
      EqModComp D Δ w w' → BC.Compat D τ_f τ'_f →
      (∀ τ ∈ τ'_s, BC.Compat D τ'_f τ) →
      BC.Value.WellFormed D Δ.toBC τ'_f → (∀ τ ∈ τ'_s, BC.Value.WellFormed D Δ.toBC τ) →
      v' = .virtualMutLoan α₀ α w' τ'_f τ'_s →
      EqModComp D Δ v v'
  | fakeMutLoan : ∀ {v v' w w' : Value} {α : Option Lifetime},
      v = .fakeMutLoan α w → EqModComp D Δ w w' →
      v' = .fakeMutLoan α w' → EqModComp D Δ v v'
  | shrLoan : ∀ {v v' w w' : Value} {vis vis' : Bool} {ℓ : LoanId}
      {α : Option Lifetime},
      v = .shrLoan vis ℓ α w → EqModComp D Δ w w' →
      v' = .shrLoan vis' ℓ α w' → EqModComp D Δ v v'
  | shrBorrow : ∀ {v v' : Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime} {τ₀ τ'₀ τ τ' : BC.Value},
      v = .shrBorrow ℓ α₀ τ₀ α τ →
      BC.Compat D τ₀ τ'₀ → BC.Compat D τ τ' →
      BC.Value.WellFormed D Δ.toBC τ'₀ → BC.Value.WellFormed D Δ.toBC τ' →
      v' = .shrBorrow ℓ α₀ τ'₀ α τ' →
      EqModComp D Δ v v'
  | deadShrBorrow : ∀ {v v' : Value}
      {α : Option Lifetime} {τ₀ τ τ' : BC.Value},
      v = .deadShrBorrow α τ₀ τ →
      BC.Compat D τ τ' →
      BC.Value.WellFormed D Δ.toBC τ' →
      v' = .deadShrBorrow α τ₀ τ' → EqModComp D Δ v v'
  | resBorrow : ∀ {v v' : Value} {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
      {β : Option Lifetime} {τ_p τ'_p τ_f_0 τ_f τ'_f : BC.Value}
      {τs τs' : List BC.Value},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      v' = .resBorrow res ℓ α₀ α τ'_p τs' β₀ β τ_f_0 τ'_f →
      BC.Compat D τ_p τ'_p → BC.Compat D τ_f τ'_f →
      (∀ τ ∈ τs', BC.Compat D τ'_p τ) →
      BC.Value.WellFormed D Δ.toBC τ'_p → BC.Value.WellFormed D Δ.toBC τ'_f →
      (∀ τ ∈ τs', BC.Value.WellFormed D Δ.toBC τ) →
      EqModComp D Δ v v'
  | activatedResBorrow : ∀ {v v' v_b v'_b : Value} {α β : Option Lifetime}
      {τ_p τ'_p τ_f τ'_f : BC.Value},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      v' = .activatedResBorrow α τ'_p β τ'_f v'_b →
      BC.Compat D τ_p τ'_p → BC.Compat D τ_f τ'_f →
      BC.Value.WellFormed D Δ.toBC τ'_p → BC.Value.WellFormed D Δ.toBC τ'_f →
      EqModComp D Δ v_b v'_b → EqModComp D Δ v v'
  | cyclicResBorrow : ∀ {v v' : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β : Option Lifetime} {τ_f_0 τ_f τ'_f τ_p τ'_p : BC.Value} {τs τs' : List BC.Value},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      v' = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ'_f τ'_p τs' →
      BC.Compat D τ_p τ'_p → BC.Compat D τ_f τ'_f →
      (∀ τ ∈ τs', BC.Compat D τ'_p τ) →
      BC.Value.WellFormed D Δ.toBC τ'_p → BC.Value.WellFormed D Δ.toBC τ'_f →
      (∀ τ ∈ τs', BC.Value.WellFormed D Δ.toBC τ) →
      EqModComp D Δ v v'
  | resLoan : ∀ {v v' v_c v'_c : Value} {res vis : Bool} {ℓ : LoanId}
      {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ'_p τ_f τ'_f : BC.Value} {τs τs' : List BC.Value},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      v' = .resLoan res ℓ α₀ α τ'_p v'_c vis β₀ β τ'_f τs' →
      BC.Compat D τ_p τ'_p → BC.Compat D τ_f τ'_f →
      (∀ τ ∈ τs', BC.Compat D τ'_f τ) →
      EqModComp D Δ v_c v'_c →
      BC.Value.WellFormed D Δ.toBC τ'_p → BC.Value.WellFormed D Δ.toBC τ'_f →
      (∀ τ ∈ τs', BC.Value.WellFormed D Δ.toBC τ) →
      EqModComp D Δ v v'
  | activatedResLoan : ∀ {v v' v_l v'_l : Value} {α β : Option Lifetime}
      {τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Value},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      v' = .activatedResLoan α τ'_p τ'_c β τ'_f v'_l →
      BC.Compat D τ_p τ'_p → BC.Compat D τ_c τ'_c → BC.Compat D τ_f τ'_f →
      BC.Value.WellFormed D Δ.toBC τ'_p → BC.Value.WellFormed D Δ.toBC τ'_c → BC.Value.WellFormed D Δ.toBC τ'_f →
      EqModComp D Δ v_l v'_l → EqModComp D Δ v v'
  | cyclicResLoan : ∀ {v v' v_c v'_c : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β : Lifetime} {τ_f τ'_f : BC.Value} {τs τs' : List BC.Value},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      v' = .cyclicResLoan vis ℓ Α_c β₀ β τ'_f τs' v'_c →
      BC.Compat D τ_f τ'_f →
      (∀ τ ∈ τs', BC.Compat D τ'_f τ) →
      BC.Value.WellFormed D Δ.toBC τ'_f → (∀ τ ∈ τs', BC.Value.WellFormed D Δ.toBC τ) →
      EqModComp D Δ v_c v'_c → EqModComp D Δ v v'
  | adt : ∀ {v v' : Value} {Τ : String} {n : Nat} {cons cons' : Bool}
      {αs? αs'? : Option (List (Option Lifetime))} {τs τs' : List BC.Value}
      {υs υs' : List Value},
      v = .adt Τ n cons αs? τs υs →
      (cons = true ↔ αs? = none) →
      (cons' = true ↔ αs'? = none) →
      (∀ βs? ∈ [αs?, αs'?], ∀ γs, βs? = some γs →
        ∃ T_d, D.HasTypeDecl Τ T_d ∧ γs.length = T_d.lifetimes.length) →
      (∀ αs αs', αs? = some αs → αs'? = some αs' → αs = αs') →
      (htypes : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      EqModCompList D Δ υs υs' →
      (∀ j (hj : j < τs'.length), BC.Value.WellFormed D Δ.toBC τs'[j]) →
      (cons' = false → ∃ T_d, D.HasTypeDecl Τ T_d ∧
        ∀ j (hj : j < τs'.length), T_d.callable[j]? = some true →
          BC.Value.Callable D Δ.toBC τs'[j]) →
      v' = .adt Τ n cons' αs'? τs' υs' →
      EqModComp D Δ v v'
  | fnPtr : ∀ {v v' : Value} {f : String}
      {τs : List BC.Value} {τ_fn τ'_fn τ_fn_0 : BC.Value},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      BC.Compat D τ_fn τ'_fn →
      BC.Value.WellFormed D Δ.toBC τ'_fn →
      v' = .fnPtr f τs τ'_fn τ_fn_0 →
      EqModComp D Δ v v'
  | bot : ∀ {v v' : Value} {w w' : Option Value} {τ τ' : BC.Value},
      v = .bot w τ → BC.Compat D τ τ' → BC.Value.WellFormed D Δ.toBC τ' → EqModCompOpt D Δ w w' →
      v' = .bot w' τ' → EqModComp D Δ v v'
  | ifThenElse : ∀ {source target v v' : Value} {s : SymbolId} {b : Bool}
      {τ_i_0 τ τ' : BC.Value},
      source = .ifThenElse s b v τ_i_0 τ →
      target = .ifThenElse s b v' τ_i_0 τ' →
      EqModComp D Δ v v' →
      BC.Compat D τ τ' →
      BC.Value.WellFormed D Δ.toBC τ' →
      EqModComp D Δ source target

@[rules_ext EqModComp "EqModComp" 24,
  typst "prawcyclicrepr" [true, true, true, true] false]
inductive EqModCompList (D : BC.DeclCtx) (Δ : TyVarCtx) : List Value → List Value → Prop where
  | nil : ∀ {vs vs' : List Value},
      vs = [] → vs' = [] → EqModCompList D Δ vs vs'
  | cons : ∀ {vs vs' : List Value} {v v' : Value} {v_s v'_s : List Value},
      vs = v :: v_s → EqModComp D Δ v v' → EqModCompList D Δ v_s v'_s →
      vs' = v' :: v'_s → EqModCompList D Δ vs vs'

@[rules_ext EqModComp "EqModComp" 26,
  typst "prawcyclicrepr" [true, true, true, true] false]
inductive EqModCompOpt (D : BC.DeclCtx) (Δ : TyVarCtx) : Option Value → Option Value → Prop where
  | none : ∀ {v v' : Option Value},
      v = none → v' = none → EqModCompOpt D Δ v v'
  | some : ∀ {v v' : Option Value} {w w' : Value},
      v = some w → EqModComp D Δ w w' →
      v' = some w' → EqModCompOpt D Δ v v'
end

@[rules_ext EqModComp "EqModComp" 28,
  typst "prawcyclicrepr" [true, true, true, true] false]
inductive EnvEqModComp (D : BC.DeclCtx) (Δ : TyVarCtx) : Env → Env → Prop where
  | empty : ∀ {Ω Ω' : Env},
      Ω = ⟨[]⟩ → Ω' = ⟨[]⟩ → EnvEqModComp D Δ Ω Ω'
  | frame : ∀ {Ω Ω' Ω₀ Ω'₀ : Env},
      Ω = Ω₀.pushFrame → EnvEqModComp D Δ Ω₀ Ω'₀ →
      Ω' = Ω'₀.pushFrame → EnvEqModComp D Δ Ω Ω'
  | binding : ∀ {Ω Ω' Ω₀ Ω'₀ : Env} {b : Binder} {v v' : Value},
      Ω = ⟨EnvElem.binding b v :: Ω₀.elems⟩ →
      EqModComp D Δ v v' → EnvEqModComp D Δ Ω₀ Ω'₀ →
      Ω' = ⟨EnvElem.binding b v' :: Ω'₀.elems⟩ →
      EnvEqModComp D Δ Ω Ω'

attribute [docRule "Literal"] EqModComp.lit
attribute [docRule "Var"] EqModComp.var
attribute [docRule "Tuple"] EqModComp.tuple
attribute [docRule "Box"] EqModComp.box
attribute [docRule "MutableLoan"] EqModComp.mutLoan
attribute [docRule "MutableBorrow"] EqModComp.mutBorrow
attribute [docRule "DeadMutableBorrow"] EqModComp.deadMutBorrow
attribute [docRule "CyclicMutableLoan"] EqModComp.cyclicMutLoan
attribute [docRule "CyclicMutableBorrow"] EqModComp.cyclicMutBorrow
attribute [docRule "VirtualMutableLoan"] EqModComp.virtualMutLoan
attribute [docRule "FakeMutableLoan"] EqModComp.fakeMutLoan
attribute [docRule "SharedLoan"] EqModComp.shrLoan
attribute [docRule "SharedBorrow"] EqModComp.shrBorrow
attribute [docRule "DeadSharedBorrow"] EqModComp.deadShrBorrow
attribute [docRule "ReservedBorrow"] EqModComp.resBorrow
attribute [docRule "ActivatedReservedBorrow"] EqModComp.activatedResBorrow
attribute [docRule "CyclicReservedBorrow"] EqModComp.cyclicResBorrow
attribute [docRule "ReservedLoan"] EqModComp.resLoan
attribute [docRule "ActivatedReservedLoan"] EqModComp.activatedResLoan
attribute [docRule "CyclicReservedLoan"] EqModComp.cyclicResLoan
attribute [docRule "Adt"] EqModComp.adt
attribute [docRule "FnPtr"] EqModComp.fnPtr
attribute [docRule "Bottom"] EqModComp.bot
attribute [docRule "IfThenElse"] EqModComp.ifThenElse
attribute [docRule "List-Nil"] EqModCompList.nil
attribute [docRule "List-Cons"] EqModCompList.cons
attribute [docRule "None"] EqModCompOpt.none
attribute [docRule "Some"] EqModCompOpt.some
attribute [docRule "Env-Empty"] EnvEqModComp.empty
attribute [docRule "Env-Frame"] EnvEqModComp.frame
attribute [docRule "Env-Binding"] EnvEqModComp.binding

end BorrowCheck.LLBCA

end
