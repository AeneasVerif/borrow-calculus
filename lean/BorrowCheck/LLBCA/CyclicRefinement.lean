module

public import BorrowCheck.LLBCA.Env
public import BorrowCheck.BC.Compatibility

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
/-- Compatible annotation changes preserve runtime structure and pointers.
    Future lists may change length; a folded ADT keeps its header and an
    ADT may be unfolded but not folded.
    The visibility of shared loans may change freely. -/
@[rules "Compatible annotation changes", "EqModComp",
  typst "prawcyclicrepr" [true, true, true] false]
inductive EqModComp (D : BC.DeclCtx) : Value → Value → Prop where
  | lit : ∀ {v v' : Value} {q : Option (SymbolicId × Bool)}
      {transparent transparent' : Bool} {lit : BC.Literal.Val},
      v = .lit q ⟨transparent, lit⟩ →
      v' = .lit q ⟨transparent', lit⟩ →
      EqModComp D v v'
  | var : ∀ {v v' w w' : Value} {a : String},
      v = .var a w → EqModComp D w w' →
      v' = .var a w' → EqModComp D v v'
  | tuple : ∀ {v v' : Value} {vs vs' : List Value},
      v = .tuple vs → EqModCompList D vs vs' →
      v' = .tuple vs' → EqModComp D v v'
  | box : ∀ {v v' w w' : Value},
      v = .box w → EqModComp D w w' →
      v' = .box w' → EqModComp D v v'
  | mutLoan : ∀ {v v' : Value} {vis : Bool} {ℓ : LoanId}
      {α₀ α : Lifetime} {τ_f τ'_f : BC.Ty} {τ_s τ'_s : List BC.Ty},
      v = .mutLoan vis ℓ α₀ α τ_f τ_s →
      BC.Compat D τ_f τ'_f →
      (∀ τ ∈ τ'_s, BC.Compat D τ'_f τ) →
      v' = .mutLoan vis ℓ α₀ α τ'_f τ'_s →
      EqModComp D v v'
  | mutBorrow : ∀ {v v' v_c v'_c : Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p τ'_p : BC.Ty},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      BC.Compat D τ_p τ'_p → EqModComp D v_c v'_c →
      v' = .mutBorrow ℓ α₀ α τ_p_0 τ'_p v'_c →
      EqModComp D v v'
  | deadMutBorrow : ∀ {v v' : Value}
      {α : Option Lifetime} {τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c : BC.Ty} {w w' : Option Value},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c w →
      BC.Compat D τ_p τ'_p → BC.Compat D τ_c τ'_c → EqModCompOpt D w w' →
      v' = .deadMutBorrow α τ_p_0 τ'_p τ_c_0 τ'_c w' →
      EqModComp D v v'
  | cyclicMutLoan : ∀ {v v' : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f τ'_f : BC.Ty} {τ_s τ'_s : List BC.Ty},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τ_s →
      BC.Compat D τ_f τ'_f →
      (∀ τ ∈ τ'_s, BC.Compat D τ'_f τ) →
      v' = .cyclicMutLoan vis ℓ Α_c α τ'_f τ'_s →
      EqModComp D v v'
  | cyclicMutBorrow : ∀ {v v' v_c v'_c : Value} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c : BC.Ty},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      BC.Compat D τ_p τ'_p → BC.Compat D τ_c τ'_c →
      EqModComp D v_c v'_c →
      v' = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ'_p τ_c_0 τ'_c v'_c →
      EqModComp D v v'
  | pinnedMutBorrow : ∀ {v v' v_c v'_c : Value} {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ'_p τ_c τ'_c : BC.Ty},
      v = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c →
      BC.Compat D τ_p τ'_p → BC.Compat D τ_c τ'_c →
      EqModComp D v_c v'_c →
      v' = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ'_p τ'_c v'_c →
      EqModComp D v v'
  | virtualMutLoan : ∀ {v v' w w' : Value} {α₀ α : Lifetime}
      {τ_f τ'_f : BC.Ty} {τ_s τ'_s : List BC.Ty},
      v = .virtualMutLoan α₀ α w τ_f τ_s →
      EqModComp D w w' → BC.Compat D τ_f τ'_f →
      (∀ τ ∈ τ'_s, BC.Compat D τ'_f τ) →
      v' = .virtualMutLoan α₀ α w' τ'_f τ'_s →
      EqModComp D v v'
  | fakeMutLoan : ∀ {v v' w w' : Value} {α : Option Lifetime},
      v = .fakeMutLoan α w → EqModComp D w w' →
      v' = .fakeMutLoan α w' → EqModComp D v v'
  | shrLoan : ∀ {v v' w w' : Value} {vis vis' : Bool} {ℓ : LoanId}
      {α : Option Lifetime},
      v = .shrLoan vis ℓ α w → EqModComp D w w' →
      v' = .shrLoan vis' ℓ α w' → EqModComp D v v'
  | shrBorrow : ∀ {v v' : Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime} {τ₀ τ'₀ τ τ' : BC.Ty},
      v = .shrBorrow ℓ α₀ τ₀ α τ →
      BC.Compat D τ₀ τ'₀ → BC.Compat D τ τ' →
      v' = .shrBorrow ℓ α₀ τ'₀ α τ' →
      EqModComp D v v'
  | deadShrBorrow : ∀ {v v' : Value}
      {α : Option Lifetime} {τ₀ τ τ' : BC.Ty} {w w' : Option Value},
      v = .deadShrBorrow α τ₀ τ w →
      BC.Compat D τ τ' → EqModCompOpt D w w' →
      v' = .deadShrBorrow α τ₀ τ' w' → EqModComp D v v'
  | resBorrow : ∀ {v v' : Value} {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
      {β : Option Lifetime} {τ_p τ'_p τ_f_0 τ_f τ'_f : BC.Ty}
      {τs τs' : List BC.Ty},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      v' = .resBorrow res ℓ α₀ α τ'_p τs' β₀ β τ_f_0 τ'_f →
      BC.Compat D τ_p τ'_p → BC.Compat D τ_f τ'_f →
      (∀ τ ∈ τs', BC.Compat D τ'_p τ) →
      EqModComp D v v'
  | activatedResBorrow : ∀ {v v' v_b v'_b : Value} {α β : Option Lifetime}
      {τ_p τ'_p τ_f τ'_f : BC.Ty},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      v' = .activatedResBorrow α τ'_p β τ'_f v'_b →
      BC.Compat D τ_p τ'_p → BC.Compat D τ_f τ'_f →
      EqModComp D v_b v'_b → EqModComp D v v'
  | cyclicResBorrow : ∀ {v v' : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β : Option Lifetime} {τ_f_0 τ_f τ'_f τ_p τ'_p : BC.Ty} {τs τs' : List BC.Ty},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      v' = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ'_f τ'_p τs' →
      BC.Compat D τ_p τ'_p → BC.Compat D τ_f τ'_f →
      (∀ τ ∈ τs', BC.Compat D τ'_p τ) →
      EqModComp D v v'
  | resLoan : ∀ {v v' v_c v'_c : Value} {res vis : Bool} {ℓ : LoanId}
      {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ'_p τ_f τ'_f : BC.Ty} {τs τs' : List BC.Ty},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      v' = .resLoan res ℓ α₀ α τ'_p v'_c vis β₀ β τ'_f τs' →
      BC.Compat D τ_p τ'_p → BC.Compat D τ_f τ'_f →
      (∀ τ ∈ τs', BC.Compat D τ'_f τ) →
      EqModComp D v_c v'_c → EqModComp D v v'
  | activatedResLoan : ∀ {v v' v_l v'_l : Value} {α β : Option Lifetime}
      {τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Ty},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      v' = .activatedResLoan α τ'_p τ'_c β τ'_f v'_l →
      BC.Compat D τ_p τ'_p → BC.Compat D τ_c τ'_c → BC.Compat D τ_f τ'_f →
      EqModComp D v_l v'_l → EqModComp D v v'
  | cyclicResLoan : ∀ {v v' v_c v'_c : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β : Lifetime} {τ_f τ'_f : BC.Ty} {τs τs' : List BC.Ty},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      v' = .cyclicResLoan vis ℓ Α_c β₀ β τ'_f τs' v'_c →
      BC.Compat D τ_f τ'_f →
      (∀ τ ∈ τs', BC.Compat D τ'_f τ) →
      EqModComp D v_c v'_c → EqModComp D v v'
  | adt : ∀ {v v' : Value} {Τ : String} {n : Nat} {cons cons' : Bool}
      {αs? αs'? : Option AdtHeader} {τs τs' : List BC.Ty}
      {υs υs' : List Value} {ηs : List Lifetime} {ζ ζ' : Option Lifetime} {φ φ' : Bool},
      v = .adt Τ n cons αs? τs υs ηs ζ φ →
      (cons = true ↔ αs? = none) →
      (cons' = true ↔ αs'? = none) →
      (∀ βs? ∈ [αs?, αs'?], ∀ γs θ, βs? = some (γs, θ) →
        ∃ T_d, D.HasTypeDecl Τ T_d ∧ γs.length = T_d.lifetimes.length) →
      (∀ αs θ₀ αs' θ'₀, αs? = some (αs, θ₀) → αs'? = some (αs', θ'₀) →
        (αs, θ₀) = (αs', θ'₀)) →
      (htypes : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      EqModCompList D υs υs' →
      (cons = false → cons' = false → τs' = τs) →
      (cons ≠ cons' → cons = false ∧ ∃ T_d, D.HasTypeDecl Τ T_d ∧ T_d.ctorExists n = []) →
      (ηs ≠ [] → cons = false ∧ cons' = false) →
      φ' = (φ && !cons') →
      ζ' = (if cons' then none else ζ) →
      v' = .adt Τ n cons' αs'? τs' υs' ηs ζ' φ' →
      EqModComp D v v'
  /-- EqModComp-Variants: the other variants evolve as in BC's
      `Subtype-Variants`, present variants by compatibility. The bounds `hl'`
      are Lean-only: they follow from the preceding length premises. -/
  | variants : ∀ {v v' : Value} {Τ : String} {T_d : BC.TypeDecl} {n : Nat}
      {τs τs' : List BC.Ty} {υs υs' : List Value} {V V' : List (Option (List BC.Ty))}
      {σ : BC.Subst},
      v = .variants Τ n τs υs V →
      v' = .variants Τ n τs' υs' V' →
      D.HasTypeDecl Τ T_d →
      (hlenτ : τs.length = τs'.length) →
      τs'.length = T_d.typeVars.length →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      V.length = V'.length →
      V'.length = T_d.constructors.length →
      BC.Variants.lookup V' n = none →
      (∀ m, BC.Variants.lookup V m ≠ none → BC.Variants.lookup V' m ≠ none) →
      (∀ m μs μs', BC.Variants.lookup V m = some μs ∧ BC.Variants.lookup V' m = some μs' →
        μs.length = μs'.length) →
      (∀ m μs μs', BC.Variants.lookup V m = some μs ∧ BC.Variants.lookup V' m = some μs' →
        ∀ l (hl : l < μs.length) (hl' : l < μs'.length), BC.Compat D μs[l] μs'[l]) →
      σ = T_d.substParams T_d.emptyLftArgs τs' →
      (∀ m μs', BC.Variants.lookup V m = none ∧ BC.Variants.lookup V' m = some μs' →
        μs'.length = (T_d.ctor m).fields.length) →
      (∀ m μs', BC.Variants.lookup V m = none ∧ BC.Variants.lookup V' m = some μs' →
        ∀ l (hl : l < μs'.length) (hl' : l < (T_d.ctor m).fields.length),
          BC.Compat D (BC.Ty.subst σ (T_d.ctor m).fields[l]) μs'[l]) →
      EqModCompList D υs υs' →
      EqModComp D v v'
  /-- EqModComp-Variants-Cons: a set of variants is seen as the application of
      its actual constructor (used by the refinement of `Eval-Match-Variants`). -/
  | variantsCons : ∀ {v v' : Value} {Τ : String} {n : Nat} {τs τs' : List BC.Ty}
      {υs υs' : List Value} {V : List (Option (List BC.Ty))},
      v = .variants Τ n τs υs V →
      v' = .adt Τ n true none τs' υs' [] none false →
      (htypes : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      EqModCompList D υs υs' →
      EqModComp D v v'
  | fnPtr : ∀ {v v' : Value} {f : String}
      {τs : List BC.Ty} {τ_fn τ'_fn τ_fn_0 : BC.Ty},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      BC.Compat D τ_fn τ'_fn →
      v' = .fnPtr f τs τ'_fn τ_fn_0 →
      EqModComp D v v'
  | bot : ∀ {v v' : Value} {w w' : Option Value} {τ τ' : BC.Ty},
      v = .bot w τ → BC.Compat D τ τ' → EqModCompOpt D w w' →
      v' = .bot w' τ' → EqModComp D v v'
  | ifThenElse : ∀ {source target v v' : Value} {s : SymbolicId} {b : Bool}
      {τ_i_0 τ τ' : BC.Ty},
      source = .ifThenElse s b v τ_i_0 τ →
      target = .ifThenElse s b v' τ_i_0 τ' →
      EqModComp D v v' →
      BC.Compat D τ τ' →
      EqModComp D source target

@[rules_ext EqModComp "EqModComp" 26,
  typst "prawcyclicrepr" [true, true, true] false]
inductive EqModCompList (D : BC.DeclCtx) : List Value → List Value → Prop where
  | nil : ∀ {vs vs' : List Value},
      vs = [] → vs' = [] → EqModCompList D vs vs'
  | cons : ∀ {vs vs' : List Value} {v v' : Value} {v_s v'_s : List Value},
      vs = v :: v_s → EqModComp D v v' → EqModCompList D v_s v'_s →
      vs' = v' :: v'_s → EqModCompList D vs vs'

@[rules_ext EqModComp "EqModComp" 28,
  typst "prawcyclicrepr" [true, true, true] false]
inductive EqModCompOpt (D : BC.DeclCtx) : Option Value → Option Value → Prop where
  | none : ∀ {v v' : Option Value},
      v = none → v' = none → EqModCompOpt D v v'
  | some : ∀ {v v' : Option Value} {w w' : Value},
      v = some w → EqModComp D w w' →
      v' = some w' → EqModCompOpt D v v'
end

@[rules_ext EqModComp "EqModComp" 30,
  typst "prawcyclicrepr" [true, true, true] false]
inductive EnvEqModComp (D : BC.DeclCtx) : Env → Env → Prop where
  | empty : ∀ {Ω Ω' : Env} {U : Finset BC.LftConstraint},
      Ω = ⟨[], U⟩ → Ω' = ⟨[], U⟩ → EnvEqModComp D Ω Ω'
  | frame : ∀ {Ω Ω' Ω₀ Ω'₀ : Env},
      Ω = Ω₀.pushFrame → EnvEqModComp D Ω₀ Ω'₀ →
      Ω' = Ω'₀.pushFrame → EnvEqModComp D Ω Ω'
  | binding : ∀ {Ω Ω' Ω₀ Ω'₀ : Env} {b : Binder} {v v' : Value},
      Ω = ⟨EnvElem.binding b v :: Ω₀.elems, Ω₀.upConstraints⟩ →
      EqModComp D v v' → EnvEqModComp D Ω₀ Ω'₀ →
      Ω' = ⟨EnvElem.binding b v' :: Ω'₀.elems, Ω'₀.upConstraints⟩ →
      EnvEqModComp D Ω Ω'

attribute [docRule "Literal"] EqModComp.lit
attribute [docRule "Var"] EqModComp.var
attribute [docRule "Tuple"] EqModComp.tuple
attribute [docRule "Box"] EqModComp.box
attribute [docRule "MutableLoan"] EqModComp.mutLoan
attribute [docRule "MutableBorrow"] EqModComp.mutBorrow
attribute [docRule "DeadMutableBorrow"] EqModComp.deadMutBorrow
attribute [docRule "CyclicMutableLoan"] EqModComp.cyclicMutLoan
attribute [docRule "CyclicMutableBorrow"] EqModComp.cyclicMutBorrow
attribute [docRule "PinnedMutableBorrow"] EqModComp.pinnedMutBorrow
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
attribute [docRule "Variants"] EqModComp.variants
attribute [docRule "Variants-Cons"] EqModComp.variantsCons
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
