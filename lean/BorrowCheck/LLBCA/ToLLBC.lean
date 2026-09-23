module

public import BorrowCheck.LLBCA.EvalStatement
public import BorrowCheck.LLBC.EvalStatement

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Finite type substitution: missing variables and all lifetimes are unchanged. -/
@[typst "llbcTyVarSubst" [true] false]
def TyVarCtx.layoutSubst (Δ : TyVarCtx) : BC.Subst where
  lft := id
  ty a := (Δ.types a).getD (.var a)

/-- Concrete conversion preserves data and permits compatible layout witnesses. -/
@[rules "Conversion from LLBCα values to LLBC", "ToLLBC",
  typst "jtollbc" [true, true, true, true] false]
inductive ToLLBC (D : BC.DeclCtx) (Δ : TyVarCtx) : Value → LLBC.Value → Prop where
  | lit : ∀ {v : Value} {w : LLBC.Value} {lv : Literal},
      v = .lit lv → w = .lit lv → ToLLBC D Δ v w
  | var : ∀ {v v₀ : Value} {w : LLBC.Value} {a : String},
      v = .var a v₀ → ToLLBC D Δ v₀ w → ToLLBC D Δ v w
  | tuple : ∀ {v : Value} {w : LLBC.Value} {vs : List Value} {ws : List LLBC.Value},
      v = .tuple vs → w = .tuple ws →
      (hlen : vs.length = ws.length) →
      (∀ i (hi : i < vs.length), ToLLBC D Δ vs[i] ws[i]) →
      ToLLBC D Δ v w
  | mutLoan : ∀ {v : Value} {w : LLBC.Value} {vis : Bool} {ℓ : LoanId}
      {α₀ α : Lifetime} {τ_f τ : BC.Value} {τ_s : List BC.Value},
      v = .mutLoan vis ℓ α₀ α τ_f τ_s →
      BC.Compat D (τ_f.subst Δ.layoutSubst) τ →
      w = .mutLoan ℓ τ →
      ToLLBC D Δ v w
  | mutBorrow : ∀ {v v_c : Value} {w w_c : LLBC.Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p v_c →
      ToLLBC D Δ v_c w_c →
      w = .mutBorrow ℓ w_c →
      ToLLBC D Δ v w
  | deadMutBorrowNone : ∀ {v : Value} {w : LLBC.Value} {α : Option Lifetime}
      {τ_p τ_c τ : BC.Value},
      v = .deadMutBorrow α τ_p τ_c none →
      BC.Compat D ((BC.Value.mutBorrow α τ_p τ_c).subst Δ.layoutSubst) τ →
      w = .bot τ →
      ToLLBC D Δ v w
  | deadMutBorrowSome : ∀ {v v₀ : Value} {w : LLBC.Value} {α : Option Lifetime}
      {τ_p τ_c : BC.Value},
      v = .deadMutBorrow α τ_p τ_c (some v₀) →
      ToLLBC D Δ v₀ w →
      ToLLBC D Δ v w
  | cyclicMutLoan : ∀ {v : Value} {w : LLBC.Value} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime} {τ_f τ : BC.Value} {τ_s : List BC.Value},
      v = .cyclicMutLoan vis ℓ α τ_f τ_s →
      BC.Compat D (τ_f.subst Δ.layoutSubst) τ →
      w = .cyclicMutLoan ℓ τ →
      ToLLBC D Δ v w
  | cyclicMutBorrow : ∀ {v v_c : Value} {w w_c : LLBC.Value} {ℓ : LoanId}
      {α : Option Lifetime} {τ_p τ_c τ : BC.Value},
      v = .cyclicMutBorrow ℓ α τ_p τ_c v_c →
      BC.Compat D ((BC.Value.mutBorrow α τ_p τ_c).subst Δ.layoutSubst) τ →
      ToLLBC D Δ v_c w_c →
      w = .cyclicMutBorrow ℓ τ w_c →
      ToLLBC D Δ v w
  | virtualMutLoan : ∀ {v v₀ : Value} {w : LLBC.Value} {α₀ α : Lifetime}
      {τ_f : BC.Value} {τ_s : List BC.Value},
      v = .virtualMutLoan α₀ α v₀ τ_f τ_s →
      ToLLBC D Δ v₀ w →
      ToLLBC D Δ v w
  | fakeMutLoan : ∀ {v v₀ : Value} {w : LLBC.Value} {α : Option Lifetime},
      v = .fakeMutLoan α v₀ → ToLLBC D Δ v₀ w → ToLLBC D Δ v w
  | shrLoan : ∀ {v v₀ : Value} {w w₀ : LLBC.Value} {vis : Bool}
      {ℓ : LoanId} {α : Option Lifetime},
      v = .shrLoan vis ℓ α v₀ →
      ToLLBC D Δ v₀ w₀ →
      w = .shrLoan ℓ w₀ →
      ToLLBC D Δ v w
  | shrBorrow : ∀ {v : Value} {w : LLBC.Value} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {α : Option Lifetime} {τ₀ τ τ' : BC.Value},
      v = .shrBorrow ℓ P α₀ τ₀ α τ →
      BC.Compat D (τ.subst Δ.layoutSubst) τ' →
      w = .shrBorrow ℓ P τ' →
      ToLLBC D Δ v w
  | deadShrBorrowNone : ∀ {v : Value} {w : LLBC.Value} {α : Option Lifetime}
      {τ τ' : BC.Value},
      v = .deadShrBorrow α τ none →
      BC.Compat D ((BC.Value.shrBorrow α τ).subst Δ.layoutSubst) τ' →
      w = .bot τ' →
      ToLLBC D Δ v w
  | deadShrBorrowSome : ∀ {v v₀ : Value} {w : LLBC.Value} {α : Option Lifetime}
      {τ : BC.Value},
      v = .deadShrBorrow α τ (some v₀) → ToLLBC D Δ v₀ w → ToLLBC D Δ v w
  | box : ∀ {v v₀ : Value} {w w₀ : LLBC.Value},
      v = .box v₀ → ToLLBC D Δ v₀ w₀ → w = .box w₀ → ToLLBC D Δ v w
  | adt : ∀ {v : Value} {w : LLBC.Value} {T : String} {n : Nat}
      {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs τs' : List BC.Value}
      {vs : List Value} {ws : List LLBC.Value},
      v = .adt T n cons αs? τs vs →
      (htypes : τs.length = τs'.length) →
      (hvalues : vs.length = ws.length) →
      (∀ j (hj : j < τs.length), BC.Compat D (τs[j].subst Δ.layoutSubst) τs'[j]) →
      (∀ k (hk : k < vs.length), ToLLBC D Δ vs[k] ws[k]) →
      w = .adt T n τs' ws →
      ToLLBC D Δ v w
  | botNone : ∀ {v : Value} {w : LLBC.Value} {τ τ' : BC.Value},
      v = .bot none τ →
      BC.Compat D (τ.subst Δ.layoutSubst) τ' →
      w = .bot τ' →
      ToLLBC D Δ v w
  | botSome : ∀ {v v₀ : Value} {w : LLBC.Value} {τ : BC.Value},
      v = .bot (some v₀) τ → ToLLBC D Δ v₀ w → ToLLBC D Δ v w

/-- Pointwise conversion preserves named/anonymous binders and every frame. -/
@[rules "Conversion from LLBCα environments to LLBC", "ToLLBC-Env",
  typst "jtollbc" [true, true, true, true] false]
inductive EnvToLLBC (D : BC.DeclCtx) (Δ : TyVarCtx) : Env → LLBC.Env → Prop where
  | empty : ∀ {Ω_r : Env} {Ω_l : LLBC.Env},
      Ω_r = ⟨[]⟩ → Ω_l = LLBC.Env.empty →
      EnvToLLBC D Δ Ω_r Ω_l
  | frame : ∀ {Ω_r Ω'_r : Env} {Ω_l Ω'_l : LLBC.Env},
      Ω_r = Ω'_r.pushFrame → Ω_l = Ω'_l.pushFrame →
      EnvToLLBC D Δ Ω'_r Ω'_l →
      EnvToLLBC D Δ Ω_r Ω_l
  | binding : ∀ {Ω_r Ω'_r : Env} {Ω_l Ω'_l : LLBC.Env}
      {b : Binder} {v : Value} {w : LLBC.Value},
      Ω_r = ⟨EnvElem.binding b v :: Ω'_r.elems⟩ →
      Ω_l = Ω'_l.cons b w →
      ToLLBC D Δ v w →
      EnvToLLBC D Δ Ω'_r Ω'_l →
      EnvToLLBC D Δ Ω_r Ω_l

@[rules "Conversion from LLBCα outcomes to LLBC", "ToLLBC-Outcome",
  typst "jtollbc" [true, true, true, true] false]
inductive OutcomeToLLBC (D : BC.DeclCtx) (Δ : TyVarCtx) :
    Outcome → LLBC.Outcome → Prop where
  | abort : ∀ {o_r : Outcome} {o_l : LLBC.Outcome},
      o_r = .abort → o_l = .abort → OutcomeToLLBC D Δ o_r o_l
  | outOfFuel : ∀ {o_r : Outcome} {o_l : LLBC.Outcome},
      o_r = .outOfFuel → o_l = .outOfFuel → OutcomeToLLBC D Δ o_r o_l
  | state : ∀ {o_r : Outcome} {o_l : LLBC.Outcome} {r : BC.Result}
      {Γ : BC.LftCtx} {Ω_r : Env} {Ω_l : LLBC.Env},
      o_r = .state r Γ Ω_r → o_l = .state r Ω_l →
      EnvToLLBC D Δ Ω_r Ω_l →
      OutcomeToLLBC D Δ o_r o_l

attribute [docRule "Literal"] ToLLBC.lit
attribute [docRule "Var"] ToLLBC.var
attribute [docRule "Tuple"] ToLLBC.tuple
attribute [docRule "MutableLoan"] ToLLBC.mutLoan
attribute [docRule "MutableBorrow"] ToLLBC.mutBorrow
attribute [docRule "DeadMutableBorrow-None"] ToLLBC.deadMutBorrowNone
attribute [docRule "DeadMutableBorrow-Some"] ToLLBC.deadMutBorrowSome
attribute [docRule "CyclicMutableLoan"] ToLLBC.cyclicMutLoan
attribute [docRule "CyclicMutableBorrow"] ToLLBC.cyclicMutBorrow
attribute [docRule "VirtualMutableLoan"] ToLLBC.virtualMutLoan
attribute [docRule "FakeMutableLoan"] ToLLBC.fakeMutLoan
attribute [docRule "SharedLoan"] ToLLBC.shrLoan
attribute [docRule "SharedBorrow"] ToLLBC.shrBorrow
attribute [docRule "DeadSharedBorrow-None"] ToLLBC.deadShrBorrowNone
attribute [docRule "DeadSharedBorrow-Some"] ToLLBC.deadShrBorrowSome
attribute [docRule "Box"] ToLLBC.box
attribute [docRule "Adt"] ToLLBC.adt
attribute [docRule "Bottom-None"] ToLLBC.botNone
attribute [docRule "Bottom-Some"] ToLLBC.botSome
attribute [docRule "Empty"] EnvToLLBC.empty
attribute [docRule "Frame"] EnvToLLBC.frame
attribute [docRule "Binding"] EnvToLLBC.binding
attribute [docRule "Abort"] OutcomeToLLBC.abort
attribute [docRule "OutOfFuel"] OutcomeToLLBC.outOfFuel
attribute [docRule "State"] OutcomeToLLBC.state

end BorrowCheck.LLBCA

end
