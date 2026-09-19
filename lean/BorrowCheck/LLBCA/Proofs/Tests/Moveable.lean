module

public import BorrowCheck.LLBCA.EvalRvalue

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem not_moveable_mutLoan {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ : BC.Value} {τs : List BC.Value} :
    ¬ Moveable D Δ Ω (.mutLoan vis ℓ α₀ α τ τs) := by
  intro h
  cases h with
  | lit he | var he | tuple he | adt he | mutBorrow he | deadMutBorrow he
  | cyclicMutBorrow he | shrBorrow he | deadShrBorrow he | box he | bot he
  | fakeMutLoan he | shrLoan he | cyclicMutLoan he => cases he

example {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
    {α : Option Lifetime} {τ_p τ_c : BC.Value} :
    Moveable D Δ Ω (.deadMutBorrow α τ_p τ_c none) :=
  .deadMutBorrow rfl (by intro w hw; cases hw)

example {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
    {α : Option Lifetime} {τ : BC.Value} :
    Moveable D Δ Ω (.deadShrBorrow α τ none) :=
  .deadShrBorrow rfl (by intro w hw; cases hw)

example {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {τ : BC.Value} :
    Moveable D Δ Ω (.bot none τ) :=
  .bot rfl (by intro w hw; cases hw)

example {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {τ : BC.Value} :
    Moveable D Δ Ω
      (.deadMutBorrow none τ τ
        (some (.deadShrBorrow none τ (some (.bot (some (.lit (.bool true))) τ))))) := by
  refine .deadMutBorrow rfl ?_
  intro w hw
  cases hw
  refine .deadShrBorrow rfl ?_
  intro w hw
  cases hw
  refine .bot rfl ?_
  intro w hw
  cases hw
  exact .lit rfl

example {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {ℓ : LoanId}
    {α₀ : Lifetime} {τ : BC.Value} :
    ¬ Moveable D Δ Ω (.deadMutBorrow none τ τ (some (.mutLoan true ℓ α₀ α₀ τ []))) := by
  intro h
  cases h with
  | deadMutBorrow he hm =>
      cases he
      exact not_moveable_mutLoan (hm _ rfl)
  | lit he | var he | tuple he | adt he | mutBorrow he | cyclicMutBorrow he
  | shrBorrow he | deadShrBorrow he | box he | bot he
  | fakeMutLoan he | shrLoan he | cyclicMutLoan he => cases he

example {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {ℓ : LoanId}
    {α₀ : Lifetime} {τ : BC.Value} :
    ¬ Moveable D Δ Ω (.deadShrBorrow none τ (some (.mutLoan true ℓ α₀ α₀ τ []))) := by
  intro h
  cases h with
  | deadShrBorrow he hm =>
      cases he
      exact not_moveable_mutLoan (hm _ rfl)
  | lit he | var he | tuple he | adt he | mutBorrow he | deadMutBorrow he
  | cyclicMutBorrow he | shrBorrow he | box he | bot he
  | fakeMutLoan he | shrLoan he | cyclicMutLoan he => cases he

example {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {ℓ : LoanId}
    {α₀ : Lifetime} {τ : BC.Value} :
    ¬ Moveable D Δ Ω (.bot (some (.mutLoan true ℓ α₀ α₀ τ [])) τ) := by
  intro h
  cases h with
  | bot he hm =>
      cases he
      exact not_moveable_mutLoan (hm _ rfl)
  | lit he | var he | tuple he | adt he | mutBorrow he | deadMutBorrow he
  | cyclicMutBorrow he | shrBorrow he | deadShrBorrow he | box he
  | fakeMutLoan he | shrLoan he | cyclicMutLoan he => cases he

example {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {ℓ : LoanId}
    {α₀ : Lifetime} {τ : BC.Value} :
    Moveable D Δ Ω (.box (.mutLoan true ℓ α₀ α₀ τ [])) := .box rfl

example {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {ℓ k : LoanId}
    {α₀ : Lifetime} {τ : BC.Value} :
    Moveable D Δ Ω (.mutBorrow ℓ α₀ none τ (.mutLoan true k α₀ α₀ τ [])) :=
  .mutBorrow rfl

example {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {ℓ k : LoanId}
    {α₀ : Lifetime} {τ : BC.Value} :
    Moveable D Δ Ω (.cyclicMutBorrow ℓ none τ τ (.mutLoan true k α₀ α₀ τ [])) :=
  .cyclicMutBorrow rfl

example {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {ℓ : LoanId}
    {vis : Bool} (hno : Ω.NoSharedBorrowFor ℓ) :
    Moveable D Δ Ω (.shrLoan vis ℓ none (.lit (.bool true))) :=
  .shrLoan rfl rfl hno (.lit rfl)

example {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {ℓ : LoanId}
    {vis : Bool} {α : Lifetime} {v : Value} :
    ¬ Moveable D Δ Ω (.shrLoan vis ℓ (some α) v) := by
  intro h
  cases h with
  | shrLoan he hα hno hm =>
      cases he
      cases hα
  | lit he | var he | tuple he | adt he | mutBorrow he | deadMutBorrow he
  | cyclicMutBorrow he | shrBorrow he | deadShrBorrow he | box he | bot he
  | fakeMutLoan he | cyclicMutLoan he => cases he

example {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {π : Path}
    {ℓ : LoanId} {P : Projs} {α₀ : Lifetime} {τ₀ τ : BC.Value}
    {α : Option Lifetime} {vis : Bool} {v : Value}
    (hb : EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ)) :
    ¬ Moveable D Δ Ω (.shrLoan vis ℓ none v) := by
  intro h
  cases h with
  | shrLoan he hα hno hm =>
      cases he
      exact hno π P α₀ τ₀ α τ hb
  | lit he | var he | tuple he | adt he | mutBorrow he | deadMutBorrow he
  | cyclicMutBorrow he | shrBorrow he | deadShrBorrow he | box he | bot he
  | fakeMutLoan he | cyclicMutLoan he => cases he

example {D : BC.DeclCtx} {Δ : TyVarCtx} {ℓ : LoanId} {τ : BC.Value} :
    Moveable D Δ
      ⟨[.binding (.named "x")
        (.cyclicMutBorrow ℓ none τ τ (.cyclicMutLoan true ℓ none τ []))]⟩
      (.cyclicMutLoan true ℓ none τ []) := by
  refine .cyclicMutLoan
    (Ω' := ⟨[.binding (.named "x") (.cyclicMutBorrow ℓ none τ τ (.bot none τ))]⟩)
    (β_b := none) (τ_p := τ) (τ_c := τ) (v_c := .bot none τ)
    (π_l := ⟨0, [.cycle]⟩) (π_b := ⟨0, []⟩) rfl rfl ?_ ?_ ?_ ?_
  · exact .base rfl (.cyclicMutBorrow rfl rfl (.base rfl rfl))
  · exact .base rfl (.cyclicMutBorrow rfl rfl rfl (.base rfl rfl)) rfl
  · exact .base rfl (.base rfl rfl)
  · exact .bot rfl (by intro w hw; cases hw)

end BorrowCheck.LLBCA

end
