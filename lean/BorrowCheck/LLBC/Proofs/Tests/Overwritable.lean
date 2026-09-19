module

public import BorrowCheck.LLBC.Proofs.Subtyping
public import BorrowCheck.LLBC.Proofs.Sim.Overwritable

@[expose] public section

namespace BorrowCheck.LLBC

private theorem not_overwritable_mutLoan {Ω : Env} {ℓ : LoanId} {τ : BC.Value} :
    ¬ Overwritable Ω (.mutLoan ℓ τ) := by
  intro h
  cases h with
  | lit he | bot he | tuple he | adt he | box he | mutBorrow he
  | shrBorrow he | cyclicMutBorrow he | shrLoan he => cases he

example {Ω : Env} {ℓ : LoanId} {τ : BC.Value} :
    ¬ Overwritable Ω (.cyclicMutLoan ℓ τ) := by
  intro h
  cases h with
  | lit he | bot he | tuple he | adt he | box he | mutBorrow he
  | shrBorrow he | cyclicMutBorrow he | shrLoan he => cases he

example {Ω : Env} {ℓ k : LoanId} {τ : BC.Value} :
    Overwritable Ω (.mutBorrow ℓ (.mutLoan k τ)) := .mutBorrow rfl

example {Ω : Env} {ℓ k : LoanId} {τ : BC.Value} :
    Overwritable Ω (.cyclicMutBorrow ℓ τ (.cyclicMutLoan k τ)) := .cyclicMutBorrow rfl

example {Ω : Env} {ℓ : LoanId} {τ : BC.Value} :
    ¬ Overwritable Ω (.box (.mutLoan ℓ τ)) := by
  intro h
  cases h with
  | box he hi =>
      cases he
      exact not_overwritable_mutLoan hi
  | lit he | bot he | tuple he | adt he | mutBorrow he
  | shrBorrow he | cyclicMutBorrow he | shrLoan he => cases he

example {Ω : Env} {π : Path} {ℓ : LoanId} {P : Projs} {τ : BC.Value} {v : Value}
    (hb : EnvRead Ω π (.shrBorrow ℓ P τ)) :
    ¬ Overwritable Ω (.shrLoan ℓ v) := by
  intro h
  cases h with
  | shrLoan he hn hi =>
      cases he
      exact hn π P τ hb
  | lit he | bot he | tuple he | adt he | box he | mutBorrow he
  | shrBorrow he | cyclicMutBorrow he => cases he

example (Ω : Env) (ℓ : LoanId) :
    Subtype Ω ∅ (.lit (.bool true)) (.shrLoan ℓ (.lit (.bool true))) :=
  .shrLoanRight rfl (by simp) (by simp [Value.loanSet, Value.loans]) (.refl rfl)

example (Ω : Env) (Λ : Finset LoanId) (ℓ : LoanId) (v : Value) :
    Subtype Ω Λ (.shrLoan ℓ v) v := .shrLoanLeft rfl (.refl rfl)

example {Ω : Env} {Λ : Finset LoanId} {ℓ : LoanId}
    (hreserved : ℓ ∈ Λ) :
    ¬ Subtype Ω Λ (.lit (.bool true)) (.shrLoan ℓ (.lit (.bool true))) := by
  intro h
  have hi := h.reserved_loan hreserved (by simp [Value.loanSet, Value.loans])
  simp [Value.loanSet, Value.loans] at hi

example {Ω : Env} {ℓ : LoanId} (hreserved : ℓ ∈ Ω.loanSet) :
    ¬ Subtype Ω Ω.loanSet (.tuple [.lit (.bool true), .lit (.bool false)])
      (.tuple [.lit (.bool true), .shrLoan ℓ (.lit (.bool false))]) := by
  intro h
  have hi := h.reserved_loan hreserved
    (by simp [Value.loanSet, Value.loans, Values.loans])
  simp [Value.loanSet, Value.loans, Values.loans] at hi

example {Ω : Env} {Λ : Finset LoanId} {vs vs' : List Value}
    (hlen : vs.length = vs'.length)
    (hfields : ∀ k (hk : k < vs.length),
      Subtype Ω
        ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
          (Value.tuple (vs'.take k)).loanSet)
        vs[k] vs'[k]) : Subtype Ω Λ (.tuple vs) (.tuple vs') :=
  .tuple rfl rfl hlen hfields

example {Ω : Env} {Λ : Finset LoanId} {Τ : String} {n : Nat}
    {τs : List BC.Value} {vs vs' : List Value}
    (hlen : vs.length = vs'.length)
    (hfields : ∀ k (hk : k < vs.length),
      Subtype Ω
        ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
          (Value.tuple (vs'.take k)).loanSet)
        vs[k] vs'[k]) : Subtype Ω Λ (.adt Τ n τs vs) (.adt Τ n τs vs') :=
  .adt rfl rfl hlen hfields

example {D : BC.DeclCtx} {Ω Ω_m : Env} {f : String} {f_d : BC.FunDecl}
    {αs : List BC.Lifetime} {τs : List BC.Value} {ops : List BC.Operand}
    {vs vs' : List Value} {σ : BC.Subst} {b : BC.Block}
    (hd : D.HasFunDecl f f_d) (hα : αs.length = f_d.lifetimes.length)
    (hτ : τs.length = f_d.typeVars.length) (heval : EvalOps D Ω ops vs Ω_m)
    (hsub : Subtype Ω_m Ω_m.loanSet (.tuple vs) (.tuple vs'))
    (hlen : vs'.length = f_d.inputs.length) (hσ : σ = FunDecl.callSubst f_d αs τs)
    (hc : ∀ k (hk : k < vs'.length), vs'[k].Compatible D (f_d.inputs[k].2.subst σ))
    (hb : b = BC.Block.subst σ f_d.body) :
    CallInit D Ω f αs τs ops b ((FunDecl.envCall f_d σ vs').pushCallFrame Ω_m) :=
  .init hd hα hτ heval hsub hlen hσ hc rfl hb

end BorrowCheck.LLBC

namespace BorrowCheck.LLBCA

example {D : BC.DeclCtx} {Δ : TyVarCtx} {ℓ : LoanId} {α₀ : Lifetime} {τ : BC.Value} :
    ¬ Overwritable ⟨[]⟩
      (.deadMutBorrow none τ τ
        (some (.deadShrBorrow none τ
          (some (.bot (some (.mutLoan true ℓ α₀ α₀ τ [])) τ))))) := by
  intro h
  have he : ToLLBC D Δ
      (.deadMutBorrow none τ τ
        (some (.deadShrBorrow none τ
          (some (.bot (some (.mutLoan true ℓ α₀ α₀ τ [])) τ)))))
      (.mutLoan ℓ (τ.subst Δ.layoutSubst)) :=
    .deadMutBorrowSome rfl
      (.deadShrBorrowSome rfl (.botSome rfl (.mutLoan rfl (.refl rfl) rfl)))
  exact LLBC.not_overwritable_mutLoan (h.toLLBC (.empty rfl rfl) he)

end BorrowCheck.LLBCA

end
