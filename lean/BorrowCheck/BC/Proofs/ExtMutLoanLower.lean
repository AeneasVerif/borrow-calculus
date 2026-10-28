module

public import BorrowCheck.BC.Proofs.ExtLayout
public import BorrowCheck.BC.Proofs.ExtMonoGen

@[expose] public section

/-!
# Lowering the lifetime of a mutable loan at the source of an extended step

Lean-only: an extended step from `mutl(α^?, σ)` gives one from `mutl(∅, σ)`, provided `σ`
avoids the forbidden lifetimes (`ExtSubtype.mutLoan_lower_none`). Every rule reading the
source as a mutable loan (ExtSubtype-MutableLoan, -MutableLoan-Dead-Left,
-SharedMutableLoan-Exists) accepts `∅`, the forgettability premises accept it
(ExtForgettable-MutableLoan with `∅` dead), and the rules with a generic source recurse.
The hypothesis on `σ` is needed for ExtSubtype-Refl and ExtSubtype-ReservedLoan-Dead-Right,
whose conclusion keeps the loan lifetime (`mutl(β, τ_f) ≤ resl(α, τ_p, τ_c, β, τ_f)`): the
step from `mutl(∅, τ_f)` goes through `mutl(β, τ_f)`, whose content step is
ExtSubtype-Refl on `τ_f`, and ExtSubtype-ReservedLoan-Dead-Right does not check
`no_forbidden(τ_f)`.
-/

namespace BorrowCheck.BC

private theorem notForbidden_none {Γ : ExtLftCtx} : Γ.NotForbidden none :=
  fun _ h => by cases h

private theorem notForbidden_of_mutLoan {Γ : ExtLftCtx} {β : Option Lifetime} {σ : Value}
    (h : Γ.NoForbidden (.mutLoan β σ)) : Γ.NotForbidden β :=
  h.notForbidden fun x hx => by
    subst hx
    simp [Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]

private theorem compat_mutLoan_lft {D : DeclCtx} {α β : Option Lifetime} {σ : Value} :
    Compat D (.mutLoan α σ) (.mutLoan β σ) :=
  .mutLoan rfl (.symm (.mutLoan rfl (.refl rfl)))

/-- ExtForgettable-MutableLoan with the loan lifetime replaced by `∅` (dead). -/
theorem ExtForgettable.mutLoan_lower_none {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {β : Option Lifetime} {σ : Value}
    (h : ExtForgettable D Δ Γ μ Α inside (.mutLoan β σ)) :
    ExtForgettable D Δ Γ μ Α inside (.mutLoan (none : Option Lifetime) σ) := by
  cases h with
  | mutLoan hv _ hc _ =>
    injection hv with _ hσ
    subst hσ
    exact .mutLoan rfl notForbidden_none hc (Or.inr .empty)
  | _ => simp only [reduceCtorEq] at *

/-- **Lowering the loan lifetime at the source of an extended step** (Lean-only): an
    extended step from `mutl(β^?, σ)` gives one from `mutl(∅, σ)` when `σ` avoids the
    forbidden lifetimes. Without that hypothesis the statement is false:
    ExtSubtype-ReservedLoan-Dead-Right relates `mutl(β, τ_f)` to
    `resl(∅, τ_p, τ_c, β, τ_f)` for a `τ_f` mentioning a forbidden lifetime, and every
    derivation from `mutl(∅, τ_f)` to that target needs a step from `τ_f` (ExtSubtype-Refl or a
    structural rule), which checks it. -/
theorem ExtSubtype.mutLoan_lower_none {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {Α : LftSet} {m : ExtSubtypeMode} {β : Option Lifetime} {σ τ' : Value}
    (h : ExtSubtype D Δ Γ Α m (.mutLoan β σ) τ') (hσ : Γ.NoForbidden σ) :
    ExtSubtype D Δ Γ Α m (.mutLoan (none : Option Lifetime) σ) τ' := by
  have key : ∀ {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
      (_ : ExtSubtype D Δ Γ Α m τ τ'), ∀ (β : Option Lifetime) (σ : Value),
      τ = .mutLoan β σ → Γ.NoForbidden σ →
      ExtSubtype D Δ Γ Α m (.mutLoan (none : Option Lifetime) σ) τ' := by
    refine @ExtSubtype.recAll D Δ
      (fun Γ Α m τ τ' _ => ∀ (β : Option Lifetime) (σ : Value),
        τ = .mutLoan β σ → Γ.NoForbidden σ →
        ExtSubtype D Δ Γ Α m (.mutLoan (none : Option Lifetime) σ) τ')
      (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ => True)
      ?refl ?literalValue ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?sharedShrLoanLeft ?sharedBot ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate ?mutBorrowExists ?sharedMutLoanExists ?sharedResLoanExists ?sharedResBorrowExists ?sharedAdtStructView ?sharedConsAdtView ?covariant ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fConsExists ?fStruct ?fSymbolic ?fIfThenElse
    case refl =>
      intro Γ _ _ v₀ v₁ τ he₀ he₁ hnf β σ hsrc hσ
      subst he₀ he₁
      subst hsrc
      exact .mutLoan rfl rfl (.deadLe .empty) ⟨notForbidden_none, notForbidden_of_mutLoan hnf⟩
        (.refl rfl rfl (ExtLftCtx.noForbidden_seal hσ))
    case literalValue =>
      intros
      simp_all
    case transRule =>
      intro _ _ _ _ _ _ _ h₁₂ ih₀₁ _ β σ hsrc hσ
      exact .transRule (ih₀₁ β σ hsrc (ExtLftCtx.noForbidden_seal hσ)) h₁₂
    case mutBorrow =>
      intros
      simp_all
    case shrBorrow =>
      intros
      simp_all
    case mutLoan =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ hnf hsub _ β σ hsrc hσ
      rw [he₀] at hsrc
      injection hsrc with _ hτ
      subst hτ
      exact .mutLoan rfl he₁ (.deadLe .empty) ⟨notForbidden_none, hnf.2⟩ hsub
    case resBorrow =>
      intros
      simp_all
    case resBorrowActivate =>
      intros
      simp_all
    case resBorrowRight =>
      intros
      simp_all
    case resLoan =>
      intros
      simp_all
    case resLoanActivate =>
      intros
      simp_all
    case resLoanDeadRight =>
      intro _ _ _ _ _ _ β' _ _ _ he₀ he₁ hne hdα hnfβ hnfp hnfc hc₁ hc₂ β σ hsrc hσ
      rw [he₀] at hsrc
      injection hsrc with _ hτ
      subst hτ
      exact .transRule (v₁ := .mutLoan β' _)
        (.mutLoan rfl rfl (.deadLe .empty)
          ⟨notForbidden_none, ExtLftCtx.notForbidden_seal hnfβ⟩
          (.refl rfl rfl (ExtLftCtx.noForbidden_seal (ExtLftCtx.noForbidden_seal hσ))))
        (.resLoanDeadRight rfl he₁ hne hdα (ExtLftCtx.notForbidden_seal hnfβ)
          (ExtLftCtx.noForbidden_seal hnfp) (ExtLftCtx.noForbidden_seal hnfc) hc₁ hc₂)
    case shrLoan =>
      intros
      simp_all
    case shrLoanSubsumed =>
      intros
      simp_all
    case box =>
      intros
      simp_all
    case bot =>
      intro _ _ _ v₀ _ τ _ he₀ he₁ hF hc hfn _ β σ hsrc hσ
      subst he₀
      subst hsrc
      refine .bot rfl he₁ (ExtForgettable.mutLoan_lower_none hF) (hc.trans compat_mutLoan_lft) ?_
      intro hm
      obtain ⟨_, h⟩ := hfn hm
      cases h
    case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hne _ hsub _ β σ hsrc hσ
      rw [he₀] at hsrc
      injection hsrc with _ hτ
      subst hτ
      exact .mutLoanDeadLeft rfl he₁ hne .empty hsub
    case shrLoanDeadLeft =>
      intros
      simp_all
    case mutLoanRight =>
      intro Γ _ _ v₀ _ α τ _ he₀ he₁ hne hnf _ hF ih _ β σ hsrc hσ
      subst he₀
      subst hsrc
      exact .mutLoanRight rfl he₁ hne hnf
        (ih β σ rfl (ExtLftCtx.noForbidden_mono
          ((ExtLftCtx.forbidden_kill_subset _ α).trans (ExtLftCtx.forbidden_seal Γ).le) hσ))
        (ExtForgettable.mutLoan_lower_none hF)
    case mutLoanSame =>
      intro _ _ _ v₀ _ _ τ _ he₀ he₁ hnf _ ih β σ hsrc hσ
      subst he₀
      subst hsrc
      exact .mutLoanSame rfl he₁ hnf (ih β σ rfl (ExtLftCtx.noForbidden_seal hσ))
    case shrLoanRight =>
      intro Γ _ _ v₀ _ α τ _ he₀ he₁ hnf _ ih β σ hsrc hσ
      subst he₀
      subst hsrc
      exact .shrLoanRight rfl he₁ hnf
        (ih β σ rfl (ExtLftCtx.noForbidden_mono (ExtLftCtx.forbidden_restrict Γ α).le hσ))
    case tuple =>
      intros
      simp_all
    case adt =>
      intros
      simp_all
    case cons =>
      intros
      simp_all
    case consAdt =>
      intros
      simp_all
    case adtStruct =>
      intros
      simp_all
    case fnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ β σ hsrc _
      subst hsrc
      simp [Value.replaceDead, Value.mapOptLifetimes] at hrd
    case symbolicElim =>
      intros
      simp_all
    case symbolicSubtype =>
      intros
      simp_all
    case ifThenElse =>
      intros
      simp_all
    case sharedShrLoanLeft =>
      intros
      simp_all
    case sharedBot =>
      intro _ _ _ v₀ _ τ _ he₀ he₁ hsh hc β σ hsrc _
      subst he₀
      subst hsrc
      exact .sharedBot rfl he₁ hsh (compat_mutLoan_lft.trans hc)
    case sharedMutLoanRight =>
      intro Γ _ _ v₀ _ α τ _ he₀ he₁ hsh hnf _ ih β σ hsrc hσ
      subst he₀
      subst hsrc
      exact .sharedMutLoanRight rfl he₁ hsh hnf
        (ih β σ rfl (ExtLftCtx.noForbidden_mono
          ((ExtLftCtx.forbidden_kill_subset _ α).trans (ExtLftCtx.forbidden_seal Γ).le) hσ))
    case sharedResLoan =>
      intros
      simp_all
    case sharedResLoanActivate =>
      intros
      simp_all
    case mutBorrowExists =>
      intros
      simp_all
    case sharedMutLoanExists =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hm hle hnf hsub _ β σ hsrc hσ
      rw [he₀] at hsrc
      injection hsrc with _ hτ
      subst hτ
      exact .sharedMutLoanExists rfl he₁ hm hle ⟨notForbidden_none, hnf.2.1, hnf.2.2⟩ hsub
    case sharedResLoanExists =>
      intros
      simp_all
    case sharedResBorrowExists =>
      intros
      simp_all
    case sharedAdtStructView =>
      intros
      simp_all
    case sharedConsAdtView =>
      intros
      simp_all
    case covariant =>
      intros
      trivial
    case contravariant =>
      intros
      trivial
    case invariant =>
      intros
      trivial
    case fVar =>
      intros
      trivial
    case fBox =>
      intros
      trivial
    case fLit =>
      intros
      trivial
    case fShrBorrow =>
      intros
      trivial
    case fBot =>
      intros
      trivial
    case fFnPtr =>
      intros
      trivial
    case fTuple =>
      intros
      trivial
    case fMutLoan =>
      intros
      trivial
    case fShrLoan =>
      intros
      trivial
    case fMutBorrow =>
      intros
      trivial
    case fResBorrow =>
      intros
      trivial
    case fResLoan =>
      intros
      trivial
    case fAdt =>
      intros
      trivial
    case fCons =>
      intros
      trivial
    case fConsExists =>
      intros
      trivial
    case fStruct =>
      intros
      trivial
    case fSymbolic =>
      intros
      trivial
    case fIfThenElse =>
      intros
      trivial
  exact key h β σ rfl hσ

end BorrowCheck.BC

end
