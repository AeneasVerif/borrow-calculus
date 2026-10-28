module

public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetIte

@[expose] public section

/-!
# The future part of the `chain_forget` decomposition at a reserved loan (D-N3)

Forgettable-ReservedLoan (LLBCα) checks `chain_forget(mutLoan β τ_f)` (the loan's future part),
while the image of a reserved loan is `resLoan α τ_p τ_c β τ_f`. A chain from the image may wrap
it in loans, step the future part (ExtSubtype-ReservedLoan), activate it
(ExtSubtype-ReservedLoan-Activate: it becomes `mutLoan β τ_f`, its own future view), and continue
from there, or stop.

`FutW a f` relates such a value `a` to its *future view* `f`: the core `resLoan α τ_p τ_c β τ` is
viewed as `mutLoan β τ`; mutable and reserved loan wrappers above the core are dropped (forgetting
a wrapped value forgets its content, `chainForget.of_mutLoan_ext`), shared-loan wrappers are kept
(as for the if-then-else head). Once the core is activated the value *is* its view (`FutRel`'s
`same` side) and the view follows the chain verbatim. A step is simulated on the view by at most
one step, or is a stop (`IteStop`, reused from the if-then-else head).

Proof-only. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx}

/-- The future view `f` of a reserved-loan core under loan wrappers `a` (not `a` itself).
    Proof-only. -/
inductive FutW : BC.Value → BC.Value → Prop where
  | core {a f τ_p τ_c τ : BC.Value} {α β : Option BC.LftVar} :
      a = .resLoan α τ_p τ_c β τ → f = .mutLoan β τ → FutW a f
  | mutLoan₀ {a f : BC.Value} {α : Option BC.LftVar} : a = .mutLoan α f → FutW a f
  | mutLoan {a a' f : BC.Value} {α : Option BC.LftVar} :
      a = .mutLoan α a' → FutW a' f → FutW a f
  | resLoan₀ {a f τ_p τ_c : BC.Value} {α β : Option BC.LftVar} :
      a = .resLoan α τ_p τ_c β f → FutW a f
  | resLoan {a a' f τ_p τ_c : BC.Value} {α β : Option BC.LftVar} :
      a = .resLoan α τ_p τ_c β a' → FutW a' f → FutW a f
  | shrLoan {a a' f f' : BC.Value} {α : Option Lifetime} :
      a = .shrLoan α a' → f = .shrLoan α f' → FutW a' f' → FutW a f

/-- `f` is the future view of `a`, or `a` itself. Proof-only. -/
def FutRel (a f : BC.Value) : Prop := a = f ∨ FutW a f

/-- The heads a `FutW` source may have. -/
def FutWHead : BC.Value → Prop
  | .mutLoan _ _ => True
  | .shrLoan _ _ => True
  | .resLoan _ _ _ _ _ => True
  | _ => False

namespace FutW

theorem head_ok {a f : BC.Value} (h : FutW a f) : FutWHead a := by
  cases h with
  | core he _ => subst he; trivial
  | mutLoan₀ he => subst he; trivial
  | mutLoan he _ => subst he; trivial
  | resLoan₀ he => subst he; trivial
  | resLoan he _ => subst he; trivial
  | shrLoan he _ _ => subst he; trivial

theorem mutLoan_inv {α : Option BC.LftVar} {τ f : BC.Value} (h : FutW (.mutLoan α τ) f) :
    FutRel τ f := by
  cases h with
  | mutLoan₀ he =>
    injection he with _ hτ
    exact Or.inl hτ
  | mutLoan he hi =>
    injection he with _ hτ
    subst hτ
    exact Or.inr hi
  | core he _ => cases he
  | resLoan₀ he => cases he
  | resLoan he _ => cases he
  | shrLoan he _ _ => cases he

theorem resLoan_inv {α β : Option BC.LftVar} {τ_p τ_c τ f : BC.Value}
    (h : FutW (.resLoan α τ_p τ_c β τ) f) : f = .mutLoan β τ ∨ FutRel τ f := by
  cases h with
  | core he hf =>
    injection he with _ _ _ hβ hτ
    subst hβ hτ hf
    exact Or.inl rfl
  | resLoan₀ he =>
    injection he with _ _ _ _ hτ
    exact Or.inr (Or.inl hτ)
  | resLoan he hi =>
    injection he with _ _ _ _ hτ
    subst hτ
    exact Or.inr (Or.inr hi)
  | mutLoan₀ he => cases he
  | mutLoan he _ => cases he
  | shrLoan he _ _ => cases he

theorem shrLoan_inv {α : Option Lifetime} {τ f : BC.Value} (h : FutW (.shrLoan α τ) f) :
    ∃ f', f = .shrLoan α f' ∧ FutW τ f' := by
  cases h with
  | shrLoan he hf hi =>
    injection he with hα hτ
    rw [BC.LftVar.monadLift_inj] at hα
    subst hα hτ
    exact ⟨_, hf, hi⟩
  | core he _ => cases he
  | mutLoan₀ he => cases he
  | mutLoan he _ => cases he
  | resLoan₀ he => cases he
  | resLoan he _ => cases he

/-- A dropped mutable-loan wrapper over a value related to its view. -/
theorem mutLoan' {α : Option BC.LftVar} {τ f : BC.Value} (h : FutRel τ f) :
    FutW (.mutLoan α τ) f := by
  rcases h with rfl | h
  case inl => exact .mutLoan₀ rfl
  case inr => exact .mutLoan rfl h

/-- A dropped reserved-loan wrapper over a value related to its view. -/
theorem resLoan' {α β : Option BC.LftVar} {τ_p τ_c τ f : BC.Value} (h : FutRel τ f) :
    FutW (.resLoan α τ_p τ_c β τ) f := by
  rcases h with rfl | h
  case inl => exact .resLoan₀ rfl
  case inr => exact .resLoan rfl h

end FutW

/-- A kept shared-loan wrapper over a value related to its view. -/
theorem FutRel.shrLoan {α : Option Lifetime} {τ f : BC.Value} (h : FutRel τ f) :
    FutRel (.shrLoan α τ) (.shrLoan α f) := by
  rcases h with rfl | h
  case inl => exact Or.inl rfl
  case inr => exact Or.inr (.shrLoan rfl rfl h)

/-- Replacing dead lifetimes keeps a `FutW` head. -/
theorem FutWHead.replaceDead_ne_fnPtr {τ : BC.Value} (h : FutWHead τ) {Γ : BC.LftCtx}
    {γ : Lifetime} {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value}
    {τ' : BC.Value} :
    BC.Value.replaceDead Γ γ τ ≠ .fnPtr n C τs τ' := by
  cases τ with
  | mutLoan _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | shrLoan _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | resLoan _ _ _ _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | var _ | lit _ | tuple _ | ifThenElse _ _ _ | mutBorrow _ _ _ | shrBorrow _ _
  | resBorrow _ _ _ _ | bot _ | fnPtr _ _ _ _ | adt _ _ _ | cons _ _ _ _ | symbolic _ _
  | box _ =>
    simp [FutWHead] at h

/-- **Forgetting a value forgets its future view**, at the same `μ^?` and `inside`, in a context
    binding a part of the bindable lifetimes. -/
theorem FutW.xf {Γ₀ : BC.LftCtx} :
    ∀ {a f : BC.Value}, FutW a f → ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
      {Α : BC.LftSet} {inside : Bool}, Γ.ctx = Γ₀ →
      BC.ExtForgettable D Δ Γ μ Α inside a →
      ∃ X ⊆ Γ.exists, BC.ExtForgettable D Δ ⟨Γ₀, X, ∅⟩ μ Α inside f := by
  intro a f h
  induction h with
  | core he hf =>
    intro Γ μ Α inside hΓ hx
    subst he hf hΓ
    exact ⟨Γ.exists, subset_refl _, xf_dropConsumed hx.resLoan_inv'⟩
  | mutLoan₀ he =>
    intro Γ μ Α inside hΓ hx
    subst he hΓ
    exact ⟨∅, Finset.empty_subset _, xf_dropConsumed hx.mutLoan_inv'⟩
  | mutLoan he _ ih =>
    intro Γ μ Α inside hΓ hx
    subst he
    obtain ⟨X, hX, hx'⟩ := ih (Γ := Γ.seal) hΓ hx.mutLoan_inv'
    exact ⟨X, hX.trans (by simp), hx'⟩
  | resLoan₀ he =>
    intro Γ μ Α inside hΓ hx
    subst he hΓ
    exact ⟨∅, Finset.empty_subset _, xf_dropConsumed hx.resLoan_inv'.mutLoan_inv'⟩
  | resLoan he _ ih =>
    intro Γ μ Α inside hΓ hx
    subst he
    obtain ⟨X, hX, hx'⟩ := ih (Γ := Γ.seal) hΓ hx.resLoan_inv'.mutLoan_inv'
    exact ⟨X, hX.trans (by simp), hx'⟩
  | @shrLoan a a' f f' α he hf _ ih =>
    intro Γ μ Α inside hΓ hx
    subst he hf hΓ
    obtain ⟨hnf, hin, hor⟩ := hx.shrLoan_inv_full
    obtain ⟨X, hX, hx'⟩ := ih (Γ := Γ.restrict α) rfl hin
    refine ⟨X, hX.trans (restrict_exists_subset Γ α), ?_⟩
    exact xf_shrLoan_rewrap (fun a ha hmem => hnf a ha
      (Finset.mem_union_left _ (restrict_exists_subset Γ α (hX hmem)))) hX hx' hor

/-! ### One step -/

/-- The outcome of one step from a value with a future view. Proof-only. -/
def FutStepResult (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ₀ : BC.LftCtx) (Γ : BC.ExtLftCtx)
    (Α : BC.LftSet) (b f : BC.Value) : Prop :=
  (∃ f', FutRel b f' ∧ BoxSeg D Δ Γ₀ Γ Α f f') ∨ IteStop D Δ Γ₀ Γ Α b f

/-- **One step from a value with a future view** in a regular-mode chain context: the step is
    simulated on the view by at most one step, or is a stop. The bindable lifetimes are not dead,
    and the enclosing shared-loan lifetimes are not forbidden. -/
theorem FutW.step {Γ₀ : BC.LftCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value} (h : BC.ExtSubtype D Δ Γ Α m a b)
    (hm : m = .regular) (hΓ : Γ.ctx = Γ₀) (hlive : ∀ γ ∈ Γ.exists, ¬ BC.LftDead Γ₀ (some γ))
    (hnfΑ : ∀ γ ∈ Α, Γ.NotForbidden γ)
    {f : BC.Value} (hR : FutW a f) : FutStepResult D Δ Γ₀ Γ Α b f := by
  subst hΓ
  revert hR
  revert f
  revert hnfΑ
  revert hlive
  revert hm
  apply BC.ExtSubtype.recAll
    (motive_1 := fun Γ Α m a b _ => m = .regular →
      (∀ γ ∈ Γ.exists, ¬ BC.LftDead Γ.ctx (some γ)) → (∀ γ ∈ Α, Γ.NotForbidden γ) →
      ∀ f : BC.Value, FutW a f → FutStepResult D Δ Γ.ctx Γ Α b f)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case covariant | contravariant | invariant | fVar | fBox | fLit | fShrBorrow | fBot | fFnPtr
    | fTuple | fMutLoan | fShrLoan | fMutBorrow | fResBorrow | fResLoan | fAdt | fCons
    | fConsExists | fStruct | fSymbolic | fIfThenElse =>
    intros
    trivial
  case literalValue | mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight
    | tuple | adt | cons | consAdt | adtStruct | symbolicElim | symbolicSubtype | box
    | ifThenElse =>
    intros
    subst_vars
    exact absurd ‹FutW _ _›.head_ok (by simp [FutWHead])
  case sharedShrLoanLeft | sharedBot | sharedMutLoanRight | sharedResLoan
    | sharedResLoanActivate =>
    intros
    subst_vars
    exact absurd ‹BC.ExtSubtypeMode.IsShared _› (by simp [BC.ExtSubtypeMode.IsShared])
  case mutBorrowExists | sharedMutLoanExists | sharedResLoanExists | sharedResBorrowExists
    | sharedAdtStructView | sharedConsAdtView =>
    intros
    subst_vars
    contradiction
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrep
    intros
    exact absurd hrep ‹FutW _ _›.head_ok.replaceDead_ne_fnPtr
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ _ _ _ _ f hR
    subst he₀ he₁
    exact Or.inl ⟨f, Or.inr hR, Or.inl rfl⟩
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ s₀ s₁ ih₀ ih₁ hm hlive hnfΑ f hR
    subst hm
    have hnfS := nfA_seal hnfΑ
    rcases ih₀ rfl live_seal hnfS f hR with ⟨f₁, hR₁, hs₁⟩ | hst
    case inl =>
      rcases hR₁ with rfl | hR₁
      case inl =>
        exact Or.inl ⟨v₂, Or.inl rfl,
          ((BoxSeg.ofSeal hs₁).trans (Or.inr s₁.unseal)).toSeg⟩
      case inr =>
        rcases ih₁ rfl live_seal hnfS f₁ hR₁ with ⟨f₂, hR₂, hs₂⟩ | hst
        case inl =>
          exact Or.inl ⟨f₂, hR₂, ((BoxSeg.ofSeal hs₁).trans (BoxSeg.ofSeal hs₂)).toSeg⟩
        case inr => exact Or.inr (IteStop.ofSeal_after (BoxSeg.ofSeal hs₁) hst)
    case inr =>
      exact Or.inr (hst.mapB (fun hB => s₁.falseBlock (by simp [BC.ExtSubtypeMode.IsShared])
        hB)).ofSeal
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ _ hxf _ _ _ _ _ _ f hR
    subst he₀
    obtain ⟨X, hX, hx⟩ := hR.xf rfl hxf
    exact Or.inr (Or.inl ⟨X, hX, false, hx, Or.inl rfl⟩)
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ hxf ih _ hm _ hnfΑ f hR
    subst he₀ he₁ hm
    by_cases hd : BC.LftDead Γ.ctx α
    case pos =>
      have hk : Γ.seal.kill α = Γ.seal := by
        simp [BC.ExtLftCtx.kill, BC.ExtLftCtx.seal, BC.LftCtx.kill_eq_of_dead hd]
      have ih' := ih rfl (by rw [hk]; exact live_seal) (by rw [hk]; exact nfA_seal hnfΑ) f hR
      rw [hk] at ih'
      rcases ih' with ⟨f', hR', hs⟩ | hst
      case inl => exact Or.inl ⟨f', Or.inr (FutW.mutLoan' hR'), (BoxSeg.ofSeal hs).toSeg⟩
      case inr => exact Or.inr (hst.mapB (fun hB => .mutLoanInner rfl hB)).ofSeal
    case neg =>
      obtain ⟨X, hX, hx⟩ := hR.xf rfl hxf
      exact Or.inr (Or.inl ⟨X, hX, true, hx, Or.inr (.mutLoanLive rfl hd)⟩)
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ hsub ih hm _ hnfΑ f hR
    subst he₀ he₁ hm
    rcases hR.mutLoan_inv with rfl | hW
    case inl => exact Or.inl ⟨τ', Or.inr (.mutLoan₀ rfl), Or.inr (Or.inr hsub.unseal)⟩
    case inr =>
      rcases ih rfl live_seal (nfA_seal hnfΑ) f hW with ⟨f', hR', hs⟩ | hst
      case inl => exact Or.inl ⟨f', Or.inr (FutW.mutLoan' hR'), (BoxSeg.ofSeal hs).toSeg⟩
      case inr => exact Or.inr (hst.mapB (fun hB => .mutLoanInner rfl hB)).ofSeal
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hm _ hnfΑ f hR
    subst he₀ he₁ hm
    rcases ih rfl live_seal (nfA_seal hnfΑ) f hR with ⟨f', hR', hs⟩ | hst
    case inl => exact Or.inl ⟨f', Or.inr (FutW.mutLoan' hR'), (BoxSeg.ofSeal hs).toSeg⟩
    case inr => exact Or.inr (hst.mapB (fun hB => .mutLoanInner rfl hB)).ofSeal
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ hββ' _ _ _ hf _ _ ihf hm
      _ hnfΑ f hR
    subst he₀ he₁ hm
    have nf := BC.ExtLftCtx.notForbidden_ext Γ.ctx
    rcases hR.resLoan_inv with rfl | rfl | hW
    case inl =>
      refine Or.inl ⟨.mutLoan β' τ'_f, Or.inr (.core rfl rfl), Or.inr (Or.inr ?_)⟩
      refine .mutLoan rfl rfl hββ' ⟨nf _, nf _⟩ ?_
      rw [BC.ExtLftCtx.seal_ext]
      exact hf.unseal
    case inr.inl => exact Or.inl ⟨τ'_f, Or.inr (.resLoan₀ rfl), Or.inr (Or.inr hf.unseal)⟩
    case inr.inr =>
      rcases ihf rfl live_seal (nfA_seal hnfΑ) f hW with ⟨f', hR', hs⟩ | hst
      case inl => exact Or.inl ⟨f', Or.inr (FutW.resLoan' hR'), (BoxSeg.ofSeal hs).toSeg⟩
      case inr => exact Or.inr (hst.mapB (fun hB => .resLoanInner rfl hB)).ofSeal
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ _ _ hle hnf _ _ hsub _ ihf hm _ hnfΑ f hR
    subst he₀ he₁ hm
    rcases hR.resLoan_inv with rfl | rfl | hW
    case inl => exact Or.inl ⟨_, Or.inl rfl, Or.inr (Or.inl (.mutLoan rfl rfl hle hnf hsub))⟩
    case inr.inl => exact Or.inl ⟨τ'_f, Or.inr (.mutLoan₀ rfl), Or.inr (Or.inr hsub.unseal)⟩
    case inr.inr =>
      rcases ihf rfl live_seal (nfA_seal hnfΑ) f hW with ⟨f', hR', hs⟩ | hst
      case inl => exact Or.inl ⟨f', Or.inr (FutW.mutLoan' hR'), (BoxSeg.ofSeal hs).toSeg⟩
      case inr => exact Or.inr (hst.mapB (fun hB => .mutLoanInner rfl hB)).ofSeal
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ _ _ f hR
    subst he₀ he₁
    exact Or.inl ⟨f, Or.inr (FutW.resLoan' hR.mutLoan_inv), Or.inl rfl⟩
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ hsub ih hm hlive hnfΑ f hR
    subst he₀ he₁ hm
    rcases hR.mutLoan_inv with rfl | hW
    case inl => exact Or.inl ⟨_, Or.inl rfl, Or.inr (Or.inl hsub)⟩
    case inr => exact ih rfl hlive hnfΑ f hW
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle hnf _ ih hm hlive hnfΑ f hR
    subst he₀ he₁ hm
    obtain ⟨f_in, rfl, hR'⟩ := hR.shrLoan_inv
    have hlR : ∀ γ ∈ (Γ.restrict α).exists, ¬ BC.LftDead (Γ.restrict α).ctx (some γ) :=
      fun γ hγ => hlive γ (restrict_exists_subset Γ α hγ)
    have hnfR : ∀ γ ∈ insert β Α, (Γ.restrict α).NotForbidden γ :=
      nfA_restrict α (nfA_insert hnfΑ hnf.2)
    have nf := BC.ExtLftCtx.notForbidden_ext Γ.ctx
    rcases ih rfl hlR hnfR f_in hR' with ⟨f', hR'', hs⟩ | hst
    case inl =>
      refine Or.inl ⟨.shrLoan β f', hR''.shrLoan, ?_⟩
      rcases hs with rfl | hs | hs
      case inl =>
        refine Or.inr (Or.inr (.shrLoan rfl rfl hle ⟨nf _, nf _⟩ ?_))
        rw [BC.ExtLftCtx.restrict_ext]
        exact BC.ExtSubtype.refl_ext _
      case inr.inl => exact Or.inr (Or.inl (.shrLoan rfl rfl hle hnf hs))
      case inr.inr =>
        refine Or.inr (Or.inr (.shrLoan rfl rfl hle ⟨nf _, nf _⟩ ?_))
        rw [BC.ExtLftCtx.restrict_ext]
        exact hs
    case inr =>
      rcases hst with ⟨X, hX, i, hx, hb⟩ | ⟨ρ', hs, i, hx, hb⟩
      case inl =>
        obtain ⟨i', hx', hb'⟩ := rewrap_first (b := .shrLoan β _)
          (fun a ha hmem => hnf.1 a ha
            (Finset.mem_union_left _ (restrict_exists_subset Γ α (hX hmem))))
          hX hx subset_rfl hle (shr_side hnfΑ) hb (fun hB => .shrLoanInner rfl hB)
        exact Or.inr (Or.inl ⟨X, hX.trans (restrict_exists_subset Γ α), i', hx', hb'⟩)
      case inr =>
        obtain ⟨i', hx', hb'⟩ := rewrap_ext (b := .shrLoan β _) hx shr_side_ext hb
          (fun hB => .shrLoanInner rfl hB)
        refine Or.inr (Or.inr ⟨.shrLoan β ρ', .shrLoan rfl rfl hle ⟨nf _, nf _⟩ ?_, i', hx', hb'⟩)
        rw [BC.ExtLftCtx.restrict_ext]
        exact hs
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hfn hβ hle hnf _ ih hm hlive hnfΑ f hR
    subst he₀ he₁ hm
    obtain ⟨f_in, rfl, hR'⟩ := hR.shrLoan_inv
    have hlR : ∀ γ ∈ (Γ.restrict α).exists, ¬ BC.LftDead (Γ.restrict α).ctx (some γ) :=
      fun γ hγ => hlive γ (restrict_exists_subset Γ α hγ)
    have nf := BC.ExtLftCtx.notForbidden_ext Γ.ctx
    rcases ih rfl hlR (nfA_restrict α hnfΑ) f_in hR' with ⟨f', hR'', hs⟩ | hst
    case inl =>
      refine Or.inl ⟨f', hR'', ?_⟩
      rcases hs with rfl | hs | hs
      case inl =>
        refine Or.inr (Or.inr (.shrLoanSubsumed rfl rfl hfn hβ hle ⟨nf _, nf _⟩ ?_))
        rw [BC.ExtLftCtx.restrict_ext]
        exact BC.ExtSubtype.refl_ext _
      case inr.inl => exact Or.inr (Or.inl (.shrLoanSubsumed rfl rfl hfn hβ hle hnf hs))
      case inr.inr =>
        refine Or.inr (Or.inr (.shrLoanSubsumed rfl rfl hfn hβ hle ⟨nf _, nf _⟩ ?_))
        rw [BC.ExtLftCtx.restrict_ext]
        exact hs
    case inr =>
      rcases hst with ⟨X, hX, i, hx, hb⟩ | ⟨ρ', hs, i, hx, hb⟩
      case inl =>
        obtain ⟨i', hx', hb'⟩ := rewrap_first (β := β)
          (fun a ha hmem => hnf.1 a ha
            (Finset.mem_union_left _ (restrict_exists_subset Γ α (hX hmem))))
          hX hx (Finset.subset_insert _ _) hle
          (Or.inl (Or.inr ⟨β, hβ, hnf.2, .refl rfl⟩)) hb id
        exact Or.inr (Or.inl ⟨X, hX.trans (restrict_exists_subset Γ α), i', hx', hb'⟩)
      case inr =>
        refine Or.inr (Or.inr ⟨ρ', .shrLoanSubsumed rfl rfl hfn hβ hle ⟨nf _, nf _⟩ ?_,
          i, hx, hb⟩)
        rw [BC.ExtLftCtx.restrict_ext]
        exact hs
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hfn hdead _ ih hm hlive hnfΑ f hR
    subst he₀ he₁ hm
    obtain ⟨f_in, rfl, hR'⟩ := hR.shrLoan_inv
    have hlR : ∀ γ ∈ (Γ.restrict α).exists, ¬ BC.LftDead (Γ.restrict α).ctx (some γ) :=
      fun γ hγ => hlive γ (restrict_exists_subset Γ α hγ)
    rcases ih rfl hlR (nfA_restrict α hnfΑ) f_in hR' with ⟨f', hR'', hs⟩ | hst
    case inl =>
      refine Or.inl ⟨f', hR'', ?_⟩
      rcases hs with rfl | hs | hs
      case inl =>
        refine Or.inr (Or.inr (.shrLoanDeadLeft rfl rfl hfn hdead ?_))
        rw [BC.ExtLftCtx.restrict_ext]
        exact BC.ExtSubtype.refl_ext _
      case inr.inl => exact Or.inr (Or.inl (.shrLoanDeadLeft rfl rfl hfn hdead hs))
      case inr.inr =>
        refine Or.inr (Or.inr (.shrLoanDeadLeft rfl rfl hfn hdead ?_))
        rw [BC.ExtLftCtx.restrict_ext]
        exact hs
    case inr =>
      rcases hst with ⟨X, hX, i, hx, hb⟩ | ⟨ρ', hs, i, hx, hb⟩
      case inl =>
        obtain ⟨i', hx', hb'⟩ := rewrap_first (β := α)
          (fun a ha hmem => by
            subst ha
            exact hlive a (restrict_exists_subset Γ _ (hX hmem)) hdead)
          hX hx (Finset.subset_insert _ _) (.refl rfl) (Or.inl (Or.inl hdead)) hb id
        exact Or.inr (Or.inl ⟨X, hX.trans (restrict_exists_subset Γ α), i', hx', hb'⟩)
      case inr =>
        refine Or.inr (Or.inr ⟨ρ', .shrLoanDeadLeft rfl rfl hfn hdead ?_, i, hx, hb⟩)
        rw [BC.ExtLftCtx.restrict_ext]
        exact hs
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hnf _ ih hm hlive hnfΑ f hR
    subst he₀ he₁ hm
    have hlR : ∀ γ ∈ (Γ.restrict α).exists, ¬ BC.LftDead (Γ.restrict α).ctx (some γ) :=
      fun γ hγ => hlive γ (restrict_exists_subset Γ α hγ)
    have hnfR : ∀ γ ∈ insert α Α, (Γ.restrict α).NotForbidden γ :=
      nfA_restrict α (nfA_insert hnfΑ hnf)
    have nf := BC.ExtLftCtx.notForbidden_ext Γ.ctx
    rcases ih rfl hlR hnfR f hR with ⟨f', hR'', hs⟩ | hst
    case inl =>
      refine Or.inl ⟨.shrLoan α f', hR''.shrLoan, ?_⟩
      rcases hs with rfl | hs | hs
      case inl =>
        refine Or.inr (Or.inr (.shrLoanRight rfl rfl (nf _) ?_))
        rw [BC.ExtLftCtx.restrict_ext]
        exact BC.ExtSubtype.refl_ext _
      case inr.inl => exact Or.inr (Or.inl (.shrLoanRight rfl rfl hnf hs))
      case inr.inr =>
        refine Or.inr (Or.inr (.shrLoanRight rfl rfl (nf _) ?_))
        rw [BC.ExtLftCtx.restrict_ext]
        exact hs
    case inr =>
      rcases hst with ⟨X, hX, i, hx, hb⟩ | ⟨ρ', hs, i, hx, hb⟩
      case inl =>
        have hXΓ : X ⊆ Γ.exists := hX.trans (restrict_exists_subset Γ α)
        refine Or.inr (Or.inl ⟨X, hXΓ, ?_⟩)
        rcases hb with rfl | hB
        case inr => exact ⟨true, (xf_true_of hx).change_alpha_inside, Or.inr (.shrLoanInner rfl hB)⟩
        case inl =>
          rcases shr_side (τ := τ') hnfΑ with hgood | hB
          case inr => exact ⟨true, hx.inside_true.change_alpha_inside, Or.inr hB⟩
          case inl =>
            refine ⟨false, hx.change_alpha fun γ hγ => ?_, Or.inl rfl⟩
            rcases Finset.mem_insert.mp hγ with rfl | hγ'
            case inl =>
              rcases hgood with hd | ⟨δ, hδ, hnfδ, hαδ⟩
              case inl => exact Or.inr (Or.inl hd)
              case inr => exact Or.inr (Or.inr (Or.inr ⟨δ, hδ, notForbidden_sub hnfδ hXΓ, hαδ⟩))
            case inr => exact Or.inr (Or.inr (Or.inl hγ'))
      case inr =>
        obtain ⟨i', hx', hb'⟩ := rewrap_ext (b := .shrLoan α _) hx shr_side_ext hb
          (fun hB => .shrLoanInner rfl hB)
        refine Or.inr (Or.inr ⟨.shrLoan α ρ', .shrLoanRight rfl rfl (nf _) ?_, i', hx', hb'⟩)
        rw [BC.ExtLftCtx.restrict_ext]
        exact hs

/-! ### Along a chain -/

section ChainLevel

variable {Δ : TyVarCtx}

/-- The outcome of a chain from a value with a future view: the view follows the chain within the
    same budget, or stops (binding with the chain prefix at most the budget), at `inside = false`
    or while the chain's end holds a blocking loan. Proof-only. -/
def FutChainResult (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Α : BC.LftSet)
    (Y : LftMultiset) (b f : BC.Value) : Prop :=
  (∃ f', FutRel b f' ∧ Chain D Δ (.ext Γ₀) Y Α .regular f f') ∨
    ∃ (Y' : LftMultiset) (X : Finset Lifetime) (ρ' : BC.Value) (i : Bool),
      (∀ γ, Y'.count γ + (if γ ∈ X then 1 else 0) ≤ Y.count γ) ∧
      Chain D Δ (.ext Γ₀) Y' Α .regular f ρ' ∧
      BC.ExtForgettable D Δ.toBC ⟨Γ₀, X, ∅⟩ none Α i ρ' ∧ (i = false ∨ FalseBlock Γ₀ Α b)

private theorem FutRel.chain_aux {Γ₀ : BC.LftCtx} {Α : BC.LftSet} {a f : BC.Value}
    (hR : FutRel a f) :
    ∀ (n : Nat) (τs : Fin (n + 1) → BC.Value) (Xs : Fin n → Finset Lifetime) (Y : LftMultiset),
      τs 0 = a →
      (∀ γ, (Finset.univ.filter (fun i => γ ∈ Xs i)).card ≤ Y.count γ) →
      (∀ i, ∀ γ ∈ Xs i, ¬ BC.LftDead Γ₀ (some γ)) →
      (∀ i, ∀ γ ∈ Α, ∀ a, γ = some a → a ∉ Xs i) →
      (∀ i, BC.ExtSubtype D Δ.toBC
        ((BC.ExtLftCtx.ext Γ₀).withExists ((BC.ExtLftCtx.ext Γ₀).exists ∪ Xs i)) Α .regular
        (τs i.castSucc) (τs i.succ)) →
      FutChainResult D Δ Γ₀ Α Y (τs (Fin.last n)) f := by
  intro n
  induction n with
  | zero =>
    intro τs Xs Y h0 _ _ _ _
    have e : τs (Fin.last 0) = τs 0 := rfl
    rw [e, h0]
    exact Or.inl ⟨f, hR, Chain.refl f⟩
  | succ n ih =>
    intro τs Xs Y h0 hY hlive hnfΑ hsteps
    let Ypre : LftMultiset :=
      ⟨fun γ => (Finset.univ.filter (fun i : Fin n => γ ∈ Xs i.castSucc)).card⟩
    have hYpre : ∀ γ, Ypre.count γ + (if γ ∈ Xs (Fin.last n) then 1 else 0) ≤ Y.count γ := by
      intro γ
      have h := hY γ
      rw [LftMultiset.card_filter_castSucc] at h
      exact h
    have hpre := ih (fun i => τs i.castSucc) (fun i => Xs i.castSucc) Ypre h0 (fun _ => le_rfl)
      (fun i => hlive i.castSucc) (fun i => hnfΑ i.castSucc) (fun i => hsteps i.castSucc)
    have hlast := hsteps (Fin.last n)
    rw [extCtx_withExists] at hlast
    have elast : τs (Fin.last (n + 1)) = τs (Fin.last n).succ := by rw [Fin.succ_last]
    rw [elast]
    have hnfL : ∀ γ ∈ Α, (⟨Γ₀, Xs (Fin.last n), ∅⟩ : BC.ExtLftCtx).NotForbidden γ := by
      intro γ hγ a ha hmem
      simp only [BC.ExtLftCtx.forbidden, Finset.union_empty] at hmem
      exact hnfΑ (Fin.last n) γ hγ a ha hmem
    rcases hpre with ⟨f₁, hR₁, hc⟩ | ⟨Y', X, ρ', i, hb, hc, hx, hB⟩
    case inr =>
      refine Or.inr ⟨Y', X, ρ', i, fun γ => ?_, hc, hx,
        hB.imp_right fun hB => hlast.falseBlock (by simp [BC.ExtSubtypeMode.IsShared]) hB⟩
      have h₁ := hb γ
      have h₂ := hYpre γ
      omega
    case inl =>
      have hstep : FutStepResult D Δ.toBC Γ₀ ⟨Γ₀, Xs (Fin.last n), ∅⟩ Α
          (τs (Fin.last n).succ) f₁ := by
        rcases hR₁ with he | hW
        case inl =>
          rw [← he]
          exact Or.inl ⟨_, Or.inl rfl, Or.inr (Or.inl hlast)⟩
        case inr => exact FutW.step hlast rfl rfl (hlive (Fin.last n)) hnfL hW
      rcases hstep with ⟨f₂, hR₂, hs⟩ | ⟨X, hX, i, hx, hB⟩ | ⟨ρ₂, hs, i, hx, hB⟩
      case inl =>
        refine Or.inl ⟨f₂, hR₂, ?_⟩
        rcases hs with rfl | hs | hs
        case inl =>
          exact hc.mono_budget (fun γ => (Nat.le_add_right _ _).trans (hYpre γ))
        case inr.inl =>
          refine hc.snoc_bind (X := Xs (Fin.last n)) ?_ hYpre
          rw [extCtx_withExists]
          exact hs
        case inr.inr =>
          exact (hc.snoc hs).mono_budget (fun γ => (Nat.le_add_right _ _).trans (hYpre γ))
      case inr.inl =>
        refine Or.inr ⟨Ypre, X, f₁, i, fun γ => ?_, hc, hx, hB⟩
        have h₂ := hYpre γ
        by_cases hγ : γ ∈ X
        case pos =>
          have hγ' : γ ∈ Xs (Fin.last n) := hX hγ
          simp only [hγ, hγ', if_true] at h₂ ⊢
          exact h₂
        case neg =>
          simp only [hγ, if_false]
          omega
      case inr.inr =>
        refine Or.inr ⟨Ypre, ∅, ρ₂, i, fun γ => ?_, hc.snoc hs, hx, hB⟩
        have h₂ := hYpre γ
        simp only [Finset.notMem_empty, if_false]
        omega

/-- **A chain from a value with a future view**, whose bindable lifetimes are not dead and avoid
    the enclosing shared-loan lifetimes. -/
theorem FutRel.chain {Γ₀ : BC.LftCtx} {Α : BC.LftSet} {Y : LftMultiset}
    {a b f : BC.Value} (h : Chain D Δ (.ext Γ₀) Y Α .regular a b)
    (hlive : ∀ γ, 0 < Y.count γ → ¬ BC.LftDead Γ₀ (some γ))
    (hΑY : ∀ γ ∈ Α, ∀ a, γ = some a → ¬ 0 < Y.count a) (hR : FutRel a f) :
    FutChainResult D Δ Γ₀ Α Y b f := by
  obtain ⟨n, τs, Xs, h0, hn, hX, hsteps⟩ := h
  rw [← hn]
  exact FutRel.chain_aux hR n τs Xs Y h0 hX
    (fun i γ hγ => hlive γ (LftMultiset.Covers.bounds hX i γ hγ))
    (fun i γ hγ a ha hmem => hΑY γ hγ a ha (LftMultiset.Covers.bounds hX i a hmem)) hsteps

private theorem fut_count_finset_val (X : Finset Lifetime) (γ : Lifetime) :
    X.val.count γ = if γ ∈ X then 1 else 0 := by
  by_cases hγ : γ ∈ X
  case pos =>
    rw [if_pos hγ]
    exact Multiset.count_eq_one_of_mem X.nodup hγ
  case neg =>
    rw [if_neg hγ]
    exact Multiset.count_eq_zero.mpr hγ

/-- **The future part of the `chain_forget` decomposition at a reserved loan**: a `chain_forget` of
    `resLoan(α, τ_p, τ_c, β, τ_f)` in `ext(Γ₀)` gives one of its future view `mutLoan(β, τ_f)` (the
    last premise of Forgettable-ReservedLoan) at the same `inside`, at the same `μ^?`, or at
    `μ^? = ∅` when the chain stops, provided the budget binds no dead lifetime and no enclosing
    shared-loan lifetime. -/
theorem chainForget.resLoan_future {Γ₀ : BC.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y : Multiset Lifetime} {inside : Bool} {α β : Option BC.LftVar} {τ_p τ_c τ_f : BC.Value}
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside (.resLoan α τ_p τ_c β τ_f))
    (hlive : ∀ γ ∈ Y, ¬ BC.LftDead Γ₀ (some γ))
    (hΑY : ∀ γ ∈ Α, ∀ a, γ = some a → a ∉ Y) :
    chainForget D Δ (.ext Γ₀) μ Α Y inside (.mutLoan β τ_f) ∨
      chainForget D Δ (.ext Γ₀) none Α Y inside (.mutLoan β τ_f) := by
  obtain ⟨Y₁, X, τ', hle, _, hc, hxf⟩ := h
  have hY₁ : Y₁ ≤ Y := le_trans (Multiset.le_add_right _ _) hle
  have hlive₁ : ∀ γ, 0 < (LftMultiset.ofMultiset Y₁).count γ → ¬ BC.LftDead Γ₀ (some γ) :=
    fun γ hγ => hlive γ (Multiset.mem_of_le hY₁ (Multiset.count_pos.mp hγ))
  have hΑY₁ : ∀ γ ∈ Α, ∀ a, γ = some a → ¬ 0 < (LftMultiset.ofMultiset Y₁).count a :=
    fun γ hγ a ha hpos => hΑY γ hγ a ha (Multiset.mem_of_le hY₁ (Multiset.count_pos.mp hpos))
  rw [extCtx_withExists] at hxf
  rcases FutRel.chain hc hlive₁ hΑY₁ (Or.inr (.core rfl rfl)) with
    ⟨f, hR, hc'⟩ | ⟨Y', X', ρ', i, hb, hc', hx, hB⟩
  case inl =>
    obtain ⟨X', hX', hx'⟩ : ∃ X' ⊆ X, BC.ExtForgettable D Δ.toBC ⟨Γ₀, X', ∅⟩ μ Α inside f := by
      rcases hR with rfl | hW
      case inl => exact ⟨X, subset_rfl, hxf⟩
      case inr => exact hW.xf rfl hxf
    refine Or.inl ⟨Y₁, X', f, le_trans (Multiset.add_le_add_iff_left.mpr
      (Finset.val_le_iff.mpr hX')) hle, by simp [BC.ExtLftCtx.ext], hc', ?_⟩
    rw [extCtx_withExists]
    exact hx'
  case inr =>
    have hx' : BC.ExtForgettable D Δ.toBC ⟨Γ₀, X', ∅⟩ none Α inside ρ' := by
      cases inside with
      | true => exact xf_true_of hx
      | false =>
        rcases hB with rfl | hB
        case inl => exact hx
        case inr => exact absurd hB (hxf.not_falseBlock rfl)
    refine Or.inr ⟨Y₁ - X'.val, X', ρ', ?_, by simp [BC.ExtLftCtx.ext], ?_, ?_⟩
    · rw [Multiset.le_iff_count]
      intro γ
      have h₁ := hb γ
      have h₂ := Multiset.le_iff_count.mp hle γ
      rw [Multiset.count_add, Multiset.count_sub, fut_count_finset_val]
      rw [Multiset.count_add, fut_count_finset_val] at h₂
      change Y'.count γ + _ ≤ Y₁.count γ at h₁
      generalize (if γ ∈ X' then 1 else 0) = c at h₁ ⊢
      generalize (if γ ∈ X then 1 else 0) = d at h₂
      omega
    · refine hc'.mono_budget (fun γ => ?_)
      have h₁ := hb γ
      change Y'.count γ ≤ (Y₁ - X'.val).count γ
      change Y'.count γ + _ ≤ Y₁.count γ at h₁
      rw [Multiset.count_sub, fut_count_finset_val]
      omega
    · rw [extCtx_withExists]
      exact hx'

/-- `chainForget.resLoan_future` without residual (`chainForget.none_mu`: no lifetime of the
    budget below `μ^?`). -/
theorem chainForget.resLoan_future_mu (hD : D.WellFormed) {Γ₀ : BC.LftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {α β : Option BC.LftVar} {τ_p τ_c τ_f : BC.Value}
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside (.resLoan α τ_p τ_c β τ_f))
    (hlive : ∀ γ ∈ Y, ¬ BC.LftDead Γ₀ (some γ))
    (hΑY : ∀ γ ∈ Α, ∀ a, γ = some a → a ∉ Y)
    (hw : (BC.Value.mutLoan β τ_f).WellFormed D Δ.toBC)
    (hnb : ∀ x ∈ Y, ¬ BC.LftLe Γ₀ (some x) μ) :
    chainForget D Δ (.ext Γ₀) μ Α Y inside (.mutLoan β τ_f) := by
  rcases h.resLoan_future hlive hΑY with h | h
  case inl => exact h
  case inr => exact h.none_mu hD hw hnb

end ChainLevel

end BorrowCheck.LLBCA

end
