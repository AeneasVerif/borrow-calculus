module

public import BorrowCheck.BC.Proofs.ExtMutLoanLower

@[expose] public section

/-!
# Lowering loan lifetimes along extended steps

Lean-only: `Value.LoanLower τ' τ` holds when `τ'` is `τ` with the lifetime of some mutable or
reserved loans (`mutl(β, σ)`, the mutable part `β` of `resl(α, τ_p, τ_c, β, τ_f)`) replaced
by `∅`, below loan contents (mutable, shared and reserved futures). An extended step from `τ`
gives one from any such `τ'`, to a lowered target (`ExtSubtype.loanLower`): the rules reading
a loan lifetime only ask it to be below another one, dead, or not forbidden, which `∅` is;
the rules that copy the source loan into the target (ExtSubtype-Refl,
ExtSubtype-ReservedLoan-Dead-Right, ExtSubtype-Shared-ReservedLoan-Activate, the `-Right`
rules wrapping the source) lower the target too. Unlike `ExtSubtype.mutLoan_lower_none`,
which keeps the target, no hypothesis on the loan contents is needed. Forgettability goes down
likewise (`ExtForgettable.loanLower`).
-/

namespace BorrowCheck.BC

/-- Lean-only: `τ'` is `τ` with some loan lifetimes lowered to `∅`. Proof-only. -/
inductive Value.LoanLower : Value → Value → Prop where
  | refl : ∀ {τ' τ : Value}, τ' = τ → Value.LoanLower τ' τ
  | mutLoan : ∀ {τ' τ σ' σ : Value} {β' β : Option Lifetime},
      τ' = .mutLoan β' σ' → τ = .mutLoan β σ → (β' = none ∨ β' = β) →
      Value.LoanLower σ' σ → Value.LoanLower τ' τ
  | shrLoan : ∀ {τ' τ σ' σ : Value} {α : Option Lifetime},
      τ' = .shrLoan α σ' → τ = .shrLoan α σ → Value.LoanLower σ' σ → Value.LoanLower τ' τ
  | resLoan : ∀ {τ' τ τ_p τ_c τ'_f τ_f : Value} {α β' β : Option Lifetime},
      τ' = .resLoan α τ_p τ_c β' τ'_f → τ = .resLoan α τ_p τ_c β τ_f →
      (β' = none ∨ β' = β) → Value.LoanLower τ'_f τ_f → Value.LoanLower τ' τ

/-- Lean-only: the head constructors `Value.LoanLower` may change. Proof-only. -/
def Value.IsLowerable : Value → Bool
  | .mutLoan .. => true
  | .shrLoan .. => true
  | .resLoan .. => true
  | _ => false

namespace Value.LoanLower

theorem eq_of_not {τ' τ : Value} (h : Value.LoanLower τ' τ) (hn : τ.IsLowerable = false) :
    τ' = τ := by
  cases h with
  | refl he => exact he
  | mutLoan _ hτ _ _ =>
    subst hτ
    cases hn
  | shrLoan _ hτ _ =>
    subst hτ
    cases hn
  | resLoan _ hτ _ _ =>
    subst hτ
    cases hn

private theorem lftVar_closedIn_ofOpt (A : List Nat) (β : Option Lifetime) :
    LftVar.ClosedIn A (LftVar.ofOpt β) := by
  cases β with
  | none => simp [LftVar.ClosedIn, LftVar.ofOpt]
  | some b => simp [LftVar.ClosedIn, LftVar.ofOpt]

private theorem freeLifetimes_lower {β' β : Option Lifetime} (h : β' = none ∨ β' = β)
    {γ : Lifetime} (hγ : γ ∈ LftVar.freeLifetimes (LftVar.ofOpt β')) :
    γ ∈ LftVar.freeLifetimes (LftVar.ofOpt β) := by
  rcases h with rfl | rfl
  · simp [LftVar.freeLifetimes, LftVar.ofOpt, LftVar.toFree?] at hγ
  · exact hγ

/-- The syntactic facts: same shape, closedness and lifetimes go down. -/
theorem props {τ' τ : Value} (h : Value.LoanLower τ' τ) :
    τ'.shape = τ.shape ∧ (∀ A, τ.ClosedIn A → τ'.ClosedIn A) ∧
      (∀ γ ∈ τ'.lifetimes, γ ∈ τ.lifetimes) := by
  induction h with
  | refl he =>
    subst he
    exact ⟨rfl, fun _ h => h, fun _ h => h⟩
  | mutLoan he' he hβ _ ih =>
    subst he' he
    refine ⟨by simpa only [Value.shape] using ih.1, fun A hc => ?_, fun γ hγ => ?_⟩
    · simp only [Value.ClosedIn, LftVar.monadLift_eq_ofOpt] at hc ⊢
      exact ⟨lftVar_closedIn_ofOpt A _, ih.2.1 A hc.2⟩
    · simp only [Value.lifetimes, Finset.mem_union, LftVar.monadLift_eq_ofOpt] at hγ ⊢
      rcases hγ with hγ | hγ
      · exact Or.inl (freeLifetimes_lower hβ hγ)
      · exact Or.inr (ih.2.2 γ hγ)
  | shrLoan he' he _ ih =>
    subst he' he
    refine ⟨by simpa only [Value.shape] using ih.1, fun A hc => ?_, fun γ hγ => ?_⟩
    · simp only [Value.ClosedIn] at hc ⊢
      exact ⟨hc.1, ih.2.1 A hc.2⟩
    · simp only [Value.lifetimes, Finset.mem_union] at hγ ⊢
      rcases hγ with hγ | hγ
      · exact Or.inl hγ
      · exact Or.inr (ih.2.2 γ hγ)
  | resLoan he' he hβ _ ih =>
    subst he' he
    refine ⟨by simp only [Value.shape], fun A hc => ?_, fun γ hγ => ?_⟩
    · simp only [Value.ClosedIn, LftVar.monadLift_eq_ofOpt] at hc ⊢
      exact ⟨hc.1, hc.2.1, hc.2.2.1, lftVar_closedIn_ofOpt A _, ih.2.1 A hc.2.2.2.2⟩
    · simp only [Value.lifetimes, Finset.mem_union, LftVar.monadLift_eq_ofOpt] at hγ ⊢
      rcases hγ with (((hγ | hγ) | hγ) | hγ) | hγ
      · exact Or.inl (Or.inl (Or.inl (Or.inl hγ)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hγ)))
      · exact Or.inl (Or.inl (Or.inr hγ))
      · exact Or.inl (Or.inr (freeLifetimes_lower hβ hγ))
      · exact Or.inr (ih.2.2 γ hγ)

theorem closed {τ' τ : Value} (h : Value.LoanLower τ' τ) (hc : τ.Closed) : τ'.Closed :=
  h.props.2.1 [] hc

theorem noForbidden {τ' τ : Value} (h : Value.LoanLower τ' τ) {Γ : ExtLftCtx}
    (hnf : Γ.NoForbidden τ) : Γ.NoForbidden τ' := by
  unfold ExtLftCtx.NoForbidden at hnf ⊢
  refine Finset.eq_empty_of_forall_notMem fun γ hγ => ?_
  have hm : γ ∈ τ.lifetimes ∩ Γ.forbidden :=
    Finset.mem_inter.mpr ⟨h.props.2.2 γ (Finset.mem_inter.mp hγ).1, (Finset.mem_inter.mp hγ).2⟩
  rw [hnf] at hm
  exact Finset.notMem_empty _ hm

/-- Well-formedness goes down; the compatibility conjuncts of a reserved loan through
    `Compat.ofShapeRec` (lowering keeps shapes). -/
theorem wellFormedL {D : DeclCtx} {Δ : TyVarCtx} {τ' τ : Value} (h : Value.LoanLower τ' τ)
    (hw : τ.WellFormedL D Δ) (hc : τ.Closed) : τ'.WellFormedL D Δ := by
  induction h with
  | refl he =>
    subst he
    exact hw
  | mutLoan he' he _ _ ih =>
    subst he' he
    rw [Value.WellFormedL] at hw ⊢
    exact ih hw hc.2
  | shrLoan he' he _ ih =>
    subst he' he
    rw [Value.WellFormedL] at hw ⊢
    exact ih hw hc.2
  | resLoan he' he _ hl ih =>
    subst he' he
    rw [Value.WellFormedL] at hw ⊢
    have hcf : Value.Closed _ := hc.2.2.2.2
    have hwf' := ih hw.2.2.2.2 hcf
    have hcomp : Compat D _ _ :=
      Compat.ofShapeRec hw.2.2.2.2 hwf' hcf (hl.closed hcf) hl.props.1.symm
    exact ⟨hw.1, hw.2.1.trans hcomp, hw.2.2.1, hw.2.2.2.1, hwf'⟩

/-- A lowered well-formed closed type is compatible with the original. -/
theorem compat {D : DeclCtx} {Δ : TyVarCtx} {τ' τ : Value} (h : Value.LoanLower τ' τ)
    (hw : τ.WellFormedL D Δ) (hc : τ.Closed) : Compat D τ τ' :=
  Compat.ofShapeRec (Δ := Δ) hw (h.wellFormedL hw hc) hc (h.closed hc) h.props.1.symm

end Value.LoanLower

private theorem lower_lftLe {Γ : LftCtx} {β' β γ : Option Lifetime} (h : β' = none ∨ β' = β)
    (hle : LftLe Γ β γ) : LftLe Γ β' γ := by
  rcases h with rfl | rfl
  · exact .deadLe .empty
  · exact hle

private theorem lower_notForbidden {Γ : ExtLftCtx} {β' β : Option Lifetime}
    (h : β' = none ∨ β' = β) (hnf : Γ.NotForbidden β) : Γ.NotForbidden β' := by
  rcases h with rfl | rfl
  · exact fun _ h => by cases h
  · exact hnf

private theorem lower_dead {Γ : LftCtx} {β' β : Option Lifetime} (h : β' = none ∨ β' = β)
    (hd : LftDead Γ β) : LftDead Γ β' := by
  rcases h with rfl | rfl
  · exact .empty
  · exact hd

private theorem wfl_mutLoan {D : DeclCtx} {Δ : TyVarCtx} {β : Option LftVar} {σ : Value}
    (hw : (Value.mutLoan β σ).WellFormedL D Δ) : σ.WellFormedL D Δ := by
  rw [Value.WellFormedL] at hw
  exact hw

private theorem wfl_shrLoan {D : DeclCtx} {Δ : TyVarCtx} {β : Option LftVar} {σ : Value}
    (hw : (Value.shrLoan β σ).WellFormedL D Δ) : σ.WellFormedL D Δ := by
  rw [Value.WellFormedL] at hw
  exact hw

private theorem wfl_resLoan {D : DeclCtx} {Δ : TyVarCtx} {α β : Option LftVar}
    {τ_p τ_c τ_f : Value} (hw : (Value.resLoan α τ_p τ_c β τ_f).WellFormedL D Δ) :
    τ_f.WellFormedL D Δ := by
  rw [Value.WellFormedL] at hw
  exact hw.2.2.2.2

private theorem closed_mutLoan {β : Option LftVar} {σ : Value}
    (hc : (Value.mutLoan β σ).Closed) : σ.Closed := hc.2

private theorem closed_shrLoan {β : Option LftVar} {σ : Value}
    (hc : (Value.shrLoan β σ).Closed) : σ.Closed := hc.2

private theorem closed_resLoan {α β : Option LftVar} {τ_p τ_c τ_f : Value}
    (hc : (Value.resLoan α τ_p τ_c β τ_f).Closed) : τ_f.Closed := hc.2.2.2.2

private theorem lowerTriv {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ₀' τ τ₁ : Value} (hder : ExtSubtype D Δ Γ Α m τ τ₁)
    (hlow : Value.LoanLower τ₀' τ) (hn : τ.IsLowerable = false) :
    ∃ τ₁', Value.LoanLower τ₁' τ₁ ∧ ExtSubtype D Δ Γ Α m τ₀' τ₁' :=
  ⟨τ₁, .refl rfl, (hlow.eq_of_not hn) ▸ hder⟩

private theorem lowerTrivF {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {μ : Option Lifetime}
    {Α : LftSet} {inside : Bool} {τ' τ : Value} (hder : ExtForgettable D Δ Γ μ Α inside τ)
    (hlow : Value.LoanLower τ' τ) (hn : τ.IsLowerable = false) :
    ExtForgettable D Δ Γ μ Α inside τ' :=
  (hlow.eq_of_not hn) ▸ hder

/-- **Lowering loan lifetimes along an extended step** (Lean-only): an extended step from a
    well-formed closed `τ` gives one from any `τ'` with lowered loan lifetimes, to a lowered
    target; and forgettability goes down. -/
theorem ExtSubtype.loanLower_both {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    (∀ {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ₁ : Value},
      ExtSubtype D Δ Γ Α m τ τ₁ → ∀ τ₀', Value.LoanLower τ₀' τ → τ.WellFormedL D Δ →
        τ.Closed → ∃ τ₁', Value.LoanLower τ₁' τ₁ ∧ ExtSubtype D Δ Γ Α m τ₀' τ₁') ∧
    (∀ {Γ : ExtLftCtx} {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value},
      ExtForgettable D Δ Γ μ Α inside τ → ∀ τ', Value.LoanLower τ' τ →
        ExtForgettable D Δ Γ μ Α inside τ') := by
  have key : (∀ {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ₁ : Value}
      (_ : ExtSubtype D Δ Γ Α m τ τ₁), ExtSubtype D Δ Γ Α m τ τ₁ → ∀ τ₀',
        Value.LoanLower τ₀' τ → τ.WellFormedL D Δ → τ.Closed →
          ∃ τ₁', Value.LoanLower τ₁' τ₁ ∧ ExtSubtype D Δ Γ Α m τ₀' τ₁') ∧
      (∀ {Γ : ExtLftCtx} {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
        (_ : ExtForgettable D Δ Γ μ Α inside τ), ExtForgettable D Δ Γ μ Α inside τ →
          ∀ τ', Value.LoanLower τ' τ → ExtForgettable D Δ Γ μ Α inside τ') := by
    refine ⟨@ExtSubtype.recAll D Δ
      (fun Γ Α m τ τ₁ _ => ExtSubtype D Δ Γ Α m τ τ₁ → ∀ τ₀', Value.LoanLower τ₀' τ →
      τ.WellFormedL D Δ → τ.Closed → ∃ τ₁', Value.LoanLower τ₁' τ₁ ∧
        ExtSubtype D Δ Γ Α m τ₀' τ₁')
      (fun _ _ _ _ _ _ => True)
      (fun Γ μ Α inside τ _ => ExtForgettable D Δ Γ μ Α inside τ → ∀ τ', Value.LoanLower τ' τ →
        ExtForgettable D Δ Γ μ Α inside τ')
      ?refl ?literalValue ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
      ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
      ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
      ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
      ?sharedShrLoanLeft ?sharedBot ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?mutBorrowExists ?sharedMutLoanExists ?sharedResLoanExists ?sharedResBorrowExists
      ?sharedAdtStructView ?sharedConsAdtView ?covariant ?contravariant ?invariant ?fVar ?fBox
      ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow ?fResBorrow
      ?fResLoan ?fAdt ?fCons ?fConsExists ?fStruct ?fSymbolic ?fIfThenElse,
      @ExtForgettable.recAll D Δ
      (fun Γ Α m τ τ₁ _ => ExtSubtype D Δ Γ Α m τ τ₁ → ∀ τ₀', Value.LoanLower τ₀' τ →
      τ.WellFormedL D Δ → τ.Closed → ∃ τ₁', Value.LoanLower τ₁' τ₁ ∧
        ExtSubtype D Δ Γ Α m τ₀' τ₁')
      (fun _ _ _ _ _ _ => True)
      (fun Γ μ Α inside τ _ => ExtForgettable D Δ Γ μ Α inside τ → ∀ τ', Value.LoanLower τ' τ →
        ExtForgettable D Δ Γ μ Α inside τ')
      ?refl ?literalValue ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
      ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
      ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
      ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
      ?sharedShrLoanLeft ?sharedBot ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?mutBorrowExists ?sharedMutLoanExists ?sharedResLoanExists ?sharedResBorrowExists
      ?sharedAdtStructView ?sharedConsAdtView ?covariant ?contravariant ?invariant ?fVar ?fBox
      ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow ?fResBorrow
      ?fResLoan ?fAdt ?fCons ?fConsExists ?fStruct ?fSymbolic ?fIfThenElse⟩
    case refl =>
      intros
      rename_i he₀ he₁ hnf hder τ₀' hlow _ _
      subst he₀ he₁
      exact ⟨τ₀', hlow, .refl rfl rfl (hlow.noForbidden hnf)⟩
    case literalValue =>
      intros
      rename_i hder τ₀' hlow _ _
      subst_vars
      exact lowerTriv hder hlow rfl
    case transRule =>
      intros
      rename_i h₀₁ h₁₂ ih₀₁ ih₁₂ _ τ₀' hlow hw hc
      obtain ⟨v₁', hl₁, hs₁⟩ := ih₀₁ h₀₁ τ₀' hlow hw hc
      obtain ⟨v₂', hl₂, hs₂⟩ := ih₁₂ h₁₂ v₁' hl₁ ((h₀₁.wellFormedL_iff hD hc).mp hw)
        ((h₀₁.closed_iff hD).mp hc)
      exact ⟨v₂', hl₂, .transRule hs₁ hs₂⟩
    case mutBorrow =>
      intros
      rename_i hder τ₀' hlow _ _
      subst_vars
      exact lowerTriv hder hlow rfl
    case shrBorrow =>
      intros
      rename_i hder τ₀' hlow _ _
      subst_vars
      exact lowerTriv hder hlow rfl
    case mutLoan =>
      intros
      rename_i he₀ he₁ hle hnf hsub ih hder τ₀' hlow hw hc
      subst he₀ he₁
      cases hlow with
      | refl he =>
        subst he
        exact ⟨_, .refl rfl, hder⟩
      | mutLoan he' he hβ hσ =>
        subst he'
        injection he with hβe hσe
        simp only [LftVar.monadLift_inj] at hβe
        subst hβe hσe
        obtain ⟨τ'', hl, hs⟩ := ih hsub _ hσ (wfl_mutLoan hw) (closed_mutLoan hc)
        exact ⟨_, .mutLoan rfl rfl (Or.inr rfl) hl,
          .mutLoan rfl rfl (lower_lftLe hβ hle) ⟨lower_notForbidden hβ hnf.1, hnf.2⟩ hs⟩
      | shrLoan _ he _ => cases he
      | resLoan _ he _ _ => cases he
    case resBorrow =>
      intros
      rename_i hder τ₀' hlow _ _
      subst_vars
      exact lowerTriv hder hlow rfl
    case resBorrowActivate =>
      intros
      rename_i hder τ₀' hlow _ _
      subst_vars
      exact lowerTriv hder hlow rfl
    case resBorrowRight =>
      intros
      rename_i hder τ₀' hlow _ _
      subst_vars
      exact lowerTriv hder hlow rfl
    case resLoan =>
      intros
      rename_i he₀ he₁ hge hle hnf hp hcc hf _ _ ihf hder τ₀' hlow hw hc
      subst he₀ he₁
      cases hlow with
      | refl he =>
        subst he
        exact ⟨_, .refl rfl, hder⟩
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ => cases he
      | resLoan he' he hβ hσ =>
        subst he'
        injection he with hαe hpe hce hβe hfe
        simp only [LftVar.monadLift_inj] at hαe hβe
        subst hαe hpe hce hβe hfe
        obtain ⟨τ'', hl, hs⟩ := ihf hf _ hσ (wfl_resLoan hw) (closed_resLoan hc)
        exact ⟨_, .resLoan rfl rfl (Or.inr rfl) hl,
          .resLoan rfl rfl hge (lower_lftLe hβ hle)
            ⟨hnf.1, hnf.2.1, lower_notForbidden hβ hnf.2.2.1, hnf.2.2.2⟩ hp hcc hs⟩
    case resLoanActivate =>
      intros
      rename_i he₀ he₁ hne hdα hle hnf hcomp hF hf _ ihf hder τ₀' hlow hw hc
      subst he₀ he₁
      cases hlow with
      | refl he =>
        subst he
        exact ⟨_, .refl rfl, hder⟩
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ => cases he
      | resLoan he' he hβ hσ =>
        subst he'
        injection he with hαe hpe hce hβe hfe
        simp only [LftVar.monadLift_inj] at hαe hβe
        subst hαe hpe hce hβe hfe
        obtain ⟨τ'', hl, hs⟩ := ihf hf _ hσ (wfl_resLoan hw) (closed_resLoan hc)
        exact ⟨_, .mutLoan rfl rfl (Or.inr rfl) hl,
          .resLoanActivate rfl rfl hne hdα (lower_lftLe hβ hle)
            ⟨lower_notForbidden hβ hnf.1, hnf.2⟩
            (hcomp.trans (hσ.compat (wfl_resLoan hw) (closed_resLoan hc))) hF hs⟩
    case resLoanDeadRight =>
      intros
      rename_i he₀ he₁ hne hdα hnfβ hnfp hnfc hc₁ hc₂ hder τ₀' hlow hw hc
      subst he₀ he₁
      cases hlow with
      | refl he =>
        subst he
        exact ⟨_, .refl rfl, hder⟩
      | mutLoan he' he hβ hσ =>
        subst he'
        injection he with hβe hσe
        simp only [LftVar.monadLift_inj] at hβe
        subst hβe hσe
        exact ⟨_, .resLoan rfl rfl hβ hσ,
          .resLoanDeadRight rfl rfl hne hdα (lower_notForbidden hβ hnfβ) hnfp hnfc hc₁
            (hc₂.trans (hσ.compat (wfl_mutLoan hw) (closed_mutLoan hc)))⟩
      | shrLoan _ he _ => cases he
      | resLoan _ he _ _ => cases he
    case shrLoan =>
      intros
      rename_i he₀ he₁ hle hnf hsub ih hder τ₀' hlow hw hc
      subst he₀ he₁
      cases hlow with
      | refl he =>
        subst he
        exact ⟨_, .refl rfl, hder⟩
      | mutLoan _ he _ _ => cases he
      | resLoan _ he _ _ => cases he
      | shrLoan he' he hσ =>
        subst he'
        injection he with hαe hσe
        simp only [LftVar.monadLift_inj] at hαe
        subst hαe hσe
        obtain ⟨τ'', hl, hs⟩ := ih hsub _ hσ (wfl_shrLoan hw) (closed_shrLoan hc)
        exact ⟨_, .shrLoan rfl rfl hl, .shrLoan rfl rfl hle hnf hs⟩
    case shrLoanSubsumed =>
      intros
      rename_i he₀ he₁ hne hβ hle hnf hsub ih hder τ₀' hlow hw hc
      subst he₀ he₁
      cases hlow with
      | refl he =>
        subst he
        exact ⟨_, .refl rfl, hder⟩
      | mutLoan _ he _ _ => cases he
      | resLoan _ he _ _ => cases he
      | shrLoan he' he hσ =>
        subst he'
        injection he with hαe hσe
        simp only [LftVar.monadLift_inj] at hαe
        subst hαe hσe
        obtain ⟨τ'', hl, hs⟩ := ih hsub _ hσ (wfl_shrLoan hw) (closed_shrLoan hc)
        exact ⟨τ'', hl, .shrLoanSubsumed rfl rfl hne hβ hle hnf hs⟩
    case box =>
      intros
      rename_i hder τ₀' hlow _ _
      subst_vars
      exact lowerTriv hder hlow rfl
    case bot =>
      intros
      rename_i he₀ he₁ hF hcb hfn ihF _ τ₀' hlow hw hc
      subst he₀ he₁
      refine ⟨_, .refl rfl, .bot rfl rfl (ihF hF τ₀' hlow) (hcb.trans (hlow.compat hw hc)) ?_⟩
      intro hm
      obtain ⟨τb, hτb⟩ := hfn hm
      subst hτb
      exact ⟨τb, hlow.eq_of_not rfl⟩
    case mutLoanDeadLeft =>
      intros
      rename_i he₀ he₁ hne hd hsub ih hder τ₀' hlow hw hc
      subst he₀ he₁
      cases hlow with
      | refl he =>
        subst he
        exact ⟨_, .refl rfl, hder⟩
      | mutLoan he' he hβ hσ =>
        subst he'
        injection he with hβe hσe
        simp only [LftVar.monadLift_inj] at hβe
        subst hβe hσe
        obtain ⟨τ'', hl, hs⟩ := ih hsub _ hσ (wfl_mutLoan hw) (closed_mutLoan hc)
        exact ⟨τ'', hl, .mutLoanDeadLeft rfl rfl hne (lower_dead hβ hd) hs⟩
      | shrLoan _ he _ => cases he
      | resLoan _ he _ _ => cases he
    case shrLoanDeadLeft =>
      intros
      rename_i he₀ he₁ hne hd hsub ih hder τ₀' hlow hw hc
      subst he₀ he₁
      cases hlow with
      | refl he =>
        subst he
        exact ⟨_, .refl rfl, hder⟩
      | mutLoan _ he _ _ => cases he
      | resLoan _ he _ _ => cases he
      | shrLoan he' he hσ =>
        subst he'
        injection he with hαe hσe
        simp only [LftVar.monadLift_inj] at hαe
        subst hαe hσe
        obtain ⟨τ'', hl, hs⟩ := ih hsub _ hσ (wfl_shrLoan hw) (closed_shrLoan hc)
        exact ⟨τ'', hl, .shrLoanDeadLeft rfl rfl hne hd hs⟩
    case mutLoanRight =>
      intros
      rename_i he₀ he₁ hne hnf hsub hF ih ihF _ τ₀' hlow hw hc
      subst he₀ he₁
      obtain ⟨τ'', hl, hs⟩ := ih hsub τ₀' hlow hw hc
      exact ⟨_, .mutLoan rfl rfl (Or.inr rfl) hl,
        .mutLoanRight rfl rfl hne hnf hs (ihF hF τ₀' hlow)⟩
    case mutLoanSame =>
      intros
      rename_i he₀ he₁ hnf hsub ih _ τ₀' hlow hw hc
      subst he₀ he₁
      obtain ⟨τ'', hl, hs⟩ := ih hsub τ₀' hlow hw hc
      exact ⟨_, .mutLoan rfl rfl (Or.inr rfl) hl, .mutLoanSame rfl rfl hnf hs⟩
    case shrLoanRight =>
      intros
      rename_i he₀ he₁ hnf hsub ih _ τ₀' hlow hw hc
      subst he₀ he₁
      obtain ⟨τ'', hl, hs⟩ := ih hsub τ₀' hlow hw hc
      exact ⟨_, .shrLoan rfl rfl hl, .shrLoanRight rfl rfl hnf hs⟩
    case tuple =>
      intros
      rename_i hder τ₀' hlow _ _
      subst_vars
      exact lowerTriv hder hlow rfl
    case adt =>
      intros
      rename_i hder τ₀' hlow _ _
      subst_vars
      exact lowerTriv hder hlow rfl
    case cons =>
      intros
      rename_i hder τ₀' hlow _ _
      subst_vars
      exact lowerTriv hder hlow rfl
    case consAdt =>
      intros
      rename_i hder τ₀' hlow _ _
      subst_vars
      exact lowerTriv hder hlow rfl
    case adtStruct =>
      intros
      rename_i hder τ₀' hlow _ _
      subst_vars
      exact lowerTriv hder hlow rfl
    case fnPtr =>
      intros
      rename_i hrd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hder τ₀' hlow _ _
      cases hlow with
      | refl he =>
        subst he
        exact ⟨_, .refl rfl, hder⟩
      | mutLoan _ he _ _ =>
        subst he
        simp [Value.replaceDead, Value.mapOptLifetimes] at hrd
      | shrLoan _ he _ =>
        subst he
        simp [Value.replaceDead, Value.mapOptLifetimes] at hrd
      | resLoan _ he _ _ =>
        subst he
        simp [Value.replaceDead, Value.mapOptLifetimes] at hrd
    case symbolicElim =>
      intros
      rename_i hder τ₀' hlow _ _
      subst_vars
      exact lowerTriv hder hlow rfl
    case symbolicSubtype =>
      intros
      rename_i hder τ₀' hlow _ _
      subst_vars
      exact lowerTriv hder hlow rfl
    case ifThenElse =>
      intros
      rename_i hder τ₀' hlow _ _
      subst_vars
      exact lowerTriv hder hlow rfl
    case sharedShrLoanLeft =>
      intros
      rename_i he₀ he₁ hsh hsub ih hder τ₀' hlow hw hc
      subst he₀ he₁
      cases hlow with
      | refl he =>
        subst he
        exact ⟨_, .refl rfl, hder⟩
      | mutLoan _ he _ _ => cases he
      | resLoan _ he _ _ => cases he
      | shrLoan he' he hσ =>
        subst he'
        injection he with hαe hσe
        simp only [LftVar.monadLift_inj] at hαe
        subst hαe hσe
        obtain ⟨τ'', hl, hs⟩ := ih hsub _ hσ (wfl_shrLoan hw) (closed_shrLoan hc)
        exact ⟨τ'', hl, .sharedShrLoanLeft rfl rfl hsh hs⟩
    case sharedBot =>
      intros
      rename_i he₀ he₁ hsh hcb _ τ₀' hlow hw hc
      subst he₀ he₁
      exact ⟨_, .refl rfl, .sharedBot rfl rfl hsh ((hlow.compat hw hc).symm.trans hcb)⟩
    case sharedMutLoanRight =>
      intros
      rename_i he₀ he₁ hsh hnf hsub ih _ τ₀' hlow hw hc
      subst he₀ he₁
      obtain ⟨τ'', hl, hs⟩ := ih hsub τ₀' hlow hw hc
      exact ⟨_, .mutLoan rfl rfl (Or.inr rfl) hl, .sharedMutLoanRight rfl rfl hsh hnf hs⟩
    case sharedResLoan =>
      intros
      rename_i he₀ he₁ hsh hge hle hnf hcp hcc hf _ ihf hder τ₀' hlow hw hc
      subst he₀ he₁
      cases hlow with
      | refl he =>
        subst he
        exact ⟨_, .refl rfl, hder⟩
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ => cases he
      | resLoan he' he hβ hσ =>
        subst he'
        injection he with hαe hpe hce hβe hfe
        simp only [LftVar.monadLift_inj] at hαe hβe
        subst hαe hpe hce hβe hfe
        obtain ⟨τ'', hl, hs⟩ := ihf hf _ hσ (wfl_resLoan hw) (closed_resLoan hc)
        exact ⟨_, .resLoan rfl rfl (Or.inr rfl) hl,
          .sharedResLoan rfl rfl hsh hge (lower_lftLe hβ hle)
            ⟨hnf.1, hnf.2.1, lower_notForbidden hβ hnf.2.2.1, hnf.2.2.2⟩ hcp hcc hs⟩
    case sharedResLoanActivate =>
      intros
      rename_i he₀ he₁ hsh hdα hnfβ hc₁ hc₂ hder τ₀' hlow hw hc
      subst he₀ he₁
      cases hlow with
      | refl he =>
        subst he
        exact ⟨_, .refl rfl, hder⟩
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ => cases he
      | resLoan he' he hβ hσ =>
        subst he'
        injection he with hαe hpe hce hβe hfe
        simp only [LftVar.monadLift_inj] at hαe hβe
        subst hαe hpe hce hβe hfe
        exact ⟨_, .mutLoan rfl rfl hβ hσ,
          .sharedResLoanActivate rfl rfl hsh hdα (lower_notForbidden hβ hnfβ) hc₁
            (hc₂.trans (hσ.compat (wfl_resLoan hw) (closed_resLoan hc)))⟩
    case mutBorrowExists =>
      intros
      rename_i hder τ₀' hlow _ _
      subst_vars
      exact lowerTriv hder hlow rfl
    case sharedMutLoanExists =>
      intros
      rename_i he₀ he₁ hm hle hnf hsub ih hder τ₀' hlow hw hc
      subst he₀ he₁
      cases hlow with
      | refl he =>
        subst he
        exact ⟨_, .refl rfl, hder⟩
      | mutLoan he' he hβ hσ =>
        subst he'
        injection he with hβe hσe
        simp only [LftVar.monadLift_inj] at hβe
        subst hβe hσe
        obtain ⟨τ'', hl, hs⟩ := ih hsub _ hσ (wfl_mutLoan hw) (closed_mutLoan hc)
        exact ⟨_, .mutLoan rfl rfl (Or.inr rfl) hl,
          .sharedMutLoanExists rfl rfl hm hle ⟨lower_notForbidden hβ hnf.1, hnf.2.1, hnf.2.2⟩ hs⟩
      | shrLoan _ he _ => cases he
      | resLoan _ he _ _ => cases he
    case sharedResLoanExists =>
      intros
      rename_i he₀ he₁ hm hge hle hnf hcp hcc hf _ ihf hder τ₀' hlow hw hc
      subst he₀ he₁
      cases hlow with
      | refl he =>
        subst he
        exact ⟨_, .refl rfl, hder⟩
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ => cases he
      | resLoan he' he hβ hσ =>
        subst he'
        injection he with hαe hpe hce hβe hfe
        simp only [LftVar.monadLift_inj] at hαe hβe
        subst hαe hpe hce hβe hfe
        obtain ⟨τ'', hl, hs⟩ := ihf hf _ hσ (wfl_resLoan hw) (closed_resLoan hc)
        exact ⟨_, .resLoan rfl rfl (Or.inr rfl) hl,
          .sharedResLoanExists rfl rfl hm hge hle
            ⟨hnf.1, hnf.2.1, hnf.2.2.1, lower_notForbidden hβ hnf.2.2.2.1, hnf.2.2.2.2⟩
            hcp hcc hs⟩
    case sharedResBorrowExists =>
      intros
      rename_i hder τ₀' hlow _ _
      subst_vars
      exact lowerTriv hder hlow rfl
    case sharedAdtStructView =>
      intros
      rename_i hder τ₀' hlow _ _
      subst_vars
      exact lowerTriv hder hlow rfl
    case sharedConsAdtView =>
      intros
      rename_i hder τ₀' hlow _ _
      subst_vars
      exact lowerTriv hder hlow rfl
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
      rename_i hder τ' hlow
      subst_vars
      exact lowerTrivF hder hlow rfl
    case fBox =>
      intros
      rename_i hder τ' hlow
      subst_vars
      exact lowerTrivF hder hlow rfl
    case fLit =>
      intros
      rename_i hder τ' hlow
      subst_vars
      exact lowerTrivF hder hlow rfl
    case fShrBorrow =>
      intros
      rename_i hder τ' hlow
      subst_vars
      exact lowerTrivF hder hlow rfl
    case fBot =>
      intros
      rename_i hder τ' hlow
      subst_vars
      exact lowerTrivF hder hlow rfl
    case fFnPtr =>
      intros
      rename_i hder τ' hlow
      subst_vars
      exact lowerTrivF hder hlow rfl
    case fTuple =>
      intros
      rename_i hder τ' hlow
      subst_vars
      exact lowerTrivF hder hlow rfl
    case fMutLoan =>
      intros
      rename_i hv hnf hF hg ih _ τ' hlow
      subst hv
      cases hlow with
      | refl he =>
        subst he
        exact .mutLoan rfl hnf hF hg
      | mutLoan he' he hβ hσ =>
        subst he'
        injection he with hβe hσe
        simp only [LftVar.monadLift_inj] at hβe
        subst hβe hσe
        refine .mutLoan rfl (lower_notForbidden hβ hnf) (ih hF _ hσ) ?_
        rcases hg with hg | hg
        · exact Or.inl hg
        · exact Or.inr (lower_dead hβ hg)
      | shrLoan _ he _ => cases he
      | resLoan _ he _ _ => cases he
    case fShrLoan =>
      intros
      rename_i hv hnf hF hg ih _ τ' hlow
      subst hv
      cases hlow with
      | refl he =>
        subst he
        exact .shrLoan rfl hnf hF hg
      | shrLoan he' he hσ =>
        subst he'
        injection he with hαe hσe
        simp only [LftVar.monadLift_inj] at hαe
        subst hαe hσe
        exact .shrLoan rfl hnf (ih hF _ hσ) hg
      | mutLoan _ he _ _ => cases he
      | resLoan _ he _ _ => cases he
    case fMutBorrow =>
      intros
      rename_i hder τ' hlow
      subst_vars
      exact lowerTrivF hder hlow rfl
    case fResBorrow =>
      intros
      rename_i hder τ' hlow
      subst_vars
      exact lowerTrivF hder hlow rfl
    case fResLoan =>
      intros
      rename_i hv hFb hFl _ ihl _ τ' hlow
      subst hv
      cases hlow with
      | refl he =>
        subst he
        exact .resLoan rfl hFb hFl
      | resLoan he' he hβ hσ =>
        subst he'
        injection he with hαe hpe hce hβe hfe
        simp only [LftVar.monadLift_inj] at hαe hβe
        subst hαe hpe hce hβe hfe
        exact .resLoan rfl hFb (ihl hFl _ (.mutLoan rfl rfl hβ hσ))
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ => cases he
    case fAdt =>
      intros
      rename_i hder τ' hlow
      subst_vars
      exact lowerTrivF hder hlow rfl
    case fCons =>
      intros
      rename_i hder τ' hlow
      subst_vars
      exact lowerTrivF hder hlow rfl
    case fConsExists =>
      intros
      rename_i hder τ' hlow
      subst_vars
      exact lowerTrivF hder hlow rfl
    case fStruct =>
      intros
      rename_i hder τ' hlow
      subst_vars
      exact lowerTrivF hder hlow rfl
    case fSymbolic =>
      intros
      rename_i hder τ' hlow
      subst_vars
      exact lowerTrivF hder hlow rfl
    case fIfThenElse =>
      intros
      rename_i hder τ' hlow
      subst_vars
      exact lowerTrivF hder hlow rfl

  exact ⟨fun h => key.1 h h, fun h => key.2 h h⟩

end BorrowCheck.BC

end
