import BorrowCheck.LLBCA.Subtyping
import BorrowCheck.LLBCA.Path
import BorrowCheck.BC.Proofs.Subtyping

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Recursive local consistency obligations for LLBCα values. -/
def Value.WellFormed (Γ : LftCtx) : Value → Prop
  | .lit _ => True
  | .pair v₁ v₂ => v₁.WellFormed Γ ∧ v₂.WellFormed Γ
  | .mutLoan _ α₀ α τ_f τs =>
      BC.LftLe Γ (some α₀) (some α) ∧
      subtypeSequence Γ τ_f τs
  | .mutBorrow _ α₀ α τ_p v =>
      BC.LftLe Γ α (some α₀) ∧
      CompatType v τ_p ∧
      v.WellFormed Γ
  | .deadMutBorrow τ_p v =>
      CompatType v τ_p ∧
      v.WellFormed Γ
  | .virtualMutLoan α₀ α v τ_f τs =>
      v.WellFormed Γ ∧
      BC.LftLe Γ (some α₀) (some α) ∧
      HasType (Γ.kill (some α₀)) v τ_f ∧
      subtypeSequence Γ τ_f τs ∧
      Forgettable Γ (some α₀) true v
  | .fakeMutLoan _ v => v.WellFormed Γ
  | .shrLoan _ _ v => v.WellFormed Γ
  | .shrBorrow _ _ α₀ τ₀ α τ =>
      BC.LftLe Γ α (some α₀) ∧ BC.SharedSubtype Γ τ₀ τ
  | .deadShrBorrow _ => True
  | .box v => v.WellFormed Γ
  | .bot none _ => True
  | .bot (some v) τ =>
      Forgettable Γ none false v ∧
      CompatType v τ ∧
      v.WellFormed Γ

/-- Every value reachable inside a well-formed value is well-formed. -/
theorem Value.WellFormed.read {Γ : LftCtx} {v r : Value}
    {P : BC.PathElems} (hwf : v.WellFormed Γ) (hread : Read v P r) :
    r.WellFormed Γ := by
  induction hread with
  | base _ hv =>
      subst hv
      exact hwf
  | derefBox hv _ _ ih =>
      subst hv
      exact ih hwf
  | derefMutBorrow hv _ _ ih =>
      subst hv
      exact ih hwf.2.2
  | virtualMutLoan hv _ _ ih =>
      subst hv
      exact ih hwf.1
  | fakeMutLoan hv _ _ ih =>
      subst hv
      exact ih hwf
  | bot hv _ _ ih =>
      subst hv
      exact ih hwf.2.2
  | shrLoan hv _ _ ih =>
      subst hv
      exact ih hwf
  | fieldFst hv _ _ ih =>
      subst hv
      exact ih hwf.1
  | fieldSnd hv _ _ ih =>
      subst hv
      exact ih hwf.2

/-- Future-view sequences are preserved by lifetime-context weakening. -/
theorem subtypeSequence.mono {Γ Δ : LftCtx} {τ_f : BC.Value}
    {τs : List BC.Value} (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : subtypeSequence Γ τ_f τs) :
    subtypeSequence Δ τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h.1.mono hΓΔ, ih h.2⟩

/-- LLBCα typing is preserved by lifetime-context weakening. -/
theorem HasType.mono {Γ Δ : LftCtx} {v : Value} {τ : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ) (h : HasType Γ v τ) :
    HasType Δ v τ := by
  obtain ⟨τ_v, hto, hsub⟩ := h
  exact ⟨τ_v, hto, hsub.mono hΓΔ⟩

/-- LLBCα forgettability is preserved by lifetime-context weakening. -/
theorem Forgettable.mono {Γ Δ : LftCtx} {α : Option Lifetime}
    {inside : Bool} {v : Value}
    (hΓΔ : BC.Ctx.Le Γ Δ) (h : Forgettable Γ α inside v) :
    Forgettable Δ α inside v := by
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun α inside v _ => Forgettable Δ α inside v)
  case refl => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case virtualMutLoanDeadLeft => intros; trivial
  case fakeMutLoanDeadLeft => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case box => intros; trivial
  case pair => intros; trivial
  case bot => intros; trivial
  case botBotEmpty => intros; trivial
  case botBotSameValue => intros; trivial
  case botBotValue => intros; trivial
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case lit =>
    intros
    exact .lit (by assumption)
  case pair =>
    intros
    exact .pair (by assumption) (by assumption) (by assumption)
  case mutBorrow =>
    intros
    exact .mutBorrow (by assumption) (by assumption)
      ((by assumption : BC.Subtype _ _ _).mono (hΓΔ.kill _))
      (by assumption)
  case deadMutBorrow =>
    intros
    exact .deadMutBorrow (by assumption) (by assumption)
      ((by assumption : BC.Subtype _ _ _).mono hΓΔ)
      (by assumption)
  case mutLoan =>
    intros
    exact .mutLoan (by assumption)
      ((by assumption : BC.Forgettable _ _ _ _).mono hΓΔ)
  case virtualMutLoan =>
    intros
    exact .virtualMutLoan (by assumption)
      ((by assumption : BC.Forgettable _ _ _ _).mono hΓΔ)
      (by assumption)
  case fakeMutLoan =>
    intros
    exact .fakeMutLoan (by assumption)
      ((by assumption : _ ∨ _).imp_right hΓΔ.lftDead)
      (by assumption)
  case shrLoan =>
    intros
    exact .shrLoan (by assumption)
      ((by assumption : _ ∨ _).imp_right hΓΔ.lftDead)
      (by assumption)
  case shrBorrow =>
    intros
    exact .shrBorrow (by assumption)
  case deadShrBorrow =>
    intros
    exact .deadShrBorrow (by assumption)
  case box =>
    intros
    exact .box (by assumption) (by assumption)
  case bot =>
    intros
    exact .bot (by assumption)

/-- Value well-formedness is preserved by lifetime-context weakening. -/
theorem Value.WellFormed.mono {Γ Δ : LftCtx} {v : Value}
    (hΓΔ : BC.Ctx.Le Γ Δ) (hwf : v.WellFormed Γ) :
    v.WellFormed Δ :=
  match v with
  | .lit _ => trivial
  | .pair v₀ v₁ =>
      ⟨Value.WellFormed.mono (v := v₀) hΓΔ hwf.1,
        Value.WellFormed.mono (v := v₁) hΓΔ hwf.2⟩
  | .mutLoan _ _ _ _ _ =>
      ⟨hΓΔ.lftLe hwf.1, hwf.2.mono hΓΔ⟩
  | .mutBorrow _ _ _ _ v =>
      ⟨hΓΔ.lftLe hwf.1, hwf.2.1,
        Value.WellFormed.mono (v := v) hΓΔ hwf.2.2⟩
  | .deadMutBorrow _ v =>
      ⟨hwf.1, Value.WellFormed.mono (v := v) hΓΔ hwf.2⟩
  | .virtualMutLoan _ _ v _ _ =>
      ⟨Value.WellFormed.mono (v := v) hΓΔ hwf.1,
        hΓΔ.lftLe hwf.2.1,
        hwf.2.2.1.mono (hΓΔ.kill _),
        hwf.2.2.2.1.mono hΓΔ,
        hwf.2.2.2.2.mono hΓΔ⟩
  | .fakeMutLoan _ v =>
      Value.WellFormed.mono (v := v) hΓΔ hwf
  | .shrLoan _ _ v =>
      Value.WellFormed.mono (v := v) hΓΔ hwf
  | .shrBorrow _ _ _ _ _ _ =>
      ⟨hΓΔ.lftLe hwf.1, hwf.2.mono hΓΔ⟩
  | .deadShrBorrow _ => trivial
  | .box v =>
      Value.WellFormed.mono (v := v) hΓΔ hwf
  | .bot none _ => trivial
  | .bot (some v) _ =>
      ⟨hwf.1.mono hΓΔ, hwf.2.1,
        Value.WellFormed.mono (v := v) hΓΔ hwf.2.2⟩

theorem subtypeSequence.baseToLatest {Γ : LftCtx} {τ_f : BC.Value}
    {τs : List BC.Value} (h : subtypeSequence Γ τ_f τs) :
    BC.Subtype Γ τ_f (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil => exact .refl rfl
  | cons τ τs ih =>
      exact BC.Subtype.trans h.1 (ih h.2)

theorem subtypeSequence.ofAppend {Γ : LftCtx} {τ_f : BC.Value}
    {τs τs' : List BC.Value}
    (h : subtypeSequence Γ τ_f (τs ++ τs')) :
    subtypeSequence Γ (latestFuture τ_f τs) τs' := by
  induction τs generalizing τ_f with
  | nil => exact h
  | cons τ τs ih => exact ih h.2

theorem subtypeSequence.prefixLatest {Γ : LftCtx} {τ_f : BC.Value}
    {τs τs' : List BC.Value} (hp : List.IsPrefix τs τs')
    (h : subtypeSequence Γ τ_f τs') :
    BC.Subtype Γ (latestFuture τ_f τs) (latestFuture τ_f τs') := by
  obtain ⟨suffix, rfl⟩ := hp
  induction τs generalizing τ_f with
  | nil => exact subtypeSequence.baseToLatest h
  | cons τ τs ih => exact ih h.2

/-- Almost-equal shared subtyping is preserved by context weakening. -/
theorem EqSharedSubtype.mono {Γ Δ : LftCtx} {τ τ' : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ) (h : EqSharedSubtype Γ τ τ') :
    EqSharedSubtype Δ τ τ' := by
  induction h with
  | refl h => exact .refl h
  | mutBorrow hτ hτ' _ ih => exact .mutBorrow hτ hτ' ih
  | mutLoan hτ hτ' _ ih => exact .mutLoan hτ hτ' ih
  | shrLoan hτ hτ' hα _ ih =>
      exact .shrLoan hτ hτ' (hΓΔ.lftLe hα) ih
  | shrLoanRight hτ hτ' _ ih => exact .shrLoanRight hτ hτ' ih
  | box hτ hτ' _ ih => exact .box hτ hτ' ih
  | pair hτ hτ' _ _ ih₁ ih₂ => exact .pair hτ hτ' ih₁ ih₂
  | bot hτ hτ' _ ih => exact .bot hτ hτ' ih

/-- LLBC^α shared subtyping is preserved by context weakening. -/
theorem SharedSubtypeVT.mono {Γ Δ : LftCtx} {v : Value} {τ : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ) (h : SharedSubtypeVT Γ v τ) :
    SharedSubtypeVT Δ v τ := by
  induction h generalizing Δ with
  | lit hv hτ => exact .lit hv hτ
  | pair hv hτ _ _ ih₁ ih₂ =>
      exact .pair hv hτ (ih₁ hΓΔ) (ih₂ hΓΔ)
  | mutBorrow hv hτ hα hcompat _ ih =>
      exact .mutBorrow hv hτ (hΓΔ.lftLe hα) hcompat (ih hΓΔ)
  | deadMutBorrow hv hτ hcompat _ ih =>
      exact .deadMutBorrow hv hτ hcompat (ih hΓΔ)
  | shrBorrow hv hτ hα hshared =>
      exact .shrBorrow hv hτ (hΓΔ.lftLe hα) (hshared.mono hΓΔ)
  | deadShrBorrow hv hτ hcompat =>
      exact .deadShrBorrow hv hτ hcompat
  | mutLoan hv hτ hα hmem hshared =>
      exact .mutLoan hv hτ (hΓΔ.lftLe hα) hmem (hshared.mono hΓΔ)
  | virtualMutLoan hv hτ hα hmem hshared =>
      exact .virtualMutLoan hv hτ (hΓΔ.lftLe hα) hmem (hshared.mono hΓΔ)
  | fakeMutLoan hv hτ hα _ ih =>
      exact .fakeMutLoan hv hτ (hΓΔ.lftLe hα) (ih hΓΔ)
  | mutLoanDeadLeft hv hdead hmem hshared =>
      exact .mutLoanDeadLeft hv (hΓΔ.lftDead hdead) hmem (hshared.mono hΓΔ)
  | virtualMutLoanSkip hv _ ih =>
      exact .virtualMutLoanSkip hv (ih hΓΔ)
  | fakeMutLoanSkip hv _ ih =>
      exact .fakeMutLoanSkip hv (ih hΓΔ)
  | shrLoan hv hτ hα _ ih =>
      exact .shrLoan hv hτ (hΓΔ.lftLe hα) (ih hΓΔ)
  | box hv hτ _ ih => exact .box hv hτ (ih hΓΔ)
  | botBot hv hτ hcompat => exact .botBot hv hτ hcompat
  | botEnter hv _ ih => exact .botEnter hv (ih hΓΔ)
  | bot hτ hcompat => exact .bot hτ hcompat
  | shrLoanLeft hv _ ih => exact .shrLoanLeft hv (ih hΓΔ)
  | mutLoanRight hτ _ ih => exact .mutLoanRight hτ (ih hΓΔ)
  | shrLoanDeadRight hτ hdead _ ih =>
      exact .shrLoanDeadRight hτ (hΓΔ.lftDead hdead) (ih hΓΔ)
  | mutBorrowDeadRight hτ hcompat =>
      exact .mutBorrowDeadRight hτ hcompat
  | shrBorrowDeadRight hτ hcompat =>
      exact .shrBorrowDeadRight hτ hcompat

end BorrowCheck.LLBCA
