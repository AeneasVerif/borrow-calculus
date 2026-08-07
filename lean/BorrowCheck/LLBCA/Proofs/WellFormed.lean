import BorrowCheck.LLBCA.Proofs.Subtyping
import BorrowCheck.LLBCA.Path
import BorrowCheck.LLBCA.Typing
import BorrowCheck.LLBCA.Proofs.Lifetime
import BorrowCheck.BC.Proofs.Subtyping

namespace BorrowCheck.LLBCA

abbrev Value.AllLive := Value.AllValidLifetimes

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
  | .deadMutBorrow α τ_p τ_c none =>
      BC.Compat τ_p τ_c ∧ BC.LftDead Γ α
  | .deadMutBorrow α τ_p τ_c (some v) =>
      BC.Compat τ_p τ_c ∧
      BC.LftDead Γ α ∧
      CompatType v (.mutBorrow α τ_p τ_c) ∧
      Forgettable Γ none false v ∧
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
  | .deadShrBorrow α _ none => BC.LftDead Γ α
  | .deadShrBorrow α τ (some v) =>
      BC.LftDead Γ α ∧
      CompatType v (.shrBorrow α τ) ∧
      Forgettable Γ none false v ∧
      v.WellFormed Γ
  | .box v => v.WellFormed Γ
  | .bot none _ => True
  | .bot (some v) τ =>
      Forgettable Γ none false v ∧
      CompatType v τ ∧
      v.WellFormed Γ

theorem Value.WellFormed.deadMutBorrow_lifetime_eq_none
    {Γ : LftCtx} {α : Option Lifetime} {τ_p τ_c : BC.Value}
    {v : Option Value}
    (hΓ : LftCtxWellFormed Γ)
    (hwf : (Value.deadMutBorrow α τ_p τ_c v).WellFormed Γ)
    (hal : Value.AllValidLifetimes Γ
      (.deadMutBorrow α τ_p τ_c v)) :
    α = none := by
  cases α with
  | none => rfl
  | some α =>
      cases v with
      | none =>
          exact (hΓ.not_live_of_dead hwf.2 hal.1).elim
      | some v =>
          exact (hΓ.not_live_of_dead hwf.2.1 hal.1).elim

theorem Value.WellFormed.deadShrBorrow_lifetime_eq_none
    {Γ : LftCtx} {α : Option Lifetime} {τ : BC.Value}
    {v : Option Value}
    (hΓ : LftCtxWellFormed Γ)
    (hwf : (Value.deadShrBorrow α τ v).WellFormed Γ)
    (hal : Value.AllValidLifetimes Γ (.deadShrBorrow α τ v)) :
    α = none := by
  cases α with
  | none => rfl
  | some α =>
      cases v with
      | none =>
          exact (hΓ.not_live_of_dead hwf hal.1).elim
      | some v =>
          exact (hΓ.not_live_of_dead hwf.1 hal.1).elim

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
  | deadMutBorrow hv _ _ ih =>
      subst hv
      exact ih hwf.2.2.2.2
  | deadShrBorrow hv _ _ ih =>
      subst hv
      exact ih hwf.2.2.2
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

theorem Value.AllValidLifetimes.read {Γ : LftCtx} {w r : Value}
    {P : BC.PathElems} (hal : Value.AllValidLifetimes Γ w)
    (hr : Read w P r) : Value.AllValidLifetimes Γ r := by
  induction hr with
  | base _ hv =>
      subst hv
      exact hal
  | derefBox he0 _ _ ih =>
      subst he0
      exact ih hal
  | derefMutBorrow he0 _ _ ih =>
      subst he0
      exact ih hal.2.2.2
  | deadMutBorrow he0 _ _ ih =>
      subst he0
      exact ih hal.2.2.2
  | deadShrBorrow he0 _ _ ih =>
      subst he0
      exact ih hal.2.2
  | virtualMutLoan he0 _ _ ih =>
      subst he0
      exact ih hal.2.2.1
  | fakeMutLoan he0 _ _ ih =>
      subst he0
      exact ih hal.2
  | bot he0 _ _ ih =>
      subst he0
      exact ih hal
  | shrLoan he0 _ _ ih =>
      subst he0
      exact ih hal.2
  | fieldFst he0 _ _ ih =>
      subst he0
      exact ih hal.1
  | fieldSnd he0 _ _ ih =>
      subst he0
      exact ih hal.2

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
  case transRule => intros; trivial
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
  case botBotValue => intros; trivial
  case mutBorrowDeadRight => intros; trivial
  case shrBorrowDeadRight => intros; trivial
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
  case mutBorrowEndable =>
    intros
    exact .mutBorrowEndable (by assumption) (by assumption)
      ((by assumption : BC.Subtype _ _ _).mono hΓΔ)
  case deadMutBorrow =>
    intros
    exact .deadMutBorrow (by assumption)
      ((by assumption : BC.Forgettable _ _ _ _).mono hΓΔ)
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

/-- The tracked optional lifetime does not affect forgettability. -/
theorem Forgettable.retrack {Γ : LftCtx} {α β : Option Lifetime}
    {inside : Bool} {v : Value}
    (h : Forgettable Γ β inside v) :
    Forgettable Γ α inside v := by
  have key : ∀ n, ∀ {α β : Option Lifetime} {inside : Bool}
      {v : Value}, Forgettable Γ β inside v → sizeOf v < n →
      Forgettable Γ α inside v := by
    intro n
    induction n with
    | zero =>
        intro α β inside v h hsize
        omega
    | succ n ih =>
        intro α β inside v h hsize
        cases h with
        | lit hv => exact .lit hv
        | pair hv hleft hright =>
            subst hv
            exact .pair rfl
              (ih hleft (by simp_all; omega))
              (ih hright (by simp_all; omega))
        | mutBorrow hv hto hsub hinner =>
            exact .mutBorrow hv hto hsub hinner
        | mutBorrowEndable hv hto hsub =>
            exact .mutBorrowEndable hv hto hsub
        | deadMutBorrow hv hforget =>
            exact .deadMutBorrow hv hforget.retrack
        | mutLoan hv hforget =>
            exact .mutLoan hv hforget.retrack
        | virtualMutLoan hv hforget hinner =>
            subst hv
            exact .virtualMutLoan rfl hforget.retrack
              (ih hinner (by simp_all; omega))
        | fakeMutLoan hv hallow hinner =>
            subst hv
            exact .fakeMutLoan rfl hallow
              (ih hinner (by simp_all; omega))
        | shrLoan hv hallow hinner =>
            subst hv
            exact .shrLoan rfl hallow
              (ih hinner (by simp_all; omega))
        | shrBorrow hv => exact .shrBorrow hv
        | deadShrBorrow hv => exact .deadShrBorrow hv
        | box hv hinner =>
            subst hv
            exact .box rfl (ih hinner (by simp_all; omega))
        | bot hv => exact .bot hv
  exact key (sizeOf v + 1) h (Nat.lt_succ_self _)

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
  | .deadMutBorrow _ _ _ none =>
      ⟨hwf.1, hΓΔ.lftDead hwf.2⟩
  | .deadMutBorrow _ _ _ (some v) =>
      ⟨hwf.1, hΓΔ.lftDead hwf.2.1, hwf.2.2.1,
        hwf.2.2.2.1.mono hΓΔ,
        Value.WellFormed.mono (v := v) hΓΔ hwf.2.2.2.2⟩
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
  | .deadShrBorrow _ _ none => hΓΔ.lftDead hwf
  | .deadShrBorrow _ _ (some v) =>
      ⟨hΓΔ.lftDead hwf.1, hwf.2.1, hwf.2.2.1.mono hΓΔ,
        Value.WellFormed.mono (v := v) hΓΔ hwf.2.2.2⟩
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
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      exact .deadMutBorrow hv hτ (hΓΔ.lftLe hα)
        hpromise (hcurrent.mono hΓΔ)
  | deadMutBorrowSkip hv _ ih =>
      exact .deadMutBorrowSkip hv (ih hΓΔ)
  | shrBorrow hv hτ hα hshared =>
      exact .shrBorrow hv hτ (hΓΔ.lftLe hα) (hshared.mono hΓΔ)
  | deadShrBorrow hv hτ hα hshared =>
      exact .deadShrBorrow hv hτ (hΓΔ.lftLe hα)
        (hshared.mono hΓΔ)
  | deadShrBorrowSkip hv _ ih =>
      exact .deadShrBorrowSkip hv (ih hΓΔ)
  | mutLoan hv hα hmem hshared =>
      exact .mutLoan hv (hΓΔ.lftLe hα) hmem (hshared.mono hΓΔ)
  | virtualMutLoan hv hα hmem hshared =>
      exact .virtualMutLoan hv (hΓΔ.lftLe hα) hmem (hshared.mono hΓΔ)
  | fakeMutLoan hv hτ hα _ ih =>
      exact .fakeMutLoan hv hτ (hΓΔ.lftLe hα) (ih hΓΔ)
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
  | mutLoanRight hτ _ ih =>
      exact .mutLoanRight hτ (ih (hΓΔ.kill _))
  | shrLoanDeadRight hτ hdead _ ih =>
      exact .shrLoanDeadRight hτ (hΓΔ.lftDead hdead) (ih hΓΔ)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ (hΓΔ.lftDead hdead) hcompat
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ (hΓΔ.lftDead hdead) hcompat

/-- LLBCα subtyping preserves liveness of every concrete mutable loan. -/
theorem Value.MutLoansLive.subtype {Γ : LftCtx}
    (hΓ : LftCtxWellFormed Γ) {Λ : Finset LoanId} {v v' : Value}
    (h : v.MutLoansLive Γ) (hsub : Subtype Γ Λ v v') :
    v'.MutLoansLive Γ := by
  revert h
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ v v' _ =>
      v.MutLoansLive Γ → v'.MutLoansLive Γ)
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intro Λ v v' hv h
    subst v'
    exact h
  case transRule =>
    intro Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ h
    exact ih₁₂ (ih₀₁ h)
  case mutBorrow =>
    intro Λ v v' ℓ α₀ α β τ_p τ'_p v_c v'_c
      hv hv' hα hpromise hinner ih h
    subst v
    subst v'
    exact ih h
  case deadMutBorrow =>
    intro Λ v v' α β τ_p τ'_p τ_c τ'_c v_inner
      hv hv' hα hpromise hcurrent h
    subst v
    subst v'
    cases v_inner with
    | none => trivial
    | some v_inner => exact h
  case shrBorrow =>
    intros
    subst_vars
    trivial
  case deadShrBorrow =>
    intro Λ v v' α β τ τ' v_inner hv hv' hα hshared h
    subst v
    subst v'
    cases v_inner with
    | none => trivial
    | some v_inner => exact h
  case mutLoan =>
    intro Λ v v' ℓ α₀ α β τ_f τs τs'
      hv hv' hα hprefix hseq h
    subst v
    subst v'
    exact hΓ.2 α β h hα
  case virtualMutLoan =>
    intro Λ v v' v_inner v'_inner α₀ α β τ_f τ_v
      τs τs' hv hv' hα hprefix hinner hseq hto hbase
      hforget ih _ h
    subst v
    subst v'
    change v_inner.MutLoansLive Γ at h
    exact ih h
  case fakeMutLoan =>
    intro Λ v v' v_inner v'_inner α β
      hv hv' hα hinner ih h
    subst v
    subst v'
    exact ih h
  case virtualMutLoanDeadLeft =>
    intro Λ v v' v_inner α₀ α τ_f τs vl
      hv hdead hlen hfirst hlast hsubs htos ih h
    subst v
    change v_inner.MutLoansLive Γ at h
    have hmll : ∀ i, i ≤ (τ_f :: τs).length →
        (vl[i]?.getD default).MutLoansLive Γ := by
      intro i hi
      induction i with
      | zero =>
          simpa [hfirst] using h
      | succ i ihIndex =>
          exact ih i (Nat.lt_of_succ_le hi)
            (ihIndex (Nat.le_of_succ_le hi))
    have hlastMll :=
      hmll (τ_f :: τs).length (Nat.le_refl _)
    have hlastEq :
        vl[(τ_f :: τs).length]?.getD default = v' := by
      rw [hlast]
      rfl
    rw [hlastEq] at hlastMll
    exact hlastMll
  case fakeMutLoanDeadLeft =>
    intro Λ v v' v_inner α hv hdead hinner ih h
    subst v
    exact ih h
  case shrLoan =>
    intro Λ v v' v_inner v'_inner ℓ α β
      hv hv' hα hinner ih h
    subst v
    subst v'
    exact ih h
  case shrLoanDeadLeft =>
    intro Λ v v' v_inner ℓ α hv hdead hinner ih h
    subst v
    exact ih h
  case box =>
    intro Λ v v' v_inner v'_inner hv hv' hinner ih h
    subst v
    subst v'
    exact ih h
  case pair =>
    intro Λ v v' v₁ v₂ v'₁ v'₂ hv hv' hleft hright
      ihleft ihright h
    subst v
    subst v'
    exact ⟨ihleft h.1, ihright h.2⟩
  case bot =>
    intro Λ v v' v_inner v'_inner τ hv hv' hinner
      hforget hcompat ih _ h
    subst v
    subst v'
    exact ih h
  case botBotEmpty =>
    intros
    subst_vars
    trivial
  case botBotValue =>
    intro Λ v v' v_inner w_inner τ τ' hv hv' hcompat
      hinner hforget hinnerCompat ih _ h
    subst v
    subst v'
    exact ih h
  case mutBorrowDeadRight =>
    intro Λ v v' α τ_p τ_c hv' hdead hforget hpc hcompat _ h
    subst v'
    exact h
  case shrBorrowDeadRight =>
    intro Λ v v' α τ hv' hdead hforget hcompat _ h
    subst v'
    exact h
  case virtualMutLoanRight =>
    intro Λ v v' v_inner v'_inner α τ_f τ_v τs
      hv hv' hlive hinner hforget hto hbase hseq ih _ h
    subst v
    subst v'
    exact ih h
  case fakeMutLoanRight =>
    intro Λ v v' v_inner v'_inner α hv hv' hinner ih h
    subst v
    subst v'
    exact ih h
  case shrLoanRight =>
    intro Λ v v' v_inner v'_inner ℓ α hv hv' hfresh
      _hvalueFresh hinner ih h
    subst v
    subst v'
    exact ih h
  case lit => intros; trivial
  case pair => intros; trivial
  case mutBorrow => intros; trivial
  case mutBorrowEndable => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial

end BorrowCheck.LLBCA
