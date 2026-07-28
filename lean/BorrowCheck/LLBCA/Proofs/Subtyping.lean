import BorrowCheck.LLBCA.Subtyping

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

def BCValueFieldsLive (Γ : LftCtx) : BC.Value → Prop
  | .lit _ => True
  | .pair τ₀ τ₁ => BCValueFieldsLive Γ τ₀ ∧ BCValueFieldsLive Γ τ₁
  | .mutBorrow α _ τ_c => BC.LftLive Γ α ∧ BCValueFieldsLive Γ τ_c
  | .shrBorrow α _ => BC.LftLive Γ α
  | .mutLoan α _ => BC.LftLive Γ α
  | .shrLoan α τ => BC.LftLive Γ α ∧ BCValueFieldsLive Γ τ
  | .box τ => BCValueFieldsLive Γ τ
  | .bot _ => True

theorem lftDead_not_live_of_closed {Γ : LftCtx}
    (hclosed : ∀ α β, BC.LftLive Γ α → BC.LftLe Γ α β →
      BC.LftLive Γ β)
    {α : Lifetime} (hdead : BC.LftDead Γ α) :
    ¬ BC.LftLive Γ α := by
  induction hdead with
  | mem hnot => exact hnot
  | @leDead β α hdead hle ih =>
      intro hα
      exact ih (hclosed α β hα hle)

/-- Almost-equal shared subtyping is preserved by context weakening. -/
theorem EqSharedSubtype.mono {Γ Δ : LftCtx} {v₀ v₁ : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ) (h : EqSharedSubtype Γ v₀ v₁) :
    EqSharedSubtype Δ v₀ v₁ := by
  induction h with
  | refl heq => exact .refl heq
  | mutBorrow he0 he1 _ ih => exact .mutBorrow he0 he1 ih
  | mutLoan he0 he1 _ ih => exact .mutLoan he0 he1 ih
  | shrLoan he0 he1 hle _ ih => exact .shrLoan he0 he1 (hΓΔ.lftLe hle) ih
  | shrLoanRight he0 he1 _ ih => exact .shrLoanRight he0 he1 ih
  | box he0 he1 _ ih => exact .box he0 he1 ih
  | pair he0 he1 _ _ ih₁ ih₂ => exact .pair he0 he1 ih₁ ih₂
  | bot he0 he1 _ ih => exact .bot he0 he1 ih

theorem HasType.mono {Γ Δ : LftCtx} {v : Value} {τ : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ) (h : HasType Γ v τ) : HasType Δ v τ := by
  obtain ⟨σ, hto, hsub⟩ := h
  exact ⟨σ, hto, hsub.mono hΓΔ⟩

theorem Forgettable.mono {Γ Δ : LftCtx} {α : Option Lifetime} {v : Value}
    (hΓΔ : BC.Ctx.Le Γ Δ) (h : Forgettable Γ α v) :
    Forgettable Δ α v := by
  obtain ⟨τ, hto, hforget⟩ := h
  exact ⟨τ, hto, hforget.mono hΓΔ⟩

theorem Forgettable.toBC {Γ : LftCtx} {α : Option Lifetime} {v : Value}
    (h : Forgettable Γ α v) : BC.Forgettable Γ α v.toBC := by
  obtain ⟨τ, hto, hforget⟩ := h
  rw [hto.toBC_eq]
  exact hforget

theorem Subtype.mono {Γ Δ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hΓΔ : BC.Ctx.Le Γ Δ) (h : Subtype Γ Λ v v') :
    Subtype Δ Λ v v' := by
  induction h with
  | refl hv => exact .refl hv
  | mutBorrow hv hv' hle hp _ ih =>
      exact .mutBorrow hv hv' (hΓΔ.lftLe hle) (hp.mono hΓΔ) ih
  | shrBorrow hv hv' hle hs =>
      exact .shrBorrow hv hv' (hΓΔ.lftLe hle) (hs.mono hΓΔ)
  | mutLoan hv hv' hle heq htarget hfuture =>
      exact .mutLoan hv hv' (hΓΔ.lftLe hle)
        (heq.mono hΓΔ) (htarget.mono hΓΔ) (hfuture.mono hΓΔ)
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture _ hty ih =>
      exact .virtualMutLoan hv hv' (hΓΔ.lftLe hle)
        (heq.mono hΓΔ) (htarget.mono hΓΔ)
        (hshared.mono hΓΔ) (hfuture.mono hΓΔ)
        ih (hty.mono hΓΔ)
  | shrLoan hv hv' hle _ ih =>
      exact .shrLoan hv hv' (hΓΔ.lftLe hle) ih
  | box hv hv' _ ih => exact .box hv hv' ih
  | pair hv hv' _ _ ih₁ ih₂ => exact .pair hv hv' ih₁ ih₂
  | bot hv hv' _ hforget hto hc ih =>
      exact .bot hv hv' ih (hforget.mono hΓΔ) hto hc
  | botBotEmpty hv hv' hc => exact .botBotEmpty hv hv' hc
  | botBotValue hv hv' hc _ hforget hto hcompat ih =>
      exact .botBotValue hv hv' hc ih (hforget.mono hΓΔ) hto hcompat
  | mutLoanRight hv hv' hle hreg hshared _ hty ih =>
      exact .mutLoanRight hv hv' (hΓΔ.lftLe hle)
        (hreg.mono hΓΔ) (hshared.mono hΓΔ) ih (hty.mono hΓΔ)
  | shrLoanRight hv hv' hfresh _ ih =>
      exact .shrLoanRight hv hv' hfresh ih

/-- Almost-equal shared subtyping preserves compatibility. -/
theorem EqSharedSubtype.toCompat {Γ : LftCtx} {v₀ v₁ : BC.Value}
    (h : EqSharedSubtype Γ v₀ v₁) : BC.Compat v₀ v₁ := by
  induction h with
  | refl heq => subst heq; exact BC.Compat.refl
  | mutBorrow he0 he1 _ ih => exact BC.Compat.mutBorrow he0 he1 ih
  | mutLoan he0 he1 _ ih =>
      exact BC.Compat.trans (BC.Compat.mutLoan he0 ih)
        (BC.Compat.symm (BC.Compat.mutLoan he1 BC.Compat.refl))
  | shrLoan he0 he1 _ _ ih =>
      exact BC.Compat.trans (BC.Compat.shrLoan he0 ih)
        (BC.Compat.symm (BC.Compat.shrLoan he1 BC.Compat.refl))
  | shrLoanRight he0 he1 _ ih =>
      subst he0; subst he1
      exact BC.Compat.symm (BC.Compat.shrLoan rfl (BC.Compat.symm ih))
  | box he0 he1 _ ih => exact BC.Compat.box he0 he1 ih
  | pair he0 he1 _ _ ih₁ ih₂ => exact BC.Compat.pair he0 he1 ih₁ ih₂
  | bot he0 he1 _ ih =>
      exact BC.Compat.trans (BC.Compat.bot he0 ih)
        (BC.Compat.symm (BC.Compat.bot he1 BC.Compat.refl))

/-- Almost-equal shared subtyping implies regular subtyping in the forward direction. -/
theorem EqSharedSubtype.toSubtype {Γ : LftCtx} {v₀ v₁ : BC.Value}
    (h : EqSharedSubtype Γ v₀ v₁) : BC.Subtype Γ v₀ v₁ := by
  induction h with
  | refl heq => exact .refl heq
  | mutBorrow he0 he1 _ ih =>
      exact .mutBorrow he0 he1 (BC.LftLe.refl rfl) (.refl rfl) ih
  | mutLoan he0 he1 _ ih =>
      exact .mutLoan he0 he1 (BC.LftLe.refl rfl) ih
  | shrLoan he0 he1 hle _ ih => exact .shrLoan he0 he1 hle ih
  | shrLoanRight he0 he1 _ ih => exact .shrLoanRight he0 he1 ih
  | box he0 he1 _ ih => exact .box he0 he1 ih
  | pair he0 he1 _ _ ih₁ ih₂ => exact .pair he0 he1 ih₁ ih₂
  | bot he0 he1 hinner _ =>
      subst he0; subst he1
      exact .bot rfl rfl (.bot rfl)
        (BC.Compat.symm (BC.Compat.bot rfl hinner.toCompat))

/-- Almost-equal shared subtyping implies shared subtyping in the reverse direction. -/
theorem EqSharedSubtype.toSharedSubtypeRev {Γ : LftCtx} {v₀ v₁ : BC.Value}
    (h : EqSharedSubtype Γ v₀ v₁) : BC.SharedSubtype Γ v₁ v₀ := by
  induction h with
  | refl heq => exact .refl heq.symm
  | mutBorrow he0 he1 _ ih =>
      exact .mutBorrow he1 he0 (BC.LftLe.refl rfl) BC.Compat.refl ih
  | mutLoan he0 he1 _ ih =>
      exact .mutLoan he1 he0 (BC.LftLe.refl rfl)
        (ih.mono (BC.Ctx.Le.kill_self Γ _))
  | shrLoan he0 he1 hle _ ih => exact .shrLoan he1 he0 hle ih
  | shrLoanRight he0 he1 _ ih => exact .shrLoanLeft he1 he0 ih
  | box he0 he1 _ ih => exact .box he1 he0 ih
  | pair he0 he1 _ _ ih₁ ih₂ => exact .pair he1 he0 ih₁ ih₂
  | bot he0 he1 hinner _ =>
      subst he0; subst he1
      exact .bot rfl rfl (BC.Compat.bot rfl (BC.Compat.symm hinner.toCompat))

/-- Almost-equal shared subtyping is transitive. -/
theorem EqSharedSubtype.trans {Γ : LftCtx} {v₀ v₁ v₂ : BC.Value}
    (h₀ : EqSharedSubtype Γ v₀ v₁) (h₁ : EqSharedSubtype Γ v₁ v₂) :
    EqSharedSubtype Γ v₀ v₂ := by
  induction h₁ generalizing v₀ with
  | refl he => subst he; exact h₀
  | mutBorrow he0 he1 hcur ih =>
      subst he0; subst he1
      cases h₀ with
      | mutBorrow _ he1 hprev =>
          injection he1
          subst_vars
          exact .mutBorrow rfl rfl (ih hprev)
      | refl he => subst he; exact .mutBorrow rfl rfl hcur
      | _ => simp_all
  | mutLoan he0 he1 hinner ih =>
      subst he0; subst he1
      cases h₀ with
      | mutLoan _ he1 hprev =>
          injection he1
          subst_vars
          exact .mutLoan rfl rfl (ih hprev)
      | refl he => subst he; exact .mutLoan rfl rfl hinner
      | _ => simp_all
  | shrLoan he0 he1 hle hinner ih =>
      subst he0; subst he1
      cases h₀ with
      | shrLoan _ he1 hle' hprev =>
          injection he1
          subst_vars
          exact .shrLoan rfl rfl (BC.LftLe.trans hle' hle) (ih hprev)
      | shrLoanRight _ he1 hprev =>
          injection he1
          subst_vars
          exact .shrLoanRight rfl rfl (ih hprev)
      | refl he => subst he; exact .shrLoan rfl rfl hle hinner
      | _ => simp_all
  | shrLoanRight he0 he1 hinner ih =>
      subst he0; subst he1
      exact .shrLoanRight rfl rfl (ih h₀)
  | box he0 he1 hinner ih =>
      subst he0; subst he1
      cases h₀ with
      | box _ he1 hprev =>
          injection he1
          subst_vars
          exact .box rfl rfl (ih hprev)
      | refl he => subst he; exact .box rfl rfl hinner
      | _ => simp_all
  | pair he0 he1 hleft hright ih₁ ih₂ =>
      subst he0; subst he1
      cases h₀ with
      | pair _ he1 hleft' hright' =>
          injection he1
          subst_vars
          exact .pair rfl rfl (ih₁ hleft') (ih₂ hright')
      | refl he => subst he; exact .pair rfl rfl hleft hright
      | _ => simp_all
  | bot he0 he1 hinner ih =>
      subst he0; subst he1
      cases h₀ with
      | bot _ he1 hprev =>
          injection he1
          subst_vars
          exact .bot rfl rfl (ih hprev)
      | refl he => subst he; exact .bot rfl rfl hinner
      | _ => simp_all

/-- A regular subtype step factors through an almost-equal evolution of its
exposed shared loans, followed by both regular and shared subtyping. -/
theorem factorSharedSubtype {Γ : LftCtx} {τ τ' : BC.Value}
    (hclosed : ∀ α β, BC.LftLive Γ α → BC.LftLe Γ α β →
      BC.LftLive Γ β)
    (h : BC.Subtype Γ τ τ') :
    ∃ τ_s,
      EqSharedSubtype Γ τ τ_s ∧
      BC.Subtype Γ τ_s τ' ∧
      BC.SharedSubtype Γ τ_s τ' ∧
      (BC.Value.AllLive Γ τ → BC.Value.AllLive Γ τ' →
        BC.Value.AllLive Γ τ_s) ∧
      (BCValueFieldsLive Γ τ → BCValueFieldsLive Γ τ_s) := by
  have key : ∀ n, ∀ {Γ : LftCtx} {τ τ' : BC.Value},
      (∀ α β, BC.LftLive Γ α → BC.LftLe Γ α β →
        BC.LftLive Γ β) →
      BC.Subtype Γ τ τ' → sizeOf τ + sizeOf τ' < n →
      ∃ τ_s,
        EqSharedSubtype Γ τ τ_s ∧
        BC.Subtype Γ τ_s τ' ∧
        BC.SharedSubtype Γ τ_s τ' ∧
        (BC.Value.AllLive Γ τ → BC.Value.AllLive Γ τ' →
          BC.Value.AllLive Γ τ_s) ∧
        (BCValueFieldsLive Γ τ → BCValueFieldsLive Γ τ_s) := by
    intro n
    induction n with
    | zero => intro _ _ hsize; omega
    | succ n ih =>
        intro Γ τ τ' hclosed h hsize
        cases h with
        | refl he =>
            subst he
            exact ⟨_, .refl rfl, .refl rfl, .refl rfl,
              fun hal _ => hal, fun hal => hal⟩
        | mutBorrow he0 he1 hle hp hinner =>
            subst he0; subst he1
            obtain ⟨τ_c, heq, hreg, hshared, hal, hfields⟩ :=
              ih hclosed hinner (by simp_all; omega)
            exact ⟨.mutBorrow _ _ τ_c, .mutBorrow rfl rfl heq,
              .mutBorrow rfl rfl hle hp hreg,
              .mutBorrow rfl rfl hle (BC.Compat.symm hp.toCompat) hshared,
              fun hal₀ hal₁ => ⟨hal₀.1, hal₀.2.1, hal hal₀.2.2 hal₁.2.2⟩,
              fun hf => ⟨hf.1, hfields hf.2⟩⟩
        | shrBorrow he0 he1 hle hshared =>
            subst he0; subst he1
            exact ⟨_, .refl rfl, .shrBorrow rfl rfl hle hshared,
              .shrBorrow rfl rfl hle hshared, fun hal _ => hal,
              fun hf => hf⟩
        | mutLoan he0 he1 hle hinner =>
            subst he0; subst he1
            obtain ⟨τ_s, heq, hreg, hshared, hal, hfields⟩ :=
              ih hclosed hinner (by simp_all; omega)
            exact ⟨.mutLoan _ τ_s, .mutLoan rfl rfl heq,
              .mutLoan rfl rfl hle hreg,
              .mutLoan rfl rfl hle
                (hshared.mono (BC.Ctx.Le.kill_self Γ _)),
              fun hal₀ hal₁ => ⟨hal₀.1, hal hal₀.2 hal₁.2⟩,
              fun hf => hf⟩
        | shrLoan he0 he1 hle hinner =>
            subst he0; subst he1
            obtain ⟨τ_s, heq, hreg, hshared, hal, hfields⟩ :=
              ih hclosed hinner (by simp_all; omega)
            exact ⟨.shrLoan _ τ_s, .shrLoan rfl rfl hle heq,
              .shrLoan rfl rfl (BC.LftLe.refl rfl) hreg,
              .shrLoan rfl rfl (BC.LftLe.refl rfl) hshared,
              fun hal₀ hal₁ => ⟨hal₁.1, hal hal₀.2 hal₁.2⟩,
              fun hf => ⟨hclosed _ _ hf.1 hle, hfields hf.2⟩⟩
        | box he0 he1 hinner =>
            subst he0; subst he1
            obtain ⟨τ_s, heq, hreg, hshared, hal, hfields⟩ :=
              ih hclosed hinner (by simp_all; omega)
            exact ⟨.box τ_s, .box rfl rfl heq, .box rfl rfl hreg,
              .box rfl rfl hshared, fun hal₀ hal₁ => hal hal₀ hal₁,
              hfields⟩
        | pair he0 he1 hinner₁ hinner₂ =>
            subst he0; subst he1
            obtain ⟨τ_s₁, heq₁, hreg₁, hshared₁, hal₁, hf₁⟩ :=
              ih hclosed hinner₁ (by simp_all; omega)
            obtain ⟨τ_s₂, heq₂, hreg₂, hshared₂, hal₂, hf₂⟩ :=
              ih hclosed hinner₂ (by simp_all; omega)
            exact ⟨.pair τ_s₁ τ_s₂, .pair rfl rfl heq₁ heq₂,
              .pair rfl rfl hreg₁ hreg₂,
              .pair rfl rfl hshared₁ hshared₂,
              fun hal₀ hal' =>
                ⟨hal₁ hal₀.1 hal'.1, hal₂ hal₀.2 hal'.2⟩,
              fun hf => ⟨hf₁ hf.1, hf₂ hf.2⟩⟩
        | bot he0 he1 hforget hcompat =>
            subst he0; subst he1
            exact ⟨_, .refl rfl, .bot rfl rfl hforget hcompat,
              .bot rfl rfl (BC.Compat.symm hcompat), fun hal _ => hal,
              fun hf => hf⟩
        | mutLoanDeadLeft he0 he1 hdead hinner =>
            subst he0; subst he1
            obtain ⟨τ_s, heq, hreg, hshared, hal, hfields⟩ :=
              ih hclosed hinner (by simp_all; omega)
            exact ⟨.mutLoan _ τ_s, .mutLoan rfl rfl heq,
              .mutLoanDeadLeft rfl rfl hdead hreg,
              .mutLoanDeadLeft rfl rfl hdead hshared,
              fun hal₀ hal₁ => ⟨hal₀.1, hal hal₀.2 hal₁⟩,
              fun hf => (lftDead_not_live_of_closed hclosed hdead
                (by simpa [BCValueFieldsLive] using hf)).elim⟩
        | shrLoanDeadLeft he0 he1 hdead hinner =>
            subst he0; subst he1
            obtain ⟨τ_s, heq, hreg, hshared, hal, hfields⟩ :=
              ih hclosed hinner (by simp_all; omega)
            exact ⟨.shrLoan _ τ_s,
              .shrLoan rfl rfl (BC.LftLe.refl rfl) heq,
              .shrLoanDeadLeft rfl rfl hdead hreg,
              .shrLoanLeft rfl rfl hshared,
              fun hal₀ hal₁ => ⟨hal₀.1, hal hal₀.2 hal₁⟩,
              fun hf => (lftDead_not_live_of_closed hclosed hdead hf.1).elim⟩
        | mutLoanRight he0 he1 hinner =>
            subst he0; subst he1
            obtain ⟨τ_s, heq, hreg, hshared, hal, hfields⟩ :=
              ih hclosed hinner (by simp_all; omega)
            exact ⟨τ_s, heq, .mutLoanRight rfl rfl hreg,
              .mutLoanRight rfl rfl
                (hshared.mono (BC.Ctx.Le.kill_self Γ _)),
              fun hal₀ hal₁ => hal hal₀ hal₁.2, hfields⟩
        | @shrLoanRight _ _ _ α τ τ' he0 he1 hinner =>
            subst he0; subst he1
            obtain ⟨τ_s, heq, hreg, hshared, hal, hfields⟩ :=
              ih hclosed hinner (by simp_all; omega)
            by_cases hlive : BC.LftLive Γ α
            · exact ⟨.shrLoan α τ_s, .shrLoanRight rfl rfl heq,
                .shrLoan rfl rfl (BC.LftLe.refl rfl) hreg,
                .shrLoan rfl rfl (BC.LftLe.refl rfl) hshared,
                fun hal₀ hal₁ => ⟨hal₁.1, hal hal₀ hal₁.2⟩,
                fun hf => ⟨hlive, hfields hf⟩⟩
            · exact ⟨τ_s, heq, .shrLoanRight rfl rfl hreg,
                .shrLoanDeadRight rfl rfl (BC.LftDead.mem hlive) hshared,
                fun hal₀ hal₁ => (hlive hal₁.1).elim, hfields⟩
        | mutBorrowDeadRight he1 hdead hforget hc =>
            subst he1
            exact ⟨τ, .refl rfl,
              .mutBorrowDeadRight rfl hdead hforget hc,
              .mutBorrowDeadRight rfl hdead hc,
              fun hal _ => hal, fun hf => hf⟩
        | shrBorrowDeadRight he1 hdead hforget hc =>
            subst he1
            exact ⟨τ, .refl rfl,
              .shrBorrowDeadRight rfl hdead hforget hc,
              .shrBorrowDeadRight rfl hdead hc,
              fun hal _ => hal, fun hf => hf⟩
  exact key (sizeOf τ + sizeOf τ' + 1) hclosed h
    (Nat.lt_succ_self _)

/-- Retarget a mutable loan's stored shared observation together with an
evolution of its future type. -/
theorem retargetSharedFuture {Γ : LftCtx}
    {τ_s τ_f τ'_f : BC.Value}
    (hclosed : ∀ α β, BC.LftLive Γ α → BC.LftLe Γ α β →
      BC.LftLive Γ β)
    (hfuture : BC.Subtype Γ τ_f τ'_f)
    (hreg : BC.Subtype Γ τ_s τ_f)
    (_hshared : BC.SharedSubtype Γ τ_s τ_f) :
    ∃ τ'_s,
      EqSharedSubtype Γ τ_s τ'_s ∧
      BC.Subtype Γ τ'_s τ'_f ∧
      BC.SharedSubtype Γ τ'_s τ'_f ∧
      (BC.Value.AllLive Γ τ_s → BC.Value.AllLive Γ τ'_f →
        BC.Value.AllLive Γ τ'_s) ∧
      (BCValueFieldsLive Γ τ_s → BCValueFieldsLive Γ τ'_s) := by
  exact factorSharedSubtype hclosed (BC.Subtype.trans hreg hfuture)

/-- Value subtyping never removes a concrete loan identifier. -/
theorem Subtype.loans_subset {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype Γ Λ v v') : v.loanSet ⊆ v'.loanSet := by
  induction h with
  | refl h => subst h; exact Finset.Subset.rfl
  | mutBorrow hv hv' _ _ _ ih =>
      subst hv; subst hv'
      simpa [Value.loanSet, Value.loans] using Finset.insert_subset_insert _ ih
  | shrBorrow hv hv' _ _ =>
      subst hv; subst hv'
      simp [Value.loanSet, Value.loans]
  | mutLoan hv hv' _ _ _ _ =>
      subst hv; subst hv'
      simp [Value.loanSet, Value.loans]
  | virtualMutLoan hv hv' _ _ _ _ _ _ _ ih =>
      subst hv; subst hv'
      simpa [Value.loanSet, Value.loans] using ih
  | shrLoan hv hv' _ _ ih =>
      subst hv; subst hv'
      simpa [Value.loanSet, Value.loans] using Finset.insert_subset_insert _ ih
  | box hv hv' _ ih =>
      subst hv; subst hv'
      simpa [Value.loanSet, Value.loans] using ih
  | pair hv hv' _ _ ih₁ ih₂ =>
      subst hv; subst hv'
      intro ℓ hℓ
      simp only [Value.loanSet, Value.loans, List.mem_toFinset, List.mem_append] at hℓ ⊢
      rcases hℓ with hℓ | hℓ
      · exact Or.inl (List.mem_toFinset.mp (ih₁ (List.mem_toFinset.mpr hℓ)))
      · exact Or.inr (List.mem_toFinset.mp (ih₂ (List.mem_toFinset.mpr hℓ)))
  | bot hv hv' _ _ _ _ ih =>
      subst hv; subst hv'
      simpa [Value.loanSet, Value.loans] using ih
  | botBotEmpty hv hv' _ =>
      subst hv; subst hv'
      simp [Value.loanSet, Value.loans]
  | botBotValue hv hv' _ _ _ _ _ ih =>
      subst hv; subst hv'
      simpa [Value.loanSet, Value.loans] using ih
  | mutLoanRight hv hv' _ _ _ _ _ ih =>
      subst hv; subst hv'
      simpa [Value.loanSet, Value.loans] using ih
  | shrLoanRight hv hv' _ _ ih =>
      subst hv; subst hv'
      simp only [Value.loanSet, Value.loans, List.toFinset_cons]
      exact Finset.Subset.trans ih (Finset.subset_insert _ _)

/-- Explicit LLBC^α value subtyping implies BC subtyping after deterministic conversion. -/
theorem Subtype.toBC {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype Γ Λ v v') : BC.Subtype Γ v.toBC v'.toBC := by
  induction h with
  | refl h => subst h; exact BC.Subtype.refl rfl
  | @mutBorrow Λ0 v0 v1 k α β τ_p τ'_p v_c v'_c hv hv' hle hp hrec ih =>
      subst hv; subst hv'
      exact BC.Subtype.mutBorrow rfl rfl hle hp ih
  | shrBorrow hv hv' hle hs =>
      subst hv; subst hv'
      exact BC.Subtype.shrBorrow rfl rfl hle hs
  | mutLoan hv hv' hle _ _ hfuture =>
      subst hv; subst hv'
      exact BC.Subtype.mutLoan rfl rfl hle hfuture
  | virtualMutLoan hv hv' hle _ _ _ hfuture _ _ _ =>
      subst hv; subst hv'
      exact BC.Subtype.mutLoan rfl rfl hle hfuture
  | @shrLoan Λ0 v0 v1 v_inner v'_inner k α β hv hv' hle hrec ih =>
      subst hv; subst hv'
      exact BC.Subtype.shrLoan rfl rfl hle ih
  | box hv hv' _ ih =>
      subst hv; subst hv'
      exact BC.Subtype.box rfl rfl ih
  | @pair Λ0 v0 v1 v₁ v₂ v'₁ v'₂ hv hv' h₁ h₂ ih₁ ih₂ =>
      subst hv; subst hv'
      exact BC.Subtype.pair rfl rfl ih₁ ih₂
  | bot hv hv' _ hforget hto hc ih =>
      subst hv; subst hv'
      rw [← hto.toBC_eq] at hc
      exact BC.Subtype.trans ih (.bot rfl rfl hforget.toBC (BC.Compat.symm hc))
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      exact BC.Subtype.bot rfl rfl (.bot rfl)
        (BC.Compat.symm (BC.Compat.bot rfl hc))
  | botBotValue hv hv' hc _ _ _ _ ih =>
      subst hv; subst hv'
      exact BC.Subtype.bot rfl rfl (.bot rfl)
        (BC.Compat.symm (BC.Compat.bot rfl hc))
  | @mutLoanRight Λ v v' v_inner v'_inner α_s α τ_s τ_f
      hv hv' hle hreg hshared hs0 hty ih =>
      subst hv; subst hv'
      obtain ⟨τ_v, hto, hs⟩ := hty
      have hto_eq := hto.toBC_eq
      subst τ_v
      exact BC.Subtype.mutLoanRight rfl rfl (BC.Subtype.trans ih hs)
  | shrLoanRight hv hv' _ _ ih =>
      subst hv; subst hv'
      exact BC.Subtype.shrLoanRight rfl rfl ih

/-- Reducing the set of already-used loan identifiers preserves a derivation. -/
theorem Subtype.anti {Γ : LftCtx} {Λ Λ' : Finset LoanId} {v v' : Value}
    (h : Subtype Γ Λ' v v') (hΛ : Λ ⊆ Λ') : Subtype Γ Λ v v' := by
  induction h generalizing Λ with
  | refl hv => exact Subtype.refl hv
  | mutBorrow hv hv' hle hp _ ih =>
      exact Subtype.mutBorrow hv hv' hle hp (ih hΛ)
  | shrBorrow hv hv' hle hs =>
      exact Subtype.shrBorrow hv hv' hle hs
  | mutLoan hv hv' hle heq htarget hfuture =>
      exact Subtype.mutLoan hv hv' hle heq htarget hfuture
  | @virtualMutLoan Λ0 v0 v1 v_inner v'_inner α_s α β
      τ_s τ'_s τ_f τ'_f hv hv' hle heq htarget hshared hfuture
      hrec hty ih =>
      exact Subtype.virtualMutLoan hv hv' hle heq htarget hshared
        hfuture (ih hΛ) hty
  | shrLoan hv hv' hle _ ih =>
      exact Subtype.shrLoan hv hv' hle (ih hΛ)
  | box hv hv' _ ih =>
      exact Subtype.box hv hv' (ih hΛ)
  | pair hv hv' _ _ ih₁ ih₂ =>
      exact Subtype.pair hv hv' (ih₁ hΛ)
        (ih₂ (Finset.union_subset_union hΛ Finset.Subset.rfl))
  | bot hv hv' _ hforget hto hc ih =>
      exact Subtype.bot hv hv' (ih hΛ) hforget hto hc
  | botBotEmpty hv hv' hc =>
      exact Subtype.botBotEmpty hv hv' hc
  | botBotValue hv hv' hc _ hforget hto hcompat ih =>
      exact Subtype.botBotValue hv hv' hc (ih hΛ) hforget hto hcompat
  | mutLoanRight hv hv' hle hreg hshared _ hty ih =>
      exact Subtype.mutLoanRight hv hv' hle hreg hshared (ih hΛ) hty
  | shrLoanRight hv hv' hfresh _ ih =>
      exact Subtype.shrLoanRight hv hv' (fun hmem => hfresh (hΛ hmem))
        (ih (Finset.insert_subset_insert _ hΛ))

/-- A fresh identifier may be added to the used-loan set when it does not occur in the target. -/
theorem Subtype.insert_fresh {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype Γ Λ v v') {ℓ : LoanId} (hfresh : ℓ ∉ v'.loanSet) :
    Subtype Γ (insert ℓ Λ) v v' := by
  induction h with
  | refl hv => exact Subtype.refl hv
  | @mutBorrow Λ0 v0 v1 k α β τ_p τ'_p v_c v'_c hv hv' hle hp hrec ih =>
      subst hv'
      have hfreshInner : ℓ ∉ v'_c.loanSet := by
        intro hmem
        exact hfresh (by
          simp only [Value.loanSet, Value.loans, List.toFinset_cons, Finset.mem_insert]
          exact Or.inr hmem)
      exact Subtype.mutBorrow hv rfl hle hp (ih hfreshInner)
  | shrBorrow hv hv' hle hs =>
      exact Subtype.shrBorrow hv hv' hle hs
  | mutLoan hv hv' hle heq htarget hfuture =>
      exact Subtype.mutLoan hv hv' hle heq htarget hfuture
  | @virtualMutLoan Λ0 v0 v1 v_inner v'_inner α_s α β
      τ_s τ'_s τ_f τ'_f hv hv' hle heq htarget hshared hfuture
      hrec hty ih =>
      subst hv'
      have hfreshInner : ℓ ∉ v'_inner.loanSet := by
        simpa [Value.loanSet, Value.loans] using hfresh
      exact Subtype.virtualMutLoan hv rfl hle heq htarget hshared
        hfuture (ih hfreshInner) hty
  | @shrLoan Λ0 v0 v1 v_inner v'_inner k α β hv hv' hle hrec ih =>
      subst hv'
      have hfreshInner : ℓ ∉ v'_inner.loanSet := by
        intro hmem
        exact hfresh (by
          simp only [Value.loanSet, Value.loans, List.toFinset_cons, Finset.mem_insert]
          exact Or.inr hmem)
      exact Subtype.shrLoan hv rfl hle (ih hfreshInner)
  | box hv hv' _ ih =>
      subst hv'
      exact Subtype.box hv rfl (ih hfresh)
  | @pair Λ0 v0 v1 v₁ v₂ v'₁ v'₂ hv hv' h₁ h₂ ih₁ ih₂ =>
      subst hv'
      have hfresh1 : ℓ ∉ v'₁.loanSet := by
        intro hmem
        exact hfresh (by
          simp only [Value.loanSet, Value.loans, List.mem_toFinset, List.mem_append] at hmem ⊢
          exact Or.inl hmem)
      have hfresh2 : ℓ ∉ v'₂.loanSet := by
        intro hmem
        exact hfresh (by
          simp only [Value.loanSet, Value.loans, List.mem_toFinset, List.mem_append] at hmem ⊢
          exact Or.inr hmem)
      refine Subtype.pair hv rfl (ih₁ hfresh1) ?_
      convert ih₂ hfresh2 using 1
      ext x
      simp [or_assoc]
  | bot hv hv' _ hforget hto hc ih =>
      subst hv'
      exact Subtype.bot hv rfl (ih hfresh) hforget hto hc
  | botBotEmpty hv hv' hc =>
      exact Subtype.botBotEmpty hv hv' hc
  | botBotValue hv hv' hc _ hforget hto hcompat ih =>
      subst hv'
      exact Subtype.botBotValue hv rfl hc (ih hfresh) hforget hto hcompat
  | mutLoanRight hv hv' hle hreg hshared _ hty ih =>
      subst hv'
      exact Subtype.mutLoanRight hv rfl hle hreg hshared
        (ih hfresh) hty
  | @shrLoanRight Λ0 v0 v1 v_inner v'_inner k α hv hv' hk hrec ih =>
      subst hv'
      have hne : k ≠ ℓ := by
        intro heq
        subst heq
        exact hfresh (by simp [Value.loanSet, Value.loans])
      have hfreshInner : ℓ ∉ v'_inner.loanSet := by
        intro hmem
        exact hfresh (by
          simp only [Value.loanSet, Value.loans, List.toFinset_cons, Finset.mem_insert]
          exact Or.inr hmem)
      refine Subtype.shrLoanRight hv rfl ?_ ?_
      · simp [hne, hk]
      · simpa [Finset.insert_comm] using ih hfreshInner

/-- Any loan newly appearing in the target is fresh for the input loan set. -/
theorem Subtype.newLoan_fresh {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype Γ Λ v v') {ℓ : LoanId}
    (htarget : ℓ ∈ v'.loanSet) (hsource : ℓ ∉ v.loanSet) : ℓ ∉ Λ := by
  induction h with
  | refl hv => subst hv; exact absurd htarget hsource
  | mutBorrow hv hv' _ _ _ ih =>
      subst hv; subst hv'
      simp only [Value.loanSet_mutBorrow, Finset.mem_insert] at htarget hsource
      rcases htarget with rfl | htarget
      · exact absurd (Or.inl rfl) hsource
      · exact ih htarget (fun hmem => hsource (Or.inr hmem))
  | shrBorrow hv hv' _ _ =>
      subst hv; subst hv'
      exact absurd htarget hsource
  | mutLoan hv hv' _ _ _ _ =>
      subst hv; subst hv'
      exact absurd htarget hsource
  | virtualMutLoan hv hv' _ _ _ _ _ _ _ ih =>
      subst hv; subst hv'
      exact ih htarget hsource
  | shrLoan hv hv' _ _ ih =>
      subst hv; subst hv'
      simp only [Value.loanSet_shrLoan, Finset.mem_insert] at htarget hsource
      rcases htarget with rfl | htarget
      · exact absurd (Or.inl rfl) hsource
      · exact ih htarget (fun hmem => hsource (Or.inr hmem))
  | box hv hv' _ ih =>
      subst hv; subst hv'
      exact ih htarget hsource
  | pair hv hv' _ _ ih₁ ih₂ =>
      subst hv; subst hv'
      simp only [Value.loanSet_pair, Finset.mem_union] at htarget hsource
      rcases htarget with htarget | htarget
      · exact ih₁ htarget (fun hmem => hsource (Or.inl hmem))
      · have hfresh₂ := ih₂ htarget (fun hmem => hsource (Or.inr hmem))
        exact fun hmem => hfresh₂ (Finset.mem_union.mpr (Or.inl hmem))
  | bot hv hv' _ _ _ _ ih =>
      subst hv; subst hv'
      exact ih htarget hsource
  | botBotEmpty hv hv' _ =>
      subst hv; subst hv'
      simp [Value.loanSet, Value.loans] at htarget
  | botBotValue hv hv' _ _ _ _ _ ih =>
      subst hv; subst hv'
      exact ih htarget hsource
  | mutLoanRight hv hv' _ _ _ _ _ ih =>
      subst hv; subst hv'
      exact ih htarget hsource
  | shrLoanRight hv hv' hfresh _ ih =>
      subst hv; subst hv'
      simp only [Value.loanSet_shrLoan, Finset.mem_insert] at htarget
      rcases htarget with rfl | htarget
      · exact hfresh
      · have hrec := ih htarget hsource
        exact fun hmem => hrec (Finset.mem_insert.mpr (Or.inr hmem))

/-- A derivation may be moved to a larger used-loan set when all newly-added identifiers are
    absent from its target. -/
theorem Subtype.grow {Γ : LftCtx} {Λ Λ' : Finset LoanId} {v v' : Value}
    (h : Subtype Γ Λ v v') (hΛ : Λ ⊆ Λ')
    (hfresh : ∀ ℓ ∈ Λ', ℓ ∉ Λ → ℓ ∉ v'.loanSet) :
    Subtype Γ Λ' v v' := by
  induction h generalizing Λ' with
  | refl hv => exact Subtype.refl hv
  | mutBorrow hv hv' hle hp _ ih =>
      subst hv'
      exact Subtype.mutBorrow hv rfl hle hp
        (ih hΛ (fun ℓ hmem hnot htarget =>
          hfresh ℓ hmem hnot (by
            simp only [Value.loanSet_mutBorrow, Finset.mem_insert]
            exact Or.inr htarget)))
  | shrBorrow hv hv' hle hs =>
      exact Subtype.shrBorrow hv hv' hle hs
  | mutLoan hv hv' hle heq htarget hfuture =>
      exact Subtype.mutLoan hv hv' hle heq htarget hfuture
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture _ hty ih =>
      subst hv'
      exact Subtype.virtualMutLoan hv rfl hle heq htarget hshared hfuture
        (ih hΛ (fun ℓ hmem hnot htarget =>
          hfresh ℓ hmem hnot (by
            simpa [Value.loanSet, Value.loans] using htarget)))
        hty
  | shrLoan hv hv' hle _ ih =>
      subst hv'
      exact Subtype.shrLoan hv rfl hle
        (ih hΛ (fun ℓ hmem hnot htarget =>
          hfresh ℓ hmem hnot (by
            simp only [Value.loanSet_shrLoan, Finset.mem_insert]
            exact Or.inr htarget)))
  | box hv hv' _ ih =>
      subst hv'
      exact Subtype.box hv rfl (ih hΛ hfresh)
  | @pair Λ0 v0 v1 a₁ a₂ b₁ b₂ hv hv' h₁ h₂ ih₁ ih₂ =>
      subst hv'
      have hfresh1 : ∀ ℓ ∈ Λ', ℓ ∉ Λ0 → ℓ ∉ b₁.loanSet :=
        fun ℓ hmem hnot htarget => hfresh ℓ hmem hnot
          (by rw [Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inl htarget))
      refine Subtype.pair hv rfl (ih₁ hΛ hfresh1) ?_
      apply ih₂ (Finset.union_subset_union hΛ Finset.Subset.rfl)
      intro ℓ hmem hnot htarget
      apply hfresh ℓ
      · rcases Finset.mem_union.mp hmem with hmem | hmem
        · exact hmem
        · exact (hnot (Finset.mem_union.mpr (Or.inr hmem))).elim
      · intro hmemΛ
        exact hnot (Finset.mem_union.mpr (Or.inl hmemΛ))
      · rw [Value.loanSet_pair]
        exact Finset.mem_union.mpr (Or.inr htarget)
  | bot hv hv' _ hforget hto hc ih =>
      subst hv'
      exact Subtype.bot hv rfl (ih hΛ hfresh) hforget hto hc
  | botBotEmpty hv hv' hc =>
      exact Subtype.botBotEmpty hv hv' hc
  | botBotValue hv hv' hc _ hforget hto hcompat ih =>
      subst hv'
      exact Subtype.botBotValue hv rfl hc (ih hΛ hfresh) hforget hto hcompat
  | mutLoanRight hv hv' hle hreg hshared _ hty ih =>
      subst hv'
      exact Subtype.mutLoanRight hv rfl hle hreg hshared
        (ih hΛ hfresh) hty
  | @shrLoanRight Λ0 v v' v_inner v'_inner k α hv hv' hk hrec ih =>
      subst hv'
      have hk' : k ∉ Λ' := by
        intro hmem
        exact hfresh k hmem hk (by simp [Value.loanSet, Value.loans])
      refine Subtype.shrLoanRight hv rfl hk' ?_
      apply ih (Finset.insert_subset_insert k hΛ)
      intro ℓ hmem hnot htarget
      have hmem' : ℓ ∈ Λ' := by
        rcases Finset.mem_insert.mp hmem with rfl | hmem
        · exact absurd (Finset.mem_insert.mpr (Or.inl rfl)) hnot
        · exact hmem
      have hnot' : ℓ ∉ Λ0 := fun h => hnot (Finset.mem_insert.mpr (Or.inr h))
      exact hfresh ℓ hmem' hnot'
        (by rw [Value.loanSet_shrLoan]; exact Finset.mem_insert.mpr (Or.inr htarget))

theorem HasType.retargetBot {Γ : LftCtx} {v : Value} {τ τ' : BC.Value}
    (h : HasType Γ v (.bot τ)) (hc : BC.Compat τ τ') :
    HasType Γ v (.bot τ') := by
  obtain ⟨σ, hto, hs⟩ := h
  exact ⟨σ, hto, BC.Subtype.trans hs
    (BC.Subtype.bot rfl rfl (.bot rfl)
      (BC.Compat.symm (BC.Compat.bot rfl hc)))⟩

/-- Generalized transitivity with an expanding set of already-used loan identifiers. -/
theorem Subtype.trans {Γ : LftCtx} {Λ Λ' : Finset LoanId} {v v' v'' : Value}
    (h₀ : Subtype Γ Λ v v') (h₁ : Subtype Γ Λ' v' v'')
    (hv : v.loanSet ⊆ Λ) (hΛ : Λ ⊆ Λ') (hv' : v'.loanSet ⊆ Λ') :
    Subtype Γ Λ v v'' := by
  induction h₁ generalizing Λ v with
  | refl heq =>
      subst heq
      exact h₀
  | bot he0 he1 hrec hforget hto hcompat ih =>
      subst he0
      exact Subtype.bot rfl he1 (ih h₀ hv hΛ hv')
        hforget hto hcompat
  | mutLoanRight he0 he1 hle hreg hshared hrec hty ih =>
      subst he0
      exact Subtype.mutLoanRight rfl he1 hle hreg hshared
        (ih h₀ hv hΛ hv') hty
  | @shrLoanRight Λ1 w w' w_inner w'_inner ℓ α he0 he1 hfresh hrec ih =>
      rw [he0] at h₀ hv'
      have hℓv' : ℓ ∉ w_inner.loanSet := fun hmem => hfresh (hv' hmem)
      have h₀' : Subtype Γ (insert ℓ Λ) v w_inner := h₀.insert_fresh hℓv'
      have hvInsert : v.loanSet ⊆ insert ℓ Λ :=
        Finset.Subset.trans hv (Finset.subset_insert _ _)
      have hΛInsert : insert ℓ Λ ⊆ insert ℓ Λ1 :=
        Finset.insert_subset_insert ℓ hΛ
      have hv'Insert : w_inner.loanSet ⊆ insert ℓ Λ1 :=
        Finset.Subset.trans hv' (Finset.subset_insert _ _)
      exact Subtype.shrLoanRight rfl he1 (fun hmem => hfresh (hΛ hmem))
        (ih h₀' hvInsert hΛInsert hv'Insert)
  | @mutBorrow Λ1 w w' k α β τ_p τ'_p w_c w'_c he0 he1 hle hp hrec ih =>
      cases h₀ with
      | refl he =>
          subst he
          exact Subtype.mutBorrow he0 he1 hle hp (hrec.anti hΛ)
      | @mutBorrow Λ0 x x' j γ δ σ_p σ'_p x_c x'_c h00 h01 hle0 hp0 hcur0 =>
          injection (h01.symm.trans he0) with eℓ eα ep ec
          subst k; subst α; subst τ_p; subst w_c
          have hvCur : x_c.loanSet ⊆ Λ := by
            intro ℓ hmem
            exact hv (by rw [h00, Value.loanSet_mutBorrow]; exact Finset.mem_insert.mpr (Or.inr hmem))
          have hvMiddle : x'_c.loanSet ⊆ Λ1 := by
            intro ℓ hmem
            exact hv' (by rw [h01, Value.loanSet_mutBorrow]; exact Finset.mem_insert.mpr (Or.inr hmem))
          exact Subtype.mutBorrow h00 he1 (BC.LftLe.trans hle hle0)
            (BC.Subtype.trans hp hp0) (ih hcur0 hvCur hΛ hvMiddle)
      | shrBorrow _ h01 _ _ => simp [he0] at h01
      | mutLoan _ h01 _ _ => simp [he0] at h01
      | virtualMutLoan _ h01 _ _ _ _ _ _ _ => simp [he0] at h01
      | shrLoan _ h01 _ _ => simp [he0] at h01
      | box _ h01 _ => simp [he0] at h01
      | pair _ h01 _ _ => simp [he0] at h01
      | bot _ h01 _ _ => simp [he0] at h01
      | botBotEmpty _ h01 _ => simp [he0] at h01
      | botBotValue _ h01 _ _ _ => simp [he0] at h01
      | mutLoanRight _ h01 _ _ _ _ _ => simp [he0] at h01
      | shrLoanRight _ h01 _ _ => simp [he0] at h01
  | @shrBorrow Λ1 w w' k P α β τ τ' he0 he1 hle hs =>
      cases h₀ with
      | refl he =>
          subst he
          exact Subtype.shrBorrow he0 he1 hle hs
      | @shrBorrow Λ0 x x' j Q γ δ σ σ' h00 h01 hle0 hs0 =>
          injection (h01.symm.trans he0) with eℓ eP eα eτ
          subst k; subst P; subst α; subst τ
          exact Subtype.shrBorrow h00 he1 (BC.LftLe.trans hle hle0)
            (BC.SharedSubtype.trans hs0 hs)
      | mutBorrow _ h01 _ _ _ => simp [he0] at h01
      | mutLoan _ h01 _ _ => simp [he0] at h01
      | virtualMutLoan _ h01 _ _ _ _ => simp [he0] at h01
      | shrLoan _ h01 _ _ => simp [he0] at h01
      | box _ h01 _ => simp [he0] at h01
      | pair _ h01 _ _ => simp [he0] at h01
      | bot _ h01 _ _ => simp [he0] at h01
      | botBotEmpty _ h01 _ => simp [he0] at h01
      | botBotValue _ h01 _ _ _ => simp [he0] at h01
      | mutLoanRight _ h01 _ _ => simp [he0] at h01
      | shrLoanRight _ h01 _ _ => simp [he0] at h01
  | @mutLoan Λ1 w w' k α_s α β τ_s τ'_s τ_f τ'_f
      he0 he1 hle heq htarget hfuture =>
      cases h₀ with
      | refl he =>
          subst he
          exact Subtype.mutLoan he0 he1 hle heq htarget hfuture
      | @mutLoan Λ0 x x' j γ_s γ δ σ_s σ'_s σ_f σ'_f
          h00 h01 hle0 heq0 htarget0 hfuture0 =>
          injection (h01.symm.trans he0) with eℓ eαs eα eτs eτf
          subst k; subst α_s; subst α; subst τ_s; subst τ_f
          exact Subtype.mutLoan h00 he1 (BC.LftLe.trans hle0 hle)
            (EqSharedSubtype.trans heq0 heq)
            htarget
            (BC.Subtype.trans hfuture0 hfuture)
      | mutBorrow _ h01 _ _ _ => simp [he0] at h01
      | shrBorrow _ h01 _ _ => simp [he0] at h01
      | virtualMutLoan _ h01 _ _ _ _ => simp [he0] at h01
      | shrLoan _ h01 _ _ => simp [he0] at h01
      | box _ h01 _ => simp [he0] at h01
      | pair _ h01 _ _ => simp [he0] at h01
      | bot _ h01 _ _ => simp [he0] at h01
      | botBotEmpty _ h01 _ => simp [he0] at h01
      | botBotValue _ h01 _ _ _ => simp [he0] at h01
      | mutLoanRight _ h01 _ _ => simp [he0] at h01
      | shrLoanRight _ h01 _ _ => simp [he0] at h01
  | @virtualMutLoan Λ1 w w' w_inner w'_inner α_s α β
      τ_s τ'_s τ_f τ'_f he0 he1 hle heq htarget hshared hfuture
      hrec hty ih =>
      cases h₀ with
      | refl he =>
          subst he
          exact Subtype.virtualMutLoan he0 he1 hle heq htarget hshared
            hfuture (hrec.anti hΛ) hty
      | @virtualMutLoan Λ0 x x' x_inner m_inner γ_s γ δ
          σ_s σ'_s σ_f σ'_f h00 h01 hle0 heq0 htarget0 hshared0
          hfuture0 hrec0 hty0 =>
          injection (h01.symm.trans he0)
          subst_vars
          have hvInner : x_inner.loanSet ⊆ Λ := by
            intro ℓ hmem
            exact hv (by simpa using hmem)
          have hvMiddle : m_inner.loanSet ⊆ Λ1 := by
            intro ℓ hmem
            exact hv' (by simpa using hmem)
          exact Subtype.virtualMutLoan rfl rfl
            (BC.LftLe.trans hle0 hle)
            (EqSharedSubtype.trans heq0 heq)
            htarget hshared
            (BC.Subtype.trans hfuture0 hfuture)
            (ih hrec0 hvInner hΛ hvMiddle) hty
      | @mutLoanRight Λ0 x x' x_inner m_inner γ_s γ σ_s σ_f
          h00 h01 hle0 hreg0 hshared0 hrec0 hty0 =>
          injection (h01.symm.trans he0)
          subst_vars
          have hvInner : x_inner.loanSet ⊆ Λ := by
            intro ℓ hmem
            exact hv hmem
          have hvMiddle : m_inner.loanSet ⊆ Λ1 := by
            intro ℓ hmem
            exact hv' (by simpa using hmem)
          exact Subtype.mutLoanRight rfl rfl
            (BC.LftLe.trans hle0 hle) htarget hshared
            (ih hrec0 hvInner hΛ hvMiddle) hty
      | mutBorrow _ h01 _ _ _ => simp [he0] at h01
      | shrBorrow _ h01 _ _ => simp [he0] at h01
      | mutLoan _ h01 _ _ => simp [he0] at h01
      | shrLoan _ h01 _ _ => simp [he0] at h01
      | box _ h01 _ => simp [he0] at h01
      | pair _ h01 _ _ => simp [he0] at h01
      | bot _ h01 _ _ => simp [he0] at h01
      | botBotEmpty _ h01 _ => simp [he0] at h01
      | botBotValue _ h01 _ _ _ => simp [he0] at h01
      | shrLoanRight _ h01 _ _ => simp [he0] at h01
  | @shrLoan Λ1 w w' w_inner w'_inner k α β he0 he1 hle hrec ih =>
      cases h₀ with
      | refl he =>
          subst he
          exact Subtype.shrLoan he0 he1 hle (hrec.anti hΛ)
      | @shrLoan Λ0 x x' x_inner m_inner j γ δ h00 h01 hle0 hrec0 =>
          injection (h01.symm.trans he0) with eℓ eα ev
          subst k; subst α; subst w_inner
          have hvInner : x_inner.loanSet ⊆ Λ := by
            intro ℓ hmem
            exact hv (by rw [h00, Value.loanSet_shrLoan]; exact Finset.mem_insert.mpr (Or.inr hmem))
          have hvMiddle : m_inner.loanSet ⊆ Λ1 := by
            intro ℓ hmem
            exact hv' (by rw [h01, Value.loanSet_shrLoan]; exact Finset.mem_insert.mpr (Or.inr hmem))
          exact Subtype.shrLoan h00 he1 (BC.LftLe.trans hle0 hle)
            (ih hrec0 hvInner hΛ hvMiddle)
      | @shrLoanRight Λ0 x x' x_inner m_inner j γ h00 h01 hfresh0 hrec0 =>
          injection (h01.symm.trans he0) with eℓ eα ev
          subst k; subst α; subst w_inner
          have hkUsed : j ∈ Λ1 := by
            exact hv' (by rw [h01, Value.loanSet_shrLoan]; simp)
          have hvInner : x_inner.loanSet ⊆ insert j Λ := by
            intro ℓ hmem
            exact Finset.mem_insert.mpr (Or.inr (hv (by rw [h00]; exact hmem)))
          have hΛInsert : insert j Λ ⊆ Λ1 := by
            intro ℓ hmem
            rcases Finset.mem_insert.mp hmem with rfl | hmem
            · exact hkUsed
            · exact hΛ hmem
          have hvMiddle : m_inner.loanSet ⊆ Λ1 := by
            intro ℓ hmem
            exact hv' (by rw [h01, Value.loanSet_shrLoan]; exact Finset.mem_insert.mpr (Or.inr hmem))
          exact Subtype.shrLoanRight h00 he1 hfresh0
            (ih hrec0 hvInner hΛInsert hvMiddle)
      | mutBorrow _ h01 _ _ _ => simp [he0] at h01
      | shrBorrow _ h01 _ _ => simp [he0] at h01
      | mutLoan _ h01 _ _ => simp [he0] at h01
      | virtualMutLoan _ h01 _ _ _ _ => simp [he0] at h01
      | box _ h01 _ => simp [he0] at h01
      | pair _ h01 _ _ => simp [he0] at h01
      | bot _ h01 _ _ => simp [he0] at h01
      | botBotEmpty _ h01 _ => simp [he0] at h01
      | botBotValue _ h01 _ _ _ => simp [he0] at h01
      | mutLoanRight _ h01 _ _ _ _ _ => simp [he0] at h01
  | @box Λ1 w w' v_inner v'_inner he0 he1 hrec ih =>
      cases h₀ with
      | refl he =>
          subst he
          exact Subtype.box he0 he1 (hrec.anti hΛ)
      | @box Λ0 x x' a_inner m_inner h00 h01 hrec0 =>
          injection (h01.symm.trans he0) with hinner
          subst v_inner
          have hvInner : a_inner.loanSet ⊆ Λ := by
            intro ℓ hmem
            exact hv (by rw [h00]; simpa using hmem)
          have hvMiddle : m_inner.loanSet ⊆ Λ1 := by
            intro ℓ hmem
            exact hv' (by rw [h01]; simpa using hmem)
          exact Subtype.box h00 he1 (ih hrec0 hvInner hΛ hvMiddle)
      | mutBorrow _ h01 _ _ _ => simp [he0] at h01
      | shrBorrow _ h01 _ _ => simp [he0] at h01
      | mutLoan _ h01 _ _ => simp [he0] at h01
      | virtualMutLoan _ h01 _ _ _ _ => simp [he0] at h01
      | shrLoan _ h01 _ _ => simp [he0] at h01
      | pair _ h01 _ _ => simp [he0] at h01
      | bot _ h01 _ _ => simp [he0] at h01
      | botBotEmpty _ h01 _ => simp [he0] at h01
      | botBotValue _ h01 _ _ _ => simp [he0] at h01
      | mutLoanRight _ h01 _ _ => simp [he0] at h01
      | shrLoanRight _ h01 _ _ => simp [he0] at h01
  | @pair Λ1 w w' v₁ v₂ v'₁ v'₂ he0 he1 hrec1 hrec2 ih1 ih2 =>
      cases h₀ with
      | refl he =>
          subst he
          exact Subtype.pair he0 he1 (hrec1.anti hΛ)
            (hrec2.anti (Finset.union_subset_union hΛ Finset.Subset.rfl))
      | @pair Λ0 x x' a₁ a₂ m₁ m₂ h00 h01 hleft hright =>
          injection (h01.symm.trans he0) with h₁ h₂
          subst v₁; subst v₂
          have hv1 : a₁.loanSet ⊆ Λ := by
            intro ℓ hmem
            exact hv (by rw [h00, Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inl hmem))
          have hv2 : a₂.loanSet ⊆ Λ ∪ m₁.loanSet := by
            intro ℓ hmem
            exact Finset.mem_union.mpr (Or.inl
              (hv (by rw [h00, Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inr hmem))))
          have hvMiddle1 : m₁.loanSet ⊆ Λ1 := by
            intro ℓ hmem
            exact hv' (by rw [h01, Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inl hmem))
          have hvMiddle2 : m₂.loanSet ⊆ Λ1 ∪ v'₁.loanSet := by
            intro ℓ hmem
            exact Finset.mem_union.mpr (Or.inl
              (hv' (by rw [h01, Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inr hmem))))
          have hvMiddle2Base : m₂.loanSet ⊆ Λ1 := by
            intro ℓ hmem
            exact hv' (by rw [h01, Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inr hmem))
          have hΛ2 : Λ ∪ m₁.loanSet ⊆ Λ1 ∪ v'₁.loanSet := by
            intro ℓ hmem
            rcases Finset.mem_union.mp hmem with hmem | hmem
            · exact Finset.mem_union.mpr (Or.inl (hΛ hmem))
            · exact Finset.mem_union.mpr (Or.inr (hrec1.loans_subset hmem))
          have hsecondSmall :=
            ih2 (Λ := Λ ∪ m₁.loanSet) hright hv2 hΛ2 hvMiddle2
          have hset : Λ ∪ m₁.loanSet ⊆ Λ ∪ v'₁.loanSet :=
            Finset.union_subset_union Finset.Subset.rfl hrec1.loans_subset
          have hfreshGrow :
              ∀ ℓ ∈ Λ ∪ v'₁.loanSet, ℓ ∉ Λ ∪ m₁.loanSet → ℓ ∉ v'₂.loanSet := by
            intro ℓ hbig hnot htarget
            have hfinal1 : ℓ ∈ v'₁.loanSet := by
              rcases Finset.mem_union.mp hbig with hmem | hmem
              · exact (hnot (Finset.mem_union.mpr (Or.inl hmem))).elim
              · exact hmem
            have hnotMiddle1 : ℓ ∉ m₁.loanSet :=
              fun hmem => hnot (Finset.mem_union.mpr (Or.inr hmem))
            have hnotBase : ℓ ∉ Λ1 :=
              hrec1.newLoan_fresh hfinal1 hnotMiddle1
            have hnotMiddle2 : ℓ ∉ m₂.loanSet :=
              fun hmem => hnotBase (hvMiddle2Base hmem)
            have hnew2 := hrec2.newLoan_fresh htarget hnotMiddle2
            exact hnew2 (Finset.mem_union.mpr (Or.inr hfinal1))
          exact Subtype.pair h00 he1
            (ih1 hleft hv1 hΛ hvMiddle1)
            (hsecondSmall.grow hset hfreshGrow)
      | mutBorrow _ h01 _ _ _ => simp [he0] at h01
      | shrBorrow _ h01 _ _ => simp [he0] at h01
      | mutLoan _ h01 _ _ => simp [he0] at h01
      | virtualMutLoan _ h01 _ _ _ _ => simp [he0] at h01
      | shrLoan _ h01 _ _ => simp [he0] at h01
      | box _ h01 _ => simp [he0] at h01
      | bot _ h01 _ _ => simp [he0] at h01
      | botBotEmpty _ h01 _ => simp [he0] at h01
      | botBotValue _ h01 _ _ _ => simp [he0] at h01
      | mutLoanRight _ h01 _ _ => simp [he0] at h01
      | shrLoanRight _ h01 _ _ => simp [he0] at h01
  | botBotEmpty he0 he1 hc =>
      cases h₀ with
      | refl he =>
          subst he
          exact Subtype.botBotEmpty he0 he1 hc
      | botBotEmpty h00 h01 hc0 =>
          injection (h01.symm.trans he0) with _ hτ
          subst hτ
          exact Subtype.botBotEmpty h00 he1 (BC.Compat.trans hc0 hc)
      | mutBorrow _ h01 _ _ _ => simp [he0] at h01
      | shrBorrow _ h01 _ _ => simp [he0] at h01
      | mutLoan _ h01 _ _ => simp [he0] at h01
      | virtualMutLoan _ h01 _ _ _ _ => simp [he0] at h01
      | shrLoan _ h01 _ _ => simp [he0] at h01
      | box _ h01 _ => simp [he0] at h01
      | pair _ h01 _ _ => simp [he0] at h01
      | bot _ h01 _ _ => simp [he0] at h01
      | botBotValue _ h01 _ _ _ => simp [he0] at h01
      | mutLoanRight _ h01 _ _ => simp [he0] at h01
      | shrLoanRight _ h01 _ _ => simp [he0] at h01
  | @botBotValue Λ1 w w' w_inner z_inner τ τ_b τ_w
      he0 he1 hc hrec hforget hto htarget ih =>
      cases h₀ with
      | refl he =>
          subst he
          exact Subtype.botBotValue he0 he1 hc (hrec.anti hΛ)
            hforget hto htarget
      | @bot Λ0 x x' x_inner m_inner σ σ_w
          h00 h01 hrec0 hforget0 hto0 htarget0 =>
          injection (h01.symm.trans he0) with hm hτ
          injection hm with hinner
          subst w_inner; subst τ
          have hvInner : x_inner.loanSet ⊆ Λ := by
            intro ℓ hmem
            exact hv (by rw [h00]; exact hmem)
          have hvMiddle : m_inner.loanSet ⊆ Λ1 := by
            intro ℓ hmem
            exact hv' (by rw [h01, Value.loanSet_bot_some]; exact hmem)
          exact Subtype.bot h00 he1
            (ih hrec0 hvInner hΛ hvMiddle)
            hforget hto htarget
      | @botBotValue Λ0 x x' x_inner m_inner σ σ_b σ_w
          h00 h01 hc0 hrec0 hforget0 hto0 htarget0 =>
          injection (h01.symm.trans he0) with hm hτ
          injection hm with hinner
          subst w_inner; subst τ
          have hvInner : x_inner.loanSet ⊆ Λ := by
            intro ℓ hmem
            exact hv (by rw [h00, Value.loanSet_bot_some]; exact hmem)
          have hvMiddle : m_inner.loanSet ⊆ Λ1 := by
            intro ℓ hmem
            exact hv' (by rw [h01, Value.loanSet_bot_some]; exact hmem)
          exact Subtype.botBotValue h00 he1 (BC.Compat.trans hc0 hc)
            (ih hrec0 hvInner hΛ hvMiddle)
            hforget hto htarget
      | mutBorrow _ h01 _ _ _ => simp [he0] at h01
      | shrBorrow _ h01 _ _ => simp [he0] at h01
      | mutLoan _ h01 _ _ => simp [he0] at h01
      | virtualMutLoan _ h01 _ _ _ _ => simp [he0] at h01
      | shrLoan _ h01 _ _ => simp [he0] at h01
      | box _ h01 _ => simp [he0] at h01
      | pair _ h01 _ _ => simp [he0] at h01
      | botBotEmpty _ h01 _ => simp [he0] at h01
      | mutLoanRight _ h01 _ _ => simp [he0] at h01
      | shrLoanRight _ h01 _ _ => simp [he0] at h01

end BorrowCheck.LLBCA
