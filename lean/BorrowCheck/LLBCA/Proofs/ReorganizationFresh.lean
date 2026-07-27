import BorrowCheck.LLBCA.Reorganization
import BorrowCheck.LLBCA.Proofs.Sim.Acyclic
import BorrowCheck.BC.Proofs.Path

namespace BorrowCheck.LLBCA

def Value.depth : Value → Nat
  | .lit _ => 1
  | .pair v₀ v₁ => 1 + v₀.depth + v₁.depth
  | .mutLoan .. => 1
  | .mutBorrow _ _ _ v => 1 + v.depth
  | .virtualMutLoan _ _ v _ _ => 1 + v.depth
  | .shrLoan _ _ v => 1 + v.depth
  | .shrBorrow .. => 1
  | .box v => 1 + v.depth
  | .bot none _ => 1
  | .bot (some v) _ => 1 + v.depth

theorem BC.LftLe.addLive_aux {Γ : BC.LftCtx}
    {α β γ : Lifetime} (hfresh : Γ.fresh α)
    (h : BC.LftLe Γ β γ) :
    (β ≠ α → BC.LftLe (Γ.addLive α) β γ) ∧
    (γ = α → β ≠ α →
      ∃ δ, δ ≠ α ∧ ¬ BC.LftLive (Γ.addLive α) δ ∧
        BC.LftLe (Γ.addLive α) β δ) := by
  induction h with
  | refl heq =>
      constructor
      · exact fun _ => .refl heq
      · intro hγ hβ
        exact (hβ (heq.trans hγ)).elim
  | assum hmem =>
      constructor
      · exact fun _ => .assum hmem
      · intro hγ _
        have := (hfresh.2.2 _ hmem).2
        exact (this hγ).elim
  | @deadLe β γ hdead =>
      constructor
      · intro hβ
        exact .deadLe (by
          intro hlive
          simp only [BC.LftLive, BC.LftCtx.addLive,
            Set.mem_insert_iff] at hlive
          exact hlive.elim (fun heq => hβ heq) hdead)
      · intro _ hβ
        exact ⟨β, hβ, by
          intro hlive
          simp only [BC.LftLive, BC.LftCtx.addLive,
            Set.mem_insert_iff] at hlive
          exact hlive.elim (fun heq => hβ heq) hdead,
          .refl rfl⟩
  | @trans β δ γ h₀ h₁ ih₀ ih₁ =>
      constructor
      · intro hβ
        by_cases hδ : δ = α
        · obtain ⟨ε, hε, hdead, hβε⟩ := ih₀.2 hδ hβ
          exact .trans hβε (.deadLe hdead)
        · exact .trans (ih₀.1 hβ) (ih₁.1 hδ)
      · intro hγ hβ
        by_cases hδ : δ = α
        · exact ih₀.2 hδ hβ
        · obtain ⟨ε, hε, hdead, hδε⟩ := ih₁.2 hγ hδ
          exact ⟨ε, hε, hdead, .trans (ih₀.1 hβ) hδε⟩

theorem BC.LftLe.addLive_of_ne {Γ : BC.LftCtx} {α β γ : Lifetime}
    (hfresh : Γ.fresh α) (hβ : β ≠ α)
    (h : BC.LftLe Γ β γ) :
    BC.LftLe (Γ.addLive α) β γ :=
  (BC.LftLe.addLive_aux hfresh h).1 hβ

theorem BC.LftLe.addLive_to_fresh {Γ : BC.LftCtx}
    {α β : Lifetime}
    (hfresh : Γ.fresh α) (hβ : β ≠ α)
    (h : BC.LftLe Γ β α) :
    ∃ γ, γ ≠ α ∧ ¬ BC.LftLive (Γ.addLive α) γ ∧
      BC.LftLe (Γ.addLive α) β γ :=
  (BC.LftLe.addLive_aux hfresh h).2 rfl hβ

theorem BC.LftDead.addLive_of_ne {Γ : BC.LftCtx}
    {α β : Lifetime}
    (hfresh : Γ.fresh α) (hβ : β ≠ α)
    (h : BC.LftDead Γ β) :
    BC.LftDead (Γ.addLive α) β := by
  induction h with
  | mem hdead =>
      exact .mem (by
        intro hlive
        simp only [BC.LftLive, BC.LftCtx.addLive,
          Set.mem_insert_iff] at hlive
        exact hlive.elim (fun heq => hβ heq) hdead)
  | @leDead δ β hdead hle ih =>
      by_cases hδ : δ = α
      · subst δ
        obtain ⟨ε, hε, hdeadε, hβε⟩ :=
          BC.LftLe.addLive_to_fresh hfresh hβ hle
        exact .leDead (.mem hdeadε) hβε
      · exact .leDead (ih hδ)
          (BC.LftLe.addLive_of_ne hfresh hβ hle)

theorem BC.LftCtx.fresh_kill {Γ : BC.LftCtx} {α β : Lifetime}
    (hfresh : Γ.fresh α) :
    (Γ.kill β).fresh α := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun h => hfresh.1 h.1
  · exact fun h => hfresh.2.1 h.1
  · exact hfresh.2.2

theorem BC.LftCtx.addLive_kill {Γ : BC.LftCtx} {α β : Lifetime}
    (hne : α ≠ β) :
    (Γ.addLive α).kill β = (Γ.kill β).addLive α := by
  cases Γ with
  | mk live frozen constraints =>
      simp only [BC.LftCtx.addLive, BC.LftCtx.kill]
      congr 1
      ext x
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      aesop

theorem BC.SharedSubtype.addLive {Γ : BC.LftCtx}
    {α : Lifetime} {τ₀ τ₁ : BC.Value}
    (hfresh : Γ.fresh α)
    (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes)
    (h : BC.SharedSubtype Γ τ₀ τ₁) :
    BC.SharedSubtype (Γ.addLive α) τ₀ τ₁ := by
  induction h with
  | refl heq => exact .refl heq
  | mutBorrow he₀ he₁ hle hc hinner ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at h₀ h₁
      exact .mutBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfresh (Ne.symm h₁.1.1) hle) hc
        (ih hfresh h₀.2 h₁.2)
  | shrBorrow he₀ he₁ hle hinner ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at h₀ h₁
      exact .shrBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfresh (Ne.symm h₁.1) hle)
        (ih hfresh h₀.2 h₁.2)
  | mutLoan he₀ he₁ hle hinner ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at h₀ h₁
      refine .mutLoan rfl rfl
        (BC.LftLe.addLive_of_ne hfresh (Ne.symm h₀.1) hle) ?_
      rw [BC.LftCtx.addLive_kill h₁.1]
      exact ih (BC.LftCtx.fresh_kill hfresh) h₀.2 h₁.2
  | shrLoan he₀ he₁ hle hinner ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at h₀ h₁
      exact .shrLoan rfl rfl
        (BC.LftLe.addLive_of_ne hfresh (Ne.symm h₁.1) hle)
        (ih hfresh h₀.2 h₁.2)
  | box he₀ he₁ hinner ih =>
      subst_vars
      exact .box rfl rfl (ih hfresh h₀ h₁)
  | pair he₀ he₁ hleft hright ih₀ ih₁ =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₀ h₁
      exact .pair rfl rfl
        (ih₀ hfresh h₀.1 h₁.1)
        (ih₁ hfresh h₀.2 h₁.2)
  | bot he₀ he₁ hc =>
      exact .bot he₀ he₁ hc
  | mutLoanDeadLeft he₀ he₁ hdead hinner ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at h₀
      exact .mutLoanDeadLeft rfl rfl
        (BC.LftDead.addLive_of_ne hfresh (Ne.symm h₀.1) hdead)
        (ih hfresh h₀.2 h₁)
  | shrLoanLeft he₀ he₁ hinner ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at h₀
      exact .shrLoanLeft rfl rfl (ih hfresh h₀.2 h₁)
  | mutLoanRight he₀ he₁ hinner ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at h₁
      refine .mutLoanRight rfl rfl ?_
      rw [BC.LftCtx.addLive_kill h₁.1]
      exact ih (BC.LftCtx.fresh_kill hfresh) h₀ h₁.2
  | shrLoanDeadRight he₀ he₁ hdead hinner ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at h₁
      exact .shrLoanDeadRight rfl rfl
        (BC.LftDead.addLive_of_ne hfresh (Ne.symm h₁.1) hdead)
        (ih hfresh h₀ h₁.2)

private theorem BC.addLiveBoth : ∀ n,
    (∀ {Γ : BC.LftCtx} {α : Lifetime} {τ₀ τ₁ : BC.Value},
      Γ.fresh α → α ∉ τ₀.lifetimes → α ∉ τ₁.lifetimes →
      BC.Subtype Γ τ₀ τ₁ →
      2 * (sizeOf τ₀ + sizeOf τ₁) + 1 < n →
      BC.Subtype (Γ.addLive α) τ₀ τ₁) ∧
    (∀ {Γ : BC.LftCtx} {α : Lifetime} {track : Option Lifetime}
      {τ : BC.Value},
      Γ.fresh α → α ∉ τ.lifetimes →
      BC.Forgettable Γ track τ → 2 * sizeOf τ < n →
      BC.Forgettable (Γ.addLive α) track τ) := by
  intro n
  induction n with
  | zero =>
      exact ⟨fun _ _ _ _ hlt => by omega,
        fun _ _ _ hlt => by omega⟩
  | succ n ih =>
      constructor
      · intro Γ α τ₀ τ₁ hfresh h₀ h₁ hsub hlt
        cases hsub with
        | refl heq => exact .refl heq
        | mutBorrow he₀ he₁ hle hp hc =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at h₀ h₁
            exact .mutBorrow rfl rfl
              (BC.LftLe.addLive_of_ne hfresh (Ne.symm h₁.1.1) hle)
              (ih.1 hfresh h₁.1.2 h₀.1.2 hp (by simp_all; omega))
              (ih.1 hfresh h₀.2 h₁.2 hc (by simp_all; omega))
        | shrBorrow he₀ he₁ hle hss =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at h₀ h₁
            exact .shrBorrow rfl rfl
              (BC.LftLe.addLive_of_ne hfresh (Ne.symm h₁.1) hle)
              (BC.SharedSubtype.addLive hfresh h₀.2 h₁.2 hss)
        | mutLoan he₀ he₁ hle hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at h₀ h₁
            refine .mutLoan rfl rfl
              (BC.LftLe.addLive_of_ne hfresh (Ne.symm h₀.1) hle) ?_
            rw [BC.LftCtx.addLive_kill h₁.1]
            exact ih.1 (BC.LftCtx.fresh_kill hfresh) h₀.2 h₁.2
              hinner (by simp_all; omega)
        | shrLoan he₀ he₁ hle hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at h₀ h₁
            exact .shrLoan rfl rfl
              (BC.LftLe.addLive_of_ne hfresh (Ne.symm h₀.1) hle)
              (ih.1 hfresh h₀.2 h₁.2 hinner (by simp_all; omega))
        | box he₀ he₁ hinner =>
            subst_vars
            exact .box rfl rfl
              (ih.1 hfresh h₀ h₁ hinner (by simp_all; omega))
        | pair he₀ he₁ hleft hright =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              not_or] at h₀ h₁
            exact .pair rfl rfl
              (ih.1 hfresh h₀.1 h₁.1 hleft (by simp_all; omega))
              (ih.1 hfresh h₀.2 h₁.2 hright (by simp_all; omega))
        | bot he₀ he₁ hforget hc =>
            subst_vars
            exact .bot rfl rfl
              (ih.2 hfresh h₀ hforget (by simp_all; omega)) hc
        | mutLoanDeadLeft he₀ he₁ hdead hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at h₀
            exact .mutLoanDeadLeft rfl rfl
              (BC.LftDead.addLive_of_ne hfresh (Ne.symm h₀.1) hdead)
              (ih.1 hfresh h₀.2 h₁ hinner (by simp_all; omega))
        | shrLoanDeadLeft he₀ he₁ hdead hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at h₀
            exact .shrLoanDeadLeft rfl rfl
              (BC.LftDead.addLive_of_ne hfresh (Ne.symm h₀.1) hdead)
              (ih.1 hfresh h₀.2 h₁ hinner (by simp_all; omega))
        | mutLoanRight he₀ he₁ hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at h₁
            refine .mutLoanRight rfl rfl ?_
            rw [BC.LftCtx.addLive_kill h₁.1]
            exact ih.1 (BC.LftCtx.fresh_kill hfresh) h₀ h₁.2
              hinner (by simp_all; omega)
        | shrLoanRight he₀ he₁ hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at h₁
            exact .shrLoanRight rfl rfl
              (ih.1 hfresh h₀ h₁.2 hinner (by simp_all; omega))
      · intro Γ α track τ hfresh hτ hforget hlt
        cases hforget with
        | box heq hinner =>
            subst_vars
            exact .box rfl
              (ih.2 hfresh hτ hinner (by simp_all; omega))
        | pair heq hleft hright =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              not_or] at hτ
            exact .pair rfl
              (ih.2 hfresh hτ.1 hleft (by simp_all; omega))
              (ih.2 hfresh hτ.2 hright (by simp_all; omega))
        | lit heq => exact .lit heq
        | mutBorrow heq hsub hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at hτ
            refine .mutBorrow rfl ?_ ?_
            · rw [BC.LftCtx.addLive_kill hτ.1.1]
              exact ih.1 (BC.LftCtx.fresh_kill hfresh)
                hτ.2 hτ.1.2 hsub (by simp_all; omega)
            · exact ih.2 hfresh hτ.2 hinner (by simp_all; omega)
        | shrBorrow heq => exact .shrBorrow heq
        | @mutLoan _ track _ β inner heq hdead hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at hτ
            refine .mutLoan rfl ?_ ?_
            · cases track with
              | none =>
                  exact BC.LftDead.addLive_of_ne hfresh
                    (Ne.symm hτ.1) hdead
              | some δ =>
                  by_cases hδα : δ = α
                  · subst δ
                    simpa [BC.LftCtx.killOpt, BC.LftCtx.addLive,
                      BC.LftCtx.kill] using hdead
                  · rw [show
                      (Γ.addLive α).killOpt (some δ) =
                        (Γ.kill δ).addLive α by
                        simp only [BC.LftCtx.killOpt]
                        exact BC.LftCtx.addLive_kill (Ne.symm hδα)]
                    exact BC.LftDead.addLive_of_ne
                      (BC.LftCtx.fresh_kill hfresh)
                      (Ne.symm hτ.1) hdead
            · rw [BC.LftCtx.addLive_kill hτ.1]
              exact ih.2 (BC.LftCtx.fresh_kill hfresh)
                hτ.2 hinner (by simp_all; omega)
        | @shrLoan _ track _ β inner heq hdead hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at hτ
            refine .shrLoan rfl ?_ ?_
            · cases track with
              | none =>
                  exact BC.LftDead.addLive_of_ne hfresh
                    (Ne.symm hτ.1) hdead
              | some δ =>
                  by_cases hδα : δ = α
                  · subst δ
                    simpa [BC.LftCtx.killOpt, BC.LftCtx.addLive,
                      BC.LftCtx.kill] using hdead
                  · rw [show
                      (Γ.addLive α).killOpt (some δ) =
                        (Γ.kill δ).addLive α by
                        simp only [BC.LftCtx.killOpt]
                        exact BC.LftCtx.addLive_kill (Ne.symm hδα)]
                    exact BC.LftDead.addLive_of_ne
                      (BC.LftCtx.fresh_kill hfresh)
                      (Ne.symm hτ.1) hdead
            · rw [BC.LftCtx.addLive_kill hτ.1]
              exact ih.2 (BC.LftCtx.fresh_kill hfresh)
                hτ.2 hinner (by simp_all; omega)
        | bot heq => exact .bot heq

theorem BC.Subtype.addLive {Γ : BC.LftCtx}
    {α : Lifetime} {τ₀ τ₁ : BC.Value}
    (hfresh : Γ.fresh α)
    (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes)
    (h : BC.Subtype Γ τ₀ τ₁) :
    BC.Subtype (Γ.addLive α) τ₀ τ₁ :=
  (BC.addLiveBoth (2 * (sizeOf τ₀ + sizeOf τ₁) + 2)).1
    hfresh h₀ h₁ h (by omega)

theorem BC.Forgettable.addLive {Γ : BC.LftCtx}
    {α : Lifetime} {track : Option Lifetime} {τ : BC.Value}
    (hfresh : Γ.fresh α) (hτ : α ∉ τ.lifetimes)
    (h : BC.Forgettable Γ track τ) :
    BC.Forgettable (Γ.addLive α) track τ :=
  (BC.addLiveBoth (2 * sizeOf τ + 1)).2
    hfresh hτ h (by omega)

theorem BC.Value.AllLive.not_mem_lifetimes {Γ : BC.LftCtx}
    {α : Lifetime} {τ : BC.Value}
    (hfresh : Γ.fresh α) (h : BC.Value.AllLive Γ τ) :
    α ∉ τ.lifetimes := by
  induction τ with
  | lit => simp [BC.Value.lifetimes]
  | pair τ₀ τ₁ ih₀ ih₁ =>
      simpa [BC.Value.lifetimes] using
        And.intro (ih₀ h.1) (ih₁ h.2)
  | mutBorrow β τ_p τ_c ihp ihc =>
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or]
      exact ⟨⟨fun heq => hfresh.1 (heq ▸ h.1),
        ihp h.2.1⟩, ihc h.2.2⟩
  | shrBorrow β τ ih =>
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or]
      exact ⟨fun heq => hfresh.1 (heq ▸ h.1), ih h.2⟩
  | mutLoan β τ ih =>
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or]
      exact ⟨fun heq => hfresh.1 (heq ▸ h.1), ih h.2⟩
  | shrLoan β τ ih =>
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or]
      exact ⟨fun heq => hfresh.1 (heq ▸ h.1), ih h.2⟩
  | box τ ih =>
      exact ih h
  | bot =>
      simp [BC.Value.lifetimes]

theorem BC.Value.AllLive.addLive {Γ : BC.LftCtx}
    {α : Lifetime} {τ : BC.Value}
    (h : BC.Value.AllLive Γ τ) :
    BC.Value.AllLive (Γ.addLive α) τ := by
  induction τ with
  | lit => trivial
  | pair τ₀ τ₁ ih₀ ih₁ => exact ⟨ih₀ h.1, ih₁ h.2⟩
  | mutBorrow β τ_p τ_c ihp ihc =>
      exact ⟨by
        simpa [BC.LftLive, BC.LftCtx.addLive] using
          Set.mem_insert_of_mem α h.1,
        ihp h.2.1, ihc h.2.2⟩
  | shrBorrow β τ ih =>
      exact ⟨by
        simpa [BC.LftLive, BC.LftCtx.addLive] using
          Set.mem_insert_of_mem α h.1,
        ih h.2⟩
  | mutLoan β τ ih =>
      exact ⟨by
        simpa [BC.LftLive, BC.LftCtx.addLive] using
          Set.mem_insert_of_mem α h.1,
        ih h.2⟩
  | shrLoan β τ ih =>
      exact ⟨by
        simpa [BC.LftLive, BC.LftCtx.addLive] using
          Set.mem_insert_of_mem α h.1,
        ih h.2⟩
  | box τ ih => exact ih h
  | bot => trivial

theorem Value.AllLive.not_mem_lifetimes {Γ : BC.LftCtx}
    {α : Lifetime} {v : Value}
    (hfresh : Γ.fresh α) (hal : Value.AllLive Γ v) :
    α ∉ v.lifetimes := by
  induction hdepth : v.depth using Nat.strong_induction_on generalizing v with
  | h n ih =>
    cases v with
    | lit => simp [Value.lifetimes]
    | pair v₀ v₁ =>
      simpa [Value.lifetimes] using
        And.intro
          (ih v₀.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hal.1 rfl)
          (ih v₁.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hal.2 rfl)
    | mutLoan ℓ α_s β τ_s τ_f =>
      simp only [Value.lifetimes, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨⟨⟨fun heq => hfresh.1 (heq ▸ hal.1),
        fun heq => hfresh.1 (heq ▸ hal.2.1)⟩,
        BC.Value.AllLive.not_mem_lifetimes hfresh hal.2.2.1⟩,
        BC.Value.AllLive.not_mem_lifetimes hfresh hal.2.2.2⟩
    | mutBorrow ℓ β τ_p w =>
      simp only [Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or]
      exact ⟨⟨fun heq => hfresh.1 (heq ▸ hal.1),
        BC.Value.AllLive.not_mem_lifetimes hfresh hal.2.1⟩,
        ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
          hal.2.2 rfl⟩
    | virtualMutLoan α_s β w τ_s τ_f =>
      simp only [Value.lifetimes, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨⟨⟨⟨fun heq => hfresh.1 (heq ▸ hal.1),
        fun heq => hfresh.1 (heq ▸ hal.2.1)⟩,
        ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
          hal.2.2.1 rfl⟩,
        BC.Value.AllLive.not_mem_lifetimes hfresh hal.2.2.2.1⟩,
        BC.Value.AllLive.not_mem_lifetimes hfresh hal.2.2.2.2⟩
    | shrLoan ℓ β w =>
      simp only [Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or]
      exact ⟨fun heq => hfresh.1 (heq ▸ hal.1),
        ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
          hal.2 rfl⟩
    | shrBorrow ℓ P β τ =>
      simp only [Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or]
      exact ⟨fun heq => hfresh.1 (heq ▸ hal.1),
        BC.Value.AllLive.not_mem_lifetimes hfresh hal.2⟩
    | box w =>
      exact ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
        (v := w) hal rfl
    | bot inner τ =>
      cases inner with
      | none => simp [Value.lifetimes]
      | some w =>
          exact ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
            (v := w) hal rfl

theorem Value.AllLive.addLive {Γ : BC.LftCtx}
    {α : Lifetime} {v : Value}
    (hal : Value.AllLive Γ v) :
    Value.AllLive (Γ.addLive α) v := by
  induction hdepth : v.depth using Nat.strong_induction_on generalizing v with
  | h n ih =>
    cases v with
    | lit => trivial
    | pair v₀ v₁ =>
      exact ⟨
        ih v₀.depth (by simp [Value.depth] at hdepth ⊢; omega) hal.1 rfl,
        ih v₁.depth (by simp [Value.depth] at hdepth ⊢; omega) hal.2 rfl⟩
    | mutLoan ℓ α_s β τ_s τ_f =>
      exact ⟨by
        simpa [BC.LftLive, BC.LftCtx.addLive] using
          Set.mem_insert_of_mem α hal.1,
        by
          simpa [BC.LftLive, BC.LftCtx.addLive] using
            Set.mem_insert_of_mem α hal.2.1,
        BC.Value.AllLive.addLive hal.2.2.1,
        BC.Value.AllLive.addLive hal.2.2.2⟩
    | mutBorrow ℓ β τ_p w =>
      exact ⟨by
        simpa [BC.LftLive, BC.LftCtx.addLive] using
          Set.mem_insert_of_mem α hal.1,
        BC.Value.AllLive.addLive hal.2.1,
        ih w.depth (by simp [Value.depth] at hdepth ⊢; omega) hal.2.2 rfl⟩
    | virtualMutLoan α_s β w τ_s τ_f =>
      exact ⟨by
        simpa [BC.LftLive, BC.LftCtx.addLive] using
          Set.mem_insert_of_mem α hal.1,
        by
          simpa [BC.LftLive, BC.LftCtx.addLive] using
            Set.mem_insert_of_mem α hal.2.1,
        ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
          hal.2.2.1 rfl,
        BC.Value.AllLive.addLive hal.2.2.2.1,
        BC.Value.AllLive.addLive hal.2.2.2.2⟩
    | shrLoan ℓ β w =>
      exact ⟨by
        simpa [BC.LftLive, BC.LftCtx.addLive] using
          Set.mem_insert_of_mem α hal.1,
        ih w.depth (by simp [Value.depth] at hdepth ⊢; omega) hal.2 rfl⟩
    | shrBorrow ℓ P β τ =>
      exact ⟨by
        simpa [BC.LftLive, BC.LftCtx.addLive] using
          Set.mem_insert_of_mem α hal.1,
        BC.Value.AllLive.addLive hal.2⟩
    | box w =>
      exact ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
        (v := w) hal rfl
    | bot inner τ =>
      cases inner with
      | none => trivial
      | some w =>
          exact ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
            (v := w) hal rfl

theorem HasType.addLive {Γ : BC.LftCtx} {α : Lifetime}
    {v : Value} {τ : BC.Value}
    (hfresh : Γ.fresh α)
    (halv : Value.AllLive Γ v) (halτ : BC.Value.AllLive Γ τ)
    (h : HasType Γ v τ) :
    HasType (Γ.addLive α) v τ := by
  obtain ⟨σ, hto, hsub⟩ := h
  have halσ : BC.Value.AllLive Γ σ := toBC_allLive halv hto
  exact ⟨σ, hto, BC.Subtype.addLive hfresh
    (BC.Value.AllLive.not_mem_lifetimes hfresh halσ)
    (BC.Value.AllLive.not_mem_lifetimes hfresh halτ) hsub⟩

theorem Forgettable.addLive {Γ : BC.LftCtx} {α : Lifetime}
    {track : Option Lifetime} {v : Value}
    (hfresh : Γ.fresh α) (hal : Value.AllLive Γ v)
    (h : Forgettable Γ track v) :
    Forgettable (Γ.addLive α) track v := by
  obtain ⟨τ, hto, hforget⟩ := h
  have halτ : BC.Value.AllLive Γ τ := toBC_allLive hal hto
  exact ⟨τ, hto, BC.Forgettable.addLive hfresh
    (BC.Value.AllLive.not_mem_lifetimes hfresh halτ) hforget⟩

theorem WellTyped.addLive {Γ : BC.LftCtx} {α : Lifetime}
    {v : Value} (hfresh : Γ.fresh α)
    (hal : Value.AllLive Γ v) (h : WellTyped Γ v) :
    WellTyped (Γ.addLive α) v := by
  induction h with
  | lit heq => exact .lit heq
  | pair heq h₀ h₁ ih₀ ih₁ =>
      subst_vars
      exact .pair rfl (ih₀ hal.1) (ih₁ hal.2)
  | mutLoan heq => exact .mutLoan heq
  | mutBorrow heq hty hc hwt ih =>
      subst_vars
      obtain ⟨σ, hto, hsub⟩ := hty
      exact .mutBorrow rfl
        ⟨σ, hto, BC.Subtype.refl rfl⟩
        (BC.Compat.trans hsub.toCompat hc)
        (ih hal.2.2)
  | virtualMutLoan heq hwt ih =>
      subst_vars
      exact .virtualMutLoan rfl (ih hal.2.2.1)
  | shrLoan heq hwt ih =>
      subst_vars
      exact .shrLoan rfl (ih hal.2)
  | shrBorrow heq => exact .shrBorrow heq
  | box heq hwt ih =>
      subst_vars
      exact .box rfl (ih hal)
  | @bot v inner τ heq hforget hcompat hwt ih =>
      subst_vars
      refine .bot rfl ?_ hcompat ?_
      · intro w hw
        apply Forgettable.addLive hfresh
        · cases inner with
          | none => simp at hw
          | some u =>
              simp only [Option.mem_def, Option.some.injEq] at hw
              subst w
              exact hal
        · exact hforget w hw
      · intro w hw
        apply ih w hw
        cases inner with
        | none => simp at hw
        | some u =>
            simp only [Option.mem_def, Option.some.injEq] at hw
            subst w
            exact hal

theorem BC.LftLe.addLive_fresh_left {Γ : BC.LftCtx}
    {α β : Lifetime} (hfresh : Γ.fresh α)
    (h : BC.LftLe (Γ.addLive α) α β) :
    β = α := by
  have key : ∀ {δ ε : Lifetime},
      BC.LftLe (Γ.addLive α) δ ε → δ = α → ε = α := by
    intro δ ε hδε
    induction hδε with
    | refl heq =>
        intro hδ
        exact heq ▸ hδ
    | assum hmem =>
        intro hδ
        rw [hδ] at hmem
        exact ((hfresh.2.2 _ hmem).1 rfl).elim
    | trans _ _ ih₀ ih₁ =>
        intro hδ
        exact ih₁ (ih₀ hδ)
    | deadLe hdead =>
        intro hδ
        rw [hδ] at hdead
        exact (hdead (by
          simp [BC.LftLive, BC.LftCtx.addLive])).elim
  exact key h rfl

theorem LftCtxWellFormed.addLive {Γ : BC.LftCtx}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (h : LftCtxWellFormed Γ) :
    LftCtxWellFormed (Γ.addLive α) := by
  constructor
  · intro β hβ
    exact Set.mem_insert_of_mem α (h.1 hβ)
  · intro β γ hβ hle
    rcases Set.mem_insert_iff.mp hβ with rfl | hβ
    · have heq := BC.LftLe.addLive_fresh_left hfresh hle
      subst γ
      simp [BC.LftLive, BC.LftCtx.addLive]
    · have key : ∀ {δ ε : Lifetime},
          BC.LftLe (Γ.addLive α) δ ε →
          BC.LftLive Γ δ → BC.LftLive Γ ε := by
        intro δ ε hδε hδ
        induction hδε with
        | refl heq => simpa [heq] using hδ
        | assum hmem => exact h.2 _ _ hδ (.assum hmem)
        | trans _ _ ih₀ ih₁ => exact ih₁ (ih₀ hδ)
        | deadLe hdead =>
            exact (hdead (by
              simpa [BC.LftLive, BC.LftCtx.addLive] using
                Set.mem_insert_of_mem α hδ)).elim
      exact Set.mem_insert_of_mem α (key hle hβ)

def Capa.NoLifetime (α : Lifetime) : Capa → Prop
  | .deref β => β ≠ α
  | _ => True

theorem PlaceEval.addLive {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} {π π' : BC.Path} {v v' : Value}
    {P : Projs} {k : Capa}
    (hfresh : Γ.fresh α) (hk : k.NoLifetime α)
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval (Γ.addLive α) Ω π v P k v' π' := by
  induction h with
  | base hP hv => exact .base hP hv
  | derefBox hv hP _ ih => exact .derefBox hv hP (ih hk)
  | derefMutBorrow hv hP hallow _ ih =>
      exact .derefMutBorrow hv hP hallow (ih hk)
  | derefMutBorrowDerefCapa hv hP heq hread hle _ ih =>
      exact .derefMutBorrowDerefCapa hv hP heq hread
        (BC.LftLe.addLive_of_ne hfresh
          (by simpa [Capa.NoLifetime, heq] using hk) hle)
        (ih hk)
  | derefShrBorrow hv hread hPk hallow _ ih =>
      refine .derefShrBorrow hv hread hPk ?_ (ih hk)
      rcases hallow with himmut | ⟨β, heq, hle⟩
      · exact Or.inl himmut
      · have hβ : β ≠ α := by
          rw [heq] at hk
          exact hk
        exact Or.inr ⟨β, heq,
          BC.LftLe.addLive_of_ne hfresh hβ hle⟩
  | enterSharedLoan hv hne _ ih =>
      exact .enterSharedLoan hv hne (ih hk)
  | enterVirtualMutLoan hv hallow _ ih =>
      exact .enterVirtualMutLoan hv hallow (ih hk)
  | enterVirtualBottom hv _ ih =>
      exact .enterVirtualBottom hv (ih hk)
  | fieldFst hv hP _ ih =>
      exact .fieldFst hv hP (ih hk)
  | fieldSnd hv hP _ ih =>
      exact .fieldSnd hv hP (ih hk)

def Env.NoLifetime (α : Lifetime) (Ω : Env) : Prop :=
  ∀ {π : BC.Path} {v : Value}, EnvRead Ω π v → α ∉ v.lifetimes

theorem Env.WellFormed.noLifetime {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (h : Env.WellFormed Γ Ω) :
    Ω.NoLifetime α := by
  intro π v hread
  exact Value.AllLive.not_mem_lifetimes hfresh
    (h.allLive_of_envRead hread)

theorem PlaceEval.noLifetime {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} {π π' : BC.Path} {v v' : Value}
    {P : Projs} {k : Capa}
    (henv : Ω.NoLifetime α) (hv : α ∉ v.lifetimes)
    (h : PlaceEval Γ Ω π v P k v' π') :
    α ∉ v'.lifetimes := by
  induction h with
  | base hP heq =>
      subst_vars
      exact hv
  | derefBox heq hP _ ih =>
      subst_vars
      exact ih hv
  | derefMutBorrow heq hP hallow _ ih =>
      subst_vars
      simp only [Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at hv
      exact ih hv.2
  | derefMutBorrowDerefCapa heq hP hk hread hle _ ih =>
      subst_vars
      simp only [Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at hv
      exact ih hv.2
  | derefShrBorrow heq hread hPk hallow _ ih =>
      subst_vars
      have hl := henv hread
      simp only [Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at hl
      exact ih hl.2
  | enterSharedLoan heq hne _ ih =>
      subst_vars
      simp only [Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at hv
      exact ih hv.2
  | enterVirtualMutLoan heq hallow _ ih =>
      subst_vars
      simp only [Value.lifetimes, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact ih hv.1.1.2
  | enterVirtualBottom heq _ ih =>
      subst_vars
      exact ih hv
  | fieldFst heq hP _ ih =>
      subst_vars
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hv
      exact ih hv.1
  | fieldSnd heq hP _ ih =>
      subst_vars
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hv
      exact ih hv.2

theorem SharedSubtypeVT.addLive {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} {v : Value} {τ : BC.Value}
    (hfresh : Γ.fresh α) (henv : Ω.NoLifetime α)
    (hv : α ∉ v.lifetimes) (hτ : α ∉ τ.lifetimes)
    (h : SharedSubtypeVT Γ Ω v τ) :
    SharedSubtypeVT (Γ.addLive α) Ω v τ := by
  induction h with
  | lit heqv heqτ hty =>
      exact .lit heqv heqτ hty
  | pair heqv heqτ h₀ h₁ ih₀ ih₁ =>
      subst_vars
      simp only [Value.lifetimes, BC.Value.lifetimes,
        Finset.mem_union, not_or] at hv hτ
      exact .pair rfl rfl
        (ih₀ hfresh henv hv.1 hτ.1)
        (ih₁ hfresh henv hv.2 hτ.2)
  | mutBorrow heqv heqτ hread hle hc hinner ih =>
      subst_vars
      simp only [Value.lifetimes, BC.Value.lifetimes,
        Finset.mem_union, Finset.mem_singleton, not_or] at hv hτ
      exact .mutBorrow rfl rfl hread
        (BC.LftLe.addLive_of_ne hfresh (Ne.symm hτ.1.1) hle) hc
        (ih hfresh henv hv.2 hτ.2)
  | shrBorrow heqv heqτ hread hpe hinner hle ih =>
      subst_vars
      simp only [Value.lifetimes, BC.Value.lifetimes,
        Finset.mem_union, Finset.mem_singleton, not_or] at hv hτ
      have hl := henv hread
      simp only [Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at hl
      have hout := PlaceEval.noLifetime henv hl.2 hpe
      exact .shrBorrow rfl rfl hread
        (PlaceEval.addLive hfresh (by
          simp [Capa.NoLifetime, Ne.symm hτ.1]) hpe)
        (ih hfresh henv hout hτ.2)
        (BC.LftLe.addLive_of_ne hfresh (Ne.symm hτ.1) hle)
  | mutLoan heqv heqτ hle hss =>
      subst_vars
      simp only [Value.lifetimes, BC.Value.lifetimes,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hv hτ
      refine .mutLoan rfl rfl
        (BC.LftLe.addLive_of_ne hfresh (Ne.symm hv.1.1.1) hle) ?_
      rw [BC.LftCtx.addLive_kill hτ.1]
      exact BC.SharedSubtype.addLive (BC.LftCtx.fresh_kill hfresh)
        hv.1.2 hτ.2 hss
  | virtualMutLoan heqv heqτ hle hss =>
      subst_vars
      simp only [Value.lifetimes, BC.Value.lifetimes,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hv hτ
      refine .virtualMutLoan rfl rfl
        (BC.LftLe.addLive_of_ne hfresh (Ne.symm hv.1.1.1.1) hle) ?_
      rw [BC.LftCtx.addLive_kill hτ.1]
      exact BC.SharedSubtype.addLive (BC.LftCtx.fresh_kill hfresh)
        hv.1.2 hτ.2 hss
  | virtualMutLoanSkip heqv hinner ih =>
      subst_vars
      simp only [Value.lifetimes, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact .virtualMutLoanSkip rfl
        (ih hfresh henv hv.1.1.2 hτ)
  | virtualMutLoanDeadLeft heqv hdead hss =>
      subst_vars
      simp only [Value.lifetimes, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact .virtualMutLoanDeadLeft rfl
        (BC.LftDead.addLive_of_ne hfresh (Ne.symm hv.1.1.1.1) hdead)
        (BC.SharedSubtype.addLive hfresh hv.1.2 hτ hss)
  | shrLoan heqv heqτ hle hinner ih =>
      subst_vars
      simp only [Value.lifetimes, BC.Value.lifetimes,
        Finset.mem_union, Finset.mem_singleton, not_or] at hv hτ
      exact .shrLoan rfl rfl
        (BC.LftLe.addLive_of_ne hfresh (Ne.symm hτ.1) hle)
        (ih hfresh henv hv.2 hτ.2)
  | box heqv heqτ hinner ih =>
      subst_vars
      exact .box rfl rfl (ih hfresh henv hv hτ)
  | botBot heqv heqτ hc =>
      exact .botBot heqv heqτ hc
  | botEnter heqv hinner ih =>
      subst_vars
      exact .botEnter rfl (ih hfresh henv hv hτ)
  | bot heqτ hto hc =>
      exact .bot heqτ hto hc
  | mutLoanDeadLeft heqv hdead hss =>
      subst_vars
      simp only [Value.lifetimes, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact .mutLoanDeadLeft rfl
        (BC.LftDead.addLive_of_ne hfresh (Ne.symm hv.1.1.1) hdead)
        (BC.SharedSubtype.addLive hfresh hv.1.2 hτ hss)
  | shrLoanLeft heqv hinner ih =>
      subst_vars
      simp only [Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at hv
      exact .shrLoanLeft rfl (ih hfresh henv hv.2 hτ)
  | mutLoanRight heqτ hinner ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at hτ
      refine .mutLoanRight rfl ?_
      rw [BC.LftCtx.addLive_kill hτ.1]
      exact ih (BC.LftCtx.fresh_kill hfresh) henv hv hτ.2
  | shrLoanDeadRight heqτ hdead hinner ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at hτ
      exact .shrLoanDeadRight rfl
        (BC.LftDead.addLive_of_ne hfresh (Ne.symm hτ.1) hdead)
        (ih hfresh henv hv hτ.2)

theorem ToBC.not_mem_lifetimes {α : Lifetime} {v : Value}
    {τ : BC.Value} (hv : α ∉ v.lifetimes)
    (h : ToBC v τ) :
    α ∉ τ.lifetimes := by
  induction h with
  | @lit _ _ lv heqv heqτ =>
      subst_vars
      cases lv with
      | bool b => simp [BC.Value.lifetimes, BC.Literal.Val.toType]
      | u32 n => simp [BC.Value.lifetimes, BC.Literal.Val.toType]
      | i32 n => simp [BC.Value.lifetimes, BC.Literal.Val.toType]
  | pair heqv heqτ h₀ h₁ ih₀ ih₁ =>
      subst_vars
      simp only [Value.lifetimes, BC.Value.lifetimes,
        Finset.mem_union, not_or] at hv ⊢
      exact ⟨ih₀ hv.1, ih₁ hv.2⟩
  | mutLoan heqv heqτ =>
      subst_vars
      simp only [Value.lifetimes, BC.Value.lifetimes,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hv ⊢
      exact ⟨hv.1.1.2, hv.2⟩
  | mutBorrow heqv hinner heqτ ih =>
      subst_vars
      simp only [Value.lifetimes, BC.Value.lifetimes,
        Finset.mem_union, Finset.mem_singleton, not_or] at hv ⊢
      exact ⟨⟨hv.1.1, hv.1.2⟩, ih hv.2⟩
  | virtualMutLoan heqv heqτ =>
      subst_vars
      simp only [Value.lifetimes, BC.Value.lifetimes,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hv ⊢
      exact ⟨hv.1.1.1.2, hv.2⟩
  | shrLoan heqv hinner heqτ ih =>
      subst_vars
      simp only [Value.lifetimes, BC.Value.lifetimes,
        Finset.mem_union, Finset.mem_singleton, not_or] at hv ⊢
      exact ⟨hv.1, ih hv.2⟩
  | shrBorrow heqv heqτ =>
      subst_vars
      simpa [Value.lifetimes, BC.Value.lifetimes] using hv
  | box heqv hinner heqτ ih =>
      subst_vars
      simpa [Value.lifetimes, BC.Value.lifetimes] using ih hv
  | bot heqv heqτ =>
      subst_vars
      simp [BC.Value.lifetimes]

theorem HasType.addLive_support {Γ : BC.LftCtx} {α : Lifetime}
    {v : Value} {τ : BC.Value}
    (hfresh : Γ.fresh α)
    (hv : α ∉ v.lifetimes) (hτ : α ∉ τ.lifetimes)
    (h : HasType Γ v τ) :
    HasType (Γ.addLive α) v τ := by
  obtain ⟨σ, hto, hsub⟩ := h
  exact ⟨σ, hto, BC.Subtype.addLive hfresh
    (hto.not_mem_lifetimes hv) hτ hsub⟩

theorem Forgettable.addLive_support {Γ : BC.LftCtx}
    {α : Lifetime} {track : Option Lifetime} {v : Value}
    (hfresh : Γ.fresh α) (hv : α ∉ v.lifetimes)
    (h : Forgettable Γ track v) :
    Forgettable (Γ.addLive α) track v := by
  obtain ⟨τ, hto, hforget⟩ := h
  exact ⟨τ, hto, BC.Forgettable.addLive hfresh
    (hto.not_mem_lifetimes hv) hforget⟩

theorem relatedMutb.addLive {Γ : BC.LftCtx} {α : Lifetime}
    {α_s β γ : Lifetime} {τ_s τ_f τ_p τ_c : BC.Value}
    (hfresh : Γ.fresh α)
    (hα_sLive : BC.LftLive Γ α_s) (hβLive : BC.LftLive Γ β)
    (hγLive : BC.LftLive Γ γ)
    (hal_s : BC.Value.AllLive Γ τ_s)
    (hal_f : BC.Value.AllLive Γ τ_f)
    (hal_p : BC.Value.AllLive Γ τ_p)
    (hal_c : BC.Value.AllLive Γ τ_c)
    (h : relatedMutb Γ α_s β τ_s τ_f γ τ_p τ_c) :
    relatedMutb (Γ.addLive α) α_s β τ_s τ_f γ τ_p τ_c := by
  have hα_s : α ≠ α_s := fun heq => hfresh.1 (heq ▸ hα_sLive)
  have hβ : α ≠ β := fun heq => hfresh.1 (heq ▸ hβLive)
  have hγ : γ ≠ α := fun heq => hfresh.1 (heq ▸ hγLive)
  have hτ_s := BC.Value.AllLive.not_mem_lifetimes hfresh hal_s
  have hτ_f := BC.Value.AllLive.not_mem_lifetimes hfresh hal_f
  have hτ_p := BC.Value.AllLive.not_mem_lifetimes hfresh hal_p
  have hτ_c := BC.Value.AllLive.not_mem_lifetimes hfresh hal_c
  refine ⟨?_, ?_, ?_, h.2.2.2.1, ?_, ?_, ?_⟩
  · rw [BC.LftCtx.addLive_kill hα_s]
    exact BC.Subtype.addLive (BC.LftCtx.fresh_kill hfresh)
      hτ_p hτ_s h.1
  · rw [BC.LftCtx.addLive_kill hβ]
    exact BC.Subtype.addLive (BC.LftCtx.fresh_kill hfresh)
      hτ_s hτ_f h.2.1
  · rw [BC.LftCtx.addLive_kill hβ]
    exact BC.SharedSubtype.addLive (BC.LftCtx.fresh_kill hfresh)
      hτ_s hτ_f h.2.2.1
  · exact BC.LftLe.addLive_of_ne hfresh hγ h.2.2.2.2.1
  · exact BC.LftLe.addLive_of_ne hfresh (Ne.symm hα_s)
      h.2.2.2.2.2.1
  · simpa [BC.LftLive, BC.LftCtx.addLive] using
      Set.mem_insert_of_mem α h.2.2.2.2.2.2

theorem Env.VmlLinked.addLive {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (hwf : Env.WellFormed Γ Ω) (h : Env.VmlLinked Γ Ω) :
    Env.VmlLinked (Γ.addLive α) Ω := by
  intro π α_s β v τ_s τ_f hread
  have hal := hwf.allLive_of_envRead hread
  obtain ⟨hle, hsub, hshared⟩ := h hread
  have hα_s : α ≠ α_s := fun heq => hfresh.1 (heq ▸ hal.1)
  have hβ : α ≠ β := fun heq => hfresh.1 (heq ▸ hal.2.1)
  have hτ_s := BC.Value.AllLive.not_mem_lifetimes hfresh hal.2.2.2.1
  have hτ_f := BC.Value.AllLive.not_mem_lifetimes hfresh hal.2.2.2.2
  refine ⟨BC.LftLe.addLive_of_ne hfresh (Ne.symm hα_s) hle, ?_, ?_⟩
  · rw [BC.LftCtx.addLive_kill hβ]
    exact BC.Subtype.addLive (BC.LftCtx.fresh_kill hfresh)
      hτ_s hτ_f hsub
  · rw [BC.LftCtx.addLive_kill hβ]
    exact BC.SharedSubtype.addLive (BC.LftCtx.fresh_kill hfresh)
      hτ_s hτ_f hshared

theorem Env.VmlTyped.addLive {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (hwf : Env.WellFormed Γ Ω) (h : Env.VmlTyped Γ Ω) :
    Env.VmlTyped (Γ.addLive α) Ω := by
  intro π α_s β v τ_s τ_f hread
  have hal := hwf.allLive_of_envRead hread
  have hβ : α ≠ β := fun heq => hfresh.1 (heq ▸ hal.2.1)
  have hv := Value.AllLive.not_mem_lifetimes hfresh hal.2.2.1
  have hτ_f :=
    BC.Value.AllLive.not_mem_lifetimes hfresh hal.2.2.2.2
  rw [BC.LftCtx.addLive_kill hβ]
  exact HasType.addLive_support (BC.LftCtx.fresh_kill hfresh)
    hv hτ_f (h hread)

theorem Env.AnonDroppable.addLive {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (hwf : Env.WellFormed Γ Ω) (h : Env.AnonDroppable Γ Ω) :
    Env.AnonDroppable (Γ.addLive α) Ω := by
  intro b v hmem hb
  have hal := hwf.allLive (b, v) hmem
  exact Forgettable.addLive_support hfresh
    (Value.AllLive.not_mem_lifetimes hfresh hal)
    (h hmem hb)

theorem Env.WellFormed.addLive {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (h : Env.WellFormed Γ Ω) :
    Env.WellFormed (Γ.addLive α) Ω := by
  have henv : Ω.NoLifetime α := h.noLifetime hfresh
  refine {
    lftWf := h.lftWf.addLive hfresh
    bindingsWt := ?_
    mlToMb := ?_
    mbToMl := ?_
    borrowPromiseCompat := h.borrowPromiseCompat
    allLive := ?_
    mlUnique := h.mlUnique
    mbUnique := h.mbUnique
    slUnique := h.slUnique
    sbToSl := ?_
  }
  · intro p hp
    exact WellTyped.addLive hfresh (h.allLive p hp)
      (h.bindingsWt p hp)
  · intro π_l ℓ α_s β τ_s τ_f hloan
    obtain ⟨π_b, γ, τ_p, v_c, τ_c, hborrow, hto,
      hdisj, hrel⟩ := h.mlToMb hloan
    have hall := h.allLive_of_envRead hloan
    have halb := h.allLive_of_envRead hborrow
    have halc := toBC_allLive halb.2.2 hto
    exact ⟨π_b, γ, τ_p, v_c, τ_c, hborrow, hto, hdisj,
      hrel.addLive hfresh hall.1 hall.2.1 halb.1
        hall.2.2.1 hall.2.2.2 halb.2.1 halc⟩
  · intro π_b ℓ γ τ_p v_c hborrow
    obtain ⟨π_l, α_s, β, τ_s, τ_f, τ_c, hloan, hto,
      hdisj, hrel⟩ := h.mbToMl hborrow
    have hall := h.allLive_of_envRead hloan
    have halb := h.allLive_of_envRead hborrow
    have halc := toBC_allLive halb.2.2 hto
    exact ⟨π_l, α_s, β, τ_s, τ_f, τ_c, hloan, hto, hdisj,
      hrel.addLive hfresh hall.1 hall.2.1 halb.1
        hall.2.2.1 hall.2.2.2 halb.2.1 halc⟩
  · intro p hp
    exact (h.allLive p hp).addLive
  · intro π_b ℓ P β τ_b hborrow
    obtain ⟨π_l, π', γ, v_l, v', hloan, hdisj, hle,
      hpe, hsub⟩ := h.sbToSl hborrow
    have halb := h.allLive_of_envRead hborrow
    have hβ : β ≠ α := fun heq => hfresh.1 (heq ▸ halb.1)
    have hl := henv hloan
    simp only [Value.lifetimes, Finset.mem_union,
      Finset.mem_singleton, not_or] at hl
    have hv' := PlaceEval.noLifetime henv hl.2 hpe
    have hτ_b :=
      BC.Value.AllLive.not_mem_lifetimes hfresh halb.2
    exact ⟨π_l, π', γ, v_l, v', hloan, hdisj,
      BC.LftLe.addLive_of_ne hfresh hβ hle,
      PlaceEval.addLive hfresh (by
        simp [Capa.NoLifetime, hβ]) hpe,
      SharedSubtypeVT.addLive hfresh henv hv' hτ_b hsub⟩

theorem Env.SimInvariant.addLive {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (h : Env.SimInvariant Γ [] Ω) :
    Env.SimInvariant (Γ.addLive α) [] Ω := by
  obtain ⟨⟨hwf, hlink, hvml, hanon⟩, hacyc⟩ := h
  exact ⟨⟨hwf.addLive hfresh,
    hlink.addLive hfresh hwf,
    hvml.addLive hfresh hwf,
    hanon.addLive hfresh hwf⟩, hacyc⟩

theorem BC.LftLe.removeConstraint {Γ : BC.LftCtx}
    {c : BC.LftConstraint} {α β : Lifetime}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : BC.LftLe Γ α β) :
    BC.LftLe (Γ.removeConstraint c) α β := by
  induction h with
  | refl heq => exact .refl heq
  | @assum α β hmem =>
      by_cases heq : (⟨α, β⟩ : BC.LftConstraint) = c
      · subst c
        exact .deadLe hshort
      · exact .assum ⟨hmem, heq⟩
  | trans _ _ ih₀ ih₁ => exact .trans ih₀ ih₁
  | deadLe hdead => exact .deadLe hdead

theorem BC.LftDead.removeConstraint {Γ : BC.LftCtx}
    {c : BC.LftConstraint} {α : Lifetime}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : BC.LftDead Γ α) :
    BC.LftDead (Γ.removeConstraint c) α := by
  induction h with
  | mem hdead => exact .mem hdead
  | leDead _ hle ih =>
      exact .leDead ih (BC.LftLe.removeConstraint hshort hle)

theorem BC.LftCtx.removeConstraint_kill {Γ : BC.LftCtx}
    {c : BC.LftConstraint} {α : Lifetime} :
    (Γ.removeConstraint c).kill α =
      (Γ.kill α).removeConstraint c := by
  rfl

theorem BC.SharedSubtype.removeConstraint {Γ : BC.LftCtx}
    {c : BC.LftConstraint} {τ₀ τ₁ : BC.Value}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : BC.SharedSubtype Γ τ₀ τ₁) :
    BC.SharedSubtype (Γ.removeConstraint c) τ₀ τ₁ := by
  induction h with
  | refl heq => exact .refl heq
  | mutBorrow he₀ he₁ hle hc _ ih =>
      exact .mutBorrow he₀ he₁
        (BC.LftLe.removeConstraint hshort hle) hc (ih hshort)
  | shrBorrow he₀ he₁ hle _ ih =>
      exact .shrBorrow he₀ he₁
        (BC.LftLe.removeConstraint hshort hle) (ih hshort)
  | mutLoan he₀ he₁ hle _ ih =>
      refine .mutLoan he₀ he₁
        (BC.LftLe.removeConstraint hshort hle) ?_
      rw [BC.LftCtx.removeConstraint_kill]
      exact ih (fun hlive => hshort hlive.1)
  | shrLoan he₀ he₁ hle _ ih =>
      exact .shrLoan he₀ he₁
        (BC.LftLe.removeConstraint hshort hle) (ih hshort)
  | box he₀ he₁ _ ih => exact .box he₀ he₁ (ih hshort)
  | pair he₀ he₁ _ _ ih₀ ih₁ =>
      exact .pair he₀ he₁ (ih₀ hshort) (ih₁ hshort)
  | bot he₀ he₁ hc => exact .bot he₀ he₁ hc
  | mutLoanDeadLeft he₀ he₁ hdead _ ih =>
      exact .mutLoanDeadLeft he₀ he₁
        (BC.LftDead.removeConstraint hshort hdead) (ih hshort)
  | shrLoanLeft he₀ he₁ _ ih =>
      exact .shrLoanLeft he₀ he₁ (ih hshort)
  | mutLoanRight he₀ he₁ _ ih =>
      refine .mutLoanRight he₀ he₁ ?_
      rw [BC.LftCtx.removeConstraint_kill]
      exact ih (fun hlive => hshort hlive.1)
  | shrLoanDeadRight he₀ he₁ hdead _ ih =>
      exact .shrLoanDeadRight he₀ he₁
        (BC.LftDead.removeConstraint hshort hdead) (ih hshort)

private theorem BC.removeConstraintBoth : ∀ n,
    (∀ {Γ : BC.LftCtx} {c : BC.LftConstraint}
      {τ₀ τ₁ : BC.Value},
      (¬ BC.LftLive Γ c.shorter) → BC.Subtype Γ τ₀ τ₁ →
      2 * (sizeOf τ₀ + sizeOf τ₁) + 1 < n →
      BC.Subtype (Γ.removeConstraint c) τ₀ τ₁) ∧
    (∀ {Γ : BC.LftCtx} {c : BC.LftConstraint}
      {track : Option Lifetime} {τ : BC.Value},
      (¬ BC.LftLive Γ c.shorter) → BC.Forgettable Γ track τ →
      2 * sizeOf τ < n →
      BC.Forgettable (Γ.removeConstraint c) track τ) := by
  intro n
  induction n with
  | zero =>
      exact ⟨fun _ _ hlt => by omega,
        fun _ _ hlt => by omega⟩
  | succ n ih =>
      constructor
      · intro Γ c τ₀ τ₁ hshort hsub hlt
        cases hsub with
        | refl heq => exact .refl heq
        | mutBorrow he₀ he₁ hle hp hc =>
            subst_vars
            exact .mutBorrow rfl rfl
              (BC.LftLe.removeConstraint hshort hle)
              (ih.1 hshort hp (by simp_all; omega))
              (ih.1 hshort hc (by simp_all; omega))
        | shrBorrow he₀ he₁ hle hss =>
            exact .shrBorrow he₀ he₁
              (BC.LftLe.removeConstraint hshort hle)
              (BC.SharedSubtype.removeConstraint hshort hss)
        | mutLoan he₀ he₁ hle hinner =>
            subst_vars
            refine .mutLoan rfl rfl
              (BC.LftLe.removeConstraint hshort hle) ?_
            rw [BC.LftCtx.removeConstraint_kill]
            exact ih.1 (fun hlive => hshort hlive.1)
              hinner (by simp_all; omega)
        | shrLoan he₀ he₁ hle hinner =>
            subst_vars
            exact .shrLoan rfl rfl
              (BC.LftLe.removeConstraint hshort hle)
              (ih.1 hshort hinner (by simp_all; omega))
        | box he₀ he₁ hinner =>
            subst_vars
            exact .box rfl rfl
              (ih.1 hshort hinner (by simp_all; omega))
        | pair he₀ he₁ hleft hright =>
            subst_vars
            exact .pair rfl rfl
              (ih.1 hshort hleft (by simp_all; omega))
              (ih.1 hshort hright (by simp_all; omega))
        | bot he₀ he₁ hforget hc =>
            subst_vars
            exact .bot rfl rfl
              (ih.2 hshort hforget (by simp_all; omega)) hc
        | mutLoanDeadLeft he₀ he₁ hdead hinner =>
            subst_vars
            exact .mutLoanDeadLeft rfl rfl
              (BC.LftDead.removeConstraint hshort hdead)
              (ih.1 hshort hinner (by simp_all; omega))
        | shrLoanDeadLeft he₀ he₁ hdead hinner =>
            subst_vars
            exact .shrLoanDeadLeft rfl rfl
              (BC.LftDead.removeConstraint hshort hdead)
              (ih.1 hshort hinner (by simp_all; omega))
        | mutLoanRight he₀ he₁ hinner =>
            subst_vars
            refine .mutLoanRight rfl rfl ?_
            rw [BC.LftCtx.removeConstraint_kill]
            exact ih.1 (fun hlive => hshort hlive.1)
              hinner (by simp_all; omega)
        | shrLoanRight he₀ he₁ hinner =>
            subst_vars
            exact .shrLoanRight rfl rfl
              (ih.1 hshort hinner (by simp_all; omega))
      · intro Γ c track τ hshort hforget hlt
        cases hforget with
        | box heq hinner =>
            subst_vars
            exact .box rfl
              (ih.2 hshort hinner (by simp_all; omega))
        | pair heq hleft hright =>
            subst_vars
            exact .pair rfl
              (ih.2 hshort hleft (by simp_all; omega))
              (ih.2 hshort hright (by simp_all; omega))
        | lit heq => exact .lit heq
        | mutBorrow heq hsub hinner =>
            subst_vars
            refine .mutBorrow rfl ?_
              (ih.2 hshort hinner (by simp_all; omega))
            rw [BC.LftCtx.removeConstraint_kill]
            exact ih.1 (fun hlive => hshort hlive.1)
              hsub (by simp_all; omega)
        | shrBorrow heq => exact .shrBorrow heq
        | @mutLoan _ track _ β inner heq hdead hinner =>
            subst_vars
            refine .mutLoan rfl ?_ ?_
            · cases track with
              | none =>
                  exact BC.LftDead.removeConstraint hshort hdead
              | some δ =>
                  change BC.LftDead ((Γ.kill δ).removeConstraint c) β
                  exact BC.LftDead.removeConstraint
                    (fun hlive => hshort hlive.1) hdead
            · rw [BC.LftCtx.removeConstraint_kill]
              exact ih.2 (fun hlive => hshort hlive.1)
                hinner (by simp_all; omega)
        | @shrLoan _ track _ β inner heq hdead hinner =>
            subst_vars
            refine .shrLoan rfl ?_ ?_
            · cases track with
              | none =>
                  exact BC.LftDead.removeConstraint hshort hdead
              | some δ =>
                  change BC.LftDead ((Γ.kill δ).removeConstraint c) β
                  exact BC.LftDead.removeConstraint
                    (fun hlive => hshort hlive.1) hdead
            · rw [BC.LftCtx.removeConstraint_kill]
              exact ih.2 (fun hlive => hshort hlive.1)
                hinner (by simp_all; omega)
        | bot heq => exact .bot heq

theorem BC.Subtype.removeConstraint {Γ : BC.LftCtx}
    {c : BC.LftConstraint} {τ₀ τ₁ : BC.Value}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : BC.Subtype Γ τ₀ τ₁) :
    BC.Subtype (Γ.removeConstraint c) τ₀ τ₁ :=
  (BC.removeConstraintBoth
    (2 * (sizeOf τ₀ + sizeOf τ₁) + 2)).1 hshort h (by omega)

theorem BC.Forgettable.removeConstraint {Γ : BC.LftCtx}
    {c : BC.LftConstraint} {track : Option Lifetime}
    {τ : BC.Value}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : BC.Forgettable Γ track τ) :
    BC.Forgettable (Γ.removeConstraint c) track τ :=
  (BC.removeConstraintBoth (2 * sizeOf τ + 1)).2
    hshort h (by omega)

theorem HasType.removeConstraint {Γ : BC.LftCtx}
    {c : BC.LftConstraint} {v : Value} {τ : BC.Value}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : HasType Γ v τ) :
    HasType (Γ.removeConstraint c) v τ := by
  obtain ⟨σ, hto, hsub⟩ := h
  exact ⟨σ, hto, BC.Subtype.removeConstraint hshort hsub⟩

theorem Forgettable.removeConstraint {Γ : BC.LftCtx}
    {c : BC.LftConstraint} {track : Option Lifetime} {v : Value}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : Forgettable Γ track v) :
    Forgettable (Γ.removeConstraint c) track v := by
  obtain ⟨τ, hto, hforget⟩ := h
  exact ⟨τ, hto, BC.Forgettable.removeConstraint hshort hforget⟩

theorem WellTyped.removeConstraint {Γ : BC.LftCtx}
    {c : BC.LftConstraint} {v : Value}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : WellTyped Γ v) :
    WellTyped (Γ.removeConstraint c) v := by
  induction h with
  | lit heq => exact .lit heq
  | pair heq h₀ h₁ ih₀ ih₁ => exact .pair heq ih₀ ih₁
  | mutLoan heq => exact .mutLoan heq
  | mutBorrow heq hty hc hwt ih =>
      exact .mutBorrow heq (hty.removeConstraint hshort) hc ih
  | virtualMutLoan heq hwt ih => exact .virtualMutLoan heq ih
  | shrLoan heq hwt ih => exact .shrLoan heq ih
  | shrBorrow heq => exact .shrBorrow heq
  | box heq hwt ih => exact .box heq ih
  | bot heq hforget hcompat hwt ih =>
      exact .bot heq
        (fun w hw => (hforget w hw).removeConstraint hshort)
        hcompat ih

theorem PlaceEval.removeConstraint {Γ : BC.LftCtx} {Ω : Env}
    {c : BC.LftConstraint} {π π' : BC.Path} {v v' : Value}
    {P : Projs} {k : Capa}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval (Γ.removeConstraint c) Ω π v P k v' π' := by
  induction h with
  | base hP hv => exact .base hP hv
  | derefBox hv hP _ ih => exact .derefBox hv hP ih
  | derefMutBorrow hv hP hallow _ ih =>
      exact .derefMutBorrow hv hP hallow ih
  | derefMutBorrowDerefCapa hv hP hk hread hle _ ih =>
      exact .derefMutBorrowDerefCapa hv hP hk hread
        (BC.LftLe.removeConstraint hshort hle) ih
  | derefShrBorrow hv hread hPk hallow _ ih =>
      refine .derefShrBorrow hv hread hPk ?_ ih
      rcases hallow with h | ⟨β, heq, hle⟩
      · exact Or.inl h
      · exact Or.inr ⟨β, heq,
          BC.LftLe.removeConstraint hshort hle⟩
  | enterSharedLoan hv hne _ ih => exact .enterSharedLoan hv hne ih
  | enterVirtualMutLoan hv hallow _ ih =>
      exact .enterVirtualMutLoan hv hallow ih
  | enterVirtualBottom hv _ ih => exact .enterVirtualBottom hv ih
  | fieldFst hv hP _ ih => exact .fieldFst hv hP ih
  | fieldSnd hv hP _ ih => exact .fieldSnd hv hP ih

theorem SharedSubtypeVT.removeConstraint {Γ : BC.LftCtx} {Ω : Env}
    {c : BC.LftConstraint} {v : Value} {τ : BC.Value}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : SharedSubtypeVT Γ Ω v τ) :
    SharedSubtypeVT (Γ.removeConstraint c) Ω v τ := by
  induction h with
  | lit hv hτ hty => exact .lit hv hτ hty
  | pair hv hτ _ _ ih₀ ih₁ =>
      exact .pair hv hτ (ih₀ hshort) (ih₁ hshort)
  | mutBorrow hv hτ hread hle hc _ ih =>
      exact .mutBorrow hv hτ hread
        (BC.LftLe.removeConstraint hshort hle) hc (ih hshort)
  | shrBorrow hv hτ hread hpe _ hle ih =>
      exact .shrBorrow hv hτ hread
        (hpe.removeConstraint hshort) (ih hshort)
        (BC.LftLe.removeConstraint hshort hle)
  | mutLoan hv hτ hle hss =>
      refine .mutLoan hv hτ
        (BC.LftLe.removeConstraint hshort hle) ?_
      rw [BC.LftCtx.removeConstraint_kill]
      exact BC.SharedSubtype.removeConstraint
        (fun hlive => hshort hlive.1) hss
  | virtualMutLoan hv hτ hle hss =>
      refine .virtualMutLoan hv hτ
        (BC.LftLe.removeConstraint hshort hle) ?_
      rw [BC.LftCtx.removeConstraint_kill]
      exact BC.SharedSubtype.removeConstraint
        (fun hlive => hshort hlive.1) hss
  | virtualMutLoanSkip hv _ ih =>
      exact .virtualMutLoanSkip hv (ih hshort)
  | virtualMutLoanDeadLeft hv hdead hss =>
      exact .virtualMutLoanDeadLeft hv
        (BC.LftDead.removeConstraint hshort hdead)
        (BC.SharedSubtype.removeConstraint hshort hss)
  | shrLoan hv hτ hle _ ih =>
      exact .shrLoan hv hτ
        (BC.LftLe.removeConstraint hshort hle) (ih hshort)
  | box hv hτ _ ih => exact .box hv hτ (ih hshort)
  | botBot hv hτ hc => exact .botBot hv hτ hc
  | botEnter hv _ ih => exact .botEnter hv (ih hshort)
  | bot hτ hto hc => exact .bot hτ hto hc
  | mutLoanDeadLeft hv hdead hss =>
      exact .mutLoanDeadLeft hv
        (BC.LftDead.removeConstraint hshort hdead)
        (BC.SharedSubtype.removeConstraint hshort hss)
  | shrLoanLeft hv _ ih => exact .shrLoanLeft hv (ih hshort)
  | mutLoanRight hτ _ ih =>
      refine .mutLoanRight hτ ?_
      rw [BC.LftCtx.removeConstraint_kill]
      exact ih (fun hlive => hshort hlive.1)
  | shrLoanDeadRight hτ hdead _ ih =>
      exact .shrLoanDeadRight hτ
        (BC.LftDead.removeConstraint hshort hdead) (ih hshort)

theorem relatedMutb.removeConstraint {Γ : BC.LftCtx}
    {c : BC.LftConstraint} {α_s α β : Lifetime}
    {τ_s τ_f τ_p τ_c : BC.Value}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : relatedMutb Γ α_s α τ_s τ_f β τ_p τ_c) :
    relatedMutb (Γ.removeConstraint c)
      α_s α τ_s τ_f β τ_p τ_c := by
  refine ⟨?_, ?_, ?_, h.2.2.2.1, ?_, ?_, h.2.2.2.2.2.2⟩
  · rw [BC.LftCtx.removeConstraint_kill]
    exact BC.Subtype.removeConstraint
      (fun hlive => hshort hlive.1) h.1
  · rw [BC.LftCtx.removeConstraint_kill]
    exact BC.Subtype.removeConstraint
      (fun hlive => hshort hlive.1) h.2.1
  · rw [BC.LftCtx.removeConstraint_kill]
    exact BC.SharedSubtype.removeConstraint
      (fun hlive => hshort hlive.1) h.2.2.1
  · exact BC.LftLe.removeConstraint hshort h.2.2.2.2.1
  · exact BC.LftLe.removeConstraint hshort h.2.2.2.2.2.1

theorem bcAllLive_mono_live {Γ Δ : BC.LftCtx}
    {τ : BC.Value}
    (hlive : ∀ x, BC.LftLive Γ x → BC.LftLive Δ x)
    (h : BC.Value.AllLive Γ τ) :
    BC.Value.AllLive Δ τ := by
  induction τ with
  | lit => trivial
  | pair τ₀ τ₁ ih₀ ih₁ => exact ⟨ih₀ h.1, ih₁ h.2⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      exact ⟨hlive _ h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih => exact ⟨hlive _ h.1, ih h.2⟩
  | mutLoan α τ ih => exact ⟨hlive _ h.1, ih h.2⟩
  | shrLoan α τ ih => exact ⟨hlive _ h.1, ih h.2⟩
  | box τ ih => exact ih h
  | bot => trivial

theorem Value.AllLive.mono_live {Γ Δ : BC.LftCtx}
    (hlive : ∀ x, BC.LftLive Γ x → BC.LftLive Δ x) :
    ∀ {v : Value}, Value.AllLive Γ v → Value.AllLive Δ v := by
  intro v hal
  induction hdepth : v.depth using Nat.strong_induction_on generalizing v with
  | h n ih =>
    cases v with
    | lit => trivial
    | pair v₀ v₁ =>
        exact ⟨ih v₀.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hal.1 rfl,
          ih v₁.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hal.2 rfl⟩
    | mutLoan ℓ α_s α τ_s τ_f =>
        exact ⟨hlive _ hal.1, hlive _ hal.2.1,
          bcAllLive_mono_live hlive hal.2.2.1,
          bcAllLive_mono_live hlive hal.2.2.2⟩
    | mutBorrow ℓ α τ_p v =>
        exact ⟨hlive _ hal.1,
          bcAllLive_mono_live hlive hal.2.1,
          ih v.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hal.2.2 rfl⟩
    | virtualMutLoan α_s α v τ_s τ_f =>
        exact ⟨hlive _ hal.1, hlive _ hal.2.1,
          ih v.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hal.2.2.1 rfl,
          bcAllLive_mono_live hlive hal.2.2.2.1,
          bcAllLive_mono_live hlive hal.2.2.2.2⟩
    | shrLoan ℓ α v =>
        exact ⟨hlive _ hal.1,
          ih v.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hal.2 rfl⟩
    | shrBorrow ℓ P α τ =>
        exact ⟨hlive _ hal.1, bcAllLive_mono_live hlive hal.2⟩
    | box v =>
        change Value.AllLive Γ v at hal
        change Value.AllLive Δ v
        exact ih v.depth (by simp [Value.depth] at hdepth ⊢; omega)
          hal rfl
    | bot v τ =>
        cases v with
        | none => trivial
        | some w =>
            change Value.AllLive Γ w at hal
            change Value.AllLive Δ w
            exact ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
              hal rfl

theorem Env.WellFormed.removeConstraint {Γ : BC.LftCtx} {Ω : Env}
    {c : BC.LftConstraint}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : Env.WellFormed Γ Ω) :
    Env.WellFormed (Γ.removeConstraint c) Ω := by
  have hback : BC.Ctx.Le (Γ.removeConstraint c) Γ := by
    refine ⟨?_, fun x hx => BC.LftDead.mem hx⟩
    intro d hd
    exact hd.1
  refine {
    lftWf := ⟨h.lftWf.1, fun α β hα hle =>
      h.lftWf.2 α β hα (hback.lftLe hle)⟩
    bindingsWt := fun p hp =>
      (h.bindingsWt p hp).removeConstraint hshort
    mlToMb := ?_
    mbToMl := ?_
    borrowPromiseCompat := h.borrowPromiseCompat
    allLive := fun p hp =>
      Value.AllLive.mono_live
        (Γ := Γ) (Δ := Γ.removeConstraint c)
        (fun _ hx => hx) (h.allLive p hp)
    mlUnique := h.mlUnique
    mbUnique := h.mbUnique
    slUnique := h.slUnique
    sbToSl := ?_
  }
  · intro π_l ℓ α_s α τ_s τ_f hloan
    obtain ⟨π_b, β, τ_p, v_c, τ_c, hborrow, hto,
      hdisj, hrel⟩ := h.mlToMb hloan
    exact ⟨π_b, β, τ_p, v_c, τ_c, hborrow, hto, hdisj,
      hrel.removeConstraint hshort⟩
  · intro π_b ℓ β τ_p v_c hborrow
    obtain ⟨π_l, α_s, α, τ_s, τ_f, τ_c, hloan, hto,
      hdisj, hrel⟩ := h.mbToMl hborrow
    exact ⟨π_l, α_s, α, τ_s, τ_f, τ_c, hloan, hto, hdisj,
      hrel.removeConstraint hshort⟩
  · intro π_b ℓ P α τ_b hborrow
    obtain ⟨π_l, π', β, v_l, v', hloan, hdisj, hle,
      hpe, hsub⟩ := h.sbToSl hborrow
    exact ⟨π_l, π', β, v_l, v', hloan, hdisj,
      BC.LftLe.removeConstraint hshort hle,
      hpe.removeConstraint hshort,
      hsub.removeConstraint hshort⟩

theorem Env.VmlLinked.removeConstraint {Γ : BC.LftCtx} {Ω : Env}
    {c : BC.LftConstraint}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : Env.VmlLinked Γ Ω) :
    Env.VmlLinked (Γ.removeConstraint c) Ω := by
  intro π α_s α v τ_s τ_f hread
  obtain ⟨hle, hsub, hshared⟩ := h hread
  refine ⟨BC.LftLe.removeConstraint hshort hle, ?_, ?_⟩
  · rw [BC.LftCtx.removeConstraint_kill]
    exact BC.Subtype.removeConstraint
      (fun hlive => hshort hlive.1) hsub
  · rw [BC.LftCtx.removeConstraint_kill]
    exact BC.SharedSubtype.removeConstraint
      (fun hlive => hshort hlive.1) hshared

theorem Env.VmlTyped.removeConstraint {Γ : BC.LftCtx} {Ω : Env}
    {c : BC.LftConstraint}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : Env.VmlTyped Γ Ω) :
    Env.VmlTyped (Γ.removeConstraint c) Ω := by
  intro π α_s α v τ_s τ_f hread
  rw [BC.LftCtx.removeConstraint_kill]
  exact HasType.removeConstraint
    (fun hlive => hshort hlive.1) (h hread)

theorem Env.AnonDroppable.removeConstraint
    {Γ : BC.LftCtx} {Ω : Env} {c : BC.LftConstraint}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : Env.AnonDroppable Γ Ω) :
    Env.AnonDroppable (Γ.removeConstraint c) Ω := by
  intro b v hmem hb
  exact (h hmem hb).removeConstraint hshort

theorem Env.SimInvariant.removeConstraint
    {Γ : BC.LftCtx} {Ω : Env} {c : BC.LftConstraint}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : Env.SimInvariant Γ [] Ω) :
    Env.SimInvariant (Γ.removeConstraint c) [] Ω := by
  obtain ⟨⟨hwf, hlink, hvml, hanon⟩, hacyc⟩ := h
  exact ⟨⟨hwf.removeConstraint hshort,
    hlink.removeConstraint hshort,
    hvml.removeConstraint hshort,
    hanon.removeConstraint hshort⟩, hacyc⟩

end BorrowCheck.LLBCA
