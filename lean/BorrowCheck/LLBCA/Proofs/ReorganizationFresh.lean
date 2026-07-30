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
  | mutBorrowDeadRight he₁ hdead hc =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at h₁
      exact .mutBorrowDeadRight rfl
        (BC.LftDead.addLive_of_ne hfresh (Ne.symm h₁.1.1) hdead) hc
  | shrBorrowDeadRight he₁ hdead hc =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at h₁
      exact .shrBorrowDeadRight rfl
        (BC.LftDead.addLive_of_ne hfresh (Ne.symm h₁.1) hdead) hc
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
        | mutBorrowDeadRight he₁ hdead hforget hc =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at h₁
            exact .mutBorrowDeadRight rfl
              (BC.LftDead.addLive_of_ne hfresh (Ne.symm h₁.1.1) hdead)
              (ih.2 hfresh h₀ hforget (by simp_all; omega)) hc
        | shrBorrowDeadRight he₁ hdead hforget hc =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at h₁
            exact .shrBorrowDeadRight rfl
              (BC.LftDead.addLive_of_ne hfresh (Ne.symm h₁.1) hdead)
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
        | mutLoanRight he₀ he₁ hinner hforget =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at h₁
            refine .mutLoanRight rfl rfl ?_
              (ih.2 hfresh h₀ hforget (by simp_all; omega))
            rw [BC.LftCtx.addLive_kill h₁.1]
            exact ih.1 (BC.LftCtx.fresh_kill hfresh)
              h₀ h₁.2 hinner (by simp_all; omega)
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
        | mutLoanOuter heq hinner hdead =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at hτ
            exact .mutLoanOuter rfl
              (ih.2 hfresh hτ.2 hinner (by simp_all; omega))
              (BC.LftDead.addLive_of_ne hfresh
                (Ne.symm hτ.1) hdead)
        | mutLoanInner heq hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at hτ
            refine .mutLoanInner rfl ?_
            rw [BC.LftCtx.addLive_kill hτ.1]
            exact ih.2 (BC.LftCtx.fresh_kill hfresh)
              hτ.2 hinner (by simp_all; omega)
        | shrLoanOuter heq hinner hdead =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at hτ
            exact .shrLoanOuter rfl
              (ih.2 hfresh hτ.2 hinner (by simp_all; omega))
              (BC.LftDead.addLive_of_ne hfresh
                (Ne.symm hτ.1) hdead)
        | shrLoanInner heq hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at hτ
            exact .shrLoanInner rfl
              (ih.2 hfresh hτ.2 hinner (by simp_all; omega))
        | bot heq => exact BC.Forgettable.bot heq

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

private theorem BC.partialAddLiveBoth : ∀ n,
    (∀ {Γ : BC.LftCtx} {α : Lifetime} {τ₀ τ₁ : BC.Value},
      Γ.fresh α → α ∉ τ₀.lifetimes → α ∉ τ₁.lifetimes →
      BC.PartialSubtype Γ τ₀ τ₁ →
      2 * (sizeOf τ₀ + sizeOf τ₁) + 1 < n →
      BC.PartialSubtype (Γ.addLive α) τ₀ τ₁) ∧
    (∀ {Γ : BC.LftCtx} {α : Lifetime}
      {track : Option Lifetime} {τ : BC.Value},
      Γ.fresh α → α ∉ τ.lifetimes →
      BC.PartialForgettable Γ track τ →
      2 * sizeOf τ < n →
      BC.PartialForgettable (Γ.addLive α) track τ) := by
  intro n
  induction n with
  | zero =>
      exact ⟨fun _ _ _ _ hlt => by omega,
        fun _ _ _ hlt => by omega⟩
  | succ n ih =>
      constructor
      · intro Γ α τ₀ τ₁ hfresh h₀ h₁ hsub hlt
        cases hsub with
        | refl he => exact .refl he
        | mutBorrow he₀ he₁ hle hc hcur =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at h₀ h₁
            exact .mutBorrow rfl rfl
              (BC.LftLe.addLive_of_ne hfresh (Ne.symm h₁.1.1) hle)
              hc (ih.1 hfresh h₀.2 h₁.2 hcur (by simp_all; omega))
        | shrBorrow he₀ he₁ hle hshared =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at h₀ h₁
            exact .shrBorrow rfl rfl
              (BC.LftLe.addLive_of_ne hfresh (Ne.symm h₁.1) hle)
              (BC.SharedSubtype.addLive hfresh h₀.2 h₁.2 hshared)
        | mutLoan he₀ he₁ hle hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at h₀ h₁
            refine .mutLoan rfl rfl
              (BC.LftLe.addLive_of_ne hfresh (Ne.symm h₀.1) hle) ?_
            rw [BC.LftCtx.addLive_kill h₁.1]
            exact ih.1 (BC.LftCtx.fresh_kill hfresh)
              h₀.2 h₁.2 hinner (by simp_all; omega)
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
        | bot he₀ he₁ hc => exact .bot he₀ he₁ hc
        | mutBorrowDeadRight he₁ hdead hc =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at h₁
            exact .mutBorrowDeadRight rfl
              (BC.LftDead.addLive_of_ne hfresh
                (Ne.symm h₁.1.1) hdead) hc
        | shrBorrowDeadRight he₁ hdead hc =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at h₁
            exact .shrBorrowDeadRight rfl
              (BC.LftDead.addLive_of_ne hfresh
                (Ne.symm h₁.1) hdead) hc
        | mutLoanDeadLeft he₀ he₁ hdead hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at h₀
            exact .mutLoanDeadLeft rfl rfl
              (BC.LftDead.addLive_of_ne hfresh
                (Ne.symm h₀.1) hdead)
              (ih.1 hfresh h₀.2 h₁ hinner (by simp_all; omega))
        | shrLoanDeadLeft he₀ he₁ hdead hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at h₀
            exact .shrLoanDeadLeft rfl rfl
              (BC.LftDead.addLive_of_ne hfresh
                (Ne.symm h₀.1) hdead)
              (ih.1 hfresh h₀.2 h₁ hinner (by simp_all; omega))
        | mutLoanRight he₀ he₁ hinner hforget =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at h₁
            refine .mutLoanRight rfl rfl ?_
              (ih.2 hfresh h₀ hforget (by simp_all; omega))
            rw [BC.LftCtx.addLive_kill h₁.1]
            exact ih.1 (BC.LftCtx.fresh_kill hfresh)
              h₀ h₁.2 hinner (by simp_all; omega)
        | shrLoanRight he₀ he₁ hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at h₁
            exact .shrLoanRight rfl rfl
              (ih.1 hfresh h₀ h₁.2 hinner (by simp_all; omega))
      · intro Γ α track τ hfresh hτ hforget hlt
        cases hforget with
        | box he hinner =>
            subst_vars
            exact .box rfl
              (ih.2 hfresh hτ hinner (by simp_all; omega))
        | pair he hleft hright =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              not_or] at hτ
            exact .pair rfl
              (ih.2 hfresh hτ.1 hleft (by simp_all; omega))
              (ih.2 hfresh hτ.2 hright (by simp_all; omega))
        | lit he => exact .lit he
        | mutBorrow he hsub hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at hτ
            refine .mutBorrow rfl ?_
              (ih.2 hfresh hτ.2 hinner (by simp_all; omega))
            rw [BC.LftCtx.addLive_kill hτ.1.1]
            exact ih.1 (BC.LftCtx.fresh_kill hfresh)
              hτ.2 hτ.1.2 hsub (by simp_all; omega)
        | shrBorrow he => exact .shrBorrow he
        | mutLoanOuter he hinner hdead =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at hτ
            exact .mutLoanOuter rfl
              (ih.2 hfresh hτ.2 hinner (by simp_all; omega))
              (BC.LftDead.addLive_of_ne hfresh
                (Ne.symm hτ.1) hdead)
        | mutLoanInner he hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at hτ
            refine .mutLoanInner rfl ?_
            rw [BC.LftCtx.addLive_kill hτ.1]
            exact ih.2 (BC.LftCtx.fresh_kill hfresh)
              hτ.2 hinner (by simp_all; omega)
        | shrLoanOuter he hinner hdead =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at hτ
            exact .shrLoanOuter rfl
              (ih.2 hfresh hτ.2 hinner (by simp_all; omega))
              (BC.LftDead.addLive_of_ne hfresh
                (Ne.symm hτ.1) hdead)
        | shrLoanInner he hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              Finset.mem_singleton, not_or] at hτ
            exact .shrLoanInner rfl
              (ih.2 hfresh hτ.2 hinner (by simp_all; omega))
        | bot he => exact BC.PartialForgettable.bot he

private theorem BC.PartialSubtype.addLiveAux :
    ∀ fuel : Nat, ∀ {Γ : BC.LftCtx} {α : Lifetime}
      {τ₀ τ₁ : BC.Value},
      Γ.fresh α →
      α ∉ τ₀.lifetimes →
      α ∉ τ₁.lifetimes →
      BC.PartialSubtype Γ τ₀ τ₁ →
      sizeOf τ₀ + sizeOf τ₁ < fuel →
      BC.PartialSubtype (Γ.addLive α) τ₀ τ₁ := by
  intro fuel Γ α τ₀ τ₁ hfresh h₀ h₁ h hsize
  exact (BC.partialAddLiveBoth
    (2 * (sizeOf τ₀ + sizeOf τ₁) + 2)).1
      hfresh h₀ h₁ h (by omega)

theorem BC.PartialSubtype.addLive {Γ : BC.LftCtx}
    {α : Lifetime} {τ₀ τ₁ : BC.Value}
    (hfresh : Γ.fresh α)
    (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes)
    (h : BC.PartialSubtype Γ τ₀ τ₁) :
    BC.PartialSubtype (Γ.addLive α) τ₀ τ₁ :=
  BC.PartialSubtype.addLiveAux (sizeOf τ₀ + sizeOf τ₁ + 1)
    hfresh h₀ h₁ h (by omega)

private theorem BC.PartialForgettable.addLiveAux :
    ∀ fuel : Nat, ∀ {Γ : BC.LftCtx} {α : Lifetime}
      {track : Option Lifetime} {τ : BC.Value},
      Γ.fresh α →
      α ∉ τ.lifetimes →
      BC.PartialForgettable Γ track τ →
      sizeOf τ < fuel →
      BC.PartialForgettable (Γ.addLive α) track τ := by
  intro fuel
  induction fuel with
  | zero => intro Γ α track τ hfresh hτ hforget hsize; omega
  | succ fuel ih =>
      intro Γ α track τ hfresh hτ hforget hsize
      cases hforget with
      | box heq hinner =>
          subst_vars
          exact .box rfl
            (ih hfresh hτ hinner (by simp_all; omega))
      | pair heq hleft hright =>
          subst_vars
          simp only [BC.Value.lifetimes, Finset.mem_union,
            not_or] at hτ
          exact .pair rfl
            (ih hfresh hτ.1 hleft (by simp_all; omega))
            (ih hfresh hτ.2 hright (by simp_all; omega))
      | lit heq => exact .lit heq
      | mutBorrow heq hsub hinner =>
          subst_vars
          simp only [BC.Value.lifetimes, Finset.mem_union,
            Finset.mem_singleton, not_or] at hτ
          refine .mutBorrow rfl ?_ ?_
          · rw [BC.LftCtx.addLive_kill hτ.1.1]
            exact BC.PartialSubtype.addLive
              (BC.LftCtx.fresh_kill hfresh)
              hτ.2 hτ.1.2 hsub
          · exact ih hfresh hτ.2 hinner (by simp_all; omega)
      | shrBorrow heq => exact .shrBorrow heq
      | mutLoanOuter heq hinner hdead =>
          subst_vars
          simp only [BC.Value.lifetimes, Finset.mem_union,
            Finset.mem_singleton, not_or] at hτ
          exact .mutLoanOuter rfl
            (ih hfresh hτ.2 hinner (by simp_all; omega))
            (BC.LftDead.addLive_of_ne hfresh
              (Ne.symm hτ.1) hdead)
      | mutLoanInner heq hinner =>
          subst_vars
          simp only [BC.Value.lifetimes, Finset.mem_union,
            Finset.mem_singleton, not_or] at hτ
          refine .mutLoanInner rfl ?_
          rw [BC.LftCtx.addLive_kill hτ.1]
          exact ih (BC.LftCtx.fresh_kill hfresh)
            hτ.2 hinner (by simp_all; omega)
      | shrLoanOuter heq hinner hdead =>
          subst_vars
          simp only [BC.Value.lifetimes, Finset.mem_union,
            Finset.mem_singleton, not_or] at hτ
          exact .shrLoanOuter rfl
            (ih hfresh hτ.2 hinner (by simp_all; omega))
            (BC.LftDead.addLive_of_ne hfresh
              (Ne.symm hτ.1) hdead)
      | shrLoanInner heq hinner =>
          subst_vars
          simp only [BC.Value.lifetimes, Finset.mem_union,
            Finset.mem_singleton, not_or] at hτ
          exact .shrLoanInner rfl
            (ih hfresh hτ.2 hinner (by simp_all; omega))
      | bot heq => exact BC.PartialForgettable.bot heq

theorem BC.PartialForgettable.addLive {Γ : BC.LftCtx}
    {α : Lifetime} {track : Option Lifetime} {τ : BC.Value}
    (hfresh : Γ.fresh α) (hτ : α ∉ τ.lifetimes)
    (h : BC.PartialForgettable Γ track τ) :
    BC.PartialForgettable (Γ.addLive α) track τ :=
  BC.PartialForgettable.addLiveAux (sizeOf τ + 1)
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

theorem Forgettable.addLive {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime}
    {track : Option Lifetime} {v : Value}
    (hfresh : Γ.fresh α) (hwf : Env.WellFormed Γ Ω)
    (hal : Value.AllLive Γ v)
    (h : Forgettable Γ Ω track v) :
    Forgettable (Γ.addLive α) Ω track v := by
  have key : ∀ n, ∀ {Δ : BC.LftCtx}
      {track : Option Lifetime} {v : Value},
      BC.Ctx.Le Γ Δ →
      Δ.fresh α →
      Value.AllLive Γ v →
      Forgettable Δ Ω track v →
      sizeOf v < n →
      Forgettable (Δ.addLive α) Ω track v := by
    intro n
    induction n with
    | zero => intro Δ track v hctx hfreshΔ hal h hsize; omega
    | succ n ih =>
        intro Δ track v hctx hfreshΔ hal h hsize
        cases h with
        | lit hv => exact .lit hv
        | pair hv h₀ h₁ =>
            subst hv
            exact .pair rfl
              (ih hctx hfreshΔ hal.1 h₀ (by simp_all; omega))
              (ih hctx hfreshΔ hal.2 h₁ (by simp_all; omega))
        | mutLoan hv hforget =>
            subst hv
            have halτ := toBC_allLive hal
              (ToBC.total (.mutLoan _ _ _ _ _))
            exact .mutLoan rfl
              (BC.PartialForgettable.addLive hfreshΔ
                (BC.Value.AllLive.not_mem_lifetimes hfresh halτ)
                hforget)
        | mutBorrow hv hloan hty hinner =>
            subst hv
            rename_i v_c ℓ α_s β γ τ_s τ_f τ_p π
            have hall := hwf.allLive_of_envRead hloan
            have hαγ : α ≠ γ := fun heq => hfresh.1 (heq ▸ hal.1)
            have hαβ : α ≠ β := fun heq => hfresh.1 (heq ▸ hall.2.1)
            have hfresh' : ((Δ.kill γ).kill β).fresh α :=
              BC.LftCtx.fresh_kill
                (BC.LftCtx.fresh_kill hfreshΔ)
            have halc : BC.Value.AllLive Γ v_c.toBC :=
              toBC_allLive hal.2.2 (ToBC.total v_c)
            have hpartial :
                BC.PartialSubtype
                  (((Δ.addLive α).kill γ).kill β)
                  v_c.toBC τ_f := by
              rw [BC.LftCtx.addLive_kill hαγ,
                BC.LftCtx.addLive_kill hαβ]
              exact BC.PartialSubtype.addLive hfresh'
                (BC.Value.AllLive.not_mem_lifetimes hfresh halc)
                (BC.Value.AllLive.not_mem_lifetimes hfresh
                  hall.2.2.2)
                hty.1
            have hlinked :
                v_c.PartialMutBorrowLinked
                  (((Δ.addLive α).kill γ).kill β) Ω := by
              rw [BC.LftCtx.addLive_kill hαγ,
                BC.LftCtx.addLive_kill hαβ]
              intro Q k δ τ_q w hread
              obtain ⟨π_l, δ_s, δ_l, σ_s, σ_f,
                  hloan', hle⟩ := hty.2 hread
              have hδLive : BC.LftLive Γ δ :=
                (Value.AllLive.read hal.2.2 hread).1
              have hδα : δ ≠ α :=
                fun heq => hfresh.1 (heq ▸ hδLive)
              exact ⟨π_l, δ_s, δ_l, σ_s, σ_f, hloan',
                BC.LftLe.addLive_of_ne hfresh' hδα hle⟩
            exact .mutBorrow rfl hloan ⟨hpartial, hlinked⟩
              (ih hctx hfreshΔ hal.2.2 hinner
                (by simp_all; omega))
        | virtualMutLoanOuter hv hforget hinner =>
            subst hv
            have halτ := toBC_allLive hal
              (ToBC.total (.virtualMutLoan _ _ _ _ _))
            exact .virtualMutLoanOuter rfl
              (BC.PartialForgettable.addLive hfreshΔ
                (BC.Value.AllLive.not_mem_lifetimes hfresh halτ)
                hforget)
              (ih hctx hfreshΔ hal.2.2.1 hinner
                (by simp_all; omega))
        | virtualMutLoanInner hv hforget hinner =>
            subst hv
            rename_i v_inner α_s β γ τ_s τ_f
            have halτ := toBC_allLive hal
              (ToBC.total
                (.virtualMutLoan α_s β v_inner τ_s τ_f))
            have hαβ : α ≠ β :=
              fun heq => hfresh.1 (heq ▸ hal.2.1)
            refine .virtualMutLoanInner rfl
              (BC.PartialForgettable.addLive hfreshΔ
                (BC.Value.AllLive.not_mem_lifetimes hfresh halτ)
                hforget) ?_
            rw [BC.LftCtx.addLive_kill hαβ]
            have hctx' : BC.Ctx.Le Γ (Δ.kill β) :=
              ⟨fun x hx =>
                  (BC.Ctx.Le.kill_self Δ β).1 (hctx.1 hx),
                fun x hdead =>
                  (BC.Ctx.Le.kill_self Δ β).lftDead
                    (hctx.2 x hdead)⟩
            exact ih hctx'
              (BC.LftCtx.fresh_kill hfreshΔ)
              hal.2.2.1 hinner (by simp_all; omega)
        | shrLoan hv hto hforget hinner =>
            subst hv
            have halτ : BC.Value.AllLive Γ (.shrLoan _ _) :=
              ⟨hal.1, toBC_allLive hal.2 hto⟩
            exact .shrLoan rfl hto
              (BC.PartialForgettable.addLive hfreshΔ
                (BC.Value.AllLive.not_mem_lifetimes hfresh halτ)
                hforget)
              (ih hctx hfreshΔ hal.2 hinner
                (by simp_all; omega))
        | shrBorrow hv => exact .shrBorrow hv
        | box hv hinner =>
            subst hv
            exact .box rfl
              (ih hctx hfreshΔ hal hinner (by simp_all; omega))
        | botNone hv => exact .botNone hv
        | botSome hv hinner =>
            subst hv
            exact .botSome rfl
              (ih hctx hfreshΔ hal hinner (by simp_all; omega))
  exact key (sizeOf v + 1)
    ⟨fun _ hx => hx, fun _ hdead => BC.LftDead.mem hdead⟩
    hfresh hal h (Nat.lt_succ_self _)
/-
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing Γ v track with
  | h n ih =>
    cases h with
    | lit hv => exact .lit hv
    | pair hv h₀ h₁ =>
        subst hv
        exact .pair rfl
          (ih _ (by simp at hsize ⊢; omega) hal.1 h₀ rfl)
          (ih _ (by simp at hsize ⊢; omega) hal.2 h₁ rfl)
    | mutLoan hv hforget =>
        subst hv
        have halτ := toBC_allLive hal
          (ToBC.total (.mutLoan _ _ _ _ _))
        exact .mutLoan rfl
          (BC.PartialForgettable.addLive hfresh
            (BC.Value.AllLive.not_mem_lifetimes hfresh halτ)
            hforget)
    | mutBorrow hv hloan hty hinner =>
        subst hv
        rename_i v_c ℓ α_s β γ τ_s τ_f τ_p π
        have hall := hwf.allLive_of_envRead hloan
        have hαγ : α ≠ γ := fun heq => hfresh.1 (heq ▸ hal.1)
        have hαβ : α ≠ β := fun heq => hfresh.1 (heq ▸ hall.2.1)
        have hfresh' : ((Γ.kill γ).kill β).fresh α :=
          BC.LftCtx.fresh_kill (BC.LftCtx.fresh_kill hfresh)
        have halc : BC.Value.AllLive Γ v_c.toBC :=
          toBC_allLive hal.2.2 (ToBC.total v_c)
        have hpartial :
            BC.PartialSubtype (((Γ.addLive α).kill γ).kill β)
              v_c.toBC τ_f := by
          rw [BC.LftCtx.addLive_kill hαγ,
            BC.LftCtx.addLive_kill hαβ]
          exact BC.PartialSubtype.addLive hfresh'
            (BC.Value.AllLive.not_mem_lifetimes hfresh halc)
            (BC.Value.AllLive.not_mem_lifetimes hfresh hall.2.2.2)
            hty.1
        have hlinked :
            v_c.PartialMutBorrowLinked
              (((Γ.addLive α).kill γ).kill β) Ω := by
          rw [BC.LftCtx.addLive_kill hαγ,
            BC.LftCtx.addLive_kill hαβ]
          intro Q k δ τ_q w hread
          obtain ⟨π_l, δ_s, δ_l, σ_s, σ_f, hloan', hle⟩ :=
            hty.2 hread
          have hδLive : BC.LftLive Γ δ :=
            (Value.AllLive.read hal.2.2 hread).1
          have hδα : δ ≠ α := fun heq => hfresh.1 (heq ▸ hδLive)
          exact ⟨π_l, δ_s, δ_l, σ_s, σ_f, hloan',
            BC.LftLe.addLive_of_ne hfresh' hδα hle⟩
        exact .mutBorrow rfl hloan ⟨hpartial, hlinked⟩
          (ih _ (by simp at hsize ⊢; omega) hal.2.2 hinner rfl)
    | virtualMutLoanOuter hv hforget hinner =>
        subst hv
        have halτ := toBC_allLive hal
          (ToBC.total (.virtualMutLoan _ _ _ _ _))
        exact .virtualMutLoanOuter rfl
          (BC.PartialForgettable.addLive hfresh
            (BC.Value.AllLive.not_mem_lifetimes hfresh halτ)
            hforget)
          (ih _ (by simp at hsize ⊢; omega) hal.2.2.1 hinner rfl)
    | virtualMutLoanInner hv hforget hinner =>
        subst hv
        rename_i v_inner α_s β γ τ_s τ_f
        have halτ := toBC_allLive hal
          (ToBC.total (.virtualMutLoan α_s β v_inner τ_s τ_f))
        have hαγ : α ≠ β := fun heq => hfresh.1 (heq ▸ hal.2.1)
        refine .virtualMutLoanInner rfl
          (BC.PartialForgettable.addLive hfresh
            (BC.Value.AllLive.not_mem_lifetimes hfresh halτ)
            hforget) ?_
        rw [BC.LftCtx.addLive_kill hαγ]
        exact ih _ (by simp at hsize ⊢; omega)
          (BC.LftCtx.fresh_kill hfresh)
          (hwf.mono (BC.Ctx.Le.kill_self Γ β))
          hal.2.2.1 hinner rfl
    | shrLoan hv hto hforget hinner =>
        subst hv
        have halτ : BC.Value.AllLive Γ (.shrLoan _ _) :=
          ⟨hal.1, toBC_allLive hal.2 hto⟩
        exact .shrLoan rfl hto
          (BC.PartialForgettable.addLive hfresh
            (BC.Value.AllLive.not_mem_lifetimes hfresh halτ)
            hforget)
          (ih _ (by simp at hsize ⊢; omega) hal.2 hinner rfl)
    | shrBorrow hv => exact .shrBorrow hv
    | box hv hinner =>
        subst hv
        exact .box rfl
          (ih _ (by simp at hsize ⊢; omega) hal hinner rfl)
    | botNone hv => exact .botNone hv
    | botSome hv hinner =>
        subst hv
        exact .botSome rfl
          (ih _ (by simp at hsize ⊢; omega) hal hinner rfl)
-/

theorem WellTyped.addLive {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime}
    {v : Value} (hfresh : Γ.fresh α) (hwf : Env.WellFormed Γ Ω)
    (hal : Value.AllLive Γ v) (h : WellTyped Γ Ω v) :
    WellTyped (Γ.addLive α) Ω v := by
  induction h with
  | lit heq => exact .lit heq
  | pair heq h₀ h₁ ih₀ ih₁ =>
      subst_vars
      exact .pair rfl (ih₀ hal.1) (ih₁ hal.2)
  | mutLoan heq => exact .mutLoan heq
  | mutBorrow heq hty hc hwt ih =>
      subst_vars
      exact .mutBorrow rfl
        (.intro (.refl rfl) (ToBC.total _))
        (BC.Compat.trans hty.toBCPartial.toCompat hc)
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
        apply Forgettable.addLive hfresh hwf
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

private theorem BC.Ctx.Le.trans {Γ Δ Θ : BC.LftCtx}
    (hΓΔ : BC.Ctx.Le Γ Δ) (hΔΘ : BC.Ctx.Le Δ Θ) :
    BC.Ctx.Le Γ Θ :=
  ⟨fun _ h => hΔΘ.1 (hΓΔ.1 h),
    fun α h => hΔΘ.lftDead (hΓΔ.2 α h)⟩

private theorem BC.Ctx.Le.refl (Γ : BC.LftCtx) : BC.Ctx.Le Γ Γ :=
  ⟨fun _ h => h, fun _ h => BC.LftDead.mem h⟩

mutual

theorem Env.WellFormed.sharedSubtype_refl_addLive_aux
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {δ : Lifetime}
    {ρ : BC.Path} {v : Value}
    (v₀ : Value) (hv : v = v₀)
    (s d : Nat) (hs : s = sizeOf v₀.toBC.shape) (hd : d = v₀.depth)
    (hwf : Env.WellFormed Γ₀ Ω) (hlink : Env.VmlLinked Γ₀ Ω)
    (hvml : Env.VmlTyped Γ₀ Ω) (hctx : BC.Ctx.Le Γ₀ Γ)
    (hfresh₀ : Γ₀.fresh δ) (hfresh : Γ.fresh δ)
    (hread : EnvRead Ω ρ v) :
    SharedSubtypeVT (Γ.addLive δ) Ω v v.toBC := by
  subst v
  have henv : Ω.NoLifetime δ := hwf.noLifetime hfresh₀
  have hal := hwf.allLive_read hread
  cases v₀ with
  | lit lv =>
      exact .lit rfl rfl rfl
  | pair v₁ v₂ =>
      exact .pair rfl rfl
        (hwf.sharedSubtype_refl_addLive_aux v₁ rfl
          (sizeOf v₁.toBC.shape) v₁.depth rfl rfl hlink hvml hctx
          hfresh₀ hfresh
          (hread.append (Read.fieldFst rfl rfl (Read.base rfl rfl))))
        (hwf.sharedSubtype_refl_addLive_aux v₂ rfl
          (sizeOf v₂.toBC.shape) v₂.depth rfl rfl hlink hvml hctx
          hfresh₀ hfresh
          (hread.append (Read.fieldSnd rfl rfl (Read.base rfl rfl))))
  | mutLoan ℓ α_s α τ_s τ_f =>
      obtain ⟨π_b, β, τ_p, v_c, τ_c, hborrow, hto,
        hdisj, hrel⟩ := hwf.mlToMb hread
      have hα_s : δ ≠ α_s := fun heq => hfresh₀.1 (heq ▸ hal.1)
      have hα : δ ≠ α := fun heq => hfresh₀.1 (heq ▸ hal.2.1)
      have hτ_s :=
        BC.Value.AllLive.not_mem_lifetimes hfresh₀ hal.2.2.1
      have hτ_f :=
        BC.Value.AllLive.not_mem_lifetimes hfresh₀ hal.2.2.2
      have hshared :
          BC.SharedSubtype ((Γ.addLive δ).kill α) τ_s τ_f := by
        rw [BC.LftCtx.addLive_kill hα]
        exact BC.SharedSubtype.addLive
          (BC.LftCtx.fresh_kill hfresh) hτ_s hτ_f
          (hrel.2.2.1.mono (hctx.kill α))
      exact .mutLoan rfl rfl
        (BC.LftLe.addLive_of_ne hfresh (Ne.symm hα_s)
          (hctx.lftLe hrel.2.2.2.2.2.1))
        hshared
  | mutBorrow ℓ β τ_p v_c =>
      obtain ⟨π_l, α_s, α, τ_s, τ_f, τ_c, hloan, hto,
        hdisj, hrel⟩ := hwf.mbToMl hread
      have hβ : δ ≠ β := fun heq => hfresh₀.1 (heq ▸ hal.1)
      exact .mutBorrow rfl rfl hloan
        (BC.LftLe.addLive_of_ne hfresh (Ne.symm hβ)
          (hctx.lftLe hrel.2.2.2.2.1))
        BC.Compat.refl
        (hwf.sharedSubtype_refl_addLive_aux v_c rfl
          (sizeOf v_c.toBC.shape) v_c.depth rfl rfl hlink hvml hctx
          hfresh₀ hfresh
          (hread.append
            (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))))
  | virtualMutLoan α_s α v_inner τ_s τ_f =>
      obtain ⟨hle, hsub, hshared₀⟩ := hlink hread
      have hα_s : δ ≠ α_s := fun heq => hfresh₀.1 (heq ▸ hal.1)
      have hα : δ ≠ α := fun heq => hfresh₀.1 (heq ▸ hal.2.1)
      have hτ_s :=
        BC.Value.AllLive.not_mem_lifetimes hfresh₀ hal.2.2.2.1
      have hτ_f :=
        BC.Value.AllLive.not_mem_lifetimes hfresh₀ hal.2.2.2.2
      have hshared :
          BC.SharedSubtype ((Γ.addLive δ).kill α) τ_s τ_f := by
        rw [BC.LftCtx.addLive_kill hα]
        exact BC.SharedSubtype.addLive
          (BC.LftCtx.fresh_kill hfresh) hτ_s hτ_f
          (hshared₀.mono (hctx.kill α))
      exact .virtualMutLoan rfl rfl
        (BC.LftLe.addLive_of_ne hfresh (Ne.symm hα_s)
          (hctx.lftLe hle))
        hshared
  | shrLoan ℓ α v_inner =>
      exact .shrLoan rfl rfl (BC.LftLe.refl rfl)
        (hwf.sharedSubtype_refl_addLive_aux v_inner rfl
          (sizeOf v_inner.toBC.shape) v_inner.depth rfl rfl hlink hvml hctx
          hfresh₀ hfresh
          (hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl))))
  | shrBorrow ℓ P α τ_b =>
      obtain ⟨π_l, π', β, v_l, v', hloan, hdisj, hle, hpe,
        hrel, hc⟩ := hwf.sbToSl hread
      have hα : δ ≠ α := fun heq => hfresh₀.1 (heq ▸ hal.1)
      have hτ_b :=
        BC.Value.AllLive.not_mem_lifetimes hfresh₀ hal.2
      have hroot :=
        hloan.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨ρ', hread'⟩ := hpe.envRead_output hroot
      have hshape :
          sizeOf v'.toBC.shape <
            sizeOf (Value.shrBorrow ℓ P α τ_b).toBC.shape := by
        rw [hc.toShape]
        simp [Value.toBC, BC.Value.shape]
      exact .shrBorrow rfl rfl hloan
        (PlaceEval.addLive hfresh (by
          simp [Capa.NoLifetime, Ne.symm hα]) (hpe.mono hctx))
        (SharedSubtypeVT.addLive_reachable_aux v' rfl τ_b rfl
          (sizeOf v'.toBC.shape) v'.depth (sizeOf τ_b + 1)
          rfl rfl rfl
          (hrel.mono hctx) hwf hlink hvml hctx hfresh₀ hfresh
          hread' hτ_b)
        (BC.LftLe.addLive_of_ne hfresh (Ne.symm hα)
          (hctx.lftLe hle))
  | box v_inner =>
      exact .box rfl rfl
        (hwf.sharedSubtype_refl_addLive_aux v_inner rfl
          (sizeOf v_inner.toBC.shape) v_inner.depth rfl rfl hlink hvml hctx
          hfresh₀ hfresh
          (hread.append (Read.derefBox rfl rfl (Read.base rfl rfl))))
  | bot v_inner τ =>
      exact .botBot rfl rfl BC.Compat.refl
termination_by (s, d, 0)
decreasing_by
  repeat
    rw [hs, hd]
    simp only [Value.toBC, Value.depth, BC.Value.shape,
      BC.Shape.pair.sizeOf_spec, BC.Shape.mutBorrow.sizeOf_spec,
      BC.Shape.shrBorrow.sizeOf_spec]
    first
    | apply Prod.Lex.left
      omega
    | apply Prod.Lex.right
      apply Prod.Lex.left
      omega
  rw [hs]
  exact Prod.Lex.left _ _ hshape
  repeat
    rw [hs, hd]
    simp only [Value.toBC, Value.depth, BC.Value.shape,
      BC.Shape.box.sizeOf_spec]
    apply Prod.Lex.left
    omega

theorem SharedSubtypeVT.addLive_reachable_aux
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {δ : Lifetime}
    {ρ : BC.Path} {v : Value} {τ : BC.Value}
    (v₀ : Value) (hv : v = v₀) (τ₀ : BC.Value) (hτeq : τ = τ₀)
    (s d k : Nat) (hs : s = sizeOf v₀.toBC.shape)
    (hd : d = v₀.depth) (hk : k = sizeOf τ₀ + 1)
    (h : SharedSubtypeVT Γ Ω v τ)
    (hwf : Env.WellFormed Γ₀ Ω) (hlink : Env.VmlLinked Γ₀ Ω)
    (hvml : Env.VmlTyped Γ₀ Ω) (hctx : BC.Ctx.Le Γ₀ Γ)
    (hfresh₀ : Γ₀.fresh δ) (hfresh : Γ.fresh δ)
    (hread : EnvRead Ω ρ v) (hτ : δ ∉ τ.lifetimes) :
    SharedSubtypeVT (Γ.addLive δ) Ω v τ := by
  subst v
  subst τ
  have henv : Ω.NoLifetime δ := hwf.noLifetime hfresh₀
  have hallCompat :=
    h.toCompat_of_invariant hwf hlink hvml hctx hread
  cases h with
  | lit hv hτ' hty =>
      exact .lit hv hτ' hty
  | pair hv hτ' h₁ h₂ =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at hτ
      exact .pair rfl rfl
        (SharedSubtypeVT.addLive_reachable_aux _ rfl _ rfl
          _ _ _ rfl rfl rfl h₁
          hwf hlink hvml hctx hfresh₀ hfresh
          (hread.append (Read.fieldFst rfl rfl (Read.base rfl rfl)))
          hτ.1)
        (SharedSubtypeVT.addLive_reachable_aux _ rfl _ rfl
          _ _ _ rfl rfl rfl h₂
          hwf hlink hvml hctx hfresh₀ hfresh
          (hread.append (Read.fieldSnd rfl rfl (Read.base rfl rfl)))
          hτ.2)
  | mutBorrow hv hτ' hloan hle hc hinner =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at hτ
      exact .mutBorrow rfl rfl hloan
        (BC.LftLe.addLive_of_ne hfresh (Ne.symm hτ.1.1) hle) hc
        (SharedSubtypeVT.addLive_reachable_aux _ rfl _ rfl
          _ _ _ rfl rfl rfl hinner
          hwf hlink hvml hctx hfresh₀ hfresh
          (hread.append
            (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
          hτ.2)
  | @shrBorrow Γ Ω v τ ℓ P α α' β τ_b τ' π π' v_l v'
      hv hτ' hloan hpe hinner hle =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at hτ
      have hl := henv hloan
      simp only [Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at hl
      have hroot :=
        hloan.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨ρ', hread'⟩ := hpe.envRead_output hroot
      have hinnerCompat :=
        hinner.toCompat_of_invariant hwf hlink hvml hctx hread'
      have hshape :
          sizeOf v'.toBC.shape <
            sizeOf (Value.shrBorrow ℓ P α τ_b).toBC.shape := by
        have hout := hinnerCompat.toShape
        have hstored : τ_b.shape = τ'.shape := by
          simpa [Value.toBC, BC.Value.shape] using hallCompat.toShape
        rw [hout, ← hstored]
        simp [Value.toBC, BC.Value.shape]
      exact .shrBorrow rfl rfl hloan
        (PlaceEval.addLive hfresh (by
          simp [Capa.NoLifetime, Ne.symm hτ.1]) hpe)
        (SharedSubtypeVT.addLive_reachable_aux _ rfl _ rfl
          _ _ _ rfl rfl rfl hinner
          hwf hlink hvml hctx hfresh₀ hfresh hread' hτ.2)
        (BC.LftLe.addLive_of_ne hfresh (Ne.symm hτ.1) hle)
  | mutLoan hv hτ' hle hss =>
      subst_vars
      have hsv := henv hread
      simp only [Value.lifetimes, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hsv
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at hτ
      refine .mutLoan rfl rfl
        (BC.LftLe.addLive_of_ne hfresh (Ne.symm hsv.1.1.1) hle) ?_
      rw [BC.LftCtx.addLive_kill hτ.1]
      exact BC.SharedSubtype.addLive (BC.LftCtx.fresh_kill hfresh)
        hsv.1.2 hτ.2 hss
  | virtualMutLoan hv hτ' hle hss =>
      subst_vars
      have hsv := henv hread
      simp only [Value.lifetimes, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hsv
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at hτ
      refine .virtualMutLoan rfl rfl
        (BC.LftLe.addLive_of_ne hfresh (Ne.symm hsv.1.1.1.1) hle) ?_
      rw [BC.LftCtx.addLive_kill hτ.1]
      exact BC.SharedSubtype.addLive (BC.LftCtx.fresh_kill hfresh)
        hsv.1.2 hτ.2 hss
  | @virtualMutLoanSkip Γ Ω v τ α_s α v_inner τ_s τ_f
      hv hinner =>
      subst_vars
      have hreadInner :=
        hread.append
          (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))
      have hinnerCompat :=
        hinner.toCompat_of_invariant hwf hlink hvml hctx hreadInner
      have hshapeEq :
          v_inner.toBC.shape =
            (Value.virtualMutLoan α_s α v_inner τ_s τ_f).toBC.shape :=
        hinnerCompat.toShape.trans hallCompat.toShape.symm
      exact .virtualMutLoanSkip rfl
        (SharedSubtypeVT.addLive_reachable_aux _ rfl _ rfl
          _ _ _ rfl rfl rfl hinner
          hwf hlink hvml hctx hfresh₀ hfresh
          hreadInner hτ)
  | virtualMutLoanDeadLeft hv hdead hss =>
      subst_vars
      have hsv := henv hread
      simp only [Value.lifetimes, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hsv
      exact .virtualMutLoanDeadLeft rfl
        (BC.LftDead.addLive_of_ne hfresh (Ne.symm hsv.1.1.1.1) hdead)
        (BC.SharedSubtype.addLive hfresh hsv.1.2 hτ hss)
  | shrLoan hv hτ' hle hinner =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at hτ
      exact .shrLoan rfl rfl
        (BC.LftLe.addLive_of_ne hfresh (Ne.symm hτ.1) hle)
        (SharedSubtypeVT.addLive_reachable_aux _ rfl _ rfl
          _ _ _ rfl rfl rfl hinner
          hwf hlink hvml hctx hfresh₀ hfresh
          (hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          hτ.2)
  | box hv hτ' hinner =>
      subst_vars
      exact .box rfl rfl
        (SharedSubtypeVT.addLive_reachable_aux _ rfl _ rfl
          _ _ _ rfl rfl rfl hinner
          hwf hlink hvml hctx hfresh₀ hfresh
          (hread.append (Read.derefBox rfl rfl (Read.base rfl rfl)))
          hτ)
  | botBot hv hτ' hc =>
      exact .botBot hv hτ' hc
  | @botEnter Γ Ω v τ v_inner τ_bot hv hinner =>
      subst_vars
      have hreadInner :=
        hread.append (Read.bot rfl rfl (Read.base rfl rfl))
      have hinnerCompat :=
        hinner.toCompat_of_invariant hwf hlink hvml hctx hreadInner
      have hshapeEq :
          v_inner.toBC.shape =
            (Value.bot (some v_inner) τ_bot).toBC.shape :=
        hinnerCompat.toShape.trans hallCompat.toShape.symm
      exact .botEnter rfl
        (SharedSubtypeVT.addLive_reachable_aux _ rfl _ rfl
          _ _ _ rfl rfl rfl hinner
          hwf hlink hvml hctx hfresh₀ hfresh
          hreadInner hτ)
  | bot hτ' hinner hc =>
      have hcompat :=
        hinner.toCompat_of_invariant hwf hlink hvml hctx hread
      exact .bot hτ'
        (hwf.sharedSubtype_refl_addLive_aux v₀ rfl s d hs hd
          hlink hvml hctx
          hfresh₀ hfresh hread)
        (BC.Compat.trans hcompat hc)
  | mutBorrowDeadRight hτ' hinner hdead hc =>
      have hallCompat' := hallCompat
      rw [hτ'] at hτ hallCompat'
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at hτ
      exact .mutBorrowDeadRight hτ'
        (hwf.sharedSubtype_refl_addLive_aux v₀ rfl s d hs hd
          hlink hvml hctx hfresh₀ hfresh hread)
        (BC.LftDead.addLive_of_ne hfresh (Ne.symm hτ.1.1) hdead)
        hallCompat'
  | shrBorrowDeadRight hτ' hinner hdead hc =>
      have hallCompat' := hallCompat
      rw [hτ'] at hτ hallCompat'
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at hτ
      exact .shrBorrowDeadRight hτ'
        (hwf.sharedSubtype_refl_addLive_aux v₀ rfl s d hs hd
          hlink hvml hctx hfresh₀ hfresh hread)
        (BC.LftDead.addLive_of_ne hfresh (Ne.symm hτ.1) hdead)
        hallCompat'
  | mutLoanDeadLeft hv hdead hss =>
      subst_vars
      have hsv := henv hread
      simp only [Value.lifetimes, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hsv
      exact .mutLoanDeadLeft rfl
        (BC.LftDead.addLive_of_ne hfresh (Ne.symm hsv.1.1.1) hdead)
        (BC.SharedSubtype.addLive hfresh hsv.1.2 hτ hss)
  | shrLoanLeft hv hinner =>
      subst_vars
      exact .shrLoanLeft rfl
        (SharedSubtypeVT.addLive_reachable_aux _ rfl _ rfl
          _ _ _ rfl rfl rfl hinner
          hwf hlink hvml hctx hfresh₀ hfresh
          (hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          hτ)
  | @mutLoanRight Γ Ω v τ β τ' hτ' hinner =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at hτ
      have hctx' : BC.Ctx.Le Γ₀ (Γ.kill β) :=
        BC.Ctx.Le.trans (BC.Ctx.Le.kill_self Γ₀ β) (hctx.kill β)
      refine .mutLoanRight rfl ?_
      rw [BC.LftCtx.addLive_kill hτ.1]
      exact SharedSubtypeVT.addLive_reachable_aux _ rfl _ rfl
        _ _ _ rfl rfl rfl hinner
        hwf hlink hvml hctx' hfresh₀
        (BC.LftCtx.fresh_kill hfresh) hread hτ.2
  | shrLoanDeadRight hτ' hdead hinner =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        Finset.mem_singleton, not_or] at hτ
      exact .shrLoanDeadRight rfl
        (BC.LftDead.addLive_of_ne hfresh (Ne.symm hτ.1) hdead)
        (SharedSubtypeVT.addLive_reachable_aux _ rfl _ rfl
          _ _ _ rfl rfl rfl hinner
          hwf hlink hvml hctx hfresh₀ hfresh hread hτ.2)
termination_by (s, d, k)
decreasing_by
  repeat
    rw [hs, hd, hk]
    simp only [Value.toBC, Value.depth, BC.Value.shape,
      BC.Shape.pair.sizeOf_spec, BC.Shape.mutBorrow.sizeOf_spec,
      BC.Shape.shrBorrow.sizeOf_spec]
    apply Prod.Lex.left
    omega
  rw [hs]
  exact Prod.Lex.left _ _ hshape
  rw [hs, hd, hshapeEq]
  apply Prod.Lex.right
  apply Prod.Lex.left
  simp [Value.depth]
  repeat
    rw [hs, hd, hk]
    simp only [Value.toBC, Value.depth, BC.Value.shape,
      BC.Shape.box.sizeOf_spec]
    first
    | apply Prod.Lex.left
      omega
    | apply Prod.Lex.right
      apply Prod.Lex.left
      omega
  rw [hs, hd, hshapeEq]
  apply Prod.Lex.right
  apply Prod.Lex.left
  simp [Value.depth]
  rw [hk]
  apply Prod.Lex.right
  apply Prod.Lex.right
  omega
  repeat
    first
    | exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))
    | rw [hs, hd, hk]
      simp only [Value.toBC, Value.depth, BC.Value.shape,
        BC.Value.mutLoan.sizeOf_spec, BC.Value.shrLoan.sizeOf_spec]
      first
      | apply Prod.Lex.right
        apply Prod.Lex.left
        omega
      | apply Prod.Lex.right
        apply Prod.Lex.right
        omega

end

theorem SharedSubtypeVT.addLive {Γ : BC.LftCtx} {Ω : Env}
    {δ : Lifetime} {ρ : BC.Path} {v : Value} {τ : BC.Value}
    (hfresh : Γ.fresh δ)
    (hwf : Env.WellFormed Γ Ω) (hlink : Env.VmlLinked Γ Ω)
    (hvml : Env.VmlTyped Γ Ω) (hread : EnvRead Ω ρ v)
    (hτ : δ ∉ τ.lifetimes) (h : SharedSubtypeVT Γ Ω v τ) :
    SharedSubtypeVT (Γ.addLive δ) Ω v τ :=
  SharedSubtypeVT.addLive_reachable_aux v rfl τ rfl
    (sizeOf v.toBC.shape) v.depth (sizeOf τ + 1) rfl rfl rfl h
    hwf hlink hvml (BC.Ctx.Le.refl Γ) hfresh hfresh hread hτ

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
  · exact BC.Subtype.addLive hfresh hτ_p hτ_s h.1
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
  -- TEMPORARY: add-live transport for future-only VML typing.
  sorry
/-
  intro π α_s β v τ_s τ_f hread
  have hal := hwf.allLive_of_envRead hread
  have hβ : α ≠ β := fun heq => hfresh.1 (heq ▸ hal.2.1)
  have hv := Value.AllLive.not_mem_lifetimes hfresh hal.2.2.1
  have hτ_f :=
    BC.Value.AllLive.not_mem_lifetimes hfresh hal.2.2.2.2
  exact h hread
-/

theorem Env.AnonDroppable.addLive {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (hwf : Env.WellFormed Γ Ω) (h : Env.AnonDroppable Γ Ω) :
    Env.AnonDroppable (Γ.addLive α) Ω := by
  intro b v hmem hb
  have hal := hwf.allLive (b, v) hmem
  exact Forgettable.addLive hfresh hwf hal (h hmem hb)

theorem Env.WellFormed.addLive {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (h : Env.WellFormed Γ Ω) (hlink : Env.VmlLinked Γ Ω)
    (hvml : Env.VmlTyped Γ Ω) :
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
    exact WellTyped.addLive hfresh h (h.allLive p hp)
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
    have hroot :=
      hloan.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
    obtain ⟨ρ', hread'⟩ := hpe.envRead_output hroot
    exact ⟨π_l, π', γ, v_l, v', hloan, hdisj,
      BC.LftLe.addLive_of_ne hfresh hβ hle,
      PlaceEval.addLive hfresh (by
        simp [Capa.NoLifetime, hβ]) hpe,
      SharedSubtypeVT.addLive hfresh h hlink hvml hread'
        hτ_b hsub.1,
      hsub.2⟩

theorem Env.SimInvariant.addLive {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (h : Env.SimInvariant Γ [] Ω) :
    Env.SimInvariant (Γ.addLive α) [] Ω := by
  obtain ⟨⟨hwf, hlink, hvml, hpartial, hanon⟩, hacyc⟩ := h
  have hwf' := hwf.addLive hfresh hlink hvml
  exact ⟨⟨hwf',
    hlink.addLive hfresh hwf,
    hvml.addLive hfresh hwf,
    (by
      intro π v τ hread
      exact (hwf'.virtualBottomForgettable hread).toPartial),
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
  | mutBorrowDeadRight he₁ hdead hc =>
      exact .mutBorrowDeadRight he₁
        (BC.LftDead.removeConstraint hshort hdead) hc
  | shrBorrowDeadRight he₁ hdead hc =>
      exact .shrBorrowDeadRight he₁
        (BC.LftDead.removeConstraint hshort hdead) hc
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
      (¬ BC.LftLive Γ c.shorter) →       BC.Forgettable Γ track τ →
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
        | mutBorrowDeadRight he₁ hdead hforget hc =>
            subst_vars
            exact .mutBorrowDeadRight rfl
              (BC.LftDead.removeConstraint hshort hdead)
              (ih.2 hshort hforget (by simp_all; omega)) hc
        | shrBorrowDeadRight he₁ hdead hforget hc =>
            subst_vars
            exact .shrBorrowDeadRight rfl
              (BC.LftDead.removeConstraint hshort hdead)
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
        | mutLoanRight he₀ he₁ hinner hforget =>
            subst_vars
            refine .mutLoanRight rfl rfl ?_
              (ih.2 hshort hforget (by simp_all; omega))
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
        | mutLoanOuter heq hinner hdead =>
            subst_vars
            exact .mutLoanOuter rfl
              (ih.2 hshort hinner (by simp_all; omega))
              (BC.LftDead.removeConstraint hshort hdead)
        | mutLoanInner heq hinner =>
            subst_vars
            refine .mutLoanInner rfl ?_
            rw [BC.LftCtx.removeConstraint_kill]
            exact ih.2 (fun hlive => hshort hlive.1)
              hinner (by simp_all; omega)
        | shrLoanOuter heq hinner hdead =>
            subst_vars
            exact .shrLoanOuter rfl
              (ih.2 hshort hinner (by simp_all; omega))
              (BC.LftDead.removeConstraint hshort hdead)
        | shrLoanInner heq hinner =>
            subst_vars
            exact .shrLoanInner rfl
              (ih.2 hshort hinner (by simp_all; omega))
        | bot heq => exact BC.Forgettable.bot heq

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

private theorem BC.partialRemoveConstraintBoth : ∀ n,
    (∀ {Γ : BC.LftCtx} {c : BC.LftConstraint}
      {τ₀ τ₁ : BC.Value},
      (¬ BC.LftLive Γ c.shorter) → BC.PartialSubtype Γ τ₀ τ₁ →
      2 * (sizeOf τ₀ + sizeOf τ₁) + 1 < n →
      BC.PartialSubtype (Γ.removeConstraint c) τ₀ τ₁) ∧
    (∀ {Γ : BC.LftCtx} {c : BC.LftConstraint}
      {track : Option Lifetime} {τ : BC.Value},
      (¬ BC.LftLive Γ c.shorter) →
      BC.PartialForgettable Γ track τ →
      2 * sizeOf τ < n →
      BC.PartialForgettable (Γ.removeConstraint c) track τ) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ _ h => by omega, fun _ _ h => by omega⟩
  | succ n ih =>
      constructor
      · intro Γ c τ₀ τ₁ hshort h hlt
        cases h with
        | refl he => exact .refl he
        | mutBorrow he₀ he₁ hle hc hcur =>
            exact .mutBorrow he₀ he₁
              (BC.LftLe.removeConstraint hshort hle) hc
              (ih.1 hshort hcur (by simp_all; omega))
        | shrBorrow he₀ he₁ hle hs =>
            exact .shrBorrow he₀ he₁
              (BC.LftLe.removeConstraint hshort hle)
              (BC.SharedSubtype.removeConstraint hshort hs)
        | mutLoan he₀ he₁ hle hinner =>
            refine .mutLoan he₀ he₁
              (BC.LftLe.removeConstraint hshort hle) ?_
            rw [BC.LftCtx.removeConstraint_kill]
            exact ih.1 (fun hlive => hshort hlive.1)
              hinner (by simp_all; omega)
        | shrLoan he₀ he₁ hle hinner =>
            exact .shrLoan he₀ he₁
              (BC.LftLe.removeConstraint hshort hle)
              (ih.1 hshort hinner (by simp_all; omega))
        | box he₀ he₁ hinner =>
            exact .box he₀ he₁
              (ih.1 hshort hinner (by simp_all; omega))
        | pair he₀ he₁ hleft hright =>
            exact .pair he₀ he₁
              (ih.1 hshort hleft (by simp_all; omega))
              (ih.1 hshort hright (by simp_all; omega))
        | bot he₀ he₁ hc => exact .bot he₀ he₁ hc
        | mutBorrowDeadRight he₁ hdead hc =>
            exact .mutBorrowDeadRight he₁
              (BC.LftDead.removeConstraint hshort hdead) hc
        | shrBorrowDeadRight he₁ hdead hc =>
            exact .shrBorrowDeadRight he₁
              (BC.LftDead.removeConstraint hshort hdead) hc
        | mutLoanDeadLeft he₀ he₁ hdead hinner =>
            exact .mutLoanDeadLeft he₀ he₁
              (BC.LftDead.removeConstraint hshort hdead)
              (ih.1 hshort hinner (by simp_all; omega))
        | shrLoanDeadLeft he₀ he₁ hdead hinner =>
            exact .shrLoanDeadLeft he₀ he₁
              (BC.LftDead.removeConstraint hshort hdead)
              (ih.1 hshort hinner (by simp_all; omega))
        | mutLoanRight he₀ he₁ hinner hforget =>
            refine .mutLoanRight he₀ he₁ ?_
              (ih.2 hshort hforget (by simp_all; omega))
            rw [BC.LftCtx.removeConstraint_kill]
            exact ih.1 (fun hlive => hshort hlive.1)
              hinner (by simp_all; omega)
        | shrLoanRight he₀ he₁ hinner =>
            exact .shrLoanRight he₀ he₁
              (ih.1 hshort hinner (by simp_all; omega))
      · intro Γ c track τ hshort h hlt
        cases h with
        | box he hinner =>
            exact .box he (ih.2 hshort hinner (by simp_all; omega))
        | pair he h₀ h₁ =>
            exact .pair he
              (ih.2 hshort h₀ (by simp_all; omega))
              (ih.2 hshort h₁ (by simp_all; omega))
        | lit he => exact .lit he
        | mutBorrow he hsub hinner =>
            refine .mutBorrow he ?_
              (ih.2 hshort hinner (by simp_all; omega))
            rw [BC.LftCtx.removeConstraint_kill]
            exact ih.1 (fun hlive => hshort hlive.1)
              hsub (by simp_all; omega)
        | shrBorrow he => exact .shrBorrow he
        | mutLoanOuter he hinner hdead =>
            exact .mutLoanOuter he
              (ih.2 hshort hinner (by simp_all; omega))
              (BC.LftDead.removeConstraint hshort hdead)
        | mutLoanInner he hinner =>
            refine .mutLoanInner he ?_
            rw [BC.LftCtx.removeConstraint_kill]
            exact ih.2 (fun hlive => hshort hlive.1)
              hinner (by simp_all; omega)
        | shrLoanOuter he hinner hdead =>
            exact .shrLoanOuter he
              (ih.2 hshort hinner (by simp_all; omega))
              (BC.LftDead.removeConstraint hshort hdead)
        | shrLoanInner he hinner =>
            exact .shrLoanInner he
              (ih.2 hshort hinner (by simp_all; omega))
        | bot he => exact BC.PartialForgettable.bot he

theorem BC.PartialSubtype.removeConstraint {Γ : BC.LftCtx}
    {c : BC.LftConstraint} {τ₀ τ₁ : BC.Value}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : BC.PartialSubtype Γ τ₀ τ₁) :
    BC.PartialSubtype (Γ.removeConstraint c) τ₀ τ₁ :=
  (BC.partialRemoveConstraintBoth
    (2 * (sizeOf τ₀ + sizeOf τ₁) + 2)).1 hshort h (by omega)

theorem BC.PartialForgettable.removeConstraint {Γ : BC.LftCtx}
    {c : BC.LftConstraint} {track : Option Lifetime} {τ : BC.Value}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : BC.PartialForgettable Γ track τ) :
    BC.PartialForgettable (Γ.removeConstraint c) track τ :=
  (BC.partialRemoveConstraintBoth (2 * sizeOf τ + 1)).2
    hshort h (by omega)

theorem EqSharedSubtype.removeConstraint {Γ : BC.LftCtx}
    {c : BC.LftConstraint} {τ₀ τ₁ : BC.Value}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : EqSharedSubtype Γ τ₀ τ₁) :
    EqSharedSubtype (Γ.removeConstraint c) τ₀ τ₁ := by
  induction h with
  | refl he => exact .refl he
  | mutBorrow he₀ he₁ hinner ih => exact .mutBorrow he₀ he₁ ih
  | mutLoan he₀ he₁ hinner ih => exact .mutLoan he₀ he₁ ih
  | shrLoan he₀ he₁ hle hinner ih =>
      exact .shrLoan he₀ he₁
        (BC.LftLe.removeConstraint hshort hle) ih
  | shrLoanRight he₀ he₁ hinner ih =>
      exact .shrLoanRight he₀ he₁ ih
  | box he₀ he₁ hinner ih => exact .box he₀ he₁ ih
  | pair he₀ he₁ h₀ h₁ ih₀ ih₁ =>
      exact .pair he₀ he₁ ih₀ ih₁
  | bot he₀ he₁ hinner ih => exact .bot he₀ he₁ ih

theorem Value.PartialMutBorrowLinked.removeConstraint
    {Γ : BC.LftCtx} {Ω : Env} {c : BC.LftConstraint} {v : Value}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : v.PartialMutBorrowLinked Γ Ω) :
    v.PartialMutBorrowLinked (Γ.removeConstraint c) Ω := by
  intro Q ℓ β τ_p v_c hread
  obtain ⟨π_l, α_s, α, τ_s, τ_f, hloan, hle⟩ := h hread
  exact ⟨π_l, α_s, α, τ_s, τ_f, hloan,
    BC.LftLe.removeConstraint hshort hle⟩

theorem PartialHasType.removeConstraint
    {Γ : BC.LftCtx} {Ω : Env} {c : BC.LftConstraint}
    {v : Value} {τ : BC.Value}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : PartialHasType Γ Ω v τ) :
    PartialHasType (Γ.removeConstraint c) Ω v τ :=
    ⟨BC.PartialSubtype.removeConstraint hshort h.1,
      Value.PartialMutBorrowLinked.removeConstraint hshort h.2⟩

private def SubtypeRemoveMotive
    (Γ : BC.LftCtx) (Ω : Env) (c : BC.LftConstraint)
    (Λ : Finset LoanId) (v v' : Value)
    (_ : Subtype Γ Ω Λ v v') : Prop :=
  ¬ BC.LftLive Γ c.shorter →
  Subtype (Γ.removeConstraint c) Ω Λ v v'

private def ForgettableRemoveMotive
    (Γ : BC.LftCtx) (Ω : Env) (c : BC.LftConstraint)
    (track : Option Lifetime) (v : Value)
    (_ : Forgettable Γ Ω track v) : Prop :=
  ¬ BC.LftLive Γ c.shorter →
  Forgettable (Γ.removeConstraint c) Ω track v

private def HasTypeRemoveMotive
    (Γ : BC.LftCtx) (Ω : Env) (c : BC.LftConstraint)
    (v : Value) (τ : BC.Value)
    (_ : HasType Γ Ω v τ) : Prop :=
  ¬ BC.LftLive Γ c.shorter →
  HasType (Γ.removeConstraint c) Ω v τ

private theorem subtypeRemoveStep
    (Γ : BC.LftCtx) (Ω : Env) (c : BC.LftConstraint)
    (Λ : Finset LoanId) (v v' : Value)
    (h : Subtype Γ Ω Λ v v')
    (below : @Subtype.below
      (fun Γ Ω Λ v v' h => SubtypeRemoveMotive Γ Ω c Λ v v' h)
      (fun Γ Ω track v h => ForgettableRemoveMotive Γ Ω c track v h)
      (fun Γ Ω v τ h => HasTypeRemoveMotive Γ Ω c v τ h)
      Γ Ω Λ v v' h) :
    SubtypeRemoveMotive Γ Ω c Λ v v' h := by
  cases below with
  | refl he =>
      intro hshort
      exact .refl he
  | mutBorrow he₀ he₁ hloan hle hc _ _ ih =>
      intro hshort
      exact .mutBorrow he₀ he₁ hloan
        (BC.LftLe.removeConstraint hshort hle)
        (BC.Subtype.removeConstraint hshort hc) (ih hshort)
  | shrBorrow he₀ he₁ hle hs =>
      intro hshort
      exact .shrBorrow he₀ he₁
        (BC.LftLe.removeConstraint hshort hle)
        (BC.SharedSubtype.removeConstraint hshort hs)
  | mutLoan he₀ he₁ hle heq htarget hfuture =>
      intro hshort
      refine .mutLoan he₀ he₁
        (BC.LftLe.removeConstraint hshort hle)
        ?_ ?_ ?_
      · rw [BC.LftCtx.removeConstraint_kill]
        exact heq.removeConstraint (fun hlive => hshort hlive.1)
      · rw [BC.LftCtx.removeConstraint_kill]
        exact BC.Subtype.removeConstraint
          (fun hlive => hshort hlive.1) htarget
      · rw [BC.LftCtx.removeConstraint_kill]
        exact BC.Subtype.removeConstraint
          (fun hlive => hshort hlive.1) hfuture
  | virtualMutLoan he₀ he₁ hle heq htarget hshared hfuture
      _ _ _ ihSub _ ihTy =>
      intro hshort
      refine .virtualMutLoan he₀ he₁
        (BC.LftLe.removeConstraint hshort hle)
        ?_ ?_ ?_ ?_ ?_ ?_
      · rw [BC.LftCtx.removeConstraint_kill]
        exact heq.removeConstraint (fun hlive => hshort hlive.1)
      · rw [BC.LftCtx.removeConstraint_kill]
        exact BC.Subtype.removeConstraint
          (fun hlive => hshort hlive.1) htarget
      · rw [BC.LftCtx.removeConstraint_kill]
        exact BC.SharedSubtype.removeConstraint
          (fun hlive => hshort hlive.1) hshared
      · rw [BC.LftCtx.removeConstraint_kill]
        exact BC.Subtype.removeConstraint
          (fun hlive => hshort hlive.1) hfuture
      · rw [BC.LftCtx.removeConstraint_kill]
        exact ihSub (fun hlive => hshort hlive.1)
      · rw [BC.LftCtx.removeConstraint_kill]
        exact ihTy (fun hlive => hshort hlive.1)
  | shrLoan he₀ he₁ hle _ _ ih =>
      intro hshort
      exact .shrLoan he₀ he₁
        (BC.LftLe.removeConstraint hshort hle) (ih hshort)
  | box he₀ he₁ _ _ ih =>
      intro hshort
      exact .box he₀ he₁ (ih hshort)
  | pair he₀ he₁ _ _ _ ih₀ _ ih₁ =>
      intro hshort
      exact .pair he₀ he₁ (ih₀ hshort) (ih₁ hshort)
  | bot he₀ he₁ _ _ hto hp hc _ ihSub _ ihForget =>
      intro hshort
      exact .bot he₀ he₁ (ihSub hshort) (ihForget hshort)
        hto (BC.PartialForgettable.removeConstraint hshort hp) hc
  | botBotEmpty he₀ he₁ hc =>
      intro hshort
      exact .botBotEmpty he₀ he₁ hc
  | botBotSameValue he₀ he₁ hc hto hcompat =>
      intro hshort
      exact .botBotSameValue he₀ he₁ hc hto hcompat
  | botBotValue he₀ he₁ hc _ _ hto hp hcompat
      _ ihSub _ ihForget =>
      intro hshort
      exact .botBotValue he₀ he₁ hc (ihSub hshort)
        (ihForget hshort) hto
        (BC.PartialForgettable.removeConstraint hshort hp) hcompat
  | mutLoanRight he₀ he₁ hle hreg hshared =>
      intro hshort
      refine .mutLoanRight he₀ he₁
        (BC.LftLe.removeConstraint hshort hle)
        ?_ ?_ ?_ ?_ ?_
      · rw [BC.LftCtx.removeConstraint_kill]
        exact BC.Subtype.removeConstraint
          (fun hlive => hshort hlive.1) hreg
      · rw [BC.LftCtx.removeConstraint_kill]
        exact BC.SharedSubtype.removeConstraint
          (fun hlive => hshort hlive.1) hshared
      · rw [BC.LftCtx.removeConstraint_kill]
        apply_assumption
        exact fun hlive => hshort hlive.1
      · rw [BC.LftCtx.removeConstraint_kill]
        apply_assumption
        exact fun hlive => hshort hlive.1
      · apply_assumption
        exact hshort
  | shrLoanRight he₀ he₁ hfresh _ _ ih =>
      intro hshort
      exact .shrLoanRight he₀ he₁ hfresh (ih hshort)

private theorem forgettableRemoveStep
    (Γ : BC.LftCtx) (Ω : Env) (c : BC.LftConstraint)
    (track : Option Lifetime) (v : Value)
    (h : Forgettable Γ Ω track v)
    (below : @Forgettable.below
      (fun Γ Ω Λ v v' h => SubtypeRemoveMotive Γ Ω c Λ v v' h)
      (fun Γ Ω track v h => ForgettableRemoveMotive Γ Ω c track v h)
      (fun Γ Ω v τ h => HasTypeRemoveMotive Γ Ω c v τ h)
      Γ Ω track v h) :
    ForgettableRemoveMotive Γ Ω c track v h := by
  cases below with
  | lit he =>
      intro hshort
      exact .lit he
  | pair he _ _ _ ih₀ _ ih₁ =>
      intro hshort
      exact .pair he (ih₀ hshort) (ih₁ hshort)
  | mutLoan he hforget =>
      intro hshort
      exact .mutLoan he
        (BC.PartialForgettable.removeConstraint hshort hforget)
  | mutBorrow he hloan hpartial _ _ ih =>
      intro hshort
      rename_i v_c ℓ α_s α β τ_s τ_f τ_p π
      have hshort' :
          ¬ BC.LftLive ((Γ.kill α_s).kill ℓ) c.shorter :=
        fun hlive => hshort hlive.1.1
      exact .mutBorrow he hloan
        (by
          simpa [BC.LftCtx.removeConstraint_kill] using
            PartialHasType.removeConstraint
              hshort' hpartial)
        (ih hshort)
  | virtualMutLoanOuter he hforget _ _ ih =>
      intro hshort
      exact .virtualMutLoanOuter he
        (BC.PartialForgettable.removeConstraint hshort hforget)
        (ih hshort)
  | virtualMutLoanInner he hforget _ _ ih =>
      intro hshort
      refine .virtualMutLoanInner he
        (BC.PartialForgettable.removeConstraint hshort hforget) ?_
      rw [BC.LftCtx.removeConstraint_kill]
      exact ih (fun hlive => hshort hlive.1)
  | shrLoan he hto hforget _ _ ih =>
      intro hshort
      exact .shrLoan he hto
        (BC.PartialForgettable.removeConstraint hshort hforget)
        (ih hshort)
  | shrBorrow he =>
      intro hshort
      exact .shrBorrow he
  | box he _ _ ih =>
      intro hshort
      exact .box he (ih hshort)
  | botNone he =>
      intro hshort
      exact .botNone he
  | botSome he _ _ ih =>
      intro hshort
      exact .botSome he (ih hshort)

private theorem hasTypeRemoveStep
    (Γ : BC.LftCtx) (Ω : Env) (c : BC.LftConstraint)
    (v : Value) (τ : BC.Value) (h : HasType Γ Ω v τ)
    (below : @HasType.below
      (fun Γ Ω Λ v v' h => SubtypeRemoveMotive Γ Ω c Λ v v' h)
      (fun Γ Ω track v h => ForgettableRemoveMotive Γ Ω c track v h)
      (fun Γ Ω v τ h => HasTypeRemoveMotive Γ Ω c v τ h)
      Γ Ω v τ h) :
    HasTypeRemoveMotive Γ Ω c v τ h := by
  cases below with
  | intro _ hto _ ih =>
      intro hshort
      exact .intro (ih hshort) hto

theorem HasType.removeConstraint {Γ : BC.LftCtx} {Ω : Env}
    {c : BC.LftConstraint} {v : Value} {τ : BC.Value}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : HasType Γ Ω v τ) :
    HasType (Γ.removeConstraint c) Ω v τ := by
  exact h.brecOn
    (subtypeRemoveStep (c := c))
    (forgettableRemoveStep (c := c))
    (hasTypeRemoveStep (c := c)) hshort
theorem Forgettable.removeConstraint {Γ : BC.LftCtx} {Ω : Env}
    {c : BC.LftConstraint} {track : Option Lifetime} {v : Value}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : Forgettable Γ Ω track v) :
    Forgettable (Γ.removeConstraint c) Ω track v := by
  exact h.brecOn
    (subtypeRemoveStep (c := c))
    (forgettableRemoveStep (c := c))
    (hasTypeRemoveStep (c := c)) hshort
theorem WellTyped.removeConstraint {Γ : BC.LftCtx} {Ω : Env}
    {c : BC.LftConstraint} {v : Value}
    (hshort : ¬ BC.LftLive Γ c.shorter)
    (h : WellTyped Γ Ω v) :
    WellTyped (Γ.removeConstraint c) Ω v := by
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
  | bot hτ hinner hc ih => exact .bot hτ (ih hshort) hc
  | mutBorrowDeadRight hτ _ hdead hc ih =>
      exact .mutBorrowDeadRight hτ (ih hshort)
        (BC.LftDead.removeConstraint hshort hdead) hc
  | shrBorrowDeadRight hτ _ hdead hc ih =>
      exact .shrBorrowDeadRight hτ (ih hshort)
        (BC.LftDead.removeConstraint hshort hdead) hc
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
  · exact BC.Subtype.removeConstraint hshort h.1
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
      hsub.1.removeConstraint hshort, hsub.2⟩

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
  exact (h hread).removeConstraint
    (fun hlive => hshort hlive.1)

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
  obtain ⟨⟨hwf, hlink, hvml, hpartial, hanon⟩, hacyc⟩ := h
  have hwf' := hwf.removeConstraint hshort
  exact ⟨⟨hwf',
    hlink.removeConstraint hshort,
    hvml.removeConstraint hshort,
    (by
      intro π v τ hread
      exact (hwf'.virtualBottomForgettable hread).toPartial),
    hanon.removeConstraint hshort⟩, hacyc⟩

end BorrowCheck.LLBCA
