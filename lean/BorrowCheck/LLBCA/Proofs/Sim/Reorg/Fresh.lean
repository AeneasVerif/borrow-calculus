import BorrowCheck.LLBCA.Reorganization
import BorrowCheck.LLBCA.Proofs.Sim.Invariant
import BorrowCheck.LLBCA.Proofs.Sim.Place
import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture

namespace BorrowCheck.LLBCA

theorem BC.LftLe.addLive_aux {Γ : BC.LftCtx}
    {α : Lifetime} {β γ : Option Lifetime} (hfresh : Γ.fresh α)
    (h : BC.LftLe Γ β γ) :
    (β ≠ some α → BC.LftLe (Γ.addLive α) β γ) ∧
    (γ = some α → β ≠ some α →
      ∃ δ, δ ≠ some α ∧ BC.LftDead (Γ.addLive α) δ ∧
        BC.LftLe (Γ.addLive α) β δ) := by
  let PLe := fun a b (_ : BC.LftLe Γ a b) =>
    (a ≠ some α → BC.LftLe (Γ.addLive α) a b) ∧
    (b = some α → a ≠ some α →
      ∃ δ, δ ≠ some α ∧ BC.LftDead (Γ.addLive α) δ ∧
        BC.LftLe (Γ.addLive α) a δ)
  let PDead := fun a (_ : BC.LftDead Γ a) =>
    a ≠ some α → BC.LftDead (Γ.addLive α) a
  have hmain : PLe β γ h :=
    @BC.LftLe.rec Γ PLe PDead
      (fun heq => ⟨fun _ => .refl heq,
        fun hb ha => (ha (heq.trans hb)).elim⟩)
      (fun hmem => ⟨fun _ => .assum hmem,
        fun hb _ => by
          injection hb with hb
          exact ((hfresh.2.2 _ hmem).2 hb).elim⟩)
      (fun {a b c} _ _ ih₀ ih₁ => ⟨fun ha => by
          by_cases hb : b = some α
          · obtain ⟨δ, hδ, hdead, hle⟩ := ih₀.2 hb ha
            exact .trans hle (.deadLe hdead)
          · exact .trans (ih₀.1 ha) (ih₁.1 hb),
        fun hc ha => by
          by_cases hb : b = some α
          · exact ih₀.2 hb ha
          · obtain ⟨δ, hδ, hdead, hle⟩ := ih₁.2 hc hb
            exact ⟨δ, hδ, hdead, .trans (ih₀.1 ha) hle⟩⟩)
      (fun {a b} _ ihdead => ⟨fun ha => .deadLe (ihdead ha),
        fun _ ha => ⟨_, ha, ihdead ha, .refl rfl⟩⟩)
      (fun hnot ha => .mem (by
        intro hlive
        simp only [BC.LftLive, BC.LftCtx.addLive,
          Set.mem_insert_iff] at hlive
        rcases hlive with heq | hlive
        · exact ha (congrArg some heq)
        · exact hnot hlive))
      (fun _ => .empty)
      (fun {a b} _ _ ihdead ihle ha => by
        by_cases htarget : a = some α
        · obtain ⟨δ, hδ, hdead, hle⟩ :=
            ihle.2 htarget ha
          exact .leDead hdead hle
        · exact .leDead (ihdead htarget) (ihle.1 ha))
      β γ h
  exact hmain

theorem BC.LftLe.addLive_of_ne {Γ : BC.LftCtx}
    {α : Lifetime} {β γ : Option Lifetime} (hfresh : Γ.fresh α)
    (hβ : β ≠ some α) (h : BC.LftLe Γ β γ) :
    BC.LftLe (Γ.addLive α) β γ :=
  (BC.LftLe.addLive_aux hfresh h).1 hβ

theorem BC.LftLe.addLive_to_fresh {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option Lifetime} (hfresh : Γ.fresh α)
    (hβ : β ≠ some α) (h : BC.LftLe Γ β (some α)) :
    ∃ δ, δ ≠ some α ∧ BC.LftDead (Γ.addLive α) δ ∧
      BC.LftLe (Γ.addLive α) β δ :=
  (BC.LftLe.addLive_aux hfresh h).2 rfl hβ

theorem BC.LftDead.addLive_of_ne {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option Lifetime}
    (hfresh : Γ.fresh α) (hβ : β ≠ some α)
    (h : BC.LftDead Γ β) :
    BC.LftDead (Γ.addLive α) β := by
  let PLe := fun a b (_ : BC.LftLe Γ a b) =>
    (a ≠ some α → BC.LftLe (Γ.addLive α) a b) ∧
    (b = some α → a ≠ some α →
      ∃ δ, δ ≠ some α ∧ BC.LftDead (Γ.addLive α) δ ∧
        BC.LftLe (Γ.addLive α) a δ)
  let PDead := fun a (_ : BC.LftDead Γ a) =>
    a ≠ some α → BC.LftDead (Γ.addLive α) a
  have hmain : PDead β h :=
    @BC.LftDead.rec Γ PLe PDead
      (fun heq => ⟨fun _ => .refl heq,
        fun hb ha => (ha (heq.trans hb)).elim⟩)
      (fun hmem => ⟨fun _ => .assum hmem,
        fun hb _ => by
          injection hb with hb
          exact ((hfresh.2.2 _ hmem).2 hb).elim⟩)
      (fun {a b c} _ _ ih₀ ih₁ => ⟨fun ha => by
          by_cases hb : b = some α
          · obtain ⟨δ, hδ, hdead, hle⟩ := ih₀.2 hb ha
            exact .trans hle (.deadLe hdead)
          · exact .trans (ih₀.1 ha) (ih₁.1 hb),
        fun hc ha => by
          by_cases hb : b = some α
          · exact ih₀.2 hb ha
          · obtain ⟨δ, hδ, hdead, hle⟩ := ih₁.2 hc hb
            exact ⟨δ, hδ, hdead, .trans (ih₀.1 ha) hle⟩⟩)
      (fun {a b} _ ihdead => ⟨fun ha => .deadLe (ihdead ha),
        fun _ ha => ⟨_, ha, ihdead ha, .refl rfl⟩⟩)
      (fun hnot ha => .mem (by
        intro hlive
        simp only [BC.LftLive, BC.LftCtx.addLive,
          Set.mem_insert_iff] at hlive
        rcases hlive with heq | hlive
        · exact ha (congrArg some heq)
        · exact hnot hlive))
      (fun _ => .empty)
      (fun {a b} _ _ ihdead ihle ha => by
        by_cases htarget : a = some α
        · obtain ⟨δ, hδ, hdead, hle⟩ :=
            ihle.2 htarget ha
          exact .leDead hdead hle
        · exact .leDead (ihdead htarget) (ihle.1 ha))
      β h
  exact hmain hβ

theorem BC.LftCtx.fresh_kill {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option Lifetime}
    (hfresh : Γ.fresh α) :
    (Γ.kill β).fresh α := by
  cases β with
  | none => exact hfresh
  | some β =>
      refine ⟨?_, ?_, ?_⟩
      · exact fun h => hfresh.1 h.1
      · exact fun h => hfresh.2.1 h.1
      · exact hfresh.2.2

theorem BC.LftCtx.addLive_kill {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option Lifetime}
    (hne : β ≠ some α) :
    (Γ.addLive α).kill β = (Γ.kill β).addLive α := by
  cases β with
  | none => rfl
  | some β =>
      cases Γ with
      | mk live frozen constraints =>
          simp only [BC.LftCtx.addLive, BC.LftCtx.kill]
          congr 1
          ext x
          simp only [Set.mem_sdiff, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          aesop

theorem optionalLifetimeSet_not_mem
    {α : Lifetime} {β : Option Lifetime}
    (h : α ∉ β.toList.toFinset) :
    β ≠ some α := by
  cases β with
  | none => simp
  | some β =>
      intro heq
      injection heq with heq
      subst β
      exact h (by simp)

theorem BC.SharedSubtype.addLive {Γ : BC.LftCtx}
    {α : Lifetime} {τ₀ τ₁ : BC.Value}
    (hfresh : Γ.fresh α)
    (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes)
    (h : BC.SharedSubtype Γ τ₀ τ₁) :
    BC.SharedSubtype (Γ.addLive α) τ₀ τ₁ := by
  induction h with
  | refl heq => exact .refl heq
  | mutBorrow he₀ he₁ hle hc _ ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₀ h₁
      exact .mutBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₁.1.1) hle)
        hc (ih hfresh h₀.2 h₁.2)
  | shrBorrow he₀ he₁ hle _ ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₀ h₁
      exact .shrBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₁.1) hle)
        (ih hfresh h₀.2 h₁.2)
  | mutLoan he₀ he₁ hle _ ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₀ h₁
      exact .mutLoan rfl rfl
        (BC.LftLe.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₀.1) hle)
        (ih hfresh h₀.2 h₁.2)
  | shrLoan he₀ he₁ hle _ ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₀ h₁
      exact .shrLoan rfl rfl
        (BC.LftLe.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₁.1) hle)
        (ih hfresh h₀.2 h₁.2)
  | box he₀ he₁ _ ih =>
      subst_vars
      exact .box rfl rfl (ih hfresh h₀ h₁)
  | pair he₀ he₁ _ _ ih₀ ih₁ =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₀ h₁
      exact .pair rfl rfl
        (ih₀ hfresh h₀.1 h₁.1) (ih₁ hfresh h₀.2 h₁.2)
  | bot he₀ he₁ hc =>
      exact .bot he₀ he₁ hc
  | mutBorrowDeadRight he₁ hdead hc =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₁
      exact .mutBorrowDeadRight rfl
        (BC.LftDead.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₁.1.1) hdead) hc
  | shrBorrowDeadRight he₁ hdead hc =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₁
      exact .shrBorrowDeadRight rfl
        (BC.LftDead.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₁.1) hdead) hc
  | mutLoanDeadLeft he₀ he₁ hdead _ ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₀
      exact .mutLoanDeadLeft rfl rfl
        (BC.LftDead.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₀.1) hdead)
        (ih hfresh h₀.2 h₁)
  | shrLoanLeft he₀ he₁ _ ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₀
      exact .shrLoanLeft rfl rfl (ih hfresh h₀.2 h₁)
  | mutLoanRight he₀ he₁ _ ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₁
      have hinner := ih (BC.LftCtx.fresh_kill hfresh) h₀ h₁.2
      rw [← BC.LftCtx.addLive_kill
        (optionalLifetimeSet_not_mem h₁.1)] at hinner
      exact .mutLoanRight rfl rfl
        hinner
  | shrLoanDeadRight he₀ he₁ hdead _ ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₁
      exact .shrLoanDeadRight rfl rfl
        (BC.LftDead.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₁.1) hdead)
        (ih hfresh h₀ h₁.2)

private theorem BC.addLiveBoth : ∀ n,
    (∀ {Γ : BC.LftCtx} {α : Lifetime} {τ₀ τ₁ : BC.Value},
      Γ.fresh α → α ∉ τ₀.lifetimes → α ∉ τ₁.lifetimes →
      BC.Subtype Γ τ₀ τ₁ →
      2 * (sizeOf τ₀ + sizeOf τ₁) + 1 < n →
      BC.Subtype (Γ.addLive α) τ₀ τ₁) ∧
    (∀ {Γ : BC.LftCtx} {α : Lifetime} {track : Option Lifetime}
      {inside : Bool} {τ : BC.Value},
      Γ.fresh α → α ∉ τ.lifetimes →
      BC.Forgettable Γ track inside τ → 2 * sizeOf τ < n →
      BC.Forgettable (Γ.addLive α) track inside τ) := by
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
              not_or] at h₀ h₁
            exact .mutBorrow rfl rfl
              (BC.LftLe.addLive_of_ne hfresh
                (optionalLifetimeSet_not_mem h₁.1.1) hle)
              (ih.1 hfresh h₁.1.2 h₀.1.2 hp (by simp_all; omega))
              (ih.1 hfresh h₀.2 h₁.2 hc (by simp_all; omega))
        | shrBorrow he₀ he₁ hle hss =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              not_or] at h₀ h₁
            exact .shrBorrow rfl rfl
              (BC.LftLe.addLive_of_ne hfresh
                (optionalLifetimeSet_not_mem h₁.1) hle)
              (BC.SharedSubtype.addLive hfresh h₀.2 h₁.2 hss)
        | mutLoan he₀ he₁ hle hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              not_or] at h₀ h₁
            exact .mutLoan rfl rfl
              (BC.LftLe.addLive_of_ne hfresh
                (optionalLifetimeSet_not_mem h₀.1) hle)
              (ih.1 hfresh h₀.2 h₁.2 hinner (by simp_all; omega))
        | shrLoan he₀ he₁ hle hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              not_or] at h₀ h₁
            exact .shrLoan rfl rfl
              (BC.LftLe.addLive_of_ne hfresh
                (optionalLifetimeSet_not_mem h₀.1) hle)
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
        | mutBorrowDeadRight he₁ hdead hforget hc₀ hc₁ =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              not_or] at h₁
            exact .mutBorrowDeadRight rfl
              (BC.LftDead.addLive_of_ne hfresh
                (optionalLifetimeSet_not_mem h₁.1.1) hdead)
              (ih.2 hfresh h₀ hforget (by simp_all; omega)) hc₀ hc₁
        | shrBorrowDeadRight he₁ hdead hforget hc =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              not_or] at h₁
            exact .shrBorrowDeadRight rfl
              (BC.LftDead.addLive_of_ne hfresh
                (optionalLifetimeSet_not_mem h₁.1) hdead)
              (ih.2 hfresh h₀ hforget (by simp_all; omega)) hc
        | mutLoanDeadLeft he₀ he₁ hdead hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              not_or] at h₀
            exact .mutLoanDeadLeft rfl rfl
              (BC.LftDead.addLive_of_ne hfresh
                (optionalLifetimeSet_not_mem h₀.1) hdead)
              (ih.1 hfresh h₀.2 h₁ hinner (by simp_all; omega))
        | shrLoanDeadLeft he₀ he₁ hdead hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              not_or] at h₀
            exact .shrLoanDeadLeft rfl rfl
              (BC.LftDead.addLive_of_ne hfresh
                (optionalLifetimeSet_not_mem h₀.1) hdead)
              (ih.1 hfresh h₀.2 h₁ hinner (by simp_all; omega))
        | mutLoanRight he₀ he₁ hinner hforget =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              not_or] at h₁
            have hinner' := ih.1 (BC.LftCtx.fresh_kill hfresh)
              h₀ h₁.2 hinner (by simp_all; omega)
            rw [← BC.LftCtx.addLive_kill
              (optionalLifetimeSet_not_mem h₁.1)] at hinner'
            exact .mutLoanRight rfl rfl
              hinner'
              (ih.2 hfresh h₀ hforget (by simp_all; omega))
        | mutLoanSame he₀ he₁ hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              not_or] at h₁
            exact .mutLoanSame rfl rfl
              (ih.1 hfresh h₀ h₁.2 hinner (by simp_all; omega))
        | shrLoanRight he₀ he₁ hinner =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              not_or] at h₁
            exact .shrLoanRight rfl rfl
              (ih.1 hfresh h₀ h₁.2 hinner (by simp_all; omega))
      · intro Γ α track inside τ hfresh hτ hforget hlt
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
              not_or] at hτ
            have hsub' := ih.1 (BC.LftCtx.fresh_kill hfresh)
              hτ.2 hτ.1.2 hsub (by simp_all; omega)
            rw [← BC.LftCtx.addLive_kill
              (optionalLifetimeSet_not_mem hτ.1.1)] at hsub'
            exact .mutBorrow rfl
              hsub'
              (ih.2 hfresh hτ.2 hinner (by simp_all; omega))
        | mutBorrowEndable heq hsub =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              not_or] at hτ
            exact .mutBorrowEndable rfl
              (ih.1 hfresh hτ.2 hτ.1.2 hsub
                (by simp_all; omega))
        | shrBorrow heq => exact .shrBorrow heq
        | mutLoan heq hinner hallow =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              not_or] at hτ
            exact .mutLoan rfl
              (ih.2 hfresh hτ.2 hinner (by simp_all; omega))
              (hallow.imp_right
                (BC.LftDead.addLive_of_ne hfresh
                  (optionalLifetimeSet_not_mem hτ.1)))
        | shrLoan heq hinner hallow =>
            subst_vars
            simp only [BC.Value.lifetimes, Finset.mem_union,
              not_or] at hτ
            exact .shrLoan rfl
              (ih.2 hfresh hτ.2 hinner (by simp_all; omega))
              (hallow.imp_right
                (BC.LftDead.addLive_of_ne hfresh
                  (optionalLifetimeSet_not_mem hτ.1)))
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
    {α : Lifetime} {track : Option Lifetime} {inside : Bool}
    {τ : BC.Value}
    (hfresh : Γ.fresh α) (hτ : α ∉ τ.lifetimes)
    (h : BC.Forgettable Γ track inside τ) :
    BC.Forgettable (Γ.addLive α) track inside τ :=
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
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or]
      refine ⟨⟨?_, ihp h.2.1⟩, ihc h.2.2⟩
      intro hmem
      have heq : β = some α := by
        cases β with
        | none => simp at hmem
        | some β =>
            simp at hmem
            exact congrArg some hmem.symm
      cases β with
      | none => simp at heq
      | some β =>
          injection heq with heq
          exact hfresh.1 (heq ▸ h.1)
  | shrBorrow β τ ih =>
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or]
      refine ⟨?_, ih h.2⟩
      intro hmem
      cases β with
      | none => simp at hmem
      | some β =>
          simp at hmem
          exact hfresh.1 (hmem ▸ h.1)
  | mutLoan β τ ih =>
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or]
      refine ⟨?_, ih h.2⟩
      intro hmem
      cases β with
      | none => simp at hmem
      | some β =>
          simp at hmem
          exact hfresh.1 (hmem ▸ h.1)
  | shrLoan β τ ih =>
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or]
      refine ⟨?_, ih h.2⟩
      intro hmem
      cases β with
      | none => simp at hmem
      | some β =>
          simp at hmem
          exact hfresh.1 (hmem ▸ h.1)
  | box τ ih => exact ih h
  | bot => simp [BC.Value.lifetimes]

theorem BC.Value.AllLive.addLive {Γ : BC.LftCtx}
    {α : Lifetime} {τ : BC.Value}
    (h : BC.Value.AllLive Γ τ) :
    BC.Value.AllLive (Γ.addLive α) τ := by
  induction τ with
  | lit => trivial
  | pair τ₀ τ₁ ih₀ ih₁ =>
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | mutBorrow β τ_p τ_c ihp ihc =>
      refine ⟨?_, ihp h.2.1, ihc h.2.2⟩
      cases β with
      | none => trivial
      | some β =>
          exact Set.mem_insert_of_mem α h.1
  | shrBorrow β τ ih =>
      refine ⟨?_, ih h.2⟩
      cases β with
      | none => trivial
      | some β =>
          exact Set.mem_insert_of_mem α h.1
  | mutLoan β τ ih =>
      refine ⟨?_, ih h.2⟩
      cases β with
      | none => trivial
      | some β =>
          exact Set.mem_insert_of_mem α h.1
  | shrLoan β τ ih =>
      refine ⟨?_, ih h.2⟩
      cases β with
      | none => trivial
      | some β =>
          exact Set.mem_insert_of_mem α h.1
  | box τ ih => exact ih h
  | bot => trivial

theorem BC.LftLe.addLive_fresh_left {Γ : BC.LftCtx}
    {α β : Lifetime} (hfresh : Γ.fresh α)
    (h : BC.LftLe (Γ.addLive α) α β) :
    β = α := by
  have key : ∀ {δ ε : Lifetime},
      BC.LftLe (Γ.addLive α) δ ε → δ = α → ε = α := by
    intro δ ε hδε hδα
    let PLe := fun a b
        (_ : BC.LftLe (Γ.addLive α) a b) =>
      ∀ δ, a = some δ → δ = α → b = some α
    let PDead := fun a
        (_ : BC.LftDead (Γ.addLive α) a) =>
      ∀ δ, a = some δ → δ = α → False
    have hmain : PLe (some δ) (some ε) hδε :=
      @BC.LftLe.rec (Γ.addLive α) PLe PDead
      (fun heq δ ha hδα => by simp [← heq, ha, hδα])
      (fun {x y} hmem δ ha hδα => by
        injection ha with ha
        subst δ
        subst x
        exact ((hfresh.2.2 _ hmem).1 rfl).elim)
      (fun {a b c} _ _ ih₀ ih₁ δ ha hδα => by
        have hb := ih₀ δ ha hδα
        exact ih₁ α hb rfl)
      (fun {a b} _ ihdead δ ha hδα =>
        (ihdead δ ha hδα).elim)
      (fun {x} hnot δ ha hδα => by
        injection ha with ha
        subst δ
        subst x
        exact hnot (Set.mem_insert_iff.mpr (Or.inl rfl)))
      (fun δ ha => by simp at ha)
      (fun {a b} _ _ ihdead ihle δ ha hδα =>
        (ihdead α (ihle δ ha hδα) rfl).elim)
      (some δ) (some ε) hδε
    exact Option.some.inj (hmain δ rfl hδα)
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
      exact Set.mem_insert_iff.mpr (Or.inl rfl)
    · let Alive : Option Lifetime → Prop
        | none => False
        | some δ => BC.LftLive Γ δ
      let PLe := fun a b (_ : BC.LftLe (Γ.addLive α) a b) =>
        Alive a → Alive b
      let PDead := fun a (_ : BC.LftDead (Γ.addLive α) a) =>
        Alive a → False
      have hmain : PLe (some β) (some γ) hle :=
        @BC.LftLe.rec (Γ.addLive α) PLe PDead
        (fun heq ha => by simpa [← heq] using ha)
        (fun hmem ha => h.2 _ _ ha (.assum hmem))
        (fun _ _ ih₀ ih₁ ha => ih₁ (ih₀ ha))
        (fun _ ihdead ha => (ihdead ha).elim)
        (fun hnot ha => hnot
          (Set.mem_insert_of_mem α ha))
        (fun ha => ha)
        (fun _ _ ihdead ihle ha => ihdead (ihle ha))
        (some β) (some γ) hle
      exact Set.mem_insert_of_mem α (hmain hβ)

theorem BC.LftLive.addLive {Γ : BC.LftCtx}
    {α β : Lifetime} (h : BC.LftLive Γ β) :
    BC.LftLive (Γ.addLive α) β :=
  Set.mem_insert_of_mem α h

theorem BC.LftLiveOpt.ne_fresh {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option Lifetime}
    (hfresh : Γ.fresh α) (h : BC.LftLiveOpt Γ β) :
    β ≠ some α := by
  cases β with
  | none => simp
  | some β =>
      intro heq
      injection heq with heq
      exact hfresh.1 (heq ▸ h)

theorem Value.AllValidLifetimes.addLive {Γ : BC.LftCtx}
    {α : Lifetime} {v : Value}
    (h : Value.AllValidLifetimes Γ v) :
    Value.AllValidLifetimes (Γ.addLive α) v := by
  have key : ∀ n (v : Value), sizeOf v < n →
      Value.AllValidLifetimes Γ v →
      Value.AllValidLifetimes (Γ.addLive α) v := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize h
        cases v with
        | lit => trivial
        | pair v₀ v₁ =>
            exact ⟨ih v₀ (by simp_all; omega) h.1,
              ih v₁ (by simp_all; omega) h.2⟩
        | mutLoan ℓ α₀ β τ_f τs =>
            exact ⟨BC.LftLive.addLive h.1,
              BC.LftLive.addLive h.2.1,
              BC.Value.AllLive.addLive h.2.2.1,
              fun τ hτ => BC.Value.AllLive.addLive
                (h.2.2.2 τ hτ)⟩
        | mutBorrow ℓ α₀ β τ_p v =>
            refine ⟨BC.LftLive.addLive h.1, ?_,
              BC.Value.AllLive.addLive h.2.2.1,
              ih v (by simp_all; omega) h.2.2.2⟩
            cases β with
            | none => trivial
            | some β => exact BC.LftLive.addLive h.2.1
        | deadMutBorrow β τ_p τ_c inner =>
            cases inner with
            | none =>
                refine ⟨?_, BC.Value.AllLive.addLive h.2.1,
                  BC.Value.AllLive.addLive h.2.2⟩
                cases β with
                | none => trivial
                | some β => exact BC.LftLive.addLive h.1
            | some v =>
                refine ⟨?_, BC.Value.AllLive.addLive h.2.1,
                  BC.Value.AllLive.addLive h.2.2.1,
                  ih v (by simp_all; omega) h.2.2.2⟩
                cases β with
                | none => trivial
                | some β => exact BC.LftLive.addLive h.1
        | virtualMutLoan α₀ β v τ_f τs =>
            exact ⟨BC.LftLive.addLive h.1,
              BC.LftLive.addLive h.2.1,
              ih v (by simp_all; omega) h.2.2.1,
              BC.Value.AllLive.addLive h.2.2.2.1,
              fun τ hτ => BC.Value.AllLive.addLive
                (h.2.2.2.2 τ hτ)⟩
        | fakeMutLoan β v =>
            refine ⟨?_, ih v (by simp_all; omega) h.2⟩
            cases β with
            | none => trivial
            | some β => exact BC.LftLive.addLive h.1
        | shrLoan ℓ β v =>
            refine ⟨?_, ih v (by simp_all; omega) h.2⟩
            cases β with
            | none => trivial
            | some β => exact BC.LftLive.addLive h.1
        | shrBorrow ℓ P α₀ τ₀ β τ =>
            refine ⟨BC.LftLive.addLive h.1,
              BC.Value.AllLive.addLive h.2.1, ?_,
              BC.Value.AllLive.addLive h.2.2.2⟩
            cases β with
            | none => trivial
            | some β => exact BC.LftLive.addLive h.2.2.1
        | deadShrBorrow β τ inner =>
            cases inner with
            | none =>
                refine ⟨?_, BC.Value.AllLive.addLive h.2⟩
                cases β with
                | none => trivial
                | some β => exact BC.LftLive.addLive h.1
            | some v =>
                refine ⟨?_, BC.Value.AllLive.addLive h.2.1,
                  ih v (by simp_all; omega) h.2.2⟩
                cases β with
                | none => trivial
                | some β => exact BC.LftLive.addLive h.1
        | box v =>
            exact ih v (by simp_all; omega) h
        | bot inner τ =>
            cases inner with
            | none => trivial
            | some v =>
                exact ih v (by simp_all; omega) h
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) h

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
  | derefMutBorrowDerefCapa hv hP heq hle _ ih =>
      exact .derefMutBorrowDerefCapa hv hP heq
        (BC.LftLe.addLive_of_ne hfresh (by
          simpa [Capa.NoLifetime, heq] using hk) hle)
        (ih hk)
  | derefShrBorrow hv hread hPk hallow _ ih =>
      refine .derefShrBorrow hv hread hPk ?_ (ih hk)
      rcases hallow with himmut | ⟨β, heq, hle⟩
      · exact Or.inl himmut
      · exact Or.inr ⟨β, heq,
          BC.LftLe.addLive_of_ne hfresh (by
            simpa [Capa.NoLifetime, heq] using hk) hle⟩
  | enterDeadMutBorrow hv hallow _ ih =>
      exact .enterDeadMutBorrow hv hallow (ih hk)
  | enterDeadShrBorrow hv hallow _ ih =>
      exact .enterDeadShrBorrow hv hallow (ih hk)
  | enterSharedLoan hv hne _ ih =>
      exact .enterSharedLoan hv hne (ih hk)
  | enterVirtualMutLoan hv hallow _ ih =>
      exact .enterVirtualMutLoan hv hallow (ih hk)
  | enterFakeMutLoan hv _ ih =>
      exact .enterFakeMutLoan hv (ih hk)
  | enterVirtualBottom hv _ ih =>
      exact .enterVirtualBottom hv (ih hk)
  | fieldFst hv hP _ ih => exact .fieldFst hv hP (ih hk)
  | fieldSnd hv hP _ ih => exact .fieldSnd hv hP (ih hk)

theorem PlaceEval.allValidLifetimes
    {Γ : BC.LftCtx} {Ω : Env} {π π' : BC.Path}
    {v v' : Value} {P : Projs} {k : Capa}
    (henv : ∀ {ρ : BC.Path} {w : Value},
      EnvRead Ω ρ w → Value.AllValidLifetimes Γ w)
    (hv : Value.AllValidLifetimes Γ v)
    (h : PlaceEval Γ Ω π v P k v' π') :
    Value.AllValidLifetimes Γ v' := by
  induction h with
  | base _ heq =>
      subst heq
      exact hv
  | derefBox heq _ _ ih =>
      subst heq
      exact ih hv
  | derefMutBorrow heq _ _ _ ih =>
      subst heq
      exact ih hv.2.2.2
  | derefMutBorrowDerefCapa heq _ _ _ _ ih =>
      subst heq
      exact ih hv.2.2.2
  | derefShrBorrow heq hread _ _ _ ih =>
      subst heq
      have hl := henv hread
      exact ih hl.2
  | enterDeadMutBorrow heq _ _ ih =>
      subst heq
      exact ih hv.2.2.2
  | enterDeadShrBorrow heq _ _ ih =>
      subst heq
      exact ih hv.2.2
  | enterSharedLoan heq _ _ ih =>
      subst heq
      exact ih hv.2
  | enterVirtualMutLoan heq _ _ ih =>
      subst heq
      exact ih hv.2.2.1
  | enterFakeMutLoan heq _ ih =>
      subst heq
      exact ih hv.2
  | enterVirtualBottom heq _ ih =>
      subst heq
      exact ih hv
  | fieldFst heq _ _ ih =>
      subst heq
      exact ih hv.1
  | fieldSnd heq _ _ ih =>
      subst heq
      exact ih hv.2

theorem subtypeSequence.addLive {Γ : BC.LftCtx}
    {α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hfresh : Γ.fresh α)
    (hf : BC.Value.AllLive Γ τ_f)
    (hs : ∀ τ ∈ τs, BC.Value.AllLive Γ τ)
    (h : subtypeSequence Γ τ_f τs) :
    subtypeSequence (Γ.addLive α) τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨BC.Subtype.addLive hfresh
        (BC.Value.AllLive.not_mem_lifetimes hfresh hf)
        (BC.Value.AllLive.not_mem_lifetimes hfresh
          (hs τ (by simp))) h.1,
        ih (hs τ (by simp))
          (fun τ' hτ' => hs τ' (by simp [hτ'])) h.2⟩

theorem Forgettable.addLive {Γ : BC.LftCtx}
    {α : Lifetime} {track : Option Lifetime} {inside : Bool}
    {v : Value}
    (hfresh : Γ.fresh α)
    (hal : Value.AllValidLifetimes Γ v)
    (h : Forgettable Γ track inside v) :
    Forgettable (Γ.addLive α) track inside v := by
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun track inside v _ =>
      Value.AllValidLifetimes Γ v →
      Forgettable (Γ.addLive α) track inside v)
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
    intro track inside v lv hv _
    exact .lit hv
  case pair =>
    intro track inside v v₀ v₁ hv _ _ ih₀ ih₁ hal
    subst hv
    exact .pair rfl (ih₀ hal.1) (ih₁ hal.2)
  case mutBorrow =>
    intro track inside v v_c ℓ β₀ β τ_p τ_c hv hto hsub
      hinner ih hal
    subst hv
    have hτ_c : BC.Value.AllLive Γ τ_c :=
      toBC_allLive hal.2.2.2 hto
    have hsub' := BC.Subtype.addLive
      (BC.LftCtx.fresh_kill hfresh)
      (BC.Value.AllLive.not_mem_lifetimes
        hfresh hτ_c)
      (BC.Value.AllLive.not_mem_lifetimes
        hfresh hal.2.2.1) hsub
    rw [← BC.LftCtx.addLive_kill
      (BC.LftLiveOpt.ne_fresh hfresh hal.2.1)] at hsub'
    exact .mutBorrow rfl hto hsub' (ih hal.2.2.2)
  case mutBorrowEndable =>
    intro track inside v v_c ℓ β₀ β τ_p τ_c hv hto hsub hal
    subst hv
    have hτ_c : BC.Value.AllLive Γ τ_c :=
      toBC_allLive hal.2.2.2 hto
    have hsub' := BC.Subtype.addLive hfresh
      (BC.Value.AllLive.not_mem_lifetimes hfresh hτ_c)
      (BC.Value.AllLive.not_mem_lifetimes
        hfresh hal.2.2.1) hsub
    exact .mutBorrowEndable rfl hto hsub'
  case deadMutBorrow =>
    intro track inside v β τ_p τ_c v_inner hv hforget hal
    subst hv
    cases v_inner with
    | none =>
        have hall : BC.Value.AllLive Γ (.mutBorrow β τ_p τ_c) :=
          ⟨hal.1, hal.2.1, hal.2.2⟩
        exact .deadMutBorrow rfl
          (BC.Forgettable.addLive hfresh
            (BC.Value.AllLive.not_mem_lifetimes hfresh hall) hforget)
    | some w =>
        have hall : BC.Value.AllLive Γ (.mutBorrow β τ_p τ_c) :=
          ⟨hal.1, hal.2.1, hal.2.2.1⟩
        exact .deadMutBorrow rfl
          (BC.Forgettable.addLive hfresh
            (BC.Value.AllLive.not_mem_lifetimes hfresh hall) hforget)
  case mutLoan =>
    intro track inside v ℓ β₀ β τ_f τs hv hforget hal
    subst hv
    have hlatest : BC.Value.AllLive Γ (latestFuture τ_f τs) :=
      BC.Value.AllLive.latestFuture hal.2.2.1 hal.2.2.2
    have hall :
        BC.Value.AllLive Γ
          (.mutLoan (some β) (latestFuture τ_f τs)) :=
      ⟨hal.2.1, hlatest⟩
    exact .mutLoan rfl
      (BC.Forgettable.addLive hfresh
        (BC.Value.AllLive.not_mem_lifetimes hfresh hall) hforget)
  case virtualMutLoan =>
    intro track inside v v_inner β₀ β τ_f τs hv hforget
      hinner ih hal
    subst hv
    have hlatest : BC.Value.AllLive Γ (latestFuture τ_f τs) :=
      BC.Value.AllLive.latestFuture hal.2.2.2.1 hal.2.2.2.2
    have hall :
        BC.Value.AllLive Γ
          (.mutLoan (some β) (latestFuture τ_f τs)) :=
      ⟨hal.2.1, hlatest⟩
    exact .virtualMutLoan rfl
      (BC.Forgettable.addLive hfresh
        (BC.Value.AllLive.not_mem_lifetimes hfresh hall) hforget)
      (ih hal.2.2.1)
  case fakeMutLoan =>
    intro track inside v v_inner β hv hallow hinner ih hal
    subst hv
    exact .fakeMutLoan rfl
      (hallow.imp_right (BC.LftDead.addLive_of_ne hfresh
        (BC.LftLiveOpt.ne_fresh hfresh hal.1)))
      (ih hal.2)
  case shrLoan =>
    intro track inside v v_inner ℓ β hv hallow hinner ih hal
    subst hv
    exact .shrLoan rfl
      (hallow.imp_right (BC.LftDead.addLive_of_ne hfresh
        (BC.LftLiveOpt.ne_fresh hfresh hal.1)))
      (ih hal.2)
  case shrBorrow =>
    intro track inside v ℓ P β₀ τ₀ β τ hv _
    exact .shrBorrow hv
  case deadShrBorrow =>
    intro track inside v β τ v_inner hv _
    exact .deadShrBorrow hv
  case box =>
    intro track inside v v_inner hv hinner ih hal
    subst hv
    exact .box rfl (ih hal)
  case bot =>
    intro track inside v v_inner τ hv _
    exact .bot hv
  case a => exact hal

theorem Value.WellFormed.addLive {Γ : BC.LftCtx}
    {α : Lifetime} {v : Value}
    (hfresh : Γ.fresh α)
    (hal : Value.AllValidLifetimes Γ v)
    (h : Value.WellFormed Γ v) :
    Value.WellFormed (Γ.addLive α) v := by
  have key : ∀ n (v : Value), sizeOf v < n →
      Value.AllValidLifetimes Γ v →
      Value.WellFormed Γ v →
      Value.WellFormed (Γ.addLive α) v := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize hal h
        cases v with
        | lit => trivial
        | pair v₀ v₁ =>
            exact ⟨ih v₀ (by simp_all; omega) hal.1 h.1,
              ih v₁ (by simp_all; omega) hal.2 h.2⟩
        | mutLoan ℓ α₀ β τ_f τs =>
            exact ⟨BC.LftLe.addLive_of_ne hfresh
              (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.1,
              subtypeSequence.addLive hfresh hal.2.2.1
                hal.2.2.2 h.2⟩
        | mutBorrow ℓ α₀ β τ_p v =>
            exact ⟨BC.LftLe.addLive_of_ne hfresh
              (BC.LftLiveOpt.ne_fresh hfresh hal.2.1) h.1,
              h.2.1,
              ih v (by simp_all; omega) hal.2.2.2 h.2.2⟩
        | deadMutBorrow β τ_p τ_c inner =>
            cases inner with
            | none =>
                exact ⟨h.1, BC.LftDead.addLive_of_ne hfresh
                  (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.2⟩
            | some v =>
                exact ⟨h.1, BC.LftDead.addLive_of_ne hfresh
                    (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.2.1,
                  h.2.2.1,
                  Forgettable.addLive hfresh hal.2.2.2 h.2.2.2.1,
                  ih v (by simp_all; omega) hal.2.2.2 h.2.2.2.2⟩
        | virtualMutLoan α₀ β v τ_f τs =>
            have hty := h.2.2.1
            obtain ⟨τ_v, hto, hsub⟩ := hty
            have hτ_v := toBC_allLive hal.2.2.1 hto
            have hsub' := BC.Subtype.addLive
              (BC.LftCtx.fresh_kill hfresh)
              (BC.Value.AllLive.not_mem_lifetimes
                hfresh hτ_v)
              (BC.Value.AllLive.not_mem_lifetimes
                hfresh hal.2.2.2.1) hsub
            rw [← BC.LftCtx.addLive_kill
              (BC.LftLiveOpt.ne_fresh hfresh hal.1)] at hsub'
            exact ⟨ih v (by simp_all; omega) hal.2.2.1 h.1,
              BC.LftLe.addLive_of_ne hfresh
                (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.2.1,
              ⟨τ_v, hto, hsub'⟩,
              subtypeSequence.addLive hfresh hal.2.2.2.1
                hal.2.2.2.2 h.2.2.2.1,
              Forgettable.addLive hfresh hal.2.2.1 h.2.2.2.2⟩
        | fakeMutLoan β v =>
            exact ih v (by simp_all; omega) hal.2 h
        | shrLoan ℓ β v =>
            exact ih v (by simp_all; omega) hal.2 h
        | shrBorrow ℓ P α₀ τ₀ β τ =>
            exact ⟨BC.LftLe.addLive_of_ne hfresh
              (BC.LftLiveOpt.ne_fresh hfresh hal.2.2.1) h.1,
              BC.SharedSubtype.addLive hfresh
                (BC.Value.AllLive.not_mem_lifetimes hfresh hal.2.1)
                (BC.Value.AllLive.not_mem_lifetimes hfresh
                  hal.2.2.2) h.2⟩
        | deadShrBorrow β τ inner =>
            cases inner with
            | none =>
                exact BC.LftDead.addLive_of_ne hfresh
                  (BC.LftLiveOpt.ne_fresh hfresh hal.1) h
            | some v =>
                exact ⟨BC.LftDead.addLive_of_ne hfresh
                    (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.1,
                  h.2.1,
                  Forgettable.addLive hfresh hal.2.2 h.2.2.1,
                  ih v (by simp_all; omega) hal.2.2 h.2.2.2⟩
        | box v =>
            exact ih v (by simp_all; omega) hal h
        | bot inner τ =>
            cases inner with
            | none => trivial
            | some v =>
                exact ⟨Forgettable.addLive hfresh hal h.1,
                  h.2.1, ih v (by simp_all; omega) hal h.2.2⟩
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) hal h

theorem BC.SharedSubtype.mutLoan_source_inv
    {Γ : BC.LftCtx} {α : Option Lifetime} {τ τ' : BC.Value}
    (h : BC.SharedSubtype Γ (.mutLoan α τ) τ') :
    BC.SharedSubtype Γ τ τ' := by
  have henter : BC.SharedSubtype Γ τ (.mutLoan α τ) :=
    .mutLoanRight rfl rfl (.refl rfl)
  exact BC.SharedSubtype.trans henter h

private theorem SharedSubtypeVT.addLiveAux
    {Γ Δ : BC.LftCtx} {α : Lifetime} {v : Value} {τ : BC.Value}
    (hfreshΓ : Γ.fresh α) (hfreshΔ : Δ.fresh α)
    (hv : Value.AllValidLifetimes Δ v)
    (hτ : BC.Value.AllLive Δ τ)
    (h : SharedSubtypeVT Γ v τ) :
    SharedSubtypeVT (Γ.addLive α) v τ := by
  induction h generalizing Δ with
  | lit heq hty => exact .lit heq hty
  | pair heq hty _ _ ih₀ ih₁ =>
      subst heq
      subst hty
      exact .pair rfl rfl
        (ih₀ hfreshΓ hfreshΔ hv.1 hτ.1)
        (ih₁ hfreshΓ hfreshΔ hv.2 hτ.2)
  | mutBorrow heq hty hle hc _ ih =>
      subst heq
      subst hty
      exact .mutBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΔ hτ.1) hle)
        hc (ih hfreshΓ hfreshΔ hv.2.2.2 hτ.2.2)
  | deadMutBorrow heq hty hle hc hshared =>
      subst heq
      subst hty
      rename_i β γ τ_p τ'_p τ_c τ'_c v_inner
      have hτ_c : BC.Value.AllLive Δ τ_c := by
        cases v_inner with
        | none => exact hv.2.2
        | some w => exact hv.2.2.1
      exact .deadMutBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΔ hτ.1) hle)
        hc (BC.SharedSubtype.addLive hfreshΓ
          (BC.Value.AllLive.not_mem_lifetimes hfreshΔ hτ_c)
          (BC.Value.AllLive.not_mem_lifetimes hfreshΔ hτ.2.2)
          hshared)
  | deadMutBorrowSkip heq _ ih =>
      subst heq
      exact .deadMutBorrowSkip rfl
        (ih hfreshΓ hfreshΔ hv.2.2.2 hτ)
  | shrBorrow heq hty hle hshared =>
      subst heq
      subst hty
      exact .shrBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΔ hτ.1) hle)
        (BC.SharedSubtype.addLive hfreshΓ
          (BC.Value.AllLive.not_mem_lifetimes hfreshΔ hv.2.1)
          (BC.Value.AllLive.not_mem_lifetimes hfreshΔ hτ.2)
          hshared)
  | deadShrBorrow heq hty hle hshared =>
      subst heq
      subst hty
      rename_i β γ τ_b τ' v_inner
      have hτ_b : BC.Value.AllLive Δ τ_b := by
        cases v_inner with
        | none => exact hv.2
        | some w => exact hv.2.1
      exact .deadShrBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΔ hτ.1) hle)
        (BC.SharedSubtype.addLive hfreshΓ
          (BC.Value.AllLive.not_mem_lifetimes hfreshΔ hτ_b)
          (BC.Value.AllLive.not_mem_lifetimes hfreshΔ hτ.2)
          hshared)
  | deadShrBorrowSkip heq _ ih =>
      subst heq
      exact .deadShrBorrowSkip rfl
        (ih hfreshΓ hfreshΔ hv.2.2 hτ)
  | mutLoan heq hle hmem hshared =>
      subst heq
      rename_i ℓ α₀ β γ τ_f τ_view τs
      have hview : BC.Value.AllLive Δ τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hv.2.2.1
        · exact hv.2.2.2 τ_view hmem
      have hsourceNe : (some α₀ : Option Lifetime) ≠ some α :=
        BC.LftLiveOpt.ne_fresh hfreshΔ hv.1
      by_cases hγ : γ = some α
      · obtain ⟨δ, hδ, hdead, hle'⟩ :=
          BC.LftLe.addLive_to_fresh hfreshΓ hsourceNe
            (hγ ▸ hle)
        have hinner :=
          BC.SharedSubtype.mutLoan_source_inv (hγ ▸ hshared)
        have hinner' := BC.SharedSubtype.addLive hfreshΓ
          (BC.Value.AllLive.not_mem_lifetimes hfreshΔ hview)
          (BC.Value.AllLive.not_mem_lifetimes hfreshΔ hτ) hinner
        exact .mutLoan rfl hle' hmem
          (.mutLoanDeadLeft rfl rfl hdead hinner')
      · have hsource :
            α ∉ (BC.Value.mutLoan γ τ_view).lifetimes := by
          simp [BC.Value.lifetimes, hγ,
            BC.Value.AllLive.not_mem_lifetimes hfreshΔ hview]
        exact .mutLoan rfl
          (BC.LftLe.addLive_of_ne hfreshΓ hsourceNe hle) hmem
          (BC.SharedSubtype.addLive hfreshΓ hsource
            (BC.Value.AllLive.not_mem_lifetimes hfreshΔ hτ)
            hshared)
  | virtualMutLoan heq hle hmem hshared =>
      subst heq
      rename_i α₀ β γ v_inner τ_f τ_view τs
      have hview : BC.Value.AllLive Δ τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hv.2.2.2.1
        · exact hv.2.2.2.2 τ_view hmem
      have hsourceNe : (some α₀ : Option Lifetime) ≠ some α :=
        BC.LftLiveOpt.ne_fresh hfreshΔ hv.1
      by_cases hγ : γ = some α
      · obtain ⟨δ, hδ, hdead, hle'⟩ :=
          BC.LftLe.addLive_to_fresh hfreshΓ hsourceNe
            (hγ ▸ hle)
        have hinner :=
          BC.SharedSubtype.mutLoan_source_inv (hγ ▸ hshared)
        have hinner' := BC.SharedSubtype.addLive hfreshΓ
          (BC.Value.AllLive.not_mem_lifetimes hfreshΔ hview)
          (BC.Value.AllLive.not_mem_lifetimes hfreshΔ hτ) hinner
        exact .virtualMutLoan rfl hle' hmem
          (.mutLoanDeadLeft rfl rfl hdead hinner')
      · have hsource :
            α ∉ (BC.Value.mutLoan γ τ_view).lifetimes := by
          simp [BC.Value.lifetimes, hγ,
            BC.Value.AllLive.not_mem_lifetimes hfreshΔ hview]
        exact .virtualMutLoan rfl
          (BC.LftLe.addLive_of_ne hfreshΓ hsourceNe hle) hmem
          (BC.SharedSubtype.addLive hfreshΓ hsource
            (BC.Value.AllLive.not_mem_lifetimes hfreshΔ hτ)
            hshared)
  | fakeMutLoan heq hty hle _ ih =>
      subst heq
      subst hty
      exact .fakeMutLoan rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΔ hv.1) hle)
        (ih hfreshΓ hfreshΔ hv.2 hτ.2)
  | virtualMutLoanSkip heq _ ih =>
      subst heq
      exact .virtualMutLoanSkip rfl
        (ih hfreshΓ hfreshΔ hv.2.2.1 hτ)
  | fakeMutLoanSkip heq _ ih =>
      subst heq
      exact .fakeMutLoanSkip rfl
        (ih hfreshΓ hfreshΔ hv.2 hτ)
  | shrLoan heq hty hle _ ih =>
      subst heq
      subst hty
      exact .shrLoan rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΔ hτ.1) hle)
        (ih hfreshΓ hfreshΔ hv.2 hτ.2)
  | box heq hty _ ih =>
      subst heq
      subst hty
      exact .box rfl rfl (ih hfreshΓ hfreshΔ hv hτ)
  | botBot heq hty hc => exact .botBot heq hty hc
  | botEnter heq _ ih =>
      subst heq
      exact .botEnter rfl (ih hfreshΓ hfreshΔ hv hτ)
  | bot hty hc => exact .bot hty hc
  | shrLoanLeft heq _ ih =>
      subst heq
      exact .shrLoanLeft rfl
        (ih hfreshΓ hfreshΔ hv.2 hτ)
  | mutLoanRight hty _ ih =>
      subst hty
      have hinner := ih (BC.LftCtx.fresh_kill hfreshΓ)
        hfreshΔ hv hτ.2
      rw [← BC.LftCtx.addLive_kill
        (BC.LftLiveOpt.ne_fresh hfreshΔ hτ.1)] at hinner
      exact .mutLoanRight rfl hinner
  | shrLoanDeadRight hty hdead _ ih =>
      subst hty
      exact .shrLoanDeadRight rfl
        (BC.LftDead.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΔ hτ.1) hdead)
        (ih hfreshΓ hfreshΔ hv hτ.2)
  | mutBorrowDeadRight hty hdead hc =>
      subst hty
      exact .mutBorrowDeadRight rfl
        (BC.LftDead.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΔ hτ.1) hdead) hc
  | shrBorrowDeadRight hty hdead hc =>
      subst hty
      exact .shrBorrowDeadRight rfl
        (BC.LftDead.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΔ hτ.1) hdead) hc

theorem SharedSubtypeVT.addLive
    {Γ : BC.LftCtx} {α : Lifetime} {v : Value} {τ : BC.Value}
    (hfresh : Γ.fresh α)
    (hv : Value.AllValidLifetimes Γ v)
    (hτ : BC.Value.AllLive Γ τ)
    (h : SharedSubtypeVT Γ v τ) :
    SharedSubtypeVT (Γ.addLive α) v τ :=
  SharedSubtypeVT.addLiveAux hfresh hfresh hv hτ h

theorem relatedMutb.addLive {Γ : BC.LftCtx}
    {α α_l₀ α_b₀ : Lifetime} {τ_f τ_p : BC.Value}
    (hfresh : Γ.fresh α)
    (hf : BC.Value.AllLive Γ τ_f)
    (hp : BC.Value.AllLive Γ τ_p)
    (h : relatedMutb Γ α_l₀ α_b₀ τ_f τ_p) :
    relatedMutb (Γ.addLive α) α_l₀ α_b₀ τ_f τ_p :=
  ⟨h.1, BC.Subtype.addLive hfresh
    (BC.Value.AllLive.not_mem_lifetimes hfresh hp)
    (BC.Value.AllLive.not_mem_lifetimes hfresh hf) h.2⟩

theorem Env.AnonDroppable.addLive {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (hwf : Env.WellFormedAndLive Γ Ω)
    (h : Env.AnonDroppable Γ Ω) :
    Env.AnonDroppable (Γ.addLive α) Ω := by
  intro b v hmem hb
  exact Forgettable.addLive hfresh (hwf.allLive (b, v) hmem)
    (h hmem hb)

theorem Env.WellFormedAndLive.addLive {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (h : Env.WellFormedAndLive Γ Ω) :
    Env.WellFormedAndLive (Γ.addLive α) Ω := by
  refine
    { lftWf := h.lftWf.addLive hfresh
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      mlUnique := h.mlUnique
      mbUnique := h.mbUnique
      slUnique := h.slUnique
      sbToSl := ?_
      allLive := ?_ }
  · intro p hp
    exact Value.WellFormed.addLive hfresh (h.allLive p hp)
      (h.bindingsWf p hp)
  · intro π_l ℓ α_l₀ α_l τ_f τs hloan
    obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur,
      hborrow, hdisj, hrel⟩ := h.mlToMb hloan
    have hall := h.allLive_read hloan
    have halb := h.allLive_read hborrow
    exact ⟨π_b, α_b₀, α_b, τ_p, v_cur,
      hborrow, hdisj,
      relatedMutb.addLive hfresh hall.2.2.1 halb.2.2.1 hrel⟩
  · intro π_b ℓ α_b₀ α_b τ_p v_cur hborrow
    obtain ⟨π_l, α_l₀, α_l, τ_f, τs,
      hloan, hdisj, hrel⟩ := h.mbToMl hborrow
    have hall := h.allLive_read hloan
    have halb := h.allLive_read hborrow
    exact ⟨π_l, α_l₀, α_l, τ_f, τs,
      hloan, hdisj,
      relatedMutb.addLive hfresh hall.2.2.1 halb.2.2.1 hrel⟩
  · intro π_b ℓ P α₀ τ₀ β τ hborrow
    obtain ⟨π_l, π', γ, v_l, v', hloan,
      hle, hpe, hsub⟩ := h.sbToSl hborrow
    have halb := h.allLive_read hborrow
    have hall := h.allLive_read hloan
    have hv' := PlaceEval.allValidLifetimes
      (fun hread => h.allLive_read hread) hall.2 hpe
    have hα₀ : (some α₀ : Option Lifetime) ≠ some α :=
      BC.LftLiveOpt.ne_fresh hfresh halb.1
    exact ⟨π_l, π', γ, v_l, v', hloan,
      BC.LftLe.addLive_of_ne hfresh hα₀ hle,
      PlaceEval.addLive hfresh (by
        change α₀ ≠ α
        intro heq
        subst α₀
        exact hfresh.1 halb.1) hpe,
      SharedSubtypeVT.addLive hfresh hv' halb.2.1 hsub⟩
  · intro p hp
    exact Value.AllValidLifetimes.addLive (h.allLive p hp)

theorem Env.SimInvariant.addLive {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (h : Env.SimInvariant Γ [] Ω) :
    Env.SimInvariant (Γ.addLive α) [] Ω :=
  ⟨⟨Env.WellFormedAndLive.addLive hfresh h.1.1,
    Env.AnonDroppable.addLive hfresh h.1.1 h.1.2⟩, h.2⟩

end BorrowCheck.LLBCA
