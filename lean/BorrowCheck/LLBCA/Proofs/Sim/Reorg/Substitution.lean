import BorrowCheck.LLBCA.Reorganization
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Fresh
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
import BorrowCheck.LLBCA.Proofs.Sim.Invariant
import BorrowCheck.LLBCA.Proofs.Path
import BorrowCheck.BC.Proofs.Path

namespace BorrowCheck.LLBCA

private theorem latestFuture_substLifetimes
    (σ : Lifetime → Lifetime) (τ_f : BC.Value) (τs : List BC.Value) :
    latestFuture (τ_f.substLifetimes σ)
        (τs.map (BC.Value.substLifetimes σ)) =
      (latestFuture τ_f τs).substLifetimes σ := by
  induction τs generalizing τ_f with
  | nil => rfl
  | cons τ τs ih =>
      simpa [latestFuture] using ih τ

theorem ToBC.substLifetimes
    {v : Value} {τ : BC.Value} (σ : Lifetime → Lifetime)
    (h : ToBC v τ) :
    ToBC (v.substLifetimes σ) (τ.substLifetimes σ) := by
  induction h with
  | lit hv hτ =>
      subst hv
      subst hτ
      exact .lit rfl rfl
  | pair hv hτ h₀ h₁ ih₀ ih₁ =>
      subst hv
      subst hτ
      exact .pair rfl rfl ih₀ ih₁
  | mutLoan hv hτ =>
      subst hv
      subst hτ
      exact .mutLoan rfl (by
        simp [BC.Value.substLifetimes,
          latestFuture_substLifetimes])
  | mutBorrow hv hinner hτ ih =>
      subst hv
      subst hτ
      exact .mutBorrow rfl ih rfl
  | deadMutBorrow hv hτ =>
      rename_i α τ_p τ_c v_inner
      subst hv
      subst hτ
      cases v_inner with
      | none => exact .deadMutBorrow rfl rfl
      | some v => exact .deadMutBorrow rfl rfl
  | virtualMutLoan hv hτ =>
      subst hv
      subst hτ
      exact .virtualMutLoan rfl (by
        simp [BC.Value.substLifetimes,
          latestFuture_substLifetimes])
  | fakeMutLoan hv hinner hτ ih =>
      subst hv
      subst hτ
      exact .fakeMutLoan rfl ih rfl
  | shrLoan hv hinner hτ ih =>
      subst hv
      subst hτ
      exact .shrLoan rfl ih rfl
  | shrBorrow hv hτ =>
      subst hv
      subst hτ
      exact .shrBorrow rfl rfl
  | deadShrBorrow hv hτ =>
      rename_i α τ_b v_inner
      subst hv
      subst hτ
      cases v_inner with
      | none => exact .deadShrBorrow rfl rfl
      | some v => exact .deadShrBorrow rfl rfl
  | box hv hinner hτ ih =>
      subst hv
      subst hτ
      exact .box rfl ih rfl
  | bot hv hτ =>
      rename_i v_inner τ_inner
      subst hv
      subst hτ
      cases v_inner with
      | none => exact .bot rfl rfl
      | some v => exact .bot rfl rfl

theorem Value.toBC_substLifetimes
    (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).toBC = v.toBC.substLifetimes σ :=
  (ToBC.total v |>.substLifetimes σ).toBC_eq

private theorem bindingsToBC_substLifetimes
    (σ : Lifetime → Lifetime) (bindings : List (TypedBinder × Value)) :
    bindingsToBC
        (bindings.map (fun (b, v) =>
          (substTypedBinderLifetimes σ b, v.substLifetimes σ))) =
      (bindingsToBC bindings).map
        (fun (x, τ) => (x, τ.substLifetimes σ)) := by
  induction bindings with
  | nil => rfl
  | cons p bindings ih =>
      obtain ⟨b, v⟩ := p
      obtain ⟨binder, ty⟩ := b
      cases binder with
      | anon =>
          simpa [bindingsToBC, substTypedBinderLifetimes,
            Value.toBC_substLifetimes] using ih
      | named x =>
          simpa [bindingsToBC, substTypedBinderLifetimes,
            Value.toBC_substLifetimes] using
            congrArg (List.cons (x,
              BC.Value.substLifetimes σ v.toBC)) ih

theorem Env.toBC_substLifetimes
    (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).toBC =
      Ω.toBC.substLifetimes σ := by
  cases Ω with
  | mk bindings =>
      apply congrArg BC.Env.mk
      exact bindingsToBC_substLifetimes σ bindings

private theorem Option.map_injective {α β : Type}
    {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Option.map f) := by
  intro x y h
  cases x with
  | none =>
      cases y with
      | none => rfl
      | some y => simp at h
  | some x =>
      cases y with
      | none => simp at h
      | some y =>
          simp only [Option.map_some, Option.some.injEq] at h
          exact congrArg some (hf h)

theorem BC.LftCtx.substLifetimes_kill
    (σ : Lifetime → Lifetime) (hinjective : Function.Injective σ)
    (Γ : BC.LftCtx) (α : Option Lifetime) :
    BC.LftCtx.substLifetimes σ (Γ.kill α) =
      (BC.LftCtx.substLifetimes σ Γ).kill (α.map σ) := by
  cases α with
  | none => rfl
  | some α =>
      cases Γ with
      | mk live frozen constraints =>
          simp only [BC.LftCtx.substLifetimes, BC.LftCtx.kill,
            Option.map_some]
          congr 1
          · ext β
            simp only [Set.mem_image, Set.mem_sdiff,
              Set.mem_singleton_iff]
            constructor
            · rintro ⟨γ, ⟨hγ, hγα⟩, rfl⟩
              exact ⟨⟨γ, hγ, rfl⟩, fun h => hγα (hinjective h)⟩
            · rintro ⟨⟨γ, hγ, rfl⟩, hσα⟩
              exact ⟨γ, ⟨hγ, fun h => hσα (congrArg σ h)⟩, rfl⟩
          · ext β
            simp only [Set.mem_image, Set.mem_sdiff,
              Set.mem_singleton_iff]
            constructor
            · rintro ⟨γ, ⟨hγ, hγα⟩, rfl⟩
              exact ⟨⟨γ, hγ, rfl⟩, fun h => hγα (hinjective h)⟩
            · rintro ⟨⟨γ, hγ, rfl⟩, hσα⟩
              exact ⟨γ, ⟨hγ, fun h => hσα (congrArg σ h)⟩, rfl⟩

theorem BC.LftLive.substLifetimes
    (σ : Lifetime → Lifetime) {Γ : BC.LftCtx} {α : Lifetime}
    (h : BC.LftLive Γ α) :
    BC.LftLive (BC.LftCtx.substLifetimes σ Γ) (σ α) := by
  exact ⟨α, h, rfl⟩

theorem BC.LftLive.substLifetimes_inv
    (σ : Lifetime → Lifetime) (hinjective : Function.Injective σ)
    {Γ : BC.LftCtx} {α : Lifetime}
    (h : BC.LftLive (BC.LftCtx.substLifetimes σ Γ) (σ α)) :
    BC.LftLive Γ α := by
  obtain ⟨β, hβ, hσα⟩ := h
  exact hinjective hσα ▸ hβ

theorem BC.LftLe.substLifetimes
    (σ : Lifetime → Lifetime) (hinjective : Function.Injective σ)
    {Γ : BC.LftCtx}
    {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    BC.LftLe (BC.LftCtx.substLifetimes σ Γ)
      (α.map σ) (β.map σ) := by
  exact BC.LftLe.rec
    (motive_1 := fun α β _ =>
      BC.LftLe (BC.LftCtx.substLifetimes σ Γ)
        (α.map σ) (β.map σ))
    (motive_2 := fun α _ =>
      BC.LftDead (BC.LftCtx.substLifetimes σ Γ) (α.map σ))
    (fun heq => .refl (congrArg (Option.map σ) heq))
    (fun hmem => .assum ⟨_, hmem, rfl⟩)
    (fun _ _ ih₀ ih₁ => .trans ih₀ ih₁)
    (fun _ ih => .deadLe ih)
    (fun hnot => .mem (fun hlive =>
      hnot (BC.LftLive.substLifetimes_inv σ hinjective hlive)))
    .empty
    (fun _ _ ihdead ihle => .leDead ihdead ihle)
    h

theorem BC.LftDead.substLifetimes
    (σ : Lifetime → Lifetime) (hinjective : Function.Injective σ)
    {Γ : BC.LftCtx}
    {α : Option Lifetime} (h : BC.LftDead Γ α) :
    BC.LftDead (BC.LftCtx.substLifetimes σ Γ) (α.map σ) := by
  exact BC.LftDead.rec
    (motive_1 := fun α β _ =>
      BC.LftLe (BC.LftCtx.substLifetimes σ Γ)
        (α.map σ) (β.map σ))
    (motive_2 := fun α _ =>
      BC.LftDead (BC.LftCtx.substLifetimes σ Γ) (α.map σ))
    (fun heq => .refl (congrArg (Option.map σ) heq))
    (fun hmem => .assum ⟨_, hmem, rfl⟩)
    (fun _ _ ih₀ ih₁ => .trans ih₀ ih₁)
    (fun _ ih => .deadLe ih)
    (fun hnot => .mem (fun hlive =>
      hnot (BC.LftLive.substLifetimes_inv σ hinjective hlive)))
    .empty
    (fun _ _ ihdead ihle => .leDead ihdead ihle)
    h

theorem LftCtxWellFormed.substLifetimes
    (σ : Lifetime → Lifetime) (hinjective : Function.Injective σ)
    {Γ : BC.LftCtx} (h : LftCtxWellFormed Γ) :
    LftCtxWellFormed (BC.LftCtx.substLifetimes σ Γ) := by
  constructor
  · rintro _ ⟨α, hα, rfl⟩
    exact ⟨α, h.1 hα, rfl⟩
  · intro α β hα hle
    obtain ⟨α₀, hα₀, hσα₀⟩ := hα
    subst α
    let Alive : Option Lifetime → Prop
      | none => False
      | some γ =>
          ∃ γ₀, BC.LftLive Γ γ₀ ∧ σ γ₀ = γ
    let PLe := fun a b
        (_ : BC.LftLe (BC.LftCtx.substLifetimes σ Γ) a b) =>
      Alive a → Alive b
    let PDead := fun a
        (_ : BC.LftDead (BC.LftCtx.substLifetimes σ Γ) a) =>
      Alive a → False
    have hmain : PLe (some (σ α₀)) (some β) hle :=
      @BC.LftLe.rec (BC.LftCtx.substLifetimes σ Γ) PLe PDead
      (fun heq ha => by simpa [heq] using ha)
      (fun hmem ha => by
        obtain ⟨c, hc, hconstraint⟩ := hmem
        obtain ⟨δ, ε⟩ := c
        simp only [BC.LftConstraint.substLifetimes,
          BC.LftConstraint.mk.injEq] at hconstraint
        obtain ⟨haδ, hbε⟩ := hconstraint
        simp only [Alive] at ha ⊢
        obtain ⟨γ, hγ, hσγ⟩ := ha
        have hγδ : γ = δ := hinjective (hσγ.trans haδ.symm)
        subst γ
        exact ⟨ε, h.2 δ ε hγ (.assum hc), hbε⟩)
      (fun _ _ ih₀ ih₁ ha => ih₁ (ih₀ ha))
      (fun _ ihdead ha => (ihdead ha).elim)
      (fun hnot ha => by
        obtain ⟨γ₀, hγ₀, hσγ₀⟩ := ha
        exact hnot (hσγ₀ ▸
          BC.LftLive.substLifetimes σ hγ₀))
      (fun ha => ha)
      (fun _ _ ihdead ihle ha => ihdead (ihle ha))
      (some (σ α₀)) (some β) hle
    obtain ⟨β₀, hβ₀, hσβ₀⟩ := hmain ⟨α₀, hα₀, rfl⟩
    exact hσβ₀ ▸ BC.LftLive.substLifetimes σ hβ₀

theorem BC.Compat.substLifetimes
    (σ : Lifetime → Lifetime) {τ τ' : BC.Value}
    (h : BC.Compat τ τ') :
    BC.Compat (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  induction h with
  | refl => exact .refl
  | symm _ ih => exact .symm ih
  | pair h₀ h₁ _ _ ih₀ ih₁ =>
      exact .pair (congrArg _ h₀) (congrArg _ h₁) ih₀ ih₁
  | mutBorrow h₀ h₁ _ _ ih₀ ih₁ =>
      exact .mutBorrow (congrArg _ h₀) (congrArg _ h₁) ih₀ ih₁
  | shrBorrow h₀ h₁ _ ih =>
      exact .shrBorrow (congrArg _ h₀) (congrArg _ h₁) ih
  | box h₀ h₁ _ ih =>
      exact .box (congrArg _ h₀) (congrArg _ h₁) ih
  | mutLoan h₀ _ ih =>
      exact .mutLoan (congrArg _ h₀) ih
  | shrLoan h₀ _ ih =>
      exact .shrLoan (congrArg _ h₀) ih
  | bot h₀ _ ih =>
      exact .bot (congrArg _ h₀) ih

theorem BC.SharedSubtype.substLifetimes
    (σ : Lifetime → Lifetime) (hinjective : Function.Injective σ)
    {Γ : BC.LftCtx} {τ τ' : BC.Value}
    (h : BC.SharedSubtype Γ τ τ') :
    BC.SharedSubtype (BC.LftCtx.substLifetimes σ Γ)
      (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  induction h with
  | refl heq =>
      exact .refl (congrArg _ heq)
  | mutBorrow h₀ h₁ hle hc _ ih =>
      exact .mutBorrow (congrArg _ h₀) (congrArg _ h₁)
        (BC.LftLe.substLifetimes σ hinjective hle)
        (BC.Compat.substLifetimes σ hc) ih
  | shrBorrow h₀ h₁ hle _ ih =>
      exact .shrBorrow (congrArg _ h₀) (congrArg _ h₁)
        (BC.LftLe.substLifetimes σ hinjective hle) ih
  | mutLoan h₀ h₁ hle _ ih =>
      exact .mutLoan (congrArg _ h₀) (congrArg _ h₁)
        (BC.LftLe.substLifetimes σ hinjective hle) ih
  | shrLoan h₀ h₁ hle _ ih =>
      exact .shrLoan (congrArg _ h₀) (congrArg _ h₁)
        (BC.LftLe.substLifetimes σ hinjective hle) ih
  | box h₀ h₁ _ ih =>
      exact .box (congrArg _ h₀) (congrArg _ h₁) ih
  | pair h₀ h₁ _ _ ih₀ ih₁ =>
      exact .pair (congrArg _ h₀) (congrArg _ h₁) ih₀ ih₁
  | bot h₀ h₁ hc =>
      exact .bot (congrArg _ h₀) (congrArg _ h₁)
        (BC.Compat.substLifetimes σ hc)
  | mutBorrowDeadRight h₁ hdead hc =>
      exact .mutBorrowDeadRight (congrArg _ h₁)
        (BC.LftDead.substLifetimes σ hinjective hdead)
        (BC.Compat.substLifetimes σ hc)
  | shrBorrowDeadRight h₁ hdead hc =>
      exact .shrBorrowDeadRight (congrArg _ h₁)
        (BC.LftDead.substLifetimes σ hinjective hdead)
        (BC.Compat.substLifetimes σ hc)
  | mutLoanDeadLeft h₀ h₁ hdead _ ih =>
      exact .mutLoanDeadLeft (congrArg _ h₀) (congrArg _ h₁)
        (BC.LftDead.substLifetimes σ hinjective hdead) ih
  | shrLoanLeft h₀ h₁ _ ih =>
      exact .shrLoanLeft (congrArg _ h₀) (congrArg _ h₁) ih
  | mutLoanRight h₀ h₁ _ ih =>
      rw [BC.LftCtx.substLifetimes_kill σ hinjective] at ih
      exact .mutLoanRight (congrArg _ h₀) (congrArg _ h₁) ih
  | shrLoanDeadRight h₀ h₁ hdead _ ih =>
      exact .shrLoanDeadRight (congrArg _ h₀) (congrArg _ h₁)
        (BC.LftDead.substLifetimes σ hinjective hdead) ih

private theorem BC.substLifetimesBoth
    (σ : Lifetime → Lifetime) (hinjective : Function.Injective σ) :
    ∀ n,
    (∀ {Γ : BC.LftCtx} {τ τ' : BC.Value},
      BC.Subtype Γ τ τ' →
      2 * (sizeOf τ + sizeOf τ') + 1 < n →
      BC.Subtype (BC.LftCtx.substLifetimes σ Γ)
        (τ.substLifetimes σ) (τ'.substLifetimes σ)) ∧
    (∀ {Γ : BC.LftCtx} {α : Option Lifetime} {inside : Bool}
      {τ : BC.Value},
      BC.Forgettable Γ α inside τ →
      2 * sizeOf τ < n →
      BC.Forgettable (BC.LftCtx.substLifetimes σ Γ)
        (α.map σ) inside (τ.substLifetimes σ)) := by
  intro n
  induction n with
  | zero =>
      exact ⟨fun _ hlt => by omega, fun _ hlt => by omega⟩
  | succ n ih =>
      constructor
      · intro Γ τ τ' hsub hsize
        cases hsub with
        | refl heq =>
            exact .refl (congrArg _ heq)
        | mutBorrow h₀ h₁ hle hp hc =>
            subst h₀
            subst h₁
            exact .mutBorrow rfl rfl
              (BC.LftLe.substLifetimes σ hinjective hle)
              (ih.1 hp (by simp_all; omega))
              (ih.1 hc (by simp_all; omega))
        | shrBorrow h₀ h₁ hle hshared =>
            exact .shrBorrow (congrArg _ h₀) (congrArg _ h₁)
              (BC.LftLe.substLifetimes σ hinjective hle)
              (BC.SharedSubtype.substLifetimes σ hinjective hshared)
        | mutLoan h₀ h₁ hle hinner =>
            subst h₀
            subst h₁
            exact .mutLoan rfl rfl
              (BC.LftLe.substLifetimes σ hinjective hle)
              (ih.1 hinner (by simp_all; omega))
        | shrLoan h₀ h₁ hle hinner =>
            subst h₀
            subst h₁
            exact .shrLoan rfl rfl
              (BC.LftLe.substLifetimes σ hinjective hle)
              (ih.1 hinner (by simp_all; omega))
        | box h₀ h₁ hinner =>
            subst h₀
            subst h₁
            exact .box rfl rfl
              (ih.1 hinner (by simp_all; omega))
        | pair h₀ h₁ hleft hright =>
            subst h₀
            subst h₁
            exact .pair rfl rfl
              (ih.1 hleft (by simp_all; omega))
              (ih.1 hright (by simp_all; omega))
        | bot h₀ h₁ hforget hc =>
            subst h₀
            subst h₁
            exact .bot rfl rfl
              (ih.2 hforget (by simp_all; omega))
              (BC.Compat.substLifetimes σ hc)
        | mutBorrowDeadRight h₁ hdead hforget hp hc =>
            exact .mutBorrowDeadRight (congrArg _ h₁)
              (BC.LftDead.substLifetimes σ hinjective hdead)
              (ih.2 hforget (by simp_all; omega))
              (BC.Compat.substLifetimes σ hp)
              (BC.Compat.substLifetimes σ hc)
        | shrBorrowDeadRight h₁ hdead hforget hc =>
            exact .shrBorrowDeadRight (congrArg _ h₁)
              (BC.LftDead.substLifetimes σ hinjective hdead)
              (ih.2 hforget (by simp_all; omega))
              (BC.Compat.substLifetimes σ hc)
        | mutLoanDeadLeft h₀ h₁ hdead hinner =>
            subst h₀
            subst h₁
            exact .mutLoanDeadLeft rfl rfl
              (BC.LftDead.substLifetimes σ hinjective hdead)
              (ih.1 hinner (by simp_all; omega))
        | shrLoanDeadLeft h₀ h₁ hdead hinner =>
            subst h₀
            subst h₁
            exact .shrLoanDeadLeft rfl rfl
              (BC.LftDead.substLifetimes σ hinjective hdead)
              (ih.1 hinner (by simp_all; omega))
        | mutLoanRight h₀ h₁ hinner hforget =>
            subst h₀
            subst h₁
            have hinner' := ih.1 hinner (by simp_all; omega)
            rw [BC.LftCtx.substLifetimes_kill σ hinjective] at hinner'
            exact .mutLoanRight rfl rfl
              hinner'
              (ih.2 hforget (by simp_all; omega))
        | mutLoanSame h₀ h₁ hinner =>
            subst h₀
            subst h₁
            exact .mutLoanSame rfl rfl
              (ih.1 hinner (by simp_all; omega))
        | shrLoanRight h₀ h₁ hinner =>
            subst h₀
            subst h₁
            exact .shrLoanRight rfl rfl
              (ih.1 hinner (by simp_all; omega))
      · intro Γ α inside τ hforget hsize
        cases hforget with
        | box hτ hinner =>
            subst hτ
            exact .box rfl (ih.2 hinner (by simp_all; omega))
        | pair hτ hleft hright =>
            subst hτ
            exact .pair rfl
              (ih.2 hleft (by simp_all; omega))
              (ih.2 hright (by simp_all; omega))
        | lit hτ =>
            exact .lit (congrArg _ hτ)
        | mutBorrow hτ hsub hinner =>
            subst hτ
            have hsub' := ih.1 hsub (by simp_all; omega)
            rw [BC.LftCtx.substLifetimes_kill σ hinjective] at hsub'
            exact .mutBorrow rfl
              hsub'
              (ih.2 hinner (by simp_all; omega))
        | shrBorrow hτ =>
            exact .shrBorrow (congrArg _ hτ)
        | mutLoan hτ hinner hallow =>
            subst hτ
            exact .mutLoan rfl
              (ih.2 hinner (by simp_all; omega))
              (hallow.imp_right
                (BC.LftDead.substLifetimes σ hinjective))
        | shrLoan hτ hinner hallow =>
            subst hτ
            exact .shrLoan rfl
              (ih.2 hinner (by simp_all; omega))
              (hallow.imp_right
                (BC.LftDead.substLifetimes σ hinjective))
        | bot hτ =>
            exact .bot (congrArg _ hτ)

theorem BC.Subtype.substLifetimes
    (σ : Lifetime → Lifetime) (hinjective : Function.Injective σ)
    {Γ : BC.LftCtx} {τ τ' : BC.Value} (h : BC.Subtype Γ τ τ') :
    BC.Subtype (BC.LftCtx.substLifetimes σ Γ)
      (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  (BC.substLifetimesBoth σ hinjective
    (2 * (sizeOf τ + sizeOf τ') + 2)).1 h (by omega)

theorem BC.Forgettable.substLifetimes
    (σ : Lifetime → Lifetime) (hinjective : Function.Injective σ)
    {Γ : BC.LftCtx} {α : Option Lifetime} {inside : Bool}
    {τ : BC.Value} (h : BC.Forgettable Γ α inside τ) :
    BC.Forgettable (BC.LftCtx.substLifetimes σ Γ)
      (α.map σ) inside (τ.substLifetimes σ) :=
  (BC.substLifetimesBoth σ hinjective
    (2 * sizeOf τ + 1)).2 h (by omega)

theorem subtypeSequence.substLifetimes
    (σ : Lifetime → Lifetime) (hinjective : Function.Injective σ)
    {Γ : BC.LftCtx} {τ_f : BC.Value} {τs : List BC.Value}
    (h : subtypeSequence Γ τ_f τs) :
    subtypeSequence (BC.LftCtx.substLifetimes σ Γ)
      (τ_f.substLifetimes σ)
      (τs.map (BC.Value.substLifetimes σ)) := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨BC.Subtype.substLifetimes σ hinjective h.1,
        ih h.2⟩

theorem CompatType.substLifetimes
    (σ : Lifetime → Lifetime) {v : Value} {τ : BC.Value}
    (h : CompatType v τ) :
    CompatType (v.substLifetimes σ) (τ.substLifetimes σ) := by
  obtain ⟨τ_v, hto, hc⟩ := h
  exact ⟨τ_v.substLifetimes σ, hto.substLifetimes σ,
    BC.Compat.substLifetimes σ hc⟩

theorem HasType.substLifetimes
    (σ : Lifetime → Lifetime) (hinjective : Function.Injective σ)
    {Γ : BC.LftCtx} {v : Value} {τ : BC.Value}
    (h : HasType Γ v τ) :
    HasType (BC.LftCtx.substLifetimes σ Γ)
      (v.substLifetimes σ) (τ.substLifetimes σ) := by
  obtain ⟨τ_v, hto, hsub⟩ := h
  exact ⟨τ_v.substLifetimes σ, hto.substLifetimes σ,
    BC.Subtype.substLifetimes σ hinjective hsub⟩

theorem Forgettable.substLifetimes
    (σ : Lifetime → Lifetime) (hinjective : Function.Injective σ)
    {Γ : BC.LftCtx} {α : Option Lifetime} {inside : Bool}
    {v : Value} (h : Forgettable Γ α inside v) :
    Forgettable (BC.LftCtx.substLifetimes σ Γ)
      (α.map σ) inside (v.substLifetimes σ) := by
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun α inside v _ =>
      Forgettable (BC.LftCtx.substLifetimes σ Γ)
        (α.map σ) inside (v.substLifetimes σ))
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
    intro α inside v lv hv
    exact .lit (congrArg _ hv)
  case pair =>
    intro α inside v v₀ v₁ hv _ _ ih₀ ih₁
    exact .pair (congrArg _ hv) ih₀ ih₁
  case mutBorrow =>
    intro α inside v v_c ℓ β₀ β τ_p τ_c hv hto hsub
      _ ih
    have hsub' := BC.Subtype.substLifetimes σ hinjective hsub
    rw [BC.LftCtx.substLifetimes_kill σ hinjective] at hsub'
    exact .mutBorrow (congrArg _ hv)
      (hto.substLifetimes σ) hsub' ih
  case deadMutBorrow =>
    intro α inside v β τ_p τ_c v_inner hv hforget
    subst hv
    cases v_inner with
    | none =>
        exact .deadMutBorrow rfl
          (BC.Forgettable.substLifetimes σ hinjective hforget)
    | some w =>
        exact .deadMutBorrow rfl
          (BC.Forgettable.substLifetimes σ hinjective hforget)
  case mutLoan =>
    intro α inside v ℓ β₀ β τ_f τs hv hforget
    exact .mutLoan (congrArg _ hv) (by
      simpa [BC.Value.substLifetimes,
        latestFuture_substLifetimes] using
        BC.Forgettable.substLifetimes σ hinjective hforget)
  case virtualMutLoan =>
    intro α inside v v_inner β₀ β τ_f τs hv hforget _ ih
    exact .virtualMutLoan (congrArg _ hv) (by
      simpa [BC.Value.substLifetimes,
        latestFuture_substLifetimes] using
        BC.Forgettable.substLifetimes σ hinjective hforget) ih
  case fakeMutLoan =>
    intro α inside v v_inner β hv hallow _ ih
    exact .fakeMutLoan (congrArg _ hv)
      (hallow.imp_right
        (BC.LftDead.substLifetimes σ hinjective)) ih
  case shrLoan =>
    intro α inside v v_inner ℓ β hv hallow _ ih
    exact .shrLoan (congrArg _ hv)
      (hallow.imp_right
        (BC.LftDead.substLifetimes σ hinjective)) ih
  case shrBorrow =>
    intro α inside v ℓ P β₀ τ₀ β τ hv
    exact .shrBorrow (congrArg _ hv)
  case deadShrBorrow =>
    intro α inside v β τ v_inner hv
    subst hv
    cases v_inner with
    | none => exact .deadShrBorrow rfl
    | some w => exact .deadShrBorrow rfl
  case box =>
    intro α inside v v_inner hv _ ih
    exact .box (congrArg _ hv) ih
  case bot =>
    intro α inside v v_inner τ hv
    subst hv
    cases v_inner with
    | none => exact .bot rfl
    | some w => exact .bot rfl

theorem Value.WellFormed.substLifetimes
    (σ : Lifetime → Lifetime) (hinjective : Function.Injective σ)
    {Γ : BC.LftCtx} {v : Value} (h : v.WellFormed Γ) :
    (v.substLifetimes σ).WellFormed
      (BC.LftCtx.substLifetimes σ Γ) := by
  have key : ∀ n (v : Value), sizeOf v < n → Value.WellFormed Γ v →
      Value.WellFormed (BC.LftCtx.substLifetimes σ Γ)
        (v.substLifetimes σ)
        := by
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
        | mutLoan ℓ α₀ α τ_f τs =>
            exact ⟨BC.LftLe.substLifetimes σ hinjective h.1,
              subtypeSequence.substLifetimes σ hinjective h.2⟩
        | mutBorrow ℓ α₀ α τ_p v =>
            exact ⟨BC.LftLe.substLifetimes σ hinjective h.1,
              CompatType.substLifetimes σ h.2.1,
              ih v (by simp_all; omega) h.2.2⟩
        | deadMutBorrow α τ_p τ_c inner =>
            cases inner with
            | none =>
                exact ⟨BC.Compat.substLifetimes σ h.1,
                  BC.LftDead.substLifetimes σ hinjective h.2⟩
            | some v =>
                exact ⟨BC.Compat.substLifetimes σ h.1,
                  BC.LftDead.substLifetimes σ hinjective h.2.1,
                  CompatType.substLifetimes σ h.2.2.1,
                  Forgettable.substLifetimes σ hinjective h.2.2.2.1,
                  ih v (by simp_all; omega) h.2.2.2.2⟩
        | virtualMutLoan α₀ α v τ_f τs =>
            have hty :=
              HasType.substLifetimes σ hinjective h.2.2.1
            rw [BC.LftCtx.substLifetimes_kill σ hinjective] at hty
            exact ⟨ih v (by simp_all; omega) h.1,
              BC.LftLe.substLifetimes σ hinjective h.2.1,
              hty,
              subtypeSequence.substLifetimes σ hinjective
                h.2.2.2.1,
              Forgettable.substLifetimes σ hinjective h.2.2.2.2⟩
        | fakeMutLoan α v =>
            exact ih v (by simp_all; omega) h
        | shrLoan ℓ α v =>
            exact ih v (by simp_all; omega) h
        | shrBorrow ℓ P α₀ τ₀ α τ =>
            exact ⟨BC.LftLe.substLifetimes σ hinjective h.1,
              BC.SharedSubtype.substLifetimes σ hinjective h.2⟩
        | deadShrBorrow α τ inner =>
            cases inner with
            | none =>
                exact BC.LftDead.substLifetimes σ hinjective h
            | some v =>
                exact ⟨BC.LftDead.substLifetimes σ hinjective h.1,
                  CompatType.substLifetimes σ h.2.1,
                  Forgettable.substLifetimes σ hinjective h.2.2.1,
                  ih v (by simp_all; omega) h.2.2.2⟩
        | box v =>
            exact ih v (by simp_all; omega) h
        | bot inner τ =>
            cases inner with
            | none => trivial
            | some v =>
                exact ⟨Forgettable.substLifetimes σ hinjective h.1,
                  CompatType.substLifetimes σ h.2.1,
                  ih v (by simp_all; omega) h.2.2⟩
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) h

theorem SharedSubtypeVT.substLifetimes
    (σ : Lifetime → Lifetime) (hinjective : Function.Injective σ)
    {Γ : BC.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT Γ v τ) :
    SharedSubtypeVT (BC.LftCtx.substLifetimes σ Γ)
      (v.substLifetimes σ) (τ.substLifetimes σ) := by
  induction h with
  | lit hv hτ =>
      exact .lit (congrArg _ hv) (congrArg _ hτ)
  | pair hv hτ _ _ ih₀ ih₁ =>
      exact .pair (congrArg _ hv) (congrArg _ hτ) ih₀ ih₁
  | mutBorrow hv hτ hle hc _ ih =>
      exact .mutBorrow (congrArg _ hv) (congrArg _ hτ)
        (BC.LftLe.substLifetimes σ hinjective hle)
        (BC.Compat.substLifetimes σ hc) ih
  | deadMutBorrow hv hτ hle hc hshared =>
      subst hv
      rename_i α β τ_p τ'_p τ_c τ'_c v_inner
      cases v_inner with
      | none =>
          exact .deadMutBorrow rfl (congrArg _ hτ)
            (BC.LftLe.substLifetimes σ hinjective hle)
            (BC.Compat.substLifetimes σ hc)
            (BC.SharedSubtype.substLifetimes σ hinjective hshared)
      | some w =>
          exact .deadMutBorrow rfl (congrArg _ hτ)
            (BC.LftLe.substLifetimes σ hinjective hle)
            (BC.Compat.substLifetimes σ hc)
            (BC.SharedSubtype.substLifetimes σ hinjective hshared)
  | deadMutBorrowSkip hv _ ih =>
      exact .deadMutBorrowSkip (congrArg _ hv) ih
  | shrBorrow hv hτ hle hshared =>
      exact .shrBorrow (congrArg _ hv) (congrArg _ hτ)
        (BC.LftLe.substLifetimes σ hinjective hle)
        (BC.SharedSubtype.substLifetimes σ hinjective hshared)
  | deadShrBorrow hv hτ hle hshared =>
      subst hv
      rename_i α β τ_b τ' v_inner
      cases v_inner with
      | none =>
          exact .deadShrBorrow rfl (congrArg _ hτ)
            (BC.LftLe.substLifetimes σ hinjective hle)
            (BC.SharedSubtype.substLifetimes σ hinjective hshared)
      | some w =>
          exact .deadShrBorrow rfl (congrArg _ hτ)
            (BC.LftLe.substLifetimes σ hinjective hle)
            (BC.SharedSubtype.substLifetimes σ hinjective hshared)
  | deadShrBorrowSkip hv _ ih =>
      exact .deadShrBorrowSkip (congrArg _ hv) ih
  | mutLoan hv hle hmem hshared =>
      exact .mutLoan (congrArg _ hv)
        (BC.LftLe.substLifetimes σ hinjective hle)
        (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        (BC.SharedSubtype.substLifetimes σ hinjective hshared)
  | virtualMutLoan hv hle hmem hshared =>
      exact .virtualMutLoan (congrArg _ hv)
        (BC.LftLe.substLifetimes σ hinjective hle)
        (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        (BC.SharedSubtype.substLifetimes σ hinjective hshared)
  | fakeMutLoan hv hτ hle _ ih =>
      exact .fakeMutLoan (congrArg _ hv) (congrArg _ hτ)
        (BC.LftLe.substLifetimes σ hinjective hle) ih
  | virtualMutLoanSkip hv _ ih =>
      exact .virtualMutLoanSkip (congrArg _ hv) ih
  | fakeMutLoanSkip hv _ ih =>
      exact .fakeMutLoanSkip (congrArg _ hv) ih
  | shrLoan hv hτ hle _ ih =>
      exact .shrLoan (congrArg _ hv) (congrArg _ hτ)
        (BC.LftLe.substLifetimes σ hinjective hle) ih
  | box hv hτ _ ih =>
      exact .box (congrArg _ hv) (congrArg _ hτ) ih
  | botBot hv hτ hc =>
      subst hv
      rename_i v_inner τ₀ τ_b
      cases v_inner with
      | none =>
          exact .botBot rfl (congrArg _ hτ)
            (BC.Compat.substLifetimes σ hc)
      | some w =>
          exact .botBot rfl (congrArg _ hτ)
            (BC.Compat.substLifetimes σ hc)
  | botEnter hv _ ih =>
      exact .botEnter (congrArg _ hv) ih
  | bot hτ hc =>
      exact .bot (congrArg _ hτ)
        (CompatType.substLifetimes σ hc)
  | shrLoanLeft hv _ ih =>
      exact .shrLoanLeft (congrArg _ hv) ih
  | mutLoanRight hτ _ ih =>
      rw [BC.LftCtx.substLifetimes_kill σ hinjective] at ih
      exact .mutLoanRight (congrArg _ hτ) ih
  | shrLoanDeadRight hτ hdead _ ih =>
      exact .shrLoanDeadRight (congrArg _ hτ)
        (BC.LftDead.substLifetimes σ hinjective hdead) ih
  | mutBorrowDeadRight hτ hdead hc =>
      exact .mutBorrowDeadRight (congrArg _ hτ)
        (BC.LftDead.substLifetimes σ hinjective hdead)
        (CompatType.substLifetimes σ hc)
  | shrBorrowDeadRight hτ hdead hc =>
      exact .shrBorrowDeadRight (congrArg _ hτ)
        (BC.LftDead.substLifetimes σ hinjective hdead)
        (CompatType.substLifetimes σ hc)

theorem BC.Value.substLifetimes_leftInverse
    {σ ρ : Lifetime → Lifetime} (hleft : Function.LeftInverse ρ σ) :
    ∀ τ : BC.Value,
      (τ.substLifetimes σ).substLifetimes ρ = τ := by
  intro τ
  induction τ with
  | lit => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
      simp [BC.Value.substLifetimes, ih₀, ih₁]
  | mutBorrow α τ_p τ_c ihp ihc =>
      cases α with
      | none =>
          simp [BC.Value.substLifetimes, ihp, ihc]
      | some α =>
          simp [BC.Value.substLifetimes, hleft α, ihp, ihc]
  | shrBorrow α τ ih =>
      cases α with
      | none => simp [BC.Value.substLifetimes, ih]
      | some α =>
          simp [BC.Value.substLifetimes, hleft α, ih]
  | mutLoan α τ ih =>
      cases α with
      | none => simp [BC.Value.substLifetimes, ih]
      | some α =>
          simp [BC.Value.substLifetimes, hleft α, ih]
  | shrLoan α τ ih =>
      cases α with
      | none => simp [BC.Value.substLifetimes, ih]
      | some α =>
          simp [BC.Value.substLifetimes, hleft α, ih]
  | box τ ih =>
      simp [BC.Value.substLifetimes, ih]
  | bot τ ih =>
      simp [BC.Value.substLifetimes, ih]

private theorem BC.Value.list_substLifetimes_leftInverse
    {σ ρ : Lifetime → Lifetime} (hleft : Function.LeftInverse ρ σ) :
    ∀ τs : List BC.Value,
      (τs.map (BC.Value.substLifetimes σ)).map
        (BC.Value.substLifetimes ρ) = τs := by
  intro τs
  induction τs with
  | nil => rfl
  | cons τ τs ih =>
      simp [BC.Value.substLifetimes_leftInverse hleft τ, ih]

theorem Value.substLifetimes_leftInverse
    {σ ρ : Lifetime → Lifetime} (hleft : Function.LeftInverse ρ σ) :
    ∀ v : Value,
      (v.substLifetimes σ).substLifetimes ρ = v := by
  intro v
  have key : ∀ n (v : Value), sizeOf v < n →
      (v.substLifetimes σ).substLifetimes ρ = v := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize
        cases v with
        | lit => rfl
        | pair v₀ v₁ =>
            simp [Value.substLifetimes,
              ih v₀ (by simp_all; omega),
              ih v₁ (by simp_all; omega)]
        | mutLoan ℓ α₀ α τ_f τs =>
            have hτs :=
              BC.Value.list_substLifetimes_leftInverse hleft τs
            simp [Value.substLifetimes, hleft α₀, hleft α,
              BC.Value.substLifetimes_leftInverse hleft, hτs]
        | mutBorrow ℓ α₀ α τ_p v =>
            cases α with
            | none =>
                simp [Value.substLifetimes, hleft α₀,
                  BC.Value.substLifetimes_leftInverse hleft,
                  ih v (by simp_all; omega)]
            | some α =>
                simp [Value.substLifetimes, hleft α₀, hleft α,
                  BC.Value.substLifetimes_leftInverse hleft,
                  ih v (by simp_all; omega)]
        | deadMutBorrow α τ_p τ_c inner =>
            cases α with
            | none =>
                cases inner with
                | none =>
                    simp [Value.substLifetimes,
                      BC.Value.substLifetimes_leftInverse hleft]
                | some v =>
                    simp [Value.substLifetimes,
                      BC.Value.substLifetimes_leftInverse hleft,
                      ih v (by simp_all; omega)]
            | some α =>
                cases inner with
                | none =>
                    simp [Value.substLifetimes, hleft α,
                      BC.Value.substLifetimes_leftInverse hleft]
                | some v =>
                    simp [Value.substLifetimes, hleft α,
                      BC.Value.substLifetimes_leftInverse hleft,
                      ih v (by simp_all; omega)]
        | virtualMutLoan α₀ α v τ_f τs =>
            have hτs :=
              BC.Value.list_substLifetimes_leftInverse hleft τs
            simp [Value.substLifetimes, hleft α₀, hleft α,
              BC.Value.substLifetimes_leftInverse hleft,
              ih v (by simp_all; omega), hτs]
        | fakeMutLoan α v =>
            cases α with
            | none =>
                simp [Value.substLifetimes,
                  ih v (by simp_all; omega)]
            | some α =>
                simp [Value.substLifetimes, hleft α,
                  ih v (by simp_all; omega)]
        | shrLoan ℓ α v =>
            cases α with
            | none =>
                simp [Value.substLifetimes,
                  ih v (by simp_all; omega)]
            | some α =>
                simp [Value.substLifetimes, hleft α,
                  ih v (by simp_all; omega)]
        | shrBorrow ℓ P α₀ τ₀ α τ =>
            cases α with
            | none =>
                simp [Value.substLifetimes, hleft α₀,
                  BC.Value.substLifetimes_leftInverse hleft]
            | some α =>
                simp [Value.substLifetimes, hleft α₀, hleft α,
                  BC.Value.substLifetimes_leftInverse hleft]
        | deadShrBorrow α τ inner =>
            cases α with
            | none =>
                cases inner with
                | none =>
                    simp [Value.substLifetimes,
                      BC.Value.substLifetimes_leftInverse hleft]
                | some v =>
                    simp [Value.substLifetimes,
                      BC.Value.substLifetimes_leftInverse hleft,
                      ih v (by simp_all; omega)]
            | some α =>
                cases inner with
                | none =>
                    simp [Value.substLifetimes, hleft α,
                      BC.Value.substLifetimes_leftInverse hleft]
                | some v =>
                    simp [Value.substLifetimes, hleft α,
                      BC.Value.substLifetimes_leftInverse hleft,
                      ih v (by simp_all; omega)]
        | box v =>
            simp [Value.substLifetimes, ih v (by simp_all; omega)]
        | bot inner τ =>
            cases inner with
            | none =>
                simp [Value.substLifetimes,
                  BC.Value.substLifetimes_leftInverse hleft]
            | some v =>
                simp [Value.substLifetimes,
                  BC.Value.substLifetimes_leftInverse hleft,
                  ih v (by simp_all; omega)]
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _)

theorem Env.substLifetimes_leftInverse
    {σ ρ : Lifetime → Lifetime} (hleft : Function.LeftInverse ρ σ)
    (Ω : Env) :
    (Ω.substLifetimes σ).substLifetimes ρ = Ω := by
  cases Ω with
  | mk bindings =>
      apply congrArg Env.mk
      change List.map _ (List.map _ bindings) = bindings
      rw [List.map_map]
      induction bindings with
      | nil => rfl
      | cons p bindings ih =>
          obtain ⟨b, v⟩ := p
          obtain ⟨binder, τ⟩ := b
          simp [Function.comp_def, substTypedBinderLifetimes,
            BC.Value.substLifetimes_leftInverse hleft,
            Value.substLifetimes_leftInverse hleft]

theorem Read.substLifetimes
    (σ : Lifetime → Lifetime) {v v' : Value}
    {P : BC.PathElems} (h : Read v P v') :
    Read (v.substLifetimes σ) P (v'.substLifetimes σ) := by
  induction h with
  | base hP hv =>
      exact .base hP (congrArg _ hv)
  | derefBox hv hP _ ih =>
      exact .derefBox (congrArg _ hv) hP ih
  | derefMutBorrow hv hP _ ih =>
      exact .derefMutBorrow (congrArg _ hv) hP ih
  | deadMutBorrow hv hP _ ih =>
      exact .deadMutBorrow (congrArg _ hv) hP ih
  | deadShrBorrow hv hP _ ih =>
      exact .deadShrBorrow (congrArg _ hv) hP ih
  | virtualMutLoan hv hP _ ih =>
      exact .virtualMutLoan (congrArg _ hv) hP ih
  | fakeMutLoan hv hP _ ih =>
      exact .fakeMutLoan (congrArg _ hv) hP ih
  | bot hv hP _ ih =>
      exact .bot (congrArg _ hv) hP ih
  | shrLoan hv hP _ ih =>
      exact .shrLoan (congrArg _ hv) hP ih
  | fieldFst hv hP _ ih =>
      exact .fieldFst (congrArg _ hv) hP ih
  | fieldSnd hv hP _ ih =>
      exact .fieldSnd (congrArg _ hv) hP ih

theorem Env.lookup_substLifetimes
    (σ : Lifetime → Lifetime) (Ω : Env) (i : Nat) :
    (Ω.substLifetimes σ).lookup i =
      (Ω.lookup i).map (Value.substLifetimes σ) := by
  cases Ω with
  | mk bindings =>
      simp [Env.substLifetimes, Env.lookup, Function.comp_def]

theorem EnvRead.substLifetimes
    (σ : Lifetime → Lifetime) {Ω : Env}
    {π : BC.Path} {v : Value} (h : EnvRead Ω π v) :
    EnvRead (Ω.substLifetimes σ) π (v.substLifetimes σ) := by
  cases h with
  | base hlook hread =>
      exact .base (by
        rw [Env.lookup_substLifetimes, hlook]
        rfl) (Read.substLifetimes σ hread)

theorem EnvRead.unsubstLifetimes
    {σ ρ : Lifetime → Lifetime} (hleft : Function.LeftInverse ρ σ)
    {Ω : Env} {π : BC.Path} {v : Value}
    (h : EnvRead (Ω.substLifetimes σ) π v) :
    EnvRead Ω π (v.substLifetimes ρ) := by
  have h' := EnvRead.substLifetimes ρ h
  rw [Env.substLifetimes_leftInverse hleft] at h'
  exact h'

theorem EnvRead.substLifetimes_roundtrip
    {σ ρ : Lifetime → Lifetime} (hleft : Function.LeftInverse ρ σ)
    {Ω : Env} {π : BC.Path} {v : Value}
    (h : EnvRead (Ω.substLifetimes σ) π v) :
    (v.substLifetimes ρ).substLifetimes σ = v := by
  have hback := EnvRead.unsubstLifetimes hleft h
  have hfwd := EnvRead.substLifetimes σ hback
  exact EnvRead.det hfwd h

theorem BC.Value.AllLive.substLifetimes
    (σ : Lifetime → Lifetime) {Γ : BC.LftCtx} :
    ∀ {τ : BC.Value}, BC.Value.AllLive Γ τ →
      BC.Value.AllLive (BC.LftCtx.substLifetimes σ Γ)
        (τ.substLifetimes σ) := by
  intro τ h
  induction τ with
  | lit => trivial
  | pair τ₀ τ₁ ih₀ ih₁ =>
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      refine ⟨?_, ihp h.2.1, ihc h.2.2⟩
      cases α with
      | none => trivial
      | some α => exact BC.LftLive.substLifetimes σ h.1
  | shrBorrow α τ ih =>
      refine ⟨?_, ih h.2⟩
      cases α with
      | none => trivial
      | some α => exact BC.LftLive.substLifetimes σ h.1
  | mutLoan α τ ih =>
      refine ⟨?_, ih h.2⟩
      cases α with
      | none => trivial
      | some α => exact BC.LftLive.substLifetimes σ h.1
  | shrLoan α τ ih =>
      refine ⟨?_, ih h.2⟩
      cases α with
      | none => trivial
      | some α => exact BC.LftLive.substLifetimes σ h.1
  | box τ ih => exact ih h
  | bot => trivial

theorem Value.AllValidLifetimes.substLifetimes
    (σ : Lifetime → Lifetime) {Γ : BC.LftCtx} {v : Value}
    (h : Value.AllValidLifetimes Γ v) :
    Value.AllValidLifetimes (BC.LftCtx.substLifetimes σ Γ)
      (v.substLifetimes σ) := by
  have key : ∀ n (v : Value), sizeOf v < n →
      Value.AllValidLifetimes Γ v →
      Value.AllValidLifetimes (BC.LftCtx.substLifetimes σ Γ)
        (v.substLifetimes σ) := by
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
        | mutLoan ℓ α₀ α τ_f τs =>
            exact ⟨BC.LftLive.substLifetimes σ h.1,
              BC.LftLive.substLifetimes σ h.2.1,
              BC.Value.AllLive.substLifetimes σ h.2.2.1,
              fun τ hτ => by
                obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
                exact BC.Value.AllLive.substLifetimes σ
                  (h.2.2.2 τ₀ hτ₀)⟩
        | mutBorrow ℓ α₀ α τ_p v =>
            refine ⟨            BC.LftLive.substLifetimes σ h.1, ?_,
            BC.Value.AllLive.substLifetimes σ h.2.2.1,
              ih v (by simp_all; omega) h.2.2.2⟩
            cases α with
            | none => trivial
            | some α => exact BC.LftLive.substLifetimes σ h.2.1
        | deadMutBorrow α τ_p τ_c inner =>
            cases inner with
            | none =>
                refine ⟨?_,
                  BC.Value.AllLive.substLifetimes σ h.2.1,
                  BC.Value.AllLive.substLifetimes σ h.2.2⟩
                cases α with
                | none => trivial
                | some α =>
                    exact BC.LftLive.substLifetimes σ h.1
            | some v =>
                refine ⟨?_,
                  BC.Value.AllLive.substLifetimes σ h.2.1,
                  BC.Value.AllLive.substLifetimes σ h.2.2.1,
                  ih v (by simp_all; omega) h.2.2.2⟩
                cases α with
                | none => trivial
                | some α =>
                    exact BC.LftLive.substLifetimes σ h.1
        | virtualMutLoan α₀ α v τ_f τs =>
            exact ⟨BC.LftLive.substLifetimes σ h.1,
              BC.LftLive.substLifetimes σ h.2.1,
              ih v (by simp_all; omega) h.2.2.1,
              BC.Value.AllLive.substLifetimes σ h.2.2.2.1,
              fun τ hτ => by
                obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
                exact BC.Value.AllLive.substLifetimes σ
                  (h.2.2.2.2 τ₀ hτ₀)⟩
        | fakeMutLoan α v =>
            refine ⟨?_, ih v (by simp_all; omega) h.2⟩
            cases α with
            | none => trivial
            | some α => exact BC.LftLive.substLifetimes σ h.1
        | shrLoan ℓ α v =>
            refine ⟨?_, ih v (by simp_all; omega) h.2⟩
            cases α with
            | none => trivial
            | some α => exact BC.LftLive.substLifetimes σ h.1
        | shrBorrow ℓ P α₀ τ₀ α τ =>
            refine ⟨BC.LftLive.substLifetimes σ h.1,
              BC.Value.AllLive.substLifetimes σ h.2.1,
              ?_, BC.Value.AllLive.substLifetimes σ h.2.2.2⟩
            cases α with
            | none => trivial
            | some α =>
                exact BC.LftLive.substLifetimes σ h.2.2.1
        | deadShrBorrow α τ inner =>
            cases inner with
            | none =>
                refine ⟨?_,
                  BC.Value.AllLive.substLifetimes σ h.2⟩
                cases α with
                | none => trivial
                | some α =>
                    exact BC.LftLive.substLifetimes σ h.1
            | some v =>
                refine ⟨?_,
                  BC.Value.AllLive.substLifetimes σ h.2.1,
                  ih v (by simp_all; omega) h.2.2⟩
                cases α with
                | none => trivial
                | some α =>
                    exact BC.LftLive.substLifetimes σ h.1
        | box v =>
            exact ih v (by simp_all; omega) h
        | bot inner τ =>
            cases inner with
            | none => trivial
            | some v =>
                exact ih v (by simp_all; omega) h
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) h

theorem Value.loans_substLifetimes
    (σ : Lifetime → Lifetime) :
    ∀ v : Value, (v.substLifetimes σ).loans = v.loans := by
  intro v
  have key : ∀ n (v : Value), sizeOf v < n →
      (v.substLifetimes σ).loans = v.loans := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize
        cases v with
        | lit => rfl
        | pair v₀ v₁ =>
            simp [Value.substLifetimes, Value.loans,
              ih v₀ (by simp_all; omega),
              ih v₁ (by simp_all; omega)]
        | mutLoan => rfl
        | mutBorrow ℓ α₀ α τ_p v =>
            simp [Value.substLifetimes, Value.loans,
              ih v (by simp_all; omega)]
        | deadMutBorrow α τ_p τ_c inner =>
            cases inner with
            | none => rfl
            | some v =>
                simp [Value.substLifetimes, Value.loans,
                  ih v (by simp_all; omega)]
        | virtualMutLoan α₀ α v τ_f τs =>
            simp [Value.substLifetimes, Value.loans,
              ih v (by simp_all; omega)]
        | fakeMutLoan α v =>
            simp [Value.substLifetimes, Value.loans,
              ih v (by simp_all; omega)]
        | shrLoan ℓ α v =>
            simp [Value.substLifetimes, Value.loans,
              ih v (by simp_all; omega)]
        | shrBorrow => rfl
        | deadShrBorrow α τ inner =>
            cases inner with
            | none => rfl
            | some v =>
                simp [Value.substLifetimes, Value.loans,
                  ih v (by simp_all; omega)]
        | box v =>
            simp [Value.substLifetimes, Value.loans,
              ih v (by simp_all; omega)]
        | bot inner τ =>
            cases inner with
            | none => rfl
            | some v =>
                simp [Value.substLifetimes, Value.loans,
                  ih v (by simp_all; omega)]
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _)

theorem Env.loanSet_substLifetimes
    (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).loanSet = Ω.loanSet := by
  cases Ω with
  | mk bindings =>
      unfold Env.loanSet Env.loans Env.substLifetimes
      congr 1
      induction bindings with
      | nil => rfl
      | cons p bindings ih =>
          obtain ⟨b, v⟩ := p
          simp [Value.loans_substLifetimes, ih]

theorem relatedMutb.substLifetimes
    (σ : Lifetime → Lifetime) (hinjective : Function.Injective σ)
    {Γ : BC.LftCtx} {α_l₀ α_b₀ : Lifetime}
    {τ_f τ_p : BC.Value}
    (h : relatedMutb Γ α_l₀ α_b₀ τ_f τ_p) :
    relatedMutb (BC.LftCtx.substLifetimes σ Γ)
      (σ α_l₀) (σ α_b₀)
      (τ_f.substLifetimes σ) (τ_p.substLifetimes σ) :=
  ⟨congrArg σ h.1,
    BC.Subtype.substLifetimes σ hinjective h.2⟩

theorem DirectBorrowDep.unsubstLifetimes
    {σ ρ : Lifetime → Lifetime} (hleft : Function.LeftInverse ρ σ)
    {Ω : Env} {source target : LoanId}
    (h : DirectBorrowDep (Ω.substLifetimes σ) source target) :
    DirectBorrowDep Ω source target := by
  cases h with
  | mutLoan hsource htarget hread hinner =>
      exact .mutLoan hsource htarget
        (EnvRead.unsubstLifetimes hleft hread)
        (Read.substLifetimes ρ hinner)
  | mutBorrow hsource htarget hread hinner =>
      exact .mutBorrow hsource htarget
        (EnvRead.unsubstLifetimes hleft hread)
        (Read.substLifetimes ρ hinner)

theorem BorrowDep.unsubstLifetimes
    {σ ρ : Lifetime → Lifetime} (hleft : Function.LeftInverse ρ σ)
    {Ω : Env} {source target : LoanId}
    (h : BorrowDep (Ω.substLifetimes σ) source target) :
    BorrowDep Ω source target := by
  induction h with
  | single h =>
      exact Relation.TransGen.single
        (DirectBorrowDep.unsubstLifetimes hleft h)
  | tail _ hlast ih =>
      exact ih.trans (Relation.TransGen.single
        (DirectBorrowDep.unsubstLifetimes hleft hlast))

theorem Env.BorrowAcyclic.substLifetimes
    {σ ρ : Lifetime → Lifetime} (hleft : Function.LeftInverse ρ σ)
    {Ω : Env} (h : Env.BorrowAcyclic Ω) :
    Env.BorrowAcyclic (Ω.substLifetimes σ) := by
  intro ℓ hmem hcycle
  have hmem' : ℓ ∈ Ω.loanSet := by
    rw [← Env.loanSet_substLifetimes σ Ω]
    exact hmem
  exact h ℓ hmem'
    (BorrowDep.unsubstLifetimes hleft hcycle)

def Capa.substLifetimes (σ : Lifetime → Lifetime) : Capa → Capa
  | .mut => .mut
  | .immut => .immut
  | .noShrDeref => .noShrDeref
  | .deref α => .deref (σ α)

theorem Capa.substLifetimes_ne_mut
    (σ : Lifetime → Lifetime) {k : Capa} (h : k ≠ .mut) :
    k.substLifetimes σ ≠ .mut := by
  cases k <;> simp_all [Capa.substLifetimes]

theorem PlaceEval.substLifetimes
    (σ : Lifetime → Lifetime) (hinjective : Function.Injective σ)
    {Γ : BC.LftCtx} {Ω : Env} {π π' : BC.Path}
    {v v' : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval (BC.LftCtx.substLifetimes σ Γ)
      (Ω.substLifetimes σ) π (v.substLifetimes σ) P
      (k.substLifetimes σ) (v'.substLifetimes σ) π' := by
  induction h with
  | base hP hv =>
      exact .base hP (congrArg _ hv)
  | derefBox hv hP _ ih =>
      exact .derefBox (congrArg _ hv) hP ih
  | derefMutBorrow hv hP hallow _ ih =>
      exact .derefMutBorrow (congrArg _ hv) hP (by
        rcases hallow with h | h | h
        · exact Or.inl (congrArg (Capa.substLifetimes σ) h)
        · exact Or.inr (Or.inl
            (congrArg (Capa.substLifetimes σ) h))
        · exact Or.inr (Or.inr
            (congrArg (Capa.substLifetimes σ) h))) ih
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      exact .derefMutBorrowDerefCapa (congrArg _ hv) hP
        (congrArg (Capa.substLifetimes σ) hk)
        (BC.LftLe.substLifetimes σ hinjective hle) ih
  | derefShrBorrow hv hread hPk hallow _ ih =>
      exact .derefShrBorrow (congrArg _ hv)
        (EnvRead.substLifetimes σ hread) hPk
        (by
          rcases hallow with h | ⟨γ, hk, hle⟩
          · exact Or.inl (congrArg (Capa.substLifetimes σ) h)
          · exact Or.inr ⟨σ γ,
              congrArg (Capa.substLifetimes σ) hk,
              BC.LftLe.substLifetimes σ hinjective hle⟩) ih
  | enterDeadMutBorrow hv hallow _ ih =>
      exact .enterDeadMutBorrow (congrArg _ hv) (by
        rcases hallow with h | ⟨β, h⟩
        · exact Or.inl (congrArg (Capa.substLifetimes σ) h)
        · exact Or.inr ⟨σ β,
            congrArg (Capa.substLifetimes σ) h⟩) ih
  | enterDeadShrBorrow hv hallow _ ih =>
      exact .enterDeadShrBorrow (congrArg _ hv) (by
        rcases hallow with h | ⟨β, h⟩
        · exact Or.inl (congrArg (Capa.substLifetimes σ) h)
        · exact Or.inr ⟨σ β,
            congrArg (Capa.substLifetimes σ) h⟩) ih
  | enterSharedLoan hv hk _ ih =>
      exact .enterSharedLoan (congrArg _ hv)
        (Capa.substLifetimes_ne_mut σ hk) ih
  | enterVirtualMutLoan hv hallow _ ih =>
      exact .enterVirtualMutLoan (congrArg _ hv) (by
        rcases hallow with h | ⟨β, h⟩
        · exact Or.inl (congrArg (Capa.substLifetimes σ) h)
        · exact Or.inr ⟨σ β,
            congrArg (Capa.substLifetimes σ) h⟩) ih
  | enterFakeMutLoan hv hallow _ ih =>
      exact .enterFakeMutLoan (congrArg _ hv) (by
        rcases hallow with h | ⟨β, h⟩
        · exact Or.inl (congrArg (Capa.substLifetimes σ) h)
        · exact Or.inr ⟨σ β,
            congrArg (Capa.substLifetimes σ) h⟩) ih
  | enterVirtualBottom hv _ ih =>
      exact .enterVirtualBottom (congrArg _ hv) ih
  | fieldFst hv hP _ ih =>
      exact .fieldFst (congrArg _ hv) hP ih
  | fieldSnd hv hP _ ih =>
      exact .fieldSnd (congrArg _ hv) hP ih

theorem Env.WellFormedAndLive.substLifetimes
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (hinjective : Function.Injective σ)
    (h : Env.WellFormedAndLive Γ Ω) :
    Env.WellFormedAndLive (BC.LftCtx.substLifetimes σ Γ)
      (Ω.substLifetimes σ) := by
  let ρ := Function.invFun σ
  have hleft : Function.LeftInverse ρ σ :=
    Function.leftInverse_invFun hinjective
  refine
    { lftWf := h.lftWf.substLifetimes σ hinjective
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      mlUnique := ?_
      mbUnique := ?_
      slUnique := ?_
      sbToSl := ?_
      allLive := ?_ }
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b, v⟩ := q
    exact Value.WellFormed.substLifetimes σ hinjective
      (h.bindingsWf (b, v) hq)
  · intro π_l ℓ α_l₀ α_l τ_f τs hread
    have hread₀ := EnvRead.unsubstLifetimes hleft hread
    have hround := EnvRead.substLifetimes_roundtrip hleft hread
    simp only [Value.substLifetimes] at hread₀ hround
    obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur,
      hborrow, hdisj, hrel⟩ := h.mlToMb hread₀
    simp only [Value.mutLoan.injEq, true_and] at hround
    rcases hround with ⟨hα_l₀, hα_l, hτ_f, hτs⟩
    refine ⟨π_b, σ α_b₀, α_b.map σ,
      τ_p.substLifetimes σ, v_cur.substLifetimes σ,
      EnvRead.substLifetimes σ hborrow, hdisj, ?_⟩
    simpa only [hα_l₀, hτ_f] using
      relatedMutb.substLifetimes σ hinjective hrel
  · intro π_b ℓ α_b₀ α_b τ_p v_cur hread
    have hread₀ := EnvRead.unsubstLifetimes hleft hread
    have hround := EnvRead.substLifetimes_roundtrip hleft hread
    simp only [Value.substLifetimes] at hread₀ hround
    obtain ⟨π_l, α_l₀, α_l, τ_f, τs,
      hloan, hdisj, hrel⟩ := h.mbToMl hread₀
    simp only [Value.mutBorrow.injEq, true_and] at hround
    rcases hround with
      ⟨hα_b₀, hα_b, hτ_p, hv_cur⟩
    refine ⟨π_l, σ α_l₀, σ α_l,
      τ_f.substLifetimes σ,
      τs.map (BC.Value.substLifetimes σ),
      EnvRead.substLifetimes σ hloan, hdisj, ?_⟩
    simpa only [hα_b₀, hτ_p] using
      relatedMutb.substLifetimes σ hinjective hrel
  · intro π π' ℓ α₀ α α'₀ α' τ_f τ'_f τs τs'
      hread hread'
    exact h.mlUnique
      (EnvRead.unsubstLifetimes hleft hread)
      (EnvRead.unsubstLifetimes hleft hread')
  · intro π π' ℓ α₀ α'₀ α α' τ_p τ_p' v v'
      hread hread'
    exact h.mbUnique
      (EnvRead.unsubstLifetimes hleft hread)
      (EnvRead.unsubstLifetimes hleft hread')
  · intro π π' ℓ α α' v v' hread hread'
    exact h.slUnique
      (EnvRead.unsubstLifetimes hleft hread)
      (EnvRead.unsubstLifetimes hleft hread')
  · intro π_b ℓ P α₀ τ₀ α τ hread
    have hread₀ := EnvRead.unsubstLifetimes hleft hread
    have hround := EnvRead.substLifetimes_roundtrip hleft hread
    simp only [Value.substLifetimes] at hread₀ hround
    obtain ⟨π_l, π', β, v_l, v', hloan, hdisj,
      hle, hpe, hsub⟩ := h.sbToSl hread₀
    simp only [Value.shrBorrow.injEq, true_and] at hround
    rcases hround with
      ⟨hα₀, hτ₀, hα, hτ⟩
    refine ⟨π_l, π', β.map σ,
      v_l.substLifetimes σ, v'.substLifetimes σ,
      EnvRead.substLifetimes σ hloan, hdisj, ?_, ?_, ?_⟩
    ·     simpa only [Option.map_some, hα₀] using
        BC.LftLe.substLifetimes σ hinjective hle
    · simpa only [hα₀, Capa.substLifetimes] using
        PlaceEval.substLifetimes σ hinjective hpe
    · simpa only [hτ₀] using
        SharedSubtypeVT.substLifetimes σ hinjective hsub
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b, v⟩ := q
    exact Value.AllValidLifetimes.substLifetimes σ
      (h.allLive (b, v) hq)

theorem Env.AnonDroppable.substLifetimes
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (hinjective : Function.Injective σ)
    (h : Env.AnonDroppable Γ Ω) :
    Env.AnonDroppable (BC.LftCtx.substLifetimes σ Γ)
      (Ω.substLifetimes σ) := by
  intro b v hmem hb
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem
  obtain ⟨b₀, v₀⟩ := q
  simp only [Prod.mk.injEq] at heq
  obtain ⟨hbinder, hv⟩ := heq
  subst b
  subst v
  simpa using (Forgettable.substLifetimes σ hinjective
    (α := none) (inside := false) (h hq (by
      simpa [substTypedBinderLifetimes] using hb)))

theorem BC.Value.AllLive.monoLive {Γ Δ : BC.LftCtx}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Δ α) :
    ∀ {τ : BC.Value}, BC.Value.AllLive Γ τ →
      BC.Value.AllLive Δ τ := by
  intro τ h
  induction τ with
  | lit => trivial
  | pair τ₀ τ₁ ih₀ ih₁ => exact ⟨ih₀ h.1, ih₁ h.2⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      cases α with
      | none => exact ⟨trivial, ihp h.2.1, ihc h.2.2⟩
      | some α => exact ⟨hlive α h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      cases α with
      | none => exact ⟨trivial, ih h.2⟩
      | some α => exact ⟨hlive α h.1, ih h.2⟩
  | mutLoan α τ ih =>
      cases α with
      | none => exact ⟨trivial, ih h.2⟩
      | some α => exact ⟨hlive α h.1, ih h.2⟩
  | shrLoan α τ ih =>
      cases α with
      | none => exact ⟨trivial, ih h.2⟩
      | some α => exact ⟨hlive α h.1, ih h.2⟩
  | box τ ih => exact ih h
  | bot => trivial

theorem Value.AllValidLifetimes.monoLive {Γ Δ : BC.LftCtx}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Δ α)
    {v : Value} (h : Value.AllValidLifetimes Γ v) :
    Value.AllValidLifetimes Δ v := by
  have key : ∀ n v, sizeOf v < n →
      Value.AllValidLifetimes Γ v →
      Value.AllValidLifetimes Δ v := by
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
            exact ⟨ih v₀ (by
              simp [Value.pair.sizeOf_spec] at hsize ⊢
              omega) h.1,
              ih v₁ (by
                simp [Value.pair.sizeOf_spec] at hsize ⊢
                omega) h.2⟩
        | mutLoan ℓ α₀ α τ_f τs =>
            exact ⟨hlive α₀ h.1, hlive α h.2.1,
              BC.Value.AllLive.monoLive hlive h.2.2.1,
              fun τ hτ => BC.Value.AllLive.monoLive hlive
                (h.2.2.2 τ hτ)⟩
        | mutBorrow ℓ α₀ α τ_p v =>
            refine ⟨hlive α₀ h.1, ?_,
              BC.Value.AllLive.monoLive hlive h.2.2.1,
              ih v (by
                simp [Value.mutBorrow.sizeOf_spec] at hsize ⊢
                omega) h.2.2.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive α h.2.1
        | deadMutBorrow α τ_p τ_c inner =>
            cases inner with
            | none =>
                refine ⟨?_,
                  BC.Value.AllLive.monoLive hlive h.2.1,
                  BC.Value.AllLive.monoLive hlive h.2.2⟩
                cases α with
                | none => trivial
                | some α => exact hlive α h.1
            | some v =>
                refine ⟨?_,
                  BC.Value.AllLive.monoLive hlive h.2.1,
                  BC.Value.AllLive.monoLive hlive h.2.2.1,
                  ih v (by
                    simp [Value.deadMutBorrow.sizeOf_spec] at hsize ⊢
                    omega) h.2.2.2⟩
                cases α with
                | none => trivial
                | some α => exact hlive α h.1
        | virtualMutLoan α₀ α v τ_f τs =>
            exact ⟨hlive α₀ h.1, hlive α h.2.1,
              ih v (by
                simp [Value.virtualMutLoan.sizeOf_spec] at hsize ⊢
                omega) h.2.2.1,
              BC.Value.AllLive.monoLive hlive h.2.2.2.1,
              fun τ hτ => BC.Value.AllLive.monoLive hlive
                (h.2.2.2.2 τ hτ)⟩
        | fakeMutLoan α v =>
            refine ⟨?_, ih v (by
              simp [Value.fakeMutLoan.sizeOf_spec] at hsize ⊢
              omega) h.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive α h.1
        | shrLoan ℓ α v =>
            refine ⟨?_, ih v (by
              simp [Value.shrLoan.sizeOf_spec] at hsize ⊢
              omega) h.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive α h.1
        | shrBorrow ℓ P α₀ τ₀ α τ =>
            refine ⟨hlive α₀ h.1,
              BC.Value.AllLive.monoLive hlive h.2.1, ?_,
              BC.Value.AllLive.monoLive hlive h.2.2.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive α h.2.2.1
        | deadShrBorrow α τ inner =>
            cases inner with
            | none =>
                refine ⟨?_, BC.Value.AllLive.monoLive hlive h.2⟩
                cases α with
                | none => trivial
                | some α => exact hlive α h.1
            | some v =>
                refine ⟨?_, BC.Value.AllLive.monoLive hlive h.2.1,
                  ih v (by
                    simp [Value.deadShrBorrow.sizeOf_spec] at hsize ⊢
                    omega) h.2.2⟩
                cases α with
                | none => trivial
                | some α => exact hlive α h.1
        | box v =>
            exact ih v (by
              simp [Value.box.sizeOf_spec] at hsize ⊢
              omega) h
        | bot inner τ =>
            cases inner with
            | none => trivial
            | some v =>
                exact ih v (by
                  simp [Value.bot.sizeOf_spec] at hsize ⊢
                  omega) h
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) h

theorem relatedMutb.mono {Γ Δ : BC.LftCtx}
    (hΓΔ : BC.Ctx.Le Γ Δ) {α_l₀ α_b₀ : Lifetime}
    {τ_f τ_p : BC.Value}
    (h : relatedMutb Γ α_l₀ α_b₀ τ_f τ_p) :
    relatedMutb Δ α_l₀ α_b₀ τ_f τ_p :=
  ⟨h.1, h.2.mono hΓΔ⟩

theorem Env.WellFormedAndLive.mono {Γ Δ : BC.LftCtx} {Ω : Env}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Δ α)
    (hlftWf : LftCtxWellFormed Δ)
    (h : Env.WellFormedAndLive Γ Ω) :
    Env.WellFormedAndLive Δ Ω := by
  refine
    { lftWf := hlftWf
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      mlUnique := h.mlUnique
      mbUnique := h.mbUnique
      slUnique := h.slUnique
      sbToSl := ?_
      allLive := ?_ }
  · intro p hp
    exact (h.bindingsWf p hp).mono hΓΔ
  · intro π_l ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur,
      hborrow, hdisj, hrel⟩ := h.mlToMb hread
    exact ⟨π_b, α_b₀, α_b, τ_p, v_cur,
      hborrow, hdisj, hrel.mono hΓΔ⟩
  · intro π_b ℓ α_b₀ α_b τ_p v_cur hread
    obtain ⟨π_l, α_l₀, α_l, τ_f, τs,
      hloan, hdisj, hrel⟩ := h.mbToMl hread
    exact ⟨π_l, α_l₀, α_l, τ_f, τs,
      hloan, hdisj, hrel.mono hΓΔ⟩
  · intro π_b ℓ P α₀ τ₀ α τ hread
    obtain ⟨π_l, π', β, v_l, v', hloan, hdisj,
      hle, hpe, hsub⟩ := h.sbToSl hread
    exact ⟨π_l, π', β, v_l, v', hloan, hdisj,
      hΓΔ.lftLe hle, hpe.mono hΓΔ, hsub.mono hΓΔ⟩
  · intro p hp
    exact Value.AllValidLifetimes.monoLive hlive
      (h.allLive p hp)

theorem Env.AnonDroppable.mono {Γ Δ : BC.LftCtx} {Ω : Env}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : Env.AnonDroppable Γ Ω) :
    Env.AnonDroppable Δ Ω := by
  intro b v hmem hb
  exact (h hmem hb).mono hΓΔ

theorem Env.SimInvariant.mono {Γ Δ : BC.LftCtx} {Ω : Env}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Δ α)
    (hlftWf : LftCtxWellFormed Δ)
    (h : Env.SimInvariant Γ [] Ω) :
    Env.SimInvariant Δ [] Ω := by
  exact ⟨⟨h.1.1.mono hΓΔ hlive hlftWf,
    Env.AnonDroppable.mono hΓΔ h.1.2⟩, h.2⟩

theorem BC.Ctx.Le.addConstraint {Γ : BC.LftCtx}
    (c : BC.LftConstraint) :
    BC.Ctx.Le Γ (Γ.addConstraint c) := by
  exact ⟨fun _ hd => Set.mem_insert_iff.mpr (Or.inr hd),
    fun _ hdead => BC.LftDead.mem hdead⟩

theorem LftCtxWellFormed.addConstraint {Γ : BC.LftCtx}
    (hwf : LftCtxWellFormed Γ) {α β : Lifetime}
    (hβ : BC.LftLive Γ β) :
    LftCtxWellFormed (Γ.addConstraint ⟨α, β⟩) := by
  constructor
  · exact hwf.1
  · intro x y hx hxy
    let Alive : Option Lifetime → Prop
      | none => False
      | some γ => BC.LftLive Γ γ
    let PLe := fun a b
        (_ : BC.LftLe (Γ.addConstraint ⟨α, β⟩) a b) =>
      Alive a → Alive b
    let PDead := fun a
        (_ : BC.LftDead (Γ.addConstraint ⟨α, β⟩) a) =>
      Alive a → False
    have hmain : PLe (some x) (some y) hxy :=
      @BC.LftLe.rec (Γ.addConstraint ⟨α, β⟩) PLe PDead
      (fun heq ha => by simpa [heq] using ha)
      (fun hmem ha => by
        rcases Set.mem_insert_iff.mp hmem with hnew | hold
        · injection hnew with _ hyβ
          subst hyβ
          exact hβ
        · exact hwf.2 _ _ ha (.assum hold))
      (fun _ _ ih₀ ih₁ ha => ih₁ (ih₀ ha))
      (fun _ ihdead ha => (ihdead ha).elim)
      (fun hnot ha => hnot ha)
      (fun ha => ha)
      (fun _ _ ihdead ihle ha => ihdead (ihle ha))
      (some x) (some y) hxy
    exact hmain hx

theorem Env.SimInvariant.substLifetimes
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (hinjective : Function.Injective σ)
    (_hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hinv : Env.SimInvariant Γ [] Ω) :
    Env.SimInvariant (BC.LftCtx.substLifetimes σ Γ) []
      (Ω.substLifetimes σ) := by
  let ρ := Function.invFun σ
  have hleft : Function.LeftInverse ρ σ :=
    Function.leftInverse_invFun hinjective
  exact ⟨⟨Env.WellFormedAndLive.substLifetimes
      σ hinjective hinv.1.1,
    Env.AnonDroppable.substLifetimes σ hinjective hinv.1.2⟩,
    Env.BorrowAcyclic.substLifetimes hleft hinv.2⟩


end BorrowCheck.LLBCA
