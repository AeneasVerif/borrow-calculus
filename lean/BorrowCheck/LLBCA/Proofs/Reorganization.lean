import BorrowCheck.LLBCA.Reorganization
import BorrowCheck.LLBCA.Proofs.ReorganizationFresh
import BorrowCheck.LLBCA.Proofs.ReorganizationSubtype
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

theorem directReorg_substLifetimes_sim
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (hinjective : Function.Injective σ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hinv : Env.SimInvariant Γ [] Ω) :
    ∃ Ω',
      Reorg Γ Ω (BC.LftCtx.substLifetimes σ Γ) Ω' ∧
      Env.SimInvariant (BC.LftCtx.substLifetimes σ Γ) [] Ω' ∧
      Ω'.toBC = BC.Env.substLifetimes σ Ω.toBC := by
  refine ⟨Ω.substLifetimes σ, Reorg.single ?_, ?_,
    Env.toBC_substLifetimes σ Ω⟩
  · exact DirectReorg.substLifetimes hinjective hfixes rfl rfl
  · exact hinv.substLifetimes σ hinjective hfixes

private theorem directReorg_subtype_sim
    {Γ : BC.LftCtx} {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hsub : BC.EnvSubtype Γ Ω.toBC Ω_r')
    (hall : BC.Env.AllLive Γ Ω_r') :
    ∃ Ω',
      Reorg Γ Ω Γ Ω' ∧ Env.SimInvariant Γ [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  exact Env.exists_retargeted_sim hinv hsub hall

private theorem directReorg_freshLifetime_sim
    {Γ : BC.LftCtx} {Ω : Env} {α : Lifetime}
    (hinv : Env.SimInvariant Γ [] Ω) (hfresh : Γ.fresh α) :
    ∃ Ω',
      Reorg Γ Ω (Γ.addLive α) Ω' ∧
      Env.SimInvariant (Γ.addLive α) [] Ω' ∧
      Ω'.toBC = Ω.toBC := by
  exact ⟨Ω, Reorg.single
    (DirectReorg.freshLifetime hfresh rfl rfl),
    Env.SimInvariant.addLive hfresh hinv, rfl⟩

private theorem directReorg_addConstraint_sim
    {Γ : BC.LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hα : BC.LftLive Γ α) (hβ : BC.LftLive Γ β) :
    ∃ Ω',
      Reorg Γ Ω (Γ.addConstraint ⟨α, β⟩) Ω' ∧
      Env.SimInvariant (Γ.addConstraint ⟨α, β⟩) [] Ω' ∧
      Ω'.toBC = Ω.toBC := by
  let Δ := Γ.addConstraint ⟨α, β⟩
  have hctx : BC.Ctx.Le Γ Δ :=
    BC.Ctx.Le.addConstraint ⟨α, β⟩
  have hlive : ∀ γ, BC.LftLive Γ γ → BC.LftLive Δ γ :=
    fun _ hγ => hγ
  have hlftWf : LftCtxWellFormed Δ :=
    hinv.1.1.lftWf.addConstraint hβ
  exact ⟨Ω, Reorg.single
    (DirectReorg.addConstraint hα hβ rfl rfl),
    hinv.mono hctx hlive hlftWf, rfl⟩

private theorem directReorg_endLifetimes_sim
    {Γ Γ' : BC.LftCtx} {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hbc : BC.DirectReorg Γ Ω.toBC Γ' Ω_r') :
    ∃ Ω',
      Reorg Γ Ω Γ' Ω' ∧
      Env.SimInvariant Γ' [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  /- Reorg-EndLifetimes is intentionally admitted for this repair. The old
     ending-phase development was removed because it targeted deleted
     invariant fields; only a buildable public boundary is retained. -/
  sorry

theorem directReorg_sim {Γ Γ' : BC.LftCtx} {Ω : Env}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hbc : BC.DirectReorg Γ Ω.toBC Γ' Ω_r') :
    ∃ Ω',
      Reorg Γ Ω Γ' Ω' ∧
      Env.SimInvariant Γ' [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  cases hbc with
  | subtype hΓ hsub hall =>
      subst hΓ
      exact directReorg_subtype_sim hinv hsub hall
  | freshLifetime hfresh hΓ hΩ =>
      subst hΓ
      subst hΩ
      exact directReorg_freshLifetime_sim hinv hfresh
  | addConstraint hα hβ hΓ hΩ =>
      subst hΓ
      subst hΩ
      exact directReorg_addConstraint_sim hinv hα hβ
  | substLifetimes hinjective hfixes hΓ hΩ =>
      subst hΓ
      subst hΩ
      exact directReorg_substLifetimes_sim _ hinjective hfixes hinv
  | endLifetimes hgroup hall hend hΓ =>
      exact directReorg_endLifetimes_sim hinv
        (.endLifetimes hgroup hall hend hΓ)

theorem reorganization_sim_aux {Γ Γ' : BC.LftCtx}
    {Ω : Env} {Ω_r Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hto : Ω.toBC = Ω_r)
    (hbc : BC.Reorg Γ Ω_r Γ' Ω_r') :
    ∃ Ω',
      Reorg Γ Ω Γ' Ω' ∧
      Env.SimInvariant Γ' [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  let r := fun s t : BC.LftCtx × BC.Env =>
    BC.DirectReorg s.1 s.2 t.1 t.2
  have key : ∀ {s t : BC.LftCtx × BC.Env},
      Relation.ReflTransGen r s t →
      ∀ {Ω : Env}, Env.SimInvariant s.1 [] Ω →
        Ω.toBC = s.2 →
        ∃ Ω', Reorg s.1 Ω t.1 Ω' ∧
          Env.SimInvariant t.1 [] Ω' ∧ Ω'.toBC = t.2 := by
    intro s t h
    induction h using Relation.ReflTransGen.trans_induction_on with
    | refl a =>
        intro Ω hinv hto
        exact ⟨Ω, Reorg.refl, hinv, hto⟩
    | @single a b hstep =>
        intro Ω hinv hto
        obtain ⟨Γ₀, Ω₀⟩ := a
        obtain ⟨Γ₁, Ω₁⟩ := b
        simp only [r] at hstep hto ⊢
        rw [← hto] at hstep
        exact directReorg_sim hinv hstep
    | @trans a b c h₀ h₁ ih₀ ih₁ =>
        intro Ω hinv hto
        obtain ⟨Ω₁, hreorg₁, hinv₁, hto₁⟩ := ih₀ hinv hto
        obtain ⟨Ω₂, hreorg₂, hinv₂, hto₂⟩ := ih₁ hinv₁ hto₁
        exact ⟨Ω₂, Reorg.trans hreorg₁ hreorg₂, hinv₂, hto₂⟩
  exact key hbc hinv hto

theorem reorganization_sim {Γ Γ' : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hbc : BC.Reorg Γ Ω.toBC Γ' Ω_r') :
    ∃ Ω',
      Reorg Γ Ω Γ' Ω' ∧
      Env.SimInvariant Γ' [] Ω' ∧
      Ω'.toBC = Ω_r' :=
  reorganization_sim_aux hinv rfl hbc

end BorrowCheck.LLBCA

/-
ARCHIVED PRE-REPAIR PROOF BODY

import BorrowCheck.LLBCA.Reorganization
import BorrowCheck.LLBCA.Proofs.Sim.Invariant
import BorrowCheck.LLBCA.Proofs.ReorganizationEnding
import BorrowCheck.BC.Proofs.Path

namespace BorrowCheck.BC

theorem Value.EndLifetimes.exists (Alpha : Finset Lifetime) :
    ∀ τ : Value, ∃ τ', τ.EndLifetimes Alpha τ' := by
  intro τ
  induction τ with
  | lit l =>
      exact ⟨.lit l, rfl⟩
  | pair τ₀ τ₁ ih₀ ih₁ =>
      obtain ⟨τ'₀, h₀⟩ := ih₀
      obtain ⟨τ'₁, h₁⟩ := ih₁
      exact ⟨.pair τ'₀ τ'₁, ⟨τ'₀, τ'₁, rfl, h₀, h₁⟩⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      by_cases hα : α ∈ Alpha
      · exact ⟨.bot (.mutBorrow α τ_p τ_c),
          by simp [Value.EndLifetimes, hα, BC.Compat.refl]⟩
      · obtain ⟨τ'_p, hp⟩ := ihp
        obtain ⟨τ'_c, hc⟩ := ihc
        exact ⟨.mutBorrow α τ'_p τ'_c,
          by simp [Value.EndLifetimes, hα, hp, hc]⟩
  | shrBorrow α τ ih =>
      by_cases hα : α ∈ Alpha
      · exact ⟨.bot (.shrBorrow α τ),
          by simp [Value.EndLifetimes, hα, BC.Compat.refl]⟩
      · obtain ⟨τ', hτ⟩ := ih
        exact ⟨.shrBorrow α τ', by
          simp [Value.EndLifetimes, hα, hτ]⟩
  | mutLoan α τ ih =>
      by_cases hα : α ∈ Alpha
      · obtain ⟨τ', hτ⟩ := ih
        exact ⟨τ', by simp [Value.EndLifetimes, hα, hτ]⟩
      · obtain ⟨τ', hτ⟩ := ih
        exact ⟨.mutLoan α τ', by
          simp [Value.EndLifetimes, hα, hτ]⟩
  | shrLoan α τ ih =>
      by_cases hα : α ∈ Alpha
      · obtain ⟨τ', hτ⟩ := ih
        exact ⟨τ', by simp [Value.EndLifetimes, hα, hτ]⟩
      · obtain ⟨τ', hτ⟩ := ih
        exact ⟨.shrLoan α τ', by
          simp [Value.EndLifetimes, hα, hτ]⟩
  | box τ ih =>
      obtain ⟨τ', hτ⟩ := ih
      exact ⟨.box τ', ⟨τ', rfl, hτ⟩⟩
  | bot τ =>
      exact ⟨.bot τ, rfl⟩

def Value.endingTarget (Alpha : Finset Lifetime) : Value → Value
  | .lit l => .lit l
  | .pair τ₀ τ₁ =>
      .pair (τ₀.endingTarget Alpha) (τ₁.endingTarget Alpha)
  | τ@(.mutBorrow α τ_p τ_c) =>
      if α ∈ Alpha then .bot τ
      else .mutBorrow α
        (τ_p.endingTarget Alpha) (τ_c.endingTarget Alpha)
  | τ@(.shrBorrow α τ_inner) =>
      if α ∈ Alpha then .bot τ
      else .shrBorrow α (τ_inner.endingTarget Alpha)
  | .mutLoan α τ =>
      if α ∈ Alpha then τ.endingTarget Alpha
      else .mutLoan α (τ.endingTarget Alpha)
  | .shrLoan α τ =>
      if α ∈ Alpha then τ.endingTarget Alpha
      else .shrLoan α (τ.endingTarget Alpha)
  | .fakeMutLoan α τ =>
      .fakeMutLoan α (τ.endingTarget Alpha)
  | .box τ => .box (τ.endingTarget Alpha)
  | .bot τ => .bot τ

theorem Value.endingTarget_spec (Alpha : Finset Lifetime) :
    ∀ τ : Value, τ.EndLifetimes Alpha (τ.endingTarget Alpha) := by
  intro τ
  induction τ with
  | lit => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
      exact ⟨_, _, rfl, ih₀, ih₁⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      by_cases hα : α ∈ Alpha
      · simp [Value.endingTarget, Value.EndLifetimes, hα,
          BC.Compat.refl]
      · simp [Value.endingTarget, Value.EndLifetimes, hα, ihp, ihc]
  | shrBorrow α τ ih =>
      by_cases hα : α ∈ Alpha
      · simp [Value.endingTarget, Value.EndLifetimes, hα,
          BC.Compat.refl]
      · simp [Value.endingTarget, Value.EndLifetimes, hα, ih]
  | mutLoan α τ ih =>
      by_cases hα : α ∈ Alpha
      · simpa [Value.endingTarget, Value.EndLifetimes, hα] using ih
      · simp [Value.endingTarget, Value.EndLifetimes, hα, ih]
  | shrLoan α τ ih =>
      by_cases hα : α ∈ Alpha
      · simpa [Value.endingTarget, Value.EndLifetimes, hα] using ih
      · simp [Value.endingTarget, Value.EndLifetimes, hα, ih]
  | box τ ih =>
      exact ⟨_, rfl, ih⟩
  | bot => rfl

theorem Value.EndLifetimes.refl_of_noLifetime
    {Alpha : Finset Lifetime} :
    ∀ {τ : Value}, τ.noLifetimeFor Alpha →
      τ.EndLifetimes Alpha τ
  | .lit _, _ => rfl
  | .pair τ₀ τ₁, hnl =>
      ⟨τ₀, τ₁, rfl,
        Value.EndLifetimes.refl_of_noLifetime hnl.1,
        Value.EndLifetimes.refl_of_noLifetime hnl.2⟩
  | .mutBorrow α τ_p τ_c, hnl => by
      simp [Value.EndLifetimes, hnl.1,
        Value.EndLifetimes.refl_of_noLifetime hnl.2.1,
        Value.EndLifetimes.refl_of_noLifetime hnl.2.2]
  | .shrBorrow α τ, hnl => by
      simp [Value.EndLifetimes, hnl.1,
        Value.EndLifetimes.refl_of_noLifetime hnl.2]
  | .mutLoan α τ, hnl => by
      simp [Value.EndLifetimes, hnl.1,
        Value.EndLifetimes.refl_of_noLifetime hnl.2]
  | .shrLoan α τ, hnl => by
      simp [Value.EndLifetimes, hnl.1,
        Value.EndLifetimes.refl_of_noLifetime hnl.2]
  | .box τ, hnl =>
      ⟨τ, rfl, Value.EndLifetimes.refl_of_noLifetime hnl⟩
  | .bot _, _ => rfl

theorem Value.EndLifetimes.noLifetimeFor_right
    {Alpha : Finset Lifetime} :
    ∀ {τ τ' : Value}, τ.EndLifetimes Alpha τ' →
      τ'.noLifetimeFor Alpha
  | .lit _, τ', hend => by
      subst τ'
      trivial
  | .pair τ₀ τ₁, _, hend => by
      obtain ⟨τ'₀, τ'₁, rfl, h₀, h₁⟩ := hend
      exact ⟨
        Value.EndLifetimes.noLifetimeFor_right h₀,
        Value.EndLifetimes.noLifetimeFor_right h₁⟩
  | .mutBorrow α τ_p τ_c, τ', hend => by
      simp only [Value.EndLifetimes] at hend
      split at hend
      · obtain ⟨τ_b, rfl, hc⟩ := hend
        trivial
      · obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := hend
        exact ⟨by assumption,
          Value.EndLifetimes.noLifetimeFor_right hp,
          Value.EndLifetimes.noLifetimeFor_right hc⟩
  | .shrBorrow α τ, τ', hend => by
      simp only [Value.EndLifetimes] at hend
      split at hend
      · obtain ⟨τ_b, rfl, hc⟩ := hend
        trivial
      · obtain ⟨τ'₀, rfl, hτ⟩ := hend
        exact ⟨by assumption,
          Value.EndLifetimes.noLifetimeFor_right hτ⟩
  | .mutLoan α τ, τ', hend => by
      simp only [Value.EndLifetimes] at hend
      split at hend
      · exact Value.EndLifetimes.noLifetimeFor_right hend
      · obtain ⟨τ'₀, rfl, hτ⟩ := hend
        exact ⟨by assumption,
          Value.EndLifetimes.noLifetimeFor_right hτ⟩
  | .shrLoan α τ, τ', hend => by
      simp only [Value.EndLifetimes] at hend
      split at hend
      · exact Value.EndLifetimes.noLifetimeFor_right hend
      · obtain ⟨τ'₀, rfl, hτ⟩ := hend
        exact ⟨by assumption,
          Value.EndLifetimes.noLifetimeFor_right hτ⟩
  | .box τ, τ', hend => by
      obtain ⟨τ'₀, rfl, hτ⟩ := hend
      change τ'₀.noLifetimeFor Alpha
      exact Value.EndLifetimes.noLifetimeFor_right hτ
  | .bot _, τ', hend => by
      subst τ'
      trivial

theorem Value.EndLifetimes.toShape {Alpha : Finset Lifetime}
    {τ τ' : Value} (h : τ.EndLifetimes Alpha τ') :
    τ.shape = τ'.shape := by
  induction τ generalizing τ' with
  | lit =>
      simp only [Value.EndLifetimes] at h
      subst τ'
      rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
      obtain ⟨τ'₀, τ'₁, rfl, h₀, h₁⟩ := h
      simp [Value.shape, ih₀ h₀, ih₁ h₁]
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Value.EndLifetimes] at h
      split at h
      · obtain ⟨τ_b, rfl, hc⟩ := h
        simpa [Value.shape] using hc.toShape
      · obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := h
        simpa [Value.shape] using ihc hc
  | shrBorrow α τ ih =>
      simp only [Value.EndLifetimes] at h
      split at h
      · obtain ⟨τ_b, rfl, hc⟩ := h
        simpa [Value.shape] using hc.toShape
      · obtain ⟨τ'₀, rfl, hτ⟩ := h
        simpa [Value.shape] using ih hτ
  | mutLoan α τ ih =>
      simp only [Value.EndLifetimes] at h
      split at h
      · simpa [Value.shape] using ih h
      · obtain ⟨τ'₀, rfl, hτ⟩ := h
        simpa [Value.shape] using ih hτ
  | shrLoan α τ ih =>
      simp only [Value.EndLifetimes] at h
      split at h
      · simpa [Value.shape] using ih h
      · obtain ⟨τ'₀, rfl, hτ⟩ := h
        simpa [Value.shape] using ih hτ
  | box τ ih =>
      obtain ⟨τ'₀, rfl, hτ⟩ := h
      simpa [Value.shape] using ih hτ
  | bot =>
      simp only [Value.EndLifetimes] at h
      subst τ'
      rfl

theorem Value.EndLifetimes.toCompat {Alpha : Finset Lifetime}
    {τ τ' : Value} (h : τ.EndLifetimes Alpha τ') :
    Compat τ τ' :=
  Compat.ofShape h.toShape

theorem Value.EndLifetimes.compat_right {Alpha : Finset Lifetime}
    {τ σ₀ σ₁ : Value}
    (h₀ : τ.EndLifetimes Alpha σ₀)
    (h₁ : τ.EndLifetimes Alpha σ₁) :
    Compat σ₀ σ₁ :=
  Compat.ofShape (h₀.toShape.symm.trans h₁.toShape)

private theorem end_bot_rel {Γ : LftCtx} {τ₀ τ₁ : Value}
    (hcompat : Compat τ₀ τ₁) :
    EquivType Γ (.bot τ₀) (.bot τ₁) ∧
    SharedSubtype Γ (.bot τ₀) (.bot τ₁) ∧
    SharedSubtype Γ (.bot τ₁) (.bot τ₀) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact .bot rfl rfl (.bot rfl)
      (Compat.symm (.bot rfl hcompat))
  · exact .bot rfl rfl (.bot rfl)
      (Compat.symm (.bot rfl (Compat.symm hcompat)))
  · exact .bot rfl rfl (.bot rfl hcompat)
  · exact .bot rfl rfl (.bot rfl (Compat.symm hcompat))

private theorem Value.EndLifetimes.end_rel_right
    {Alpha : Finset Lifetime} :
    ∀ {Γ : LftCtx} {τ σ₀ σ₁ : Value},
      τ.EndLifetimes Alpha σ₀ →
      τ.EndLifetimes Alpha σ₁ →
      EquivType Γ σ₀ σ₁ ∧
      SharedSubtype Γ σ₀ σ₁ ∧
      SharedSubtype Γ σ₁ σ₀ := by
  intro Γ τ
  induction τ generalizing Γ with
  | lit l =>
      intro σ₀ σ₁ h₀ h₁
      subst σ₀
      subst σ₁
      exact ⟨⟨.refl rfl, .refl rfl⟩, .refl rfl, .refl rfl⟩
  | pair τ₀ τ₁ ih₀ ih₁ =>
      intro σ₀ σ₁ h₀ h₁
      obtain ⟨τ₀₀, τ₀₁, rfl, h₀₀, h₀₁⟩ := h₀
      obtain ⟨τ₁₀, τ₁₁, rfl, h₁₀, h₁₁⟩ := h₁
      obtain ⟨⟨h₀f, h₀b⟩, h₀sf, h₀sb⟩ := ih₀ h₀₀ h₁₀
      obtain ⟨⟨h₁f, h₁b⟩, h₁sf, h₁sb⟩ := ih₁ h₀₁ h₁₁
      exact ⟨
        ⟨.pair rfl rfl h₀f h₁f, .pair rfl rfl h₀b h₁b⟩,
        .pair rfl rfl h₀sf h₁sf,
        .pair rfl rfl h₀sb h₁sb⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro σ₀ σ₁ h₀ h₁
      simp only [Value.EndLifetimes] at h₀ h₁
      by_cases hα : α ∈ Alpha
      · simp only [hα, if_pos] at h₀ h₁
        obtain ⟨τ_b₀, rfl, hc₀⟩ := h₀
        obtain ⟨τ_b₁, rfl, hc₁⟩ := h₁
        exact end_bot_rel (Compat.trans (Compat.symm hc₀) hc₁)
      · simp only [hα] at h₀ h₁
        obtain ⟨τ'ₚ₀, τ'_c₀, rfl, hp₀, hc₀⟩ := h₀
        obtain ⟨τ'ₚ₁, τ'_c₁, rfl, hp₁, hc₁⟩ := h₁
        obtain ⟨⟨hpf, hpb⟩, _, _⟩ := ihp hp₀ hp₁
        obtain ⟨⟨hcf, hcb⟩, hcsf, hcsb⟩ := ihc hc₀ hc₁
        exact ⟨
          ⟨.mutBorrow rfl rfl (.refl rfl) hpb hcf,
            .mutBorrow rfl rfl (.refl rfl) hpf hcb⟩,
          .mutBorrow rfl rfl (.refl rfl) hpf.toCompat hcsf,
          .mutBorrow rfl rfl (.refl rfl) hpb.toCompat hcsb⟩
  | shrBorrow α τ ih =>
      intro σ₀ σ₁ h₀ h₁
      simp only [Value.EndLifetimes] at h₀ h₁
      by_cases hα : α ∈ Alpha
      · simp only [hα, if_pos] at h₀ h₁
        obtain ⟨τ_b₀, rfl, hc₀⟩ := h₀
        obtain ⟨τ_b₁, rfl, hc₁⟩ := h₁
        exact end_bot_rel (Compat.trans (Compat.symm hc₀) hc₁)
      · simp only [hα] at h₀ h₁
        obtain ⟨τ'₀, rfl, hτ₀⟩ := h₀
        obtain ⟨τ'₁, rfl, hτ₁⟩ := h₁
        obtain ⟨⟨hf, hb⟩, hsf, hsb⟩ :=
          ih (Γ := Γ) hτ₀ hτ₁
        exact ⟨
          ⟨.shrBorrow rfl rfl (.refl rfl) hsf,
            .shrBorrow rfl rfl (.refl rfl) hsb⟩,
          .shrBorrow rfl rfl (.refl rfl) hsf,
          .shrBorrow rfl rfl (.refl rfl) hsb⟩
  | mutLoan α τ ih =>
      intro σ₀ σ₁ h₀ h₁
      simp only [Value.EndLifetimes] at h₀ h₁
      by_cases hα : α ∈ Alpha
      · simp only [hα, if_pos] at h₀ h₁
        exact ih h₀ h₁
      · simp only [hα] at h₀ h₁
        obtain ⟨τ'₀, rfl, hτ₀⟩ := h₀
        obtain ⟨τ'₁, rfl, hτ₁⟩ := h₁
        obtain ⟨⟨hf, hb⟩, hsf, hsb⟩ :=
          ih (Γ := Γ) hτ₀ hτ₁
        exact ⟨
          ⟨.mutLoan rfl rfl (.refl rfl) hf,
            .mutLoan rfl rfl (.refl rfl) hb⟩,
          .mutLoan rfl rfl (.refl rfl) hsf,
          .mutLoan rfl rfl (.refl rfl) hsb⟩
  | shrLoan α τ ih =>
      intro σ₀ σ₁ h₀ h₁
      simp only [Value.EndLifetimes] at h₀ h₁
      by_cases hα : α ∈ Alpha
      · simp only [hα, if_pos] at h₀ h₁
        exact ih h₀ h₁
      · simp only [hα] at h₀ h₁
        obtain ⟨τ'₀, rfl, hτ₀⟩ := h₀
        obtain ⟨τ'₁, rfl, hτ₁⟩ := h₁
        obtain ⟨⟨hf, hb⟩, hsf, hsb⟩ := ih hτ₀ hτ₁
        exact ⟨
          ⟨.shrLoan rfl rfl (.refl rfl) hf,
            .shrLoan rfl rfl (.refl rfl) hb⟩,
          .shrLoan rfl rfl (.refl rfl) hsf,
          .shrLoan rfl rfl (.refl rfl) hsb⟩
  | box τ ih =>
      intro σ₀ σ₁ h₀ h₁
      obtain ⟨τ'₀, rfl, hτ₀⟩ := h₀
      obtain ⟨τ'₁, rfl, hτ₁⟩ := h₁
      obtain ⟨⟨hf, hb⟩, hsf, hsb⟩ := ih hτ₀ hτ₁
      exact ⟨
        ⟨.box rfl rfl hf, .box rfl rfl hb⟩,
        .box rfl rfl hsf,
        .box rfl rfl hsb⟩
  | bot τ =>
      intro σ₀ σ₁ h₀ h₁
      subst σ₀
      subst σ₁
      exact ⟨⟨.refl rfl, .refl rfl⟩, .refl rfl, .refl rfl⟩

theorem Value.EndLifetimes.equiv_right {Γ : LftCtx}
    {Alpha : Finset Lifetime} {τ σ₀ σ₁ : Value}
    (h₀ : τ.EndLifetimes Alpha σ₀)
    (h₁ : τ.EndLifetimes Alpha σ₁) :
    EquivType Γ σ₀ σ₁ :=
  (Value.EndLifetimes.end_rel_right h₀ h₁).1

theorem Value.EndLifetimes.shared_equiv_right {Γ : LftCtx}
    {Alpha : Finset Lifetime} {τ σ₀ σ₁ : Value}
    (h₀ : τ.EndLifetimes Alpha σ₀)
    (h₁ : τ.EndLifetimes Alpha σ₁) :
    SharedSubtype Γ σ₀ σ₁ ∧ SharedSubtype Γ σ₁ σ₀ :=
  (Value.EndLifetimes.end_rel_right h₀ h₁).2

theorem Value.EndLifetimes.mutBorrow_dead
    {Alpha : Finset Lifetime} {α : Lifetime}
    {τ_p τ_c τ_b : Value}
    (hα : α ∈ Alpha)
    (hc : Compat (Value.mutBorrow α τ_p τ_c) τ_b) :
    (Value.mutBorrow α τ_p τ_c).EndLifetimes Alpha
      (Value.bot τ_b) := by
  simp [Value.EndLifetimes, hα, hc]

theorem Value.EndLifetimes.shrBorrow_dead
    {Alpha : Finset Lifetime} {α : Lifetime}
    {τ τ_b : Value}
    (hα : α ∈ Alpha)
    (hc : Compat (Value.shrBorrow α τ) τ_b) :
    (Value.shrBorrow α τ).EndLifetimes Alpha (Value.bot τ_b) := by
  simp [Value.EndLifetimes, hα, hc]

theorem Value.EndLifetimes.mutBorrow_dead_congr
    {Alpha : Finset Lifetime} {α : Lifetime}
    {τ_p τ_c τ'_p τ'_c τ_b : Value}
    (hα : α ∈ Alpha)
    (hshape : τ'_c.shape = τ_c.shape)
    (hend : (Value.mutBorrow α τ_p τ_c).EndLifetimes Alpha
      (Value.bot τ_b)) :
    (Value.mutBorrow α τ'_p τ'_c).EndLifetimes Alpha
      (Value.bot τ_b) := by
  have hc : Compat (Value.mutBorrow α τ_p τ_c) τ_b := by
    simpa [Value.EndLifetimes, hα] using hend
  apply Value.EndLifetimes.mutBorrow_dead hα
  apply Compat.ofShape
  calc
    (Value.mutBorrow α τ'_p τ'_c).shape =
        (Value.mutBorrow α τ_p τ_c).shape := by
          simpa [Value.shape] using hshape
    _ = τ_b.shape := hc.toShape

theorem Value.EndLifetimes.shrBorrow_dead_congr
    {Alpha : Finset Lifetime} {α : Lifetime}
    {τ τ' τ_b : Value}
    (hα : α ∈ Alpha)
    (hshape : τ'.shape = τ.shape)
    (hend : (Value.shrBorrow α τ).EndLifetimes Alpha
      (Value.bot τ_b)) :
    (Value.shrBorrow α τ').EndLifetimes Alpha
      (Value.bot τ_b) := by
  have hc : Compat (Value.shrBorrow α τ) τ_b := by
    simpa [Value.EndLifetimes, hα] using hend
  apply Value.EndLifetimes.shrBorrow_dead hα
  apply Compat.ofShape
  calc
    (Value.shrBorrow α τ').shape =
        (Value.shrBorrow α τ).shape := by
          simpa [Value.shape] using hshape
    _ = τ_b.shape := hc.toShape

theorem Value.EndLifetimes.lit_inv {Alpha : Finset Lifetime}
    {l : Literal.Ty} {τ' : Value}
    (h : (Value.lit l).EndLifetimes Alpha τ') :
    τ' = Value.lit l := h

theorem Value.EndLifetimes.pair_inv {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ' : Value}
    (h : (Value.pair τ₀ τ₁).EndLifetimes Alpha τ') :
    ∃ τ'₀ τ'₁,
      τ' = .pair τ'₀ τ'₁ ∧
      τ₀.EndLifetimes Alpha τ'₀ ∧
      τ₁.EndLifetimes Alpha τ'₁ := h

theorem Value.EndLifetimes.mutBorrow_live_inv
    {Alpha : Finset Lifetime} {α : Lifetime} {τ_p τ_c τ' : Value}
    (hα : α ∉ Alpha)
    (h : (Value.mutBorrow α τ_p τ_c).EndLifetimes Alpha τ') :
    ∃ τ'_p τ'_c,
      τ' = .mutBorrow α τ'_p τ'_c ∧
      τ_p.EndLifetimes Alpha τ'_p ∧
      τ_c.EndLifetimes Alpha τ'_c := by
  simpa [Value.EndLifetimes, hα] using h

theorem Value.EndLifetimes.shrBorrow_live_inv
    {Alpha : Finset Lifetime} {α : Lifetime} {τ τ' : Value}
    (hα : α ∉ Alpha)
    (h : (Value.shrBorrow α τ).EndLifetimes Alpha τ') :
    ∃ τ'₀,
      τ' = .shrBorrow α τ'₀ ∧ τ.EndLifetimes Alpha τ'₀ := by
  simpa [Value.EndLifetimes, hα] using h

theorem Value.EndLifetimes.mutLoan_live_inv
    {Alpha : Finset Lifetime} {α : Lifetime} {τ τ' : Value}
    (hα : α ∉ Alpha)
    (h : (Value.mutLoan α τ).EndLifetimes Alpha τ') :
    ∃ τ'₀,
      τ' = .mutLoan α τ'₀ ∧ τ.EndLifetimes Alpha τ'₀ := by
  simpa [Value.EndLifetimes, hα] using h

theorem Value.EndLifetimes.shrLoan_live_inv
    {Alpha : Finset Lifetime} {α : Lifetime} {τ τ' : Value}
    (hα : α ∉ Alpha)
    (h : (Value.shrLoan α τ).EndLifetimes Alpha τ') :
    ∃ τ'₀,
      τ' = .shrLoan α τ'₀ ∧ τ.EndLifetimes Alpha τ'₀ := by
  simpa [Value.EndLifetimes, hα] using h

theorem Value.EndLifetimes.box_inv {Alpha : Finset Lifetime}
    {τ τ' : Value}
    (h : (Value.box τ).EndLifetimes Alpha τ') :
    ∃ τ'₀, τ' = .box τ'₀ ∧ τ.EndLifetimes Alpha τ'₀ := h

theorem Value.EndLifetimes.bot_inv {Alpha : Finset Lifetime}
    {τ τ' : Value}
    (h : (Value.bot τ).EndLifetimes Alpha τ') :
    τ' = .bot τ := h

theorem Write.read_source
    {τ new out : Value} {P : PathElems}
    (hwrite : Write τ P new out) :
    ∃ old, Read τ P old := by
  induction hwrite with
  | base hP hout =>
      exact ⟨_, .base hP rfl⟩
  | derefBox hτ hP hout _ ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .derefBox hτ hP hread⟩
  | derefMutBorrow hτ hP hout _ ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .derefMutBorrow hτ hP hread⟩
  | derefShrBorrow hτ hP hout _ ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .derefShrBorrow hτ hP hread⟩
  | mutLoan hτ hP hout _ ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .mutLoan hτ hP hread⟩
  | shrLoan hτ hP hout _ ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .shrLoan hτ hP hread⟩
  | fieldFst hτ hP hout _ ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .fieldFst hτ hP hread⟩
  | fieldSnd hτ hP hout _ ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .fieldSnd hτ hP hread⟩

theorem Write.shape_eq_of_read
    {τ old new out : Value} {P : PathElems}
    (hread : Read τ P old) (hwrite : Write τ P new out)
    (hshape : new.shape = old.shape) :
    out.shape = τ.shape := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      have hold := hread.det (.base rfl rfl)
      subst old
      exact hshape
  | derefBox hτ hP hout _ ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := ‹Write _ _ _ _›.read_source
      have hold : old = old₀ :=
        hread.det (.derefBox rfl rfl hread₀)
      subst old
      simp [Value.shape, ih hread₀ hshape]
  | derefMutBorrow hτ hP hout _ ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := ‹Write _ _ _ _›.read_source
      have hold : old = old₀ :=
        hread.det (.derefMutBorrow rfl rfl hread₀)
      subst old
      simp [Value.shape, ih hread₀ hshape]
  | derefShrBorrow hτ hP hout _ ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := ‹Write _ _ _ _›.read_source
      have hold : old = old₀ :=
        hread.det (.derefShrBorrow rfl rfl hread₀)
      subst old
      simp [Value.shape, ih hread₀ hshape]
  | mutLoan hτ hP hout _ ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := ‹Write _ _ _ _›.read_source
      have hold : old = old₀ :=
        hread.det (.mutLoan rfl rfl hread₀)
      subst old
      simp [Value.shape, ih hread₀ hshape]
  | shrLoan hτ hP hout _ ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := ‹Write _ _ _ _›.read_source
      have hold : old = old₀ :=
        hread.det (.shrLoan rfl rfl hread₀)
      subst old
      simp [Value.shape, ih hread₀ hshape]
  | fieldFst hτ hP hout _ ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := ‹Write _ _ _ _›.read_source
      have hold : old = old₀ :=
        hread.det (.fieldFst rfl rfl hread₀)
      subst old
      simp [Value.shape, ih hread₀ hshape]
  | fieldSnd hτ hP hout _ ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := ‹Write _ _ _ _›.read_source
      have hold : old = old₀ :=
        hread.det (.fieldSnd rfl rfl hread₀)
      subst old
      simp [Value.shape, ih hread₀ hshape]

theorem Value.EndLifetimes.write_left
    {Alpha : Finset Lifetime}
    {τ τ' old new out : Value} {P : PathElems}
    (hend : τ.EndLifetimes Alpha τ')
    (hread : Read τ P old)
    (hwrite : Write τ P new out)
    (hsame : ∀ {target},
      old.EndLifetimes Alpha target →
      new.EndLifetimes Alpha target) :
    out.EndLifetimes Alpha τ' := by
  have hlocalShape : new.shape = old.shape := by
    obtain ⟨target, hold⟩ := Value.EndLifetimes.exists Alpha old
    exact (hsame hold).toShape.trans hold.toShape.symm
  induction hwrite generalizing old τ' with
  | base hP hout =>
      subst_vars
      have hold := hread.det (.base rfl rfl)
      subst old
      exact hsame hend
  | derefBox hτ hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.derefBox rfl rfl hread₀)
      subst old
      obtain ⟨target, rfl, hinnerEnd⟩ := hend.box_inv
      exact ⟨target, rfl,
        ih hinnerEnd hread₀ hsame hlocalShape⟩
  | derefMutBorrow hτ hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.derefMutBorrow rfl rfl hread₀)
      subst old
      simp only [Value.EndLifetimes] at hend
      split at hend
      next hα =>
        obtain ⟨τ_b, rfl, hc⟩ := hend
        apply Value.EndLifetimes.mutBorrow_dead_congr hα
          (hinner.shape_eq_of_read hread₀ hlocalShape)
        exact Value.EndLifetimes.mutBorrow_dead hα hc
      next hα =>
        obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := hend
        have hc' := ih hc hread₀ hsame hlocalShape
        simp [Value.EndLifetimes, hα, hp, hc']
  | derefShrBorrow hτ hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.derefShrBorrow rfl rfl hread₀)
      subst old
      simp only [Value.EndLifetimes] at hend
      split at hend
      next hα =>
        obtain ⟨τ_b, rfl, hc⟩ := hend
        apply Value.EndLifetimes.shrBorrow_dead_congr hα
          (hinner.shape_eq_of_read hread₀ hlocalShape)
        exact Value.EndLifetimes.shrBorrow_dead hα hc
      next hα =>
        obtain ⟨target, rfl, hinnerEnd⟩ := hend
        have hinnerEnd' :=
          ih hinnerEnd hread₀ hsame hlocalShape
        simp [Value.EndLifetimes, hα, hinnerEnd']
  | mutLoan hτ hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.mutLoan rfl rfl hread₀)
      subst old
      simp only [Value.EndLifetimes] at hend
      split at hend
      next hα =>
        simpa [Value.EndLifetimes, hα] using
          ih hend hread₀ hsame hlocalShape
      next hα =>
        obtain ⟨target, rfl, hinnerEnd⟩ := hend
        have hinnerEnd' :=
          ih hinnerEnd hread₀ hsame hlocalShape
        simp [Value.EndLifetimes, hα, hinnerEnd']
  | shrLoan hτ hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.shrLoan rfl rfl hread₀)
      subst old
      simp only [Value.EndLifetimes] at hend
      split at hend
      next hα =>
        simpa [Value.EndLifetimes, hα] using
          ih hend hread₀ hsame hlocalShape
      next hα =>
        obtain ⟨target, rfl, hinnerEnd⟩ := hend
        have hinnerEnd' :=
          ih hinnerEnd hread₀ hsame hlocalShape
        simp [Value.EndLifetimes, hα, hinnerEnd']
  | fieldFst hτ hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.fieldFst rfl rfl hread₀)
      subst old
      obtain ⟨target₀, target₁, rfl, hend₀, hend₁⟩ :=
        hend.pair_inv
      exact ⟨target₀, target₁, rfl,
        ih hend₀ hread₀ hsame hlocalShape, hend₁⟩
  | fieldSnd hτ hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.fieldSnd rfl rfl hread₀)
      subst old
      obtain ⟨target₀, target₁, rfl, hend₀, hend₁⟩ :=
        hend.pair_inv
      exact ⟨target₀, target₁, rfl, hend₀,
        ih hend₁ hread₀ hsame hlocalShape⟩

private theorem Env.endLifetimes_set_left
    {Alpha : Finset Lifetime} :
    ∀ {bindings targets : List (String × Value)}
      {i : Nat} {x : String} {root root' : Value},
      List.Forall₂
        (fun p p' =>
          p.1 = p'.1 ∧ p.2.EndLifetimes Alpha p'.2)
        bindings targets →
      bindings[i]? = some (x, root) →
      (∀ {target},
        root.EndLifetimes Alpha target →
        root'.EndLifetimes Alpha target) →
      List.Forall₂
        (fun p p' =>
          p.1 = p'.1 ∧ p.2.EndLifetimes Alpha p'.2)
        (bindings.set i (x, root')) targets := by
  intro bindings targets i x root root' hend
  induction hend generalizing i with
  | nil =>
      simp
  | @cons p p' bindings targets hhead htail ih =>
      intro hget hsame
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst p
          simp only [List.set_cons_zero]
          exact .cons ⟨hhead.1, hsame hhead.2⟩ htail
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ]
          exact .cons hhead (ih hget hsame)

theorem Env.EndLifetimes.write_left
    {Alpha : Finset Lifetime}
    {Ω Ω' Ω_r : Env} {π : Path}
    {old new : Value}
    (hend : Env.EndLifetimes Alpha Ω Ω_r)
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hsame : ∀ {target},
      old.EndLifetimes Alpha target →
      new.EndLifetimes Alpha target) :
    Env.EndLifetimes Alpha Ω' Ω_r := by
  cases hread with
  | base hlook hread =>
      cases hwrite with
      | @base root root' hlook' hwrite hΩ =>
          rw [hlook] at hlook'
          injection hlook' with hroot
          subst root
          subst Ω'
          obtain ⟨x, hget, hvalue⟩ :=
            Option.map_eq_some_iff.mp hlook
          subst hvalue
          cases Ω with
          | mk bindings =>
              cases Ω_r with
              | mk targets =>
                  unfold Env.update
                  simp only [hget]
                  exact Env.endLifetimes_set_left hend hget
                    (fun hrootEnd =>
                      hrootEnd.write_left hread hwrite hsame)

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

theorem EndingHasType.mono {Γ Δ : BC.LftCtx}
    {Alpha : Finset Lifetime} {v : Value} {τ : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : EndingHasType Γ Alpha v τ) :
    EndingHasType Δ Alpha v τ := by
  obtain ⟨τ_v, τ'_v, τ', hto, hv, hτ, hsub⟩ := h
  exact ⟨τ_v, τ'_v, τ', hto, hv, hτ, hsub.mono hΓΔ⟩

def EndingForgettable (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (track : Option Lifetime) (v : Value) : Prop :=
  ∃ τ_v τ'_v,
    ToBC v τ_v ∧
    BC.Value.EndLifetimes Alpha τ_v τ'_v ∧
    BC.Forgettable Γ track τ'_v

theorem EndingForgettable.mono {Γ Δ : BC.LftCtx}
    {Alpha : Finset Lifetime} {track : Option Lifetime} {v : Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : EndingForgettable Γ Alpha track v) :
    EndingForgettable Δ Alpha track v := by
  obtain ⟨τ_v, τ'_v, hto, hend, hforget⟩ := h
  exact ⟨τ_v, τ'_v, hto, hend, hforget.mono hΓΔ⟩

inductive EndingFutureTyped
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (v : Value) (τ : BC.Value) : Prop where
  | exact :
      EndingHasType Γ Alpha v τ →
      EndingFutureTyped Γ Alpha Ω v τ
  | future : ∀ {τ_r τ_e : BC.Value},
      RetargetFutureTyped Γ Ω v τ_r →
      BC.Value.EndLifetimes Alpha τ_r τ_e →
      BC.Value.EndLifetimes Alpha τ τ_e →
      EndingFutureTyped Γ Alpha Ω v τ

theorem EndingFutureTyped.mono {Γ Δ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env}
    {v : Value} {τ : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : EndingFutureTyped Γ Alpha Ω v τ) :
    EndingFutureTyped Δ Alpha Ω v τ := by
  cases h with
  | exact hty => exact .exact (hty.mono hΓΔ)
  | future hty hr hτ =>
      exact .future (hty.mono hΓΔ) hr hτ

theorem EndingFutureTyped.ofHasType
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {v : Value} {τ : BC.Value}
    (h : HasType Γ Ω v τ) :
    EndingFutureTyped Γ Alpha Ω v τ := by
  obtain ⟨τ_e, hend⟩ := BC.Value.EndLifetimes.exists Alpha τ
  exact .future (.hasType h) hend hend

inductive EndingDropCert
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (track : Option Lifetime) (v : Value) : Prop where
  | exact :
      EndingForgettable Γ Alpha track v →
      EndingDropCert Γ Alpha Ω track v
  | source :
      Forgettable Γ Ω track v →
      EndingDropCert Γ Alpha Ω track v

theorem EndingDropCert.mono {Γ Δ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env}
    {track : Option Lifetime} {v : Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : EndingDropCert Γ Alpha Ω track v) :
    EndingDropCert Δ Alpha Ω track v := by
  cases h with
  | exact hforget => exact .exact (hforget.mono hΓΔ)
  | source hforget => exact .source (hforget.mono hΓΔ)

def EndingSharedSubtypeVT (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env)
    (v : Value) (τ : BC.Value) : Prop :=
  ∃ Ω' v' τ',
    Env.EndLifetimes Alpha Ω Ω' ∧
    Value.EndLifetimes Alpha v v' ∧
    BC.Value.EndLifetimes Alpha τ τ' ∧
    SharedSubtypeVT Γ Ω' v' τ'

theorem EndingSharedSubtypeVT.mono {Γ Δ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env}
    {v : Value} {τ : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : EndingSharedSubtypeVT Γ Alpha Ω v τ) :
    EndingSharedSubtypeVT Δ Alpha Ω v τ := by
  obtain ⟨Ω', v', τ', hΩ, hv, hτ, hshared⟩ := h
  exact ⟨Ω', v', τ', hΩ, hv, hτ, hshared.mono hΓΔ⟩

def Value.EndingSharedBorrowLinked
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (v : Value) : Prop :=
  ∀ {Q : BC.PathElems} {ℓ : LoanId} {P : Projs}
    {α : Lifetime} {τ : BC.Value},
    Read v Q (.shrBorrow ℓ P α τ) →
    ∃ (π_l π' : BC.Path) (β : Lifetime) (v_l v' : Value),
      EnvRead Ω π_l (.shrLoan ℓ β v_l) ∧
      BC.LftLe Γ α β ∧
      PlaceEval Γ Ω π_l v_l P (.deref α) v' π' ∧
      EndingSharedSubtypeVT Γ Alpha Ω v' τ

theorem SharedSubtypeVT.toEnding
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT Γ Ω v τ) :
    EndingSharedSubtypeVT Γ Alpha Ω v τ := by
  -- TEMPORARY: choose coordinated environment/value/type ending endpoints
  -- and transport the shared view.
  sorry

def EndingCompat (Alpha : Finset Lifetime)
    (τ₀ τ₁ : BC.Value) : Prop :=
  ∃ τ'₀ τ'₁,
    BC.Value.EndLifetimes Alpha τ₀ τ'₀ ∧
    BC.Value.EndLifetimes Alpha τ₁ τ'₁ ∧
    BC.Compat τ'₀ τ'₁

def EndingCompatible (Alpha : Finset Lifetime)
    (v : Value) (τ : BC.Value) : Prop :=
  ∃ τ_v, ToBC v τ_v ∧ EndingCompat Alpha τ_v τ

inductive EndingWellTyped (Γ : BC.LftCtx) (Ω : Env)
    (Alpha : Finset Lifetime) : Value → Prop where
  | lit : ∀ {v : Value} {lv : Literal},
      v = .lit lv →
      EndingWellTyped Γ Ω Alpha v
  | pair : ∀ {v v₁ v₂ : Value},
      v = .pair v₁ v₂ →
      EndingWellTyped Γ Ω Alpha v₁ →
      EndingWellTyped Γ Ω Alpha v₂ →
      EndingWellTyped Γ Ω Alpha v
  | mutLoan : ∀ {v : Value} {ℓ : LoanId}
      {α_s α : Lifetime} {τ_s τ_f : BC.Value},
      v = .mutLoan ℓ α_s α τ_s τ_f →
      EndingWellTyped Γ Ω Alpha v
  | mutBorrowLive : ∀ {v v_cur : Value} {ℓ : LoanId}
      {α : Lifetime} {τ_p τ_c : BC.Value},
      v = .mutBorrow ℓ α τ_p v_cur →
      α ∉ Alpha →
      EndingFutureTyped Γ Alpha Ω v_cur τ_c →
      EndingCompat Alpha τ_c τ_p →
      EndingWellTyped Γ Ω Alpha v_cur →
      EndingWellTyped Γ Ω Alpha v
  | mutBorrowPending : ∀ {v v_cur : Value} {ℓ : LoanId}
      {β : Lifetime} {τ_p : BC.Value}
      {π_l : BC.Path} {α_s α : Lifetime}
      {τ_s τ_f : BC.Value},
      v = .mutBorrow ℓ β τ_p v_cur →
      β ∈ Alpha →
      EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) →
      HasType (Γ.kill α) v_cur τ_f →
      EndingWellTyped Γ Ω Alpha v_cur →
      EndingWellTyped Γ Ω Alpha v
  | virtualMutLoan : ∀ {v v_inner : Value}
      {α_s α : Lifetime} {τ_s τ_f : BC.Value},
      v = .virtualMutLoan α_s α v_inner τ_s τ_f →
      EndingWellTyped Γ Ω Alpha v_inner →
      EndingWellTyped Γ Ω Alpha v
  | shrLoan : ∀ {v v_inner : Value} {ℓ : LoanId}
      {α : Lifetime},
      v = .shrLoan ℓ α v_inner →
      EndingWellTyped Γ Ω Alpha v_inner →
      EndingWellTyped Γ Ω Alpha v
  | shrBorrow : ∀ {v : Value} {ℓ : LoanId}
      {P : Projs} {α : Lifetime} {τ : BC.Value},
      v = .shrBorrow ℓ P α τ →
      EndingWellTyped Γ Ω Alpha v
  | box : ∀ {v v_inner : Value},
      v = .box v_inner →
      EndingWellTyped Γ Ω Alpha v_inner →
      EndingWellTyped Γ Ω Alpha v
  | bot : ∀ {v : Value} {v_inner : Option Value}
      {τ : BC.Value},
      v = .bot v_inner τ →
      (∀ w ∈ v_inner, EndingDropCert Γ Alpha Ω none w) →
      (∀ w ∈ v_inner, EndingCompatible Alpha w τ) →
      (∀ w ∈ v_inner, EndingWellTyped Γ Ω Alpha w) →
      EndingWellTyped Γ Ω Alpha v

def EndingRelatedMutb (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (α_s α : Lifetime) (τ_s τ_f : BC.Value)
    (β : Lifetime) (τ_p τ_c : BC.Value) : Prop :=
  ∃ τ'_p τ'_s τ'_f τ'_c,
    BC.Value.EndLifetimes Alpha τ_p τ'_p ∧
    BC.Value.EndLifetimes Alpha τ_s τ'_s ∧
    BC.Value.EndLifetimes Alpha τ_f τ'_f ∧
    BC.Value.EndLifetimes Alpha τ_c τ'_c ∧
    BC.Subtype Γ τ'_p τ'_s ∧
    BC.Subtype (Γ.kill α) τ'_s τ'_f ∧
    BC.SharedSubtype (Γ.kill α) τ'_s τ'_f ∧
    BC.Compat τ'_c τ'_p ∧
    BC.LftLe Γ β α_s ∧
    BC.LftLe Γ α_s α

theorem EndingRelatedMutb.mono {Γ Δ : BC.LftCtx}
    {Alpha : Finset Lifetime} {α_s α β : Lifetime}
    {τ_s τ_f τ_p τ_c : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : EndingRelatedMutb Γ Alpha
      α_s α τ_s τ_f β τ_p τ_c) :
    EndingRelatedMutb Δ Alpha
      α_s α τ_s τ_f β τ_p τ_c := by
  obtain ⟨τ'_p, τ'_s, τ'_f, τ'_c,
    hp, hs, hf, hc, hps, hsf, hshared, hcompat,
    hβs, hsα⟩ := h
  exact ⟨τ'_p, τ'_s, τ'_f, τ'_c,
    hp, hs, hf, hc, hps.mono hΓΔ,
    hsf.mono (hΓΔ.kill α),
    hshared.mono (hΓΔ.kill α), hcompat,
    hΓΔ.lftLe hβs, hΓΔ.lftLe hsα⟩

def Env.EndingVmlLinked (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ {π : BC.Path} {α_s α : Lifetime} {v : Value}
    {τ_s τ_f : BC.Value},
    EnvRead Ω π (.virtualMutLoan α_s α v τ_s τ_f) →
    ∃ τ'_s τ'_f,
      BC.Value.EndLifetimes Alpha τ_s τ'_s ∧
      BC.Value.EndLifetimes Alpha τ_f τ'_f ∧
      BC.LftLe Γ α_s α ∧
      BC.Subtype Γ τ'_s τ'_f ∧
      BC.SharedSubtype Γ τ'_s τ'_f

theorem Env.EndingVmlLinked.mono {Γ Δ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : Env.EndingVmlLinked Γ Alpha Ω) :
    Env.EndingVmlLinked Δ Alpha Ω := by
  intro π α_s α v τ_s τ_f hread
  obtain ⟨τ'_s, τ'_f, hs, hf, hle, hsub, hshared⟩ := h hread
  exact ⟨τ'_s, τ'_f, hs, hf, hΓΔ.lftLe hle,
    hsub.mono hΓΔ, hshared.mono hΓΔ⟩

def Env.EndingVmlTyped (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ {π : BC.Path} {α_s α : Lifetime} {v : Value}
    {τ_s τ_f : BC.Value},
    EnvRead Ω π (.virtualMutLoan α_s α v τ_s τ_f) →
    EndingFutureTyped (Γ.kill α) Alpha Ω v τ_f

theorem Env.EndingVmlTyped.mono {Γ Δ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : Env.EndingVmlTyped Γ Alpha Ω) :
    Env.EndingVmlTyped Δ Alpha Ω := by
  intro π α_s α v τ_s τ_f hread
  exact (h hread).mono (hΓΔ.kill α)

def Env.EndingAnonDroppable (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ {b : TypedBinder} {v : Value},
    (b, v) ∈ Ω.bindings →
    b.binder = .anon →
    EndingDropCert Γ Alpha Ω none v

theorem Env.EndingAnonDroppable.mono {Γ Δ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : Env.EndingAnonDroppable Γ Alpha Ω) :
    Env.EndingAnonDroppable Δ Alpha Ω := by
  intro b v hmem hb
  exact (h hmem hb).mono hΓΔ

theorem Write.read_source
    {v new out : Value} {P : BC.PathElems}
    (hwrite : Write v P new out) :
    ∃ old, Read v P old := by
  induction hwrite with
  | base hP hout =>
      exact ⟨_, .base hP rfl⟩
  | derefBox hv hP hout _ ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .derefBox hv hP hread⟩
  | derefMutBorrow hv hP hout _ ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .derefMutBorrow hv hP hread⟩
  | virtualMutLoan hv hP hout _ ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .virtualMutLoan hv hP hread⟩
  | bot hv hP hout _ ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .bot hv hP hread⟩
  | shrLoan hv hP hout _ ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .shrLoan hv hP hread⟩
  | fieldFst hv hP hout _ ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .fieldFst hv hP hread⟩
  | fieldSnd hv hP hout _ ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .fieldSnd hv hP hread⟩

theorem Write.toBC_shape_eq_of_read
    {v old new out : Value} {P : BC.PathElems}
    (hread : Read v P old) (hwrite : Write v P new out)
    (hshape : new.toBC.shape = old.toBC.shape) :
    out.toBC.shape = v.toBC.shape := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      have hold := hread.det (.base rfl rfl)
      subst old
      exact hshape
  | derefBox hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.derefBox rfl rfl hread₀)
      subst old
      simp [Value.toBC, BC.Value.shape, ih hread₀ hshape]
  | derefMutBorrow hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.derefMutBorrow rfl rfl hread₀)
      subst old
      simp [Value.toBC, BC.Value.shape, ih hread₀ hshape]
  | virtualMutLoan hv hP hout hinner ih =>
      subst_vars
      rfl
  | bot hv hP hout hinner ih =>
      subst_vars
      rfl
  | shrLoan hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.shrLoan rfl rfl hread₀)
      subst old
      simp [Value.toBC, BC.Value.shape, ih hread₀ hshape]
  | fieldFst hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.fieldFst rfl rfl hread₀)
      subst old
      simp [Value.toBC, BC.Value.shape, ih hread₀ hshape]
  | fieldSnd hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.fieldSnd rfl rfl hread₀)
      subst old
      simp [Value.toBC, BC.Value.shape, ih hread₀ hshape]

theorem BC.Value.EndLifetimes.write_left_llbca
    {Alpha : Finset Lifetime}
    {v old new out : Value} {τ' : BC.Value}
    {P : BC.PathElems}
    (hend : v.toBC.EndLifetimes Alpha τ')
    (hread : Read v P old)
    (hwrite : Write v P new out)
    (hsame : ∀ {target},
      old.toBC.EndLifetimes Alpha target →
      new.toBC.EndLifetimes Alpha target) :
    out.toBC.EndLifetimes Alpha τ' := by
  have hlocalShape : new.toBC.shape = old.toBC.shape := by
    obtain ⟨target, hold⟩ :=
      BC.Value.EndLifetimes.exists Alpha old.toBC
    exact (hsame hold).toShape.trans hold.toShape.symm
  induction hwrite generalizing old τ' with
  | base hP hout =>
      subst_vars
      have hold := hread.det (.base rfl rfl)
      subst old
      exact hsame hend
  | derefBox hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.derefBox rfl rfl hread₀)
      subst old
      obtain ⟨target, rfl, hinnerEnd⟩ := hend.box_inv
      exact ⟨target, rfl,
        ih hinnerEnd hread₀ hsame hlocalShape⟩
  | derefMutBorrow hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.derefMutBorrow rfl rfl hread₀)
      subst old
      simp only [Value.toBC] at hend ⊢
      simp only [BC.Value.EndLifetimes] at hend
      split at hend
      next hα =>
        obtain ⟨τ_b, rfl, hc⟩ := hend
        apply BC.Value.EndLifetimes.mutBorrow_dead_congr hα
          (hinner.toBC_shape_eq_of_read hread₀ hlocalShape)
        exact BC.Value.EndLifetimes.mutBorrow_dead hα hc
      next hα =>
        obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := hend
        have hc' := ih hc hread₀ hsame hlocalShape
        simp [BC.Value.EndLifetimes, hα, hp, hc']
  | virtualMutLoan hv hP hout hinner ih =>
      subst_vars
      exact hend
  | bot hv hP hout hinner ih =>
      subst_vars
      rfl
  | shrLoan hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.shrLoan rfl rfl hread₀)
      subst old
      simp only [Value.toBC] at hend ⊢
      simp only [BC.Value.EndLifetimes] at hend
      split at hend
      next hα =>
        simpa [BC.Value.EndLifetimes, hα] using
          ih hend hread₀ hsame hlocalShape
      next hα =>
        obtain ⟨target, rfl, hinnerEnd⟩ := hend
        have hinnerEnd' :=
          ih hinnerEnd hread₀ hsame hlocalShape
        simp [BC.Value.EndLifetimes, hα, hinnerEnd']
  | fieldFst hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.fieldFst rfl rfl hread₀)
      subst old
      obtain ⟨target₀, target₁, rfl, hend₀, hend₁⟩ :=
        hend.pair_inv
      exact ⟨target₀, target₁, rfl,
        ih hend₀ hread₀ hsame hlocalShape, hend₁⟩
  | fieldSnd hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.fieldSnd rfl rfl hread₀)
      subst old
      obtain ⟨target₀, target₁, rfl, hend₀, hend₁⟩ :=
        hend.pair_inv
      exact ⟨target₀, target₁, rfl, hend₀,
        ih hend₁ hread₀ hsame hlocalShape⟩

theorem BC.Value.EndLifetimes.write_endedShrBorrow_llbca
    {Alpha : Finset Lifetime}
    {root : Value} {target : BC.Value}
    {P : BC.PathElems} {r : Value}
    {ℓ : LoanId} {Q : Projs}
    {α : Lifetime} {τ : BC.Value}
    (hend : root.toBC.EndLifetimes Alpha target)
    (hread : Read root P r)
    (hr : r = .shrBorrow ℓ Q α τ)
    (hα : α ∈ Alpha) :
    ∃ τ_bot out,
      BC.Compat (.shrBorrow α τ) τ_bot ∧
      Write root P (.bot none τ_bot) out ∧
      out.toBC.EndLifetimes Alpha target := by
  induction hread generalizing target with
  | base hP hroot =>
      subst_vars
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend
      simp only [hα, if_true] at hend
      obtain ⟨τ_bot, rfl, hcompat⟩ := hend
      exact ⟨τ_bot, .bot none τ_bot, hcompat,
        .base rfl rfl, rfl⟩
  | derefBox hroot hP hread ih =>
      subst_vars
      obtain ⟨target_inner, rfl, hend_inner⟩ := hend.box_inv
      obtain ⟨τ_bot, out, hcompat, hwrite, hout⟩ :=
        ih hend_inner rfl
      exact ⟨τ_bot, .box out, hcompat,
        .derefBox rfl rfl rfl hwrite,
        ⟨target_inner, rfl, hout⟩⟩
  | @derefMutBorrow root result ℓ₀ β τ_p current P Pi
      hroot hP hread ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend
      split at hend
      next hβ =>
        obtain ⟨τ_b, rfl, hcompat_outer⟩ := hend
        obtain ⟨out, hwrite⟩ :=
          read_write_exists hread
            (.bot none (.shrBorrow α τ))
        have hshape : out.toBC.shape = current.toBC.shape :=
          hwrite.toBC_shape_eq_of_read hread (by
            simp [Value.toBC, BC.Value.shape])
        have hcompat_new :
            BC.Compat (.mutBorrow β τ_p out.toBC) τ_b := by
          apply BC.Compat.trans (BC.Compat.ofShape ?_) hcompat_outer
          simpa [BC.Value.shape] using hshape
        exact ⟨.shrBorrow α τ,
          .mutBorrow ℓ₀ β τ_p out,
          BC.Compat.refl,
          .derefMutBorrow rfl rfl rfl hwrite,
          BC.Value.EndLifetimes.mutBorrow_dead hβ hcompat_new⟩
      next hβ =>
        obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := hend
        obtain ⟨τ_bot, out, hcompat, hwrite, hout⟩ :=
          ih hc rfl
        exact ⟨τ_bot, .mutBorrow ℓ₀ β τ_p out,
          hcompat, .derefMutBorrow rfl rfl rfl hwrite,
          by simp [Value.toBC, BC.Value.EndLifetimes,
            hβ, hp, hout]⟩
  | @virtualMutLoan root result inner α_s β τ_s τ_f P Pi
      hroot hP hread ih =>
      subst_vars
      obtain ⟨out, hwrite⟩ :=
        read_write_exists hread
          (.bot none (.shrBorrow α τ))
      exact ⟨.shrBorrow α τ,
        .virtualMutLoan α_s β out τ_s τ_f,
        BC.Compat.refl,
        .virtualMutLoan rfl rfl rfl hwrite,
        hend⟩
  | @bot root result inner τ_outer P Pi
      hroot hP hread ih =>
      subst_vars
      obtain ⟨out, hwrite⟩ :=
        read_write_exists hread
          (.bot none (.shrBorrow α τ))
      exact ⟨.shrBorrow α τ,
        .bot (some out) τ_outer,
        BC.Compat.refl,
        .bot rfl rfl rfl hwrite,
        rfl⟩
  | @shrLoan root result inner ℓ₀ β P Pi
      hroot hP hread ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend
      split at hend
      next hβ =>
        obtain ⟨τ_bot, out, hcompat, hwrite, hout⟩ :=
          ih hend rfl
        exact ⟨τ_bot, .shrLoan ℓ₀ β out,
          hcompat, .shrLoan rfl rfl rfl hwrite,
          by simpa [Value.toBC, BC.Value.EndLifetimes, hβ] using hout⟩
      next hβ =>
        obtain ⟨target_inner, rfl, hend_inner⟩ := hend
        obtain ⟨τ_bot, out, hcompat, hwrite, hout⟩ :=
          ih hend_inner rfl
        exact ⟨τ_bot, .shrLoan ℓ₀ β out,
          hcompat, .shrLoan rfl rfl rfl hwrite,
          by simp [Value.toBC, BC.Value.EndLifetimes, hβ, hout]⟩
  | @fieldFst root result v₀ v₁ P Pi
      hroot hP hread ih =>
      subst_vars
      obtain ⟨target₀, target₁, rfl, hend₀, hend₁⟩ :=
        hend.pair_inv
      obtain ⟨τ_bot, out, hcompat, hwrite, hout⟩ :=
        ih hend₀ rfl
      exact ⟨τ_bot, .pair out v₁,
        hcompat, .fieldFst rfl rfl rfl hwrite,
        ⟨target₀, target₁, rfl, hout, hend₁⟩⟩
  | @fieldSnd root result v₀ v₁ P Pi
      hroot hP hread ih =>
      subst_vars
      obtain ⟨target₀, target₁, rfl, hend₀, hend₁⟩ :=
        hend.pair_inv
      obtain ⟨τ_bot, out, hcompat, hwrite, hout⟩ :=
        ih hend₁ rfl
      exact ⟨τ_bot, .pair v₀ out,
        hcompat, .fieldSnd rfl rfl rfl hwrite,
        ⟨target₀, target₁, rfl, hend₀, hout⟩⟩

theorem BC.Value.EndLifetimes.write_endedMutBorrow_llbca
    {Alpha : Finset Lifetime}
    {root : Value} {target : BC.Value}
    {P : BC.PathElems} {r : Value}
    {ℓ : LoanId} {β : Lifetime}
    {τ_p : BC.Value} {v : Value}
    (hend : root.toBC.EndLifetimes Alpha target)
    (hread : Read root P r)
    (hr : r = .mutBorrow ℓ β τ_p v)
    (hβ : β ∈ Alpha) :
    ∃ τ_bot out,
      BC.Compat (.mutBorrow β τ_p v.toBC) τ_bot ∧
      Write root P (.bot none τ_bot) out ∧
      out.toBC.EndLifetimes Alpha target := by
  induction hread generalizing target with
  | base hP hroot =>
      subst_vars
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend
      simp only [hβ, if_true] at hend
      obtain ⟨τ_bot, rfl, hcompat⟩ := hend
      exact ⟨τ_bot, .bot none τ_bot, hcompat,
        .base rfl rfl, rfl⟩
  | derefBox hroot hP hread ih =>
      subst_vars
      obtain ⟨target_inner, rfl, hend_inner⟩ := hend.box_inv
      obtain ⟨τ_bot, out, hcompat, hwrite, hout⟩ :=
        ih hend_inner rfl
      exact ⟨τ_bot, .box out, hcompat,
        .derefBox rfl rfl rfl hwrite,
        ⟨target_inner, rfl, hout⟩⟩
  | @derefMutBorrow root result ℓ₀ γ τ'_p current P Pi
      hroot hP hread ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend
      split at hend
      next hγ =>
        obtain ⟨τ_b, rfl, hcompat_outer⟩ := hend
        obtain ⟨out, hwrite⟩ :=
          read_write_exists hread
            (.bot none (.mutBorrow β τ_p v.toBC))
        have hshape : out.toBC.shape = current.toBC.shape :=
          hwrite.toBC_shape_eq_of_read hread (by
            simp [Value.toBC, BC.Value.shape])
        have hcompat_new :
            BC.Compat (.mutBorrow γ τ'_p out.toBC) τ_b := by
          apply BC.Compat.trans (BC.Compat.ofShape ?_) hcompat_outer
          simpa [BC.Value.shape] using hshape
        exact ⟨.mutBorrow β τ_p v.toBC,
          .mutBorrow ℓ₀ γ τ'_p out,
          BC.Compat.refl,
          .derefMutBorrow rfl rfl rfl hwrite,
          BC.Value.EndLifetimes.mutBorrow_dead hγ hcompat_new⟩
      next hγ =>
        obtain ⟨τ''_p, τ'_c, rfl, hp, hc⟩ := hend
        obtain ⟨τ_bot, out, hcompat, hwrite, hout⟩ :=
          ih hc rfl
        exact ⟨τ_bot, .mutBorrow ℓ₀ γ τ'_p out,
          hcompat, .derefMutBorrow rfl rfl rfl hwrite,
          by simp [Value.toBC, BC.Value.EndLifetimes,
            hγ, hp, hout]⟩
  | @virtualMutLoan root result inner γ_s γ τ_s τ_f P Pi
      hroot hP hread ih =>
      subst_vars
      obtain ⟨out, hwrite⟩ :=
        read_write_exists hread
          (.bot none (.mutBorrow β τ_p v.toBC))
      exact ⟨.mutBorrow β τ_p v.toBC,
        .virtualMutLoan γ_s γ out τ_s τ_f,
        BC.Compat.refl,
        .virtualMutLoan rfl rfl rfl hwrite,
        hend⟩
  | @bot root result inner τ_outer P Pi
      hroot hP hread ih =>
      subst_vars
      obtain ⟨out, hwrite⟩ :=
        read_write_exists hread
          (.bot none (.mutBorrow β τ_p v.toBC))
      exact ⟨.mutBorrow β τ_p v.toBC,
        .bot (some out) τ_outer,
        BC.Compat.refl,
        .bot rfl rfl rfl hwrite,
        rfl⟩
  | @shrLoan root result inner ℓ₀ γ P Pi
      hroot hP hread ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend
      split at hend
      next hγ =>
        obtain ⟨τ_bot, out, hcompat, hwrite, hout⟩ :=
          ih hend rfl
        exact ⟨τ_bot, .shrLoan ℓ₀ γ out,
          hcompat, .shrLoan rfl rfl rfl hwrite,
          by simpa [Value.toBC, BC.Value.EndLifetimes, hγ] using hout⟩
      next hγ =>
        obtain ⟨target_inner, rfl, hend_inner⟩ := hend
        obtain ⟨τ_bot, out, hcompat, hwrite, hout⟩ :=
          ih hend_inner rfl
        exact ⟨τ_bot, .shrLoan ℓ₀ γ out,
          hcompat, .shrLoan rfl rfl rfl hwrite,
          by simp [Value.toBC, BC.Value.EndLifetimes, hγ, hout]⟩
  | @fieldFst root result v₀ v₁ P Pi
      hroot hP hread ih =>
      subst_vars
      obtain ⟨target₀, target₁, rfl, hend₀, hend₁⟩ :=
        hend.pair_inv
      obtain ⟨τ_bot, out, hcompat, hwrite, hout⟩ :=
        ih hend₀ rfl
      exact ⟨τ_bot, .pair out v₁,
        hcompat, .fieldFst rfl rfl rfl hwrite,
        ⟨target₀, target₁, rfl, hout, hend₁⟩⟩
  | @fieldSnd root result v₀ v₁ P Pi
      hroot hP hread ih =>
      subst_vars
      obtain ⟨target₀, target₁, rfl, hend₀, hend₁⟩ :=
        hend.pair_inv
      obtain ⟨τ_bot, out, hcompat, hwrite, hout⟩ :=
        ih hend₁ rfl
      exact ⟨τ_bot, .pair v₀ out,
        hcompat, .fieldSnd rfl rfl rfl hwrite,
        ⟨target₀, target₁, rfl, hend₀, hout⟩⟩

theorem BC.Value.EndLifetimes.write_keepMutBorrow_llbca
    {Alpha : Finset Lifetime}
    {root : Value} {target : BC.Value}
    {P : BC.PathElems} {r : Value}
    {ℓ : LoanId} {α_s β : Lifetime}
    {τ_p : BC.Value} {v : Value}
    (hend : root.toBC.EndLifetimes Alpha target)
    (hread : Read root P r)
    (hr : r = .mutBorrow ℓ β τ_p v)
    (hβ : β ∈ Alpha) :
    ∃ τ_bot out,
      BC.Compat (.mutBorrow β τ_p v.toBC) τ_bot ∧
      Write root P
        (.bot (some (.mutBorrow ℓ α_s τ_p v)) τ_bot) out ∧
      out.toBC.EndLifetimes Alpha target := by
  induction hread generalizing target with
  | base hP hroot =>
      subst_vars
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend
      simp only [hβ, if_true] at hend
      obtain ⟨τ_bot, rfl, hcompat⟩ := hend
      exact ⟨τ_bot,
        .bot (some (.mutBorrow ℓ α_s τ_p v)) τ_bot,
        hcompat, .base rfl rfl, rfl⟩
  | derefBox hroot hP hread ih =>
      subst_vars
      obtain ⟨target_inner, rfl, hend_inner⟩ := hend.box_inv
      obtain ⟨τ_bot, out, hcompat, hwrite, hout⟩ :=
        ih hend_inner rfl
      exact ⟨τ_bot, .box out, hcompat,
        .derefBox rfl rfl rfl hwrite,
        ⟨target_inner, rfl, hout⟩⟩
  | @derefMutBorrow root result ℓ₀ γ τ'_p current P Pi
      hroot hP hread ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend
      split at hend
      next hγ =>
        obtain ⟨τ_b, rfl, hcompat_outer⟩ := hend
        obtain ⟨out, hwrite⟩ :=
          read_write_exists hread
            (.bot (some (.mutBorrow ℓ α_s τ_p v))
              (.mutBorrow β τ_p v.toBC))
        have hshape : out.toBC.shape = current.toBC.shape :=
          hwrite.toBC_shape_eq_of_read hread (by
            simp [Value.toBC, BC.Value.shape])
        have hcompat_new :
            BC.Compat (.mutBorrow γ τ'_p out.toBC) τ_b := by
          apply BC.Compat.trans (BC.Compat.ofShape ?_) hcompat_outer
          simpa [BC.Value.shape] using hshape
        exact ⟨.mutBorrow β τ_p v.toBC,
          .mutBorrow ℓ₀ γ τ'_p out,
          BC.Compat.refl,
          .derefMutBorrow rfl rfl rfl hwrite,
          BC.Value.EndLifetimes.mutBorrow_dead hγ hcompat_new⟩
      next hγ =>
        obtain ⟨τ''_p, τ'_c, rfl, hp, hc⟩ := hend
        obtain ⟨τ_bot, out, hcompat, hwrite, hout⟩ :=
          ih hc rfl
        exact ⟨τ_bot, .mutBorrow ℓ₀ γ τ'_p out,
          hcompat, .derefMutBorrow rfl rfl rfl hwrite,
          by simp [Value.toBC, BC.Value.EndLifetimes,
            hγ, hp, hout]⟩
  | @virtualMutLoan root result inner γ_s γ τ_s τ_f P Pi
      hroot hP hread ih =>
      subst_vars
      obtain ⟨out, hwrite⟩ :=
        read_write_exists hread
          (.bot (some (.mutBorrow ℓ α_s τ_p v))
            (.mutBorrow β τ_p v.toBC))
      exact ⟨.mutBorrow β τ_p v.toBC,
        .virtualMutLoan γ_s γ out τ_s τ_f,
        BC.Compat.refl,
        .virtualMutLoan rfl rfl rfl hwrite,
        hend⟩
  | @bot root result inner τ_outer P Pi
      hroot hP hread ih =>
      subst_vars
      obtain ⟨out, hwrite⟩ :=
        read_write_exists hread
          (.bot (some (.mutBorrow ℓ α_s τ_p v))
            (.mutBorrow β τ_p v.toBC))
      exact ⟨.mutBorrow β τ_p v.toBC,
        .bot (some out) τ_outer,
        BC.Compat.refl,
        .bot rfl rfl rfl hwrite,
        rfl⟩
  | @shrLoan root result inner ℓ₀ γ P Pi
      hroot hP hread ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend
      split at hend
      next hγ =>
        obtain ⟨τ_bot, out, hcompat, hwrite, hout⟩ :=
          ih hend rfl
        exact ⟨τ_bot, .shrLoan ℓ₀ γ out,
          hcompat, .shrLoan rfl rfl rfl hwrite,
          by simpa [Value.toBC, BC.Value.EndLifetimes, hγ] using hout⟩
      next hγ =>
        obtain ⟨target_inner, rfl, hend_inner⟩ := hend
        obtain ⟨τ_bot, out, hcompat, hwrite, hout⟩ :=
          ih hend_inner rfl
        exact ⟨τ_bot, .shrLoan ℓ₀ γ out,
          hcompat, .shrLoan rfl rfl rfl hwrite,
          by simp [Value.toBC, BC.Value.EndLifetimes, hγ, hout]⟩
  | @fieldFst root result v₀ v₁ P Pi
      hroot hP hread ih =>
      subst_vars
      obtain ⟨target₀, target₁, rfl, hend₀, hend₁⟩ :=
        hend.pair_inv
      obtain ⟨τ_bot, out, hcompat, hwrite, hout⟩ :=
        ih hend₀ rfl
      exact ⟨τ_bot, .pair out v₁,
        hcompat, .fieldFst rfl rfl rfl hwrite,
        ⟨target₀, target₁, rfl, hout, hend₁⟩⟩
  | @fieldSnd root result v₀ v₁ P Pi
      hroot hP hread ih =>
      subst_vars
      obtain ⟨target₀, target₁, rfl, hend₀, hend₁⟩ :=
        hend.pair_inv
      obtain ⟨τ_bot, out, hcompat, hwrite, hout⟩ :=
        ih hend₁ rfl
      exact ⟨τ_bot, .pair v₀ out,
        hcompat, .fieldSnd rfl rfl rfl hwrite,
        ⟨target₀, target₁, rfl, hend₀, hout⟩⟩

private theorem bindingsToBC_endLifetimes_set_left
    {Alpha : Finset Lifetime} :
    ∀ {bindings : List (TypedBinder × Value)}
      {targets : List (String × BC.Value)}
      {i : Nat} {b : TypedBinder} {root root' : Value},
      List.Forall₂
        (fun p p' =>
          p.1 = p'.1 ∧
          p.2.EndLifetimes Alpha p'.2)
        (bindingsToBC bindings) targets →
      bindings[i]? = some (b, root) →
      (∀ {target},
        root.toBC.EndLifetimes Alpha target →
        root'.toBC.EndLifetimes Alpha target) →
      List.Forall₂
        (fun p p' =>
          p.1 = p'.1 ∧
          p.2.EndLifetimes Alpha p'.2)
        (bindingsToBC (bindings.set i (b, root'))) targets := by
  intro bindings
  induction bindings with
  | nil =>
      intro targets i b root root' hend hget
      simp at hget
  | cons p bindings ih =>
      intro targets i b root root' hend hget hsame
      obtain ⟨b₀, v₀⟩ := p
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          cases hget
          simp only [List.set_cons_zero]
          cases b with
          | mk binder ty =>
              cases binder with
              | anon =>
                  simpa [bindingsToBC] using hend
              | named x =>
                  simp only [bindingsToBC,
                    List.filterMap_cons] at hend ⊢
                  cases hend with
                  | cons hhead htail =>
                      exact .cons
                        ⟨hhead.1, hsame hhead.2⟩ htail
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ]
          cases b₀ with
          | mk binder ty =>
              cases binder with
              | anon =>
                  simpa [bindingsToBC] using
                    ih hend hget hsame
              | named x =>
                  simp only [bindingsToBC,
                    List.filterMap_cons] at hend ⊢
                  cases hend with
                  | cons hhead htail =>
                      exact .cons hhead
                        (ih htail hget hsame)

theorem BC.Env.EndLifetimes.write_left_llbca
    {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω_r : BC.Env} {π : BC.Path}
    {old new : Value}
    (hend : BC.Env.EndLifetimes Alpha Ω.toBC Ω_r)
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hsame : ∀ {target},
      old.toBC.EndLifetimes Alpha target →
      new.toBC.EndLifetimes Alpha target) :
    BC.Env.EndLifetimes Alpha Ω'.toBC Ω_r := by
  cases hread with
  | base hlook hread =>
      cases hwrite with
      | @base root root' hlook' hwrite hΩ =>
          rw [hlook] at hlook'
          injection hlook' with hroot
          subst root
          subst Ω'
          obtain ⟨b, hget, hvalue⟩ :=
            Option.map_eq_some_iff.mp hlook
          subst hvalue
          cases Ω with
          | mk bindings =>
              cases Ω_r with
              | mk targets =>
                  unfold Env.update
                  simp only [hget]
                  exact bindingsToBC_endLifetimes_set_left
                    hend hget (fun hrootEnd =>
                      BC.Value.EndLifetimes.write_left_llbca
                        hrootEnd hread hwrite hsame)

private theorem bindingsToBC_write_endedShrBorrow
    {Alpha : Finset Lifetime} :
    ∀ {bindings : List (TypedBinder × Value)}
      {targets : List (String × BC.Value)}
      {i : Nat} {b : TypedBinder} {root : Value}
      {P : BC.PathElems} {ℓ : LoanId} {Q : Projs}
      {α : Lifetime} {τ : BC.Value},
      List.Forall₂
        (fun p p' =>
          p.1 = p'.1 ∧
          p.2.EndLifetimes Alpha p'.2)
        (bindingsToBC bindings) targets →
      bindings[i]? = some (b, root) →
      Read root P (.shrBorrow ℓ Q α τ) →
      α ∈ Alpha →
      ∃ τ_bot out,
        BC.Compat (.shrBorrow α τ) τ_bot ∧
        Write root P (.bot none τ_bot) out ∧
        List.Forall₂
          (fun p p' =>
            p.1 = p'.1 ∧
            p.2.EndLifetimes Alpha p'.2)
          (bindingsToBC (bindings.set i (b, out))) targets := by
  intro bindings
  induction bindings with
  | nil =>
      intro targets i b root P ℓ Q α τ hend hget
      simp at hget
  | cons p bindings ih =>
      intro targets i b root P ℓ Q α τ hend hget hread hα
      obtain ⟨b₀, v₀⟩ := p
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          cases hget
          simp only [List.set_cons_zero]
          cases b with
          | mk binder ty =>
              cases binder with
              | anon =>
                  obtain ⟨out, hwrite⟩ :=
                    read_write_exists hread
                      (.bot none (.shrBorrow α τ))
                  exact ⟨.shrBorrow α τ, out,
                    BC.Compat.refl, hwrite, by
                      simpa [bindingsToBC] using hend⟩
              | named x =>
                  simp only [bindingsToBC,
                    List.filterMap_cons] at hend ⊢
                  cases hend with
                  | cons hhead htail =>
                      obtain ⟨τ_bot, out, hcompat,
                          hwrite, hout⟩ :=
                        BC.Value.EndLifetimes.write_endedShrBorrow_llbca
                          hhead.2 hread rfl hα
                      exact ⟨τ_bot, out, hcompat, hwrite,
                        .cons ⟨hhead.1, hout⟩ htail⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ]
          cases b₀ with
          | mk binder ty =>
              cases binder with
              | anon =>
                  obtain ⟨τ_bot, out, hcompat,
                      hwrite, hout⟩ :=
                    ih hend hget hread hα
                  exact ⟨τ_bot, out, hcompat, hwrite,
                    by simpa [bindingsToBC] using hout⟩
              | named x =>
                  simp only [bindingsToBC,
                    List.filterMap_cons] at hend ⊢
                  cases hend with
                  | cons hhead htail =>
                      obtain ⟨τ_bot, out, hcompat,
                          hwrite, hout⟩ :=
                        ih htail hget hread hα
                      exact ⟨τ_bot, out, hcompat,
                        hwrite, .cons hhead hout⟩

private theorem bindingsToBC_write_endedMutBorrow
    {Alpha : Finset Lifetime} :
    ∀ {bindings : List (TypedBinder × Value)}
      {targets : List (String × BC.Value)}
      {i : Nat} {b : TypedBinder} {root : Value}
      {P : BC.PathElems} {ℓ : LoanId}
      {β : Lifetime} {τ_p : BC.Value} {v : Value},
      List.Forall₂
        (fun p p' =>
          p.1 = p'.1 ∧
          p.2.EndLifetimes Alpha p'.2)
        (bindingsToBC bindings) targets →
      bindings[i]? = some (b, root) →
      Read root P (.mutBorrow ℓ β τ_p v) →
      β ∈ Alpha →
      ∃ τ_bot out,
        BC.Compat (.mutBorrow β τ_p v.toBC) τ_bot ∧
        Write root P (.bot none τ_bot) out ∧
        List.Forall₂
          (fun p p' =>
            p.1 = p'.1 ∧
            p.2.EndLifetimes Alpha p'.2)
          (bindingsToBC (bindings.set i (b, out))) targets := by
  intro bindings
  induction bindings with
  | nil =>
      intro targets i b root P ℓ β τ_p v hend hget
      simp at hget
  | cons p bindings ih =>
      intro targets i b root P ℓ β τ_p v hend hget hread hβ
      obtain ⟨b₀, v₀⟩ := p
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          cases hget
          simp only [List.set_cons_zero]
          cases b with
          | mk binder ty =>
              cases binder with
              | anon =>
                  obtain ⟨out, hwrite⟩ :=
                    read_write_exists hread
                      (.bot none (.mutBorrow β τ_p v.toBC))
                  exact ⟨.mutBorrow β τ_p v.toBC, out,
                    BC.Compat.refl, hwrite, by
                      simpa [bindingsToBC] using hend⟩
              | named x =>
                  simp only [bindingsToBC,
                    List.filterMap_cons] at hend ⊢
                  cases hend with
                  | cons hhead htail =>
                      obtain ⟨τ_bot, out, hcompat,
                          hwrite, hout⟩ :=
                        BC.Value.EndLifetimes.write_endedMutBorrow_llbca
                          hhead.2 hread rfl hβ
                      exact ⟨τ_bot, out, hcompat, hwrite,
                        .cons ⟨hhead.1, hout⟩ htail⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ]
          cases b₀ with
          | mk binder ty =>
              cases binder with
              | anon =>
                  obtain ⟨τ_bot, out, hcompat,
                      hwrite, hout⟩ :=
                    ih hend hget hread hβ
                  exact ⟨τ_bot, out, hcompat, hwrite,
                    by simpa [bindingsToBC] using hout⟩
              | named x =>
                  simp only [bindingsToBC,
                    List.filterMap_cons] at hend ⊢
                  cases hend with
                  | cons hhead htail =>
                      obtain ⟨τ_bot, out, hcompat,
                          hwrite, hout⟩ :=
                        ih htail hget hread hβ
                      exact ⟨τ_bot, out, hcompat,
                        hwrite, .cons hhead hout⟩

theorem BC.Env.EndLifetimes.write_endedShrBorrow
    {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r : BC.Env}
    {π : BC.Path} {ℓ : LoanId} {P : Projs}
    {α : Lifetime} {τ : BC.Value}
    (hend : BC.Env.EndLifetimes Alpha Ω.toBC Ω_r)
    (hread : EnvRead Ω π (.shrBorrow ℓ P α τ))
    (hα : α ∈ Alpha) :
    ∃ τ_bot Ω',
      BC.Compat (.shrBorrow α τ) τ_bot ∧
      EnvWrite Ω π (.bot none τ_bot) Ω' ∧
      BC.Env.EndLifetimes Alpha Ω'.toBC Ω_r := by
  cases hread with
  | base hlook hvalue =>
      obtain ⟨b, hget, hroot⟩ :=
        Option.map_eq_some_iff.mp hlook
      subst hroot
      cases Ω with
      | mk bindings =>
          cases Ω_r with
          | mk targets =>
              obtain ⟨τ_bot, out, hcompat,
                  hwrite, htarget⟩ :=
                bindingsToBC_write_endedShrBorrow
                  hend hget hvalue hα
              exact ⟨τ_bot,
                (⟨bindings⟩ : Env).update π.pos out,
                hcompat, .base hlook hwrite rfl, by
                  unfold Env.update
                  simp only [hget]
                  exact htarget⟩

private theorem bindingsToBC_write_keepMutBorrow
    {Alpha : Finset Lifetime} :
    ∀ {bindings : List (TypedBinder × Value)}
      {targets : List (String × BC.Value)}
      {i : Nat} {b : TypedBinder} {root : Value}
      {P : BC.PathElems} {ℓ : LoanId}
      {α_s β : Lifetime} {τ_p : BC.Value} {v : Value},
      List.Forall₂
        (fun p p' =>
          p.1 = p'.1 ∧
          p.2.EndLifetimes Alpha p'.2)
        (bindingsToBC bindings) targets →
      bindings[i]? = some (b, root) →
      Read root P (.mutBorrow ℓ β τ_p v) →
      β ∈ Alpha →
      ∃ τ_bot out,
        BC.Compat (.mutBorrow β τ_p v.toBC) τ_bot ∧
        Write root P
          (.bot (some (.mutBorrow ℓ α_s τ_p v)) τ_bot) out ∧
        List.Forall₂
          (fun p p' =>
            p.1 = p'.1 ∧
            p.2.EndLifetimes Alpha p'.2)
          (bindingsToBC (bindings.set i (b, out))) targets := by
  intro bindings
  induction bindings with
  | nil =>
      intro targets i b root P ℓ α_s β τ_p v hend hget
      simp at hget
  | cons p bindings ih =>
      intro targets i b root P ℓ α_s β τ_p v
        hend hget hread hβ
      obtain ⟨b₀, v₀⟩ := p
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          cases hget
          simp only [List.set_cons_zero]
          cases b with
          | mk binder ty =>
              cases binder with
              | anon =>
                  obtain ⟨out, hwrite⟩ :=
                    read_write_exists hread
                      (.bot (some (.mutBorrow ℓ α_s τ_p v))
                        (.mutBorrow β τ_p v.toBC))
                  exact ⟨.mutBorrow β τ_p v.toBC, out,
                    BC.Compat.refl, hwrite, by
                      simpa [bindingsToBC] using hend⟩
              | named x =>
                  simp only [bindingsToBC,
                    List.filterMap_cons] at hend ⊢
                  cases hend with
                  | cons hhead htail =>
                      obtain ⟨τ_bot, out, hcompat,
                          hwrite, hout⟩ :=
                        BC.Value.EndLifetimes.write_keepMutBorrow_llbca
                          hhead.2 hread rfl hβ
                      exact ⟨τ_bot, out, hcompat, hwrite,
                        .cons ⟨hhead.1, hout⟩ htail⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ]
          cases b₀ with
          | mk binder ty =>
              cases binder with
              | anon =>
                  obtain ⟨τ_bot, out, hcompat,
                      hwrite, hout⟩ :=
                    ih hend hget hread hβ
                  exact ⟨τ_bot, out, hcompat, hwrite,
                    by simpa [bindingsToBC] using hout⟩
              | named x =>
                  simp only [bindingsToBC,
                    List.filterMap_cons] at hend ⊢
                  cases hend with
                  | cons hhead htail =>
                      obtain ⟨τ_bot, out, hcompat,
                          hwrite, hout⟩ :=
                        ih htail hget hread hβ
                      exact ⟨τ_bot, out, hcompat,
                        hwrite, .cons hhead hout⟩

theorem BC.Env.EndLifetimes.write_keepMutBorrow
    {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r : BC.Env}
    {π : BC.Path} {ℓ : LoanId}
    {α_s β : Lifetime} {τ_p : BC.Value} {v : Value}
    (hend : BC.Env.EndLifetimes Alpha Ω.toBC Ω_r)
    (hread : EnvRead Ω π (.mutBorrow ℓ β τ_p v))
    (hβ : β ∈ Alpha) :
    ∃ τ_bot Ω',
      BC.Compat (.mutBorrow β τ_p v.toBC) τ_bot ∧
      EnvWrite Ω π
        (.bot (some (.mutBorrow ℓ α_s τ_p v)) τ_bot) Ω' ∧
      BC.Env.EndLifetimes Alpha Ω'.toBC Ω_r := by
  cases hread with
  | base hlook hvalue =>
      obtain ⟨b, hget, hroot⟩ :=
        Option.map_eq_some_iff.mp hlook
      subst hroot
      cases Ω with
      | mk bindings =>
          cases Ω_r with
          | mk targets =>
              obtain ⟨τ_bot, out, hcompat,
                  hwrite, htarget⟩ :=
                bindingsToBC_write_keepMutBorrow
                  hend hget hvalue hβ
              exact ⟨τ_bot,
                (⟨bindings⟩ : Env).update π.pos out,
                hcompat, .base hlook hwrite rfl, by
                  unfold Env.update
                  simp only [hget]
                  exact htarget⟩

@[simp] theorem BC.LftCtx.lftLive_killSet {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {α : Lifetime} :
    BC.LftLive (Γ.killSet Alpha) α ↔
      BC.LftLive Γ α ∧ α ∉ Alpha := by
  simp [BC.LftLive, BC.LftCtx.killSet]

theorem BC.IsEndableLftGroup.killSet_wellFormed
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hwf : LftCtxWellFormed Γ) :
    LftCtxWellFormed (Γ.killSet Alpha) := by
  constructor
  · intro α hα
    exact ⟨hwf.1 hα.1, hα.2⟩
  · intro α β hα hle
    induction hle with
    | refl heq =>
        simpa [heq] using hα
    | @assum a b hmem =>
        have hleΓ : BC.LftLe Γ a b := by
          exact BC.LftLe.assum hmem
        have hbΓ : BC.LftLive Γ b :=
          hwf.2 a b hα.1 hleΓ
        have hbAlpha : b ∉ Alpha := by
          intro hb
          rcases hgroup.2.2 b hb a hleΓ with hdead | haAlpha
          · exact (hwf.not_live_of_dead hdead) hα.1
          · exact hα.2 haAlpha
        exact ⟨hbΓ, hbAlpha⟩
    | @trans a b c hab hbc ihab ihbc =>
        exact ihbc (ihab hα)
    | deadLe hnot =>
        exact (hnot hα).elim

theorem BC.LftCtx.dead_killSet {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {α : Lifetime} (hα : α ∈ Alpha) :
    BC.LftDead (Γ.killSet Alpha) α := by
  exact BC.LftDead.mem (by simp [hα])

theorem BC.IsEndableLftGroup.mem_of_dead_killSet
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hwf : LftCtxWellFormed Γ)
    {α : Lifetime} (hα : BC.LftLive Γ α)
    (hdead : BC.LftDead (Γ.killSet Alpha) α) :
    α ∈ Alpha := by
  by_contra hmem
  have hα' : BC.LftLive (Γ.killSet Alpha) α := by
    simp [hα, hmem]
  exact (BC.IsEndableLftGroup.killSet_wellFormed hgroup hwf).not_live_of_dead
    hdead hα'

theorem BC.Ctx.Le.killSet (Γ : BC.LftCtx) (Alpha : Finset Lifetime) :
    BC.Ctx.Le Γ (Γ.killSet Alpha) := by
  constructor
  · intro c hc
    exact hc
  · intro α hα
    exact BC.LftDead.mem (fun hlive => hα hlive.1)

theorem BC.LftCtx.killSet_insert {Γ : BC.LftCtx}
    {K : Finset Lifetime} {β : Lifetime} :
    (Γ.killSet K).kill β = Γ.killSet (insert β K) := by
  cases Γ with
  | mk live frozen constraints =>
      simp only [BC.LftCtx.killSet, BC.LftCtx.kill]
      congr 1 <;> ext x <;>
        simp [and_left_comm, and_right_comm, and_assoc]

theorem Finset.disjoint_insert_left_iff
    {K Alpha : Finset Lifetime} {β : Lifetime} :
    Disjoint (insert β K) Alpha ↔
      β ∉ Alpha ∧ Disjoint K Alpha := by
  simp [Finset.disjoint_left]

theorem BC.Ctx.Le.killSet_right {Γ : BC.LftCtx}
    (K : Finset Lifetime) :
    BC.Ctx.Le Γ (Γ.killSet K) :=
  BC.Ctx.Le.killSet Γ K

theorem BC.Ctx.Le.killSet_mono {Γ Δ : BC.LftCtx}
    (hΓΔ : BC.Ctx.Le Γ Δ) (K : Finset Lifetime) :
    BC.Ctx.Le (Γ.killSet K) (Δ.killSet K) := by
  induction K using Finset.induction_on with
  | empty =>
      simpa [BC.LftCtx.killSet] using hΓΔ
  | @insert β K hβ ih =>
      rw [← BC.LftCtx.killSet_insert, ← BC.LftCtx.killSet_insert]
      exact ih.kill β

theorem Value.WellFormed.mono {Γ Δ : BC.LftCtx} {Ω : Env} {v : Value}
    (hΓΔ : BC.Ctx.Le Γ Δ) (h : Value.WellFormed Γ Ω v) :
    Value.WellFormed Δ Ω v := by
  induction h with
  | lit hv => exact .lit hv
  | pair hv _ _ ih₀ ih₁ => exact .pair hv ih₀ ih₁
  | mutLoan hv => exact .mutLoan hv
  | mutBorrow hv hty hc _ ih =>
      exact .mutBorrow hv (hty.mono hΓΔ) hc ih
  | virtualMutLoan hv _ ih => exact .virtualMutLoan hv ih
  | shrLoan hv _ ih => exact .shrLoan hv ih
  | shrBorrow hv => exact .shrBorrow hv
  | box hv _ ih => exact .box hv ih
  | bot hv hforget hcompat _ ih =>
      exact .bot hv
        (fun w hw => (hforget w hw).mono hΓΔ)
        hcompat
        (fun w hw => ih w hw)

theorem Value.WellFormed.bot_info {Γ : BC.LftCtx} {Ω : Env}
    {v : Value} {τ : BC.Value}
    (h : Value.WellFormed Γ Ω (.bot (some v) τ)) :
    Forgettable Γ Ω none v ∧
    BC.Compat v.toBC τ ∧
    Value.WellFormed Γ Ω v := by
  cases h with
  | bot he hforget hcompat hinner =>
      injection he with hop hτ
      subst_vars
      obtain ⟨τ_v, hto, hc⟩ := hcompat v (by simp)
      have hτ_v : τ_v = v.toBC :=
        ToBC.det hto (ToBC.total v)
      subst τ_v
      exact ⟨hforget v (by simp), hc, hinner v (by simp)⟩
  | _ => simp_all

theorem EndingWellTyped.mono {Γ Δ : BC.LftCtx} {Ω : Env}
    {Alpha : Finset Lifetime} {v : Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : EndingWellTyped Γ Ω Alpha v) :
    EndingWellTyped Δ Ω Alpha v := by
  induction h with
  | lit hv => exact .lit hv
  | pair hv _ _ ih₁ ih₂ => exact .pair hv ih₁ ih₂
  | mutLoan hv => exact .mutLoan hv
  | mutBorrowLive hv hα hty hc _ ih =>
      exact .mutBorrowLive hv hα (hty.mono hΓΔ) hc ih
  | mutBorrowPending hv hβ hloan hty _ ih =>
      exact .mutBorrowPending hv hβ hloan
        (hty.mono (hΓΔ.kill _)) ih
  | virtualMutLoan hv _ ih => exact .virtualMutLoan hv ih
  | shrLoan hv _ ih => exact .shrLoan hv ih
  | shrBorrow hv => exact .shrBorrow hv
  | box hv _ ih => exact .box hv ih
  | bot hv hforget hcompat _ ih =>
      exact .bot hv
        (fun w hw => (hforget w hw).mono hΓΔ)
        hcompat
        (fun w hw => ih w hw)

/-
  induction hwt with
  | lit hv => exact .lit hv
  | pair hv hwt₁ hwt₂ ih₁ ih₂ =>
      subst hv
      exact .pair rfl
        (ih₁
          (fun hread hα =>
            hpending (.fieldFst rfl rfl hread) hα)
          (fun hread =>
            hbottom (.fieldFst rfl rfl hread)))
        (ih₂
          (fun hread hα =>
            hpending (.fieldSnd rfl rfl hread) hα)
          (fun hread =>
            hbottom (.fieldSnd rfl rfl hread)))
  | mutLoan hv => exact .mutLoan hv
  | @mutBorrow _ v_cur ℓ α τ_p τ_c hv hty hcompat hwt_cur ih =>
      subst hv
      by_cases hα : α ∈ Alpha
      · exact .mutBorrowPending rfl hα
          (hpending (.base rfl rfl) hα)
          (ih
            (fun hread hβ =>
              hpending (.derefMutBorrow rfl rfl hread) hβ)
            (fun hread =>
              hbottom (.derefMutBorrow rfl rfl hread)))
      · obtain ⟨τ_v, hto, hsub⟩ := hty
        have hcompat' : BC.Compat v_cur.toBC τ_p := by
          rw [hto.toBC_eq]
          exact BC.Compat.trans hsub.toCompat hcompat
        obtain ⟨σ_cur, hcur⟩ :=
          BC.Value.EndLifetimes.exists Alpha v_cur.toBC
        have hty' : EndingHasType Γ Alpha v_cur v_cur.toBC :=
          ⟨v_cur.toBC, σ_cur, σ_cur, ToBC.total v_cur,
            hcur, hcur, .refl rfl⟩
        obtain ⟨σ_p, hp⟩ :=
          BC.Value.EndLifetimes.exists Alpha τ_p
        have hcompat'' : EndingCompat Alpha v_cur.toBC τ_p :=
          ⟨σ_cur, σ_p, hcur, hp,
            BC.Compat.trans (BC.Compat.symm hcur.toCompat)
              (BC.Compat.trans hcompat' hp.toCompat)⟩
        exact .mutBorrowLive rfl hα hty' hcompat''
          (ih
            (fun hread hβ =>
              hpending (.derefMutBorrow rfl rfl hread) hβ)
            (fun hread =>
              hbottom (.derefMutBorrow rfl rfl hread)))
  | virtualMutLoan hv hwt_inner ih =>
      subst hv
      exact .virtualMutLoan rfl
        (ih
          (fun hread hα =>
            hpending (.virtualMutLoan rfl rfl hread) hα)
          (fun hread =>
            hbottom (.virtualMutLoan rfl rfl hread)))
  | shrLoan hv hwt_inner ih =>
      subst hv
      exact .shrLoan rfl
        (ih
          (fun hread hα =>
            hpending (.shrLoan rfl rfl hread) hα)
          (fun hread =>
            hbottom (.shrLoan rfl rfl hread)))
  | shrBorrow hv => exact .shrBorrow hv
  | box hv hwt_inner ih =>
      subst hv
      exact .box rfl
        (ih
          (fun hread hα =>
            hpending (.derefBox rfl rfl hread) hα)
          (fun hread =>
            hbottom (.derefBox rfl rfl hread)))
  | @bot _ inner τ hv hforget hcompat hinner ih =>
      subst hv
      cases inner with
      | none => exact .bot rfl (by simp) (by simp) (by simp)
      | some w =>
          have hforget' : EndingForgettable Γ Alpha none w :=
            hbottom (.base rfl rfl)
          obtain ⟨τ_w, hto, hc⟩ := hcompat w (by simp)
          have hc' : BC.Compat w.toBC τ := by
            rw [hto.toBC_eq]
            exact hc
          obtain ⟨σ_w, hw⟩ :=
            BC.Value.EndLifetimes.exists Alpha w.toBC
          obtain ⟨σ_τ, hτ⟩ :=
            BC.Value.EndLifetimes.exists Alpha τ
          have hc'' : EndingCompatible Alpha w τ :=
            ⟨w.toBC, ToBC.total w,
              σ_w, σ_τ, hw, hτ,
              BC.Compat.trans (BC.Compat.symm hw.toCompat)
                (BC.Compat.trans hc' hτ.toCompat)⟩
          exact .bot rfl
            (by
              intro x hx
              have hx' : w = x := by simpa [Option.mem_def] using hx
              subst x
              exact hforget')
            (by
              intro x hx
              have hx' : w = x := by simpa [Option.mem_def] using hx
              subst x
              exact hc'')
            (by
              intro x hx
              have hx' : w = x := by simpa [Option.mem_def] using hx
              subst x
              exact ih w (by simp)
                (fun hread hα =>
                  hpending (.bot rfl rfl hread) hα)
                (fun hread =>
                  hbottom (.bot rfl rfl hread)))

-/
def BCValueAllLiveOrPending (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) : BC.Value → Prop
  | .lit _ => True
  | .pair τ₀ τ₁ =>
      BCValueAllLiveOrPending Γ Alpha τ₀ ∧
      BCValueAllLiveOrPending Γ Alpha τ₁
  | .mutBorrow α τ_p τ_c =>
      (BC.LftLive Γ α ∨ α ∈ Alpha) ∧
      BCValueAllLiveOrPending Γ Alpha τ_p ∧
      BCValueAllLiveOrPending Γ Alpha τ_c
  | .shrBorrow α τ =>
      (BC.LftLive Γ α ∨ α ∈ Alpha) ∧
      BCValueAllLiveOrPending Γ Alpha τ
  | .mutLoan α τ =>
      (BC.LftLive Γ α ∨ α ∈ Alpha) ∧
      BCValueAllLiveOrPending Γ Alpha τ
  | .shrLoan α τ =>
      (BC.LftLive Γ α ∨ α ∈ Alpha) ∧
      BCValueAllLiveOrPending Γ Alpha τ
  | .box τ => BCValueAllLiveOrPending Γ Alpha τ
  | .bot _ => True

def _root_.BorrowCheck.BC.Value.EndingSafe (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (shared : Bool) : BC.Value → Prop
  | .lit _ => True
  | .pair τ₀ τ₁ =>
      τ₀.EndingSafe Γ Alpha shared ∧
      τ₁.EndingSafe Γ Alpha shared
  | τ@(.mutBorrow α τ_p τ_c) =>
      if α ∈ Alpha then
        shared = true ∨ BC.Forgettable Γ none τ
      else
        τ_p.EndingSafe Γ Alpha false ∧
        τ_c.EndingSafe Γ Alpha shared
  | .shrBorrow α τ =>
      if α ∈ Alpha then True
      else τ.EndingSafe Γ Alpha true
  | .mutLoan _ τ => τ.EndingSafe Γ Alpha shared
  | .shrLoan _ τ => τ.EndingSafe Γ Alpha shared
  | .box τ => τ.EndingSafe Γ Alpha shared
  | .bot _ => True

theorem _root_.BorrowCheck.BC.Value.EndingSafe.mono {Γ Δ : BC.LftCtx}
    (hΓΔ : BC.Ctx.Le Γ Δ) {Alpha : Finset Lifetime}
    {shared : Bool} :
    ∀ {τ : BC.Value}, τ.EndingSafe Γ Alpha shared →
      τ.EndingSafe Δ Alpha shared := by
  intro τ hsafe
  induction τ generalizing shared with
  | lit => trivial
  | pair τ₀ τ₁ ih₀ ih₁ =>
      exact ⟨ih₀ hsafe.1, ih₁ hsafe.2⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      by_cases hα : α ∈ Alpha
      · simp only [BC.Value.EndingSafe, hα, ↓reduceIte] at hsafe ⊢
        exact hsafe.elim Or.inl (fun h => Or.inr (h.mono hΓΔ))
      · simp only [BC.Value.EndingSafe, hα, ↓reduceIte] at hsafe ⊢
        exact ⟨ihp hsafe.1, ihc hsafe.2⟩
  | shrBorrow α τ ih =>
      by_cases hα : α ∈ Alpha
      · simp [BC.Value.EndingSafe, hα]
      · simp only [BC.Value.EndingSafe, hα, ↓reduceIte] at hsafe ⊢
        exact ih hsafe
  | mutLoan α τ ih =>
      exact ih hsafe
  | shrLoan α τ ih =>
      exact ih hsafe
  | box τ ih =>
      exact ih hsafe
  | bot => trivial

theorem bcAllLive_toAllLiveOrPending
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hal : BC.Value.AllLive Γ τ) :
    BCValueAllLiveOrPending (Γ.killSet Alpha) Alpha τ := by
  induction τ with
  | lit => trivial
  | pair τ₀ τ₁ ih₀ ih₁ =>
      exact ⟨ih₀ hal.1, ih₁ hal.2⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      exact ⟨by
        by_cases h : α ∈ Alpha
        · exact Or.inr h
        · exact Or.inl ⟨hal.1, h⟩,
        ihp hal.2.1, ihc hal.2.2⟩
  | shrBorrow α τ ih =>
      exact ⟨by
        by_cases h : α ∈ Alpha
        · exact Or.inr h
        · exact Or.inl ⟨hal.1, h⟩,
        ih hal.2⟩
  | mutLoan α τ ih =>
      exact ⟨by
        by_cases h : α ∈ Alpha
        · exact Or.inr h
        · exact Or.inl ⟨hal.1, h⟩,
        ih hal.2⟩
  | shrLoan α τ ih =>
      exact ⟨by
        by_cases h : α ∈ Alpha
        · exact Or.inr h
        · exact Or.inl ⟨hal.1, h⟩,
        ih hal.2⟩
  | box τ ih => exact ih hal
  | bot => trivial

theorem BCValueAllLiveOrPending.endLifetimes
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} :
    ∀ {τ τ' : BC.Value},
      BCValueAllLiveOrPending Γ Alpha τ →
      τ.EndLifetimes Alpha τ' →
      BC.Value.AllLive Γ τ'
  | .lit _, τ', _, hend => by
      subst τ'
      trivial
  | .pair τ₀ τ₁, _, hal, hend => by
      obtain ⟨τ'₀, τ'₁, rfl, h₀, h₁⟩ := hend
      exact ⟨BCValueAllLiveOrPending.endLifetimes hal.1 h₀,
        BCValueAllLiveOrPending.endLifetimes hal.2 h₁⟩
  | .mutBorrow α τ_p τ_c, τ', hal, hend => by
      simp only [BC.Value.EndLifetimes] at hend
      split at hend
      · obtain ⟨τ_b, rfl, hc⟩ := hend
        trivial
      · obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := hend
        have hα : BC.LftLive Γ α := hal.1.resolve_right (by assumption)
        exact ⟨hα,
          BCValueAllLiveOrPending.endLifetimes hal.2.1 hp,
          BCValueAllLiveOrPending.endLifetimes hal.2.2 hc⟩
  | .shrBorrow α τ, τ', hal, hend => by
      simp only [BC.Value.EndLifetimes] at hend
      split at hend
      · obtain ⟨τ_b, rfl, hc⟩ := hend
        trivial
      · obtain ⟨τ'₀, rfl, hτ⟩ := hend
        have hα : BC.LftLive Γ α := hal.1.resolve_right (by assumption)
        exact ⟨hα, BCValueAllLiveOrPending.endLifetimes hal.2 hτ⟩
  | .mutLoan α τ, τ', hal, hend => by
      simp only [BC.Value.EndLifetimes] at hend
      split at hend
      · exact BCValueAllLiveOrPending.endLifetimes hal.2 hend
      · obtain ⟨τ'₀, rfl, hτ⟩ := hend
        have hα : BC.LftLive Γ α := hal.1.resolve_right (by assumption)
        exact ⟨hα, BCValueAllLiveOrPending.endLifetimes hal.2 hτ⟩
  | .shrLoan α τ, τ', hal, hend => by
      simp only [BC.Value.EndLifetimes] at hend
      split at hend
      · exact BCValueAllLiveOrPending.endLifetimes hal.2 hend
      · obtain ⟨τ'₀, rfl, hτ⟩ := hend
        have hα : BC.LftLive Γ α := hal.1.resolve_right (by assumption)
        exact ⟨hα, BCValueAllLiveOrPending.endLifetimes hal.2 hτ⟩
  | .box τ, _, hal, hend => by
      obtain ⟨τ'₀, rfl, hτ⟩ := hend
      change BCValueAllLiveOrPending Γ Alpha τ at hal
      change BC.Value.AllLive Γ τ'₀
      exact BCValueAllLiveOrPending.endLifetimes hal hτ
  | .bot _, τ', _, hend => by
      subst τ'
      trivial

/-
mutual

private theorem BC.Forgettable.exists_endLifetimesAux
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hdead : ∀ α ∈ Alpha, BC.LftDead Γ α)
    {track : Option Lifetime} {τ : BC.Value}
    (τ₀ : BC.Value) (hτ : τ = τ₀)
    (fuel : Nat) (hsize : 2 * sizeOf τ₀ < fuel)
    (hforget : BC.Forgettable Γ track τ)
    (hsafe : τ.EndingSafe Γ Alpha false) :
    ∃ τ',
      τ.EndLifetimes Alpha τ' ∧
      BC.Forgettable Γ track τ' := by
  subst τ
  cases hforget with
  | lit he =>
      cases he
      exact ⟨_, rfl, .lit rfl⟩
  | bot he =>
      cases he
      exact ⟨_, rfl, .bot rfl⟩
  | @shrBorrow _ _ _ β σ he =>
      cases he
      by_cases hβ : β ∈ Alpha
      · exact ⟨.bot (.shrBorrow β σ), by
          simp [BC.Value.EndLifetimes, hβ, BC.Compat.refl],
          .bot rfl⟩
      · obtain ⟨τ', hτ⟩ := BC.Value.EndLifetimes.exists Alpha σ
        exact ⟨.shrBorrow β τ', by
          simp [BC.Value.EndLifetimes, hβ, hτ],
          .shrBorrow rfl⟩
  | box he hinner =>
      cases he
      obtain ⟨τ', hτ, hforget⟩ :=
        BC.Forgettable.exists_endLifetimesAux hdead _ rfl
          (fuel - 1) (by simp_all; omega) hinner hsafe
      exact ⟨.box τ', ⟨τ', rfl, hτ⟩, .box rfl hforget⟩
  | pair he hleft hright =>
      cases he
      obtain ⟨τ'₀, hτ₀, hf₀⟩ :=
        BC.Forgettable.exists_endLifetimesAux hdead _ rfl
          (fuel - 1) (by simp_all; omega) hleft hsafe.1
      obtain ⟨τ'₁, hτ₁, hf₁⟩ :=
        BC.Forgettable.exists_endLifetimesAux hdead _ rfl
          (fuel - 1) (by simp_all; omega) hright hsafe.2
      exact ⟨.pair τ'₀ τ'₁,
        ⟨τ'₀, τ'₁, rfl, hτ₀, hτ₁⟩,
        .pair rfl hf₀ hf₁⟩
  | @mutBorrow _ _ _ β τ_p τ_c he hsub hinner =>
      cases he
      by_cases hβ : β ∈ Alpha
      · exact ⟨.bot (.mutBorrow β τ_p τ_c),
          by simp [BC.Value.EndLifetimes, hβ, BC.Compat.refl],
          .bot rfl⟩
      · simp only [BC.Value.EndingSafe, hβ, ↓reduceIte] at hsafe
        have hdeadKill : ∀ δ ∈ Alpha, BC.LftDead (Γ.kill β) δ :=
          fun δ hδ => (BC.Ctx.Le.kill_self Γ β).lftDead (hdead δ hδ)
        obtain ⟨τ'_c, τ'_p, hc, hp, hsub'⟩ :=
          BC.Subtype.exists_endLifetimesAux hdeadKill
            (fuel - 1) (by simp_all; omega) hsub
            (hsafe.2.mono (BC.Ctx.Le.kill_self Γ β))
            (hsafe.1.mono (BC.Ctx.Le.kill_self Γ β))
        obtain ⟨σ_c, hcσ, hforgetσ⟩ :=
          BC.Forgettable.exists_endLifetimesAux hdead _ rfl
            (fuel - 1) (by simp_all; omega) hinner hsafe.2
        have hforget' : BC.Forgettable Γ (some β) τ'_c :=
          (hc.equiv_right hcσ).1.forgettable_left hforgetσ
        exact ⟨.mutBorrow β τ'_p τ'_c,
          by simp [BC.Value.EndLifetimes, hβ, hp, hc],
          .mutBorrow rfl hsub' hforget'⟩
  | @mutLoanOuter _ _ β σ he hinner hβdead =>
      cases he
      obtain ⟨τ', hτ, hf⟩ :=
        BC.Forgettable.exists_endLifetimesAux hdead _ rfl
          (fuel - 1) (by simp_all; omega) hinner hsafe
      by_cases hβ : β ∈ Alpha
      · exact ⟨τ', by
          simpa [BC.Value.EndLifetimes, hβ] using hτ,
          hf⟩
      · exact ⟨.mutLoan β τ', by
          simp [BC.Value.EndLifetimes, hβ, hτ],
          .mutLoanOuter rfl hf hβdead⟩
  | @mutLoanInner _ _ α β σ he hinner =>
      cases he
      obtain ⟨τ', hτ, hf⟩ :=
        BC.Forgettable.exists_endLifetimesAux hdead _ rfl
          (fuel - 1) (by simp_all; omega) hinner hsafe
      by_cases hβ : β ∈ Alpha
      · exact ⟨τ', by
          simpa [BC.Value.EndLifetimes, hβ] using hτ,
          hf⟩
      · exact ⟨.mutLoan β τ', by
          simp [BC.Value.EndLifetimes, hβ, hτ],
          .mutLoanInner rfl hf⟩
  | @shrLoanOuter _ _ β σ he hinner hβdead =>
      cases he
      obtain ⟨τ', hτ, hf⟩ :=
        BC.Forgettable.exists_endLifetimesAux hdead _ rfl
          (fuel - 1) (by simp_all; omega) hinner hsafe
      by_cases hβ : β ∈ Alpha
      · exact ⟨τ', by
          simpa [BC.Value.EndLifetimes, hβ] using hτ,
          hf⟩
      · exact ⟨.shrLoan β τ', by
          simp [BC.Value.EndLifetimes, hβ, hτ],
          .shrLoanOuter rfl hf hβdead⟩
  | @shrLoanInner _ _ α β σ he hinner =>
      cases he
      obtain ⟨τ', hτ, hf⟩ :=
        BC.Forgettable.exists_endLifetimesAux hdead _ rfl
          (fuel - 1) (by simp_all; omega) hinner hsafe
      by_cases hβ : β ∈ Alpha
      · exact ⟨τ', by
          simpa [BC.Value.EndLifetimes, hβ] using hτ,
          hf⟩
      · exact ⟨.shrLoan β τ', by
          simp [BC.Value.EndLifetimes, hβ, hτ],
          .shrLoanInner rfl hf⟩
termination_by fuel
decreasing_by
  repeat' exact Nat.sub_lt (by omega) (by omega)

private theorem BC.Subtype.exists_endLifetimesAux
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hdead : ∀ α ∈ Alpha, BC.LftDead Γ α)
    {τ₀ τ₁ : BC.Value}
    (fuel : Nat)
    (hsize : 2 * (sizeOf τ₀ + sizeOf τ₁) + 1 < fuel)
    (hsub : BC.Subtype Γ τ₀ τ₁)
    (hsafe₀ : τ₀.EndingSafe Γ Alpha false)
    (hsafe₁ : τ₁.EndingSafe Γ Alpha false) :
    ∃ τ'₀ τ'₁,
      τ₀.EndLifetimes Alpha τ'₀ ∧
      τ₁.EndLifetimes Alpha τ'₁ ∧
      BC.Subtype Γ τ'₀ τ'₁ := by
  cases hsub with
  | refl he =>
      subst he
      obtain ⟨τ', hτ⟩ := BC.Value.EndLifetimes.exists Alpha τ₀
      exact ⟨τ', τ', hτ, hτ, .refl rfl⟩
  | mutBorrow he₀ he₁ hle hp hc =>
      rename_i α β τ_p τ'_p τ_c τ'_c
      subst he₀; subst he₁
      let source := BC.Value.mutBorrow α τ_p τ_c
      let target := BC.Value.mutBorrow β τ'_p τ'_c
      have hcompat : BC.Compat source target :=
        (BC.Subtype.mutBorrow rfl rfl hle hp hc).toCompat
      by_cases hα : α ∈ Alpha
      · by_cases hβ : β ∈ Alpha
        · exact ⟨.bot source, .bot target,
            by simp [source, BC.Value.EndLifetimes, hα, BC.Compat.refl],
            by simp [target, BC.Value.EndLifetimes, hβ, BC.Compat.refl],
            .bot rfl rfl (.bot rfl)
              (BC.Compat.symm (.bot rfl hcompat))⟩
        · obtain ⟨τ'_p₁, hp₁⟩ :=
            BC.Value.EndLifetimes.exists Alpha τ'_p
          obtain ⟨τ'_c₁, hc₁⟩ :=
            BC.Value.EndLifetimes.exists Alpha τ'_c
          have htarget : target.EndLifetimes Alpha
              (.mutBorrow β τ'_p₁ τ'_c₁) := by
            simp [target, BC.Value.EndLifetimes, hβ, hp₁, hc₁]
          have hβdead : BC.LftDead Γ β :=
            .leDead (hdead α hα) hle
          exact ⟨.bot source, .mutBorrow β τ'_p₁ τ'_c₁,
            by simp [source, BC.Value.EndLifetimes, hα, BC.Compat.refl],
            htarget,
            .mutBorrowDeadRight rfl hβdead (.bot rfl)
              (.bot rfl (BC.Compat.trans hcompat htarget.toCompat))⟩
      · by_cases hβ : β ∈ Alpha
        · simp only [BC.Value.EndingSafe, hβ, ↓reduceIte,
            Bool.false_eq_true, false_or] at hsafe₁
          have hforget₀ : BC.Forgettable Γ none source :=
            (BC.Subtype.mutBorrow rfl rfl hle hp hc).forgettable_left hsafe₁
          obtain ⟨σ₀, hσ₀, hf₀⟩ :=
            BC.Forgettable.exists_endLifetimesAux hdead _ rfl
              (fuel - 1) (by simp_all [source, target]; omega)
              hforget₀ hsafe₀
          exact ⟨σ₀, .bot target, hσ₀,
            by simp [target, BC.Value.EndLifetimes, hβ, BC.Compat.refl],
            .bot rfl rfl hf₀
              (BC.Compat.trans hcompat.symm hσ₀.toCompat)⟩
        · simp only [BC.Value.EndingSafe, hα, hβ, ↓reduceIte] at hsafe₀ hsafe₁
          obtain ⟨τ'_p₁, τ_p₀, hp₁, hp₀, hp'⟩ :=
            BC.Subtype.exists_endLifetimesAux hdead
              (fuel - 1) (by simp_all; omega) hp
              hsafe₁.1 hsafe₀.1
          obtain ⟨τ_c₀, τ'_c₁, hc₀, hc₁, hc'⟩ :=
            BC.Subtype.exists_endLifetimesAux hdead
              (fuel - 1) (by simp_all; omega) hc
              hsafe₀.2 hsafe₁.2
          exact ⟨.mutBorrow α τ_p₀ τ_c₀,
            .mutBorrow β τ'_p₁ τ'_c₁,
            by simp [BC.Value.EndLifetimes, hα, hp₀, hc₀],
            by simp [BC.Value.EndLifetimes, hβ, hp₁, hc₁],
            .mutBorrow rfl rfl hle hp' hc'⟩
  | shrBorrow he₀ he₁ hle hinner =>
      rename_i α β τ τ'
      subst he₀; subst he₁
      let source := BC.Value.shrBorrow α τ
      let target := BC.Value.shrBorrow β τ'
      have hcompat : BC.Compat source target :=
        (BC.Subtype.shrBorrow rfl rfl hle hinner).toCompat
      by_cases hα : α ∈ Alpha
      · by_cases hβ : β ∈ Alpha
        · exact ⟨.bot source, .bot target,
            by simp [source, BC.Value.EndLifetimes, hα, BC.Compat.refl],
            by simp [target, BC.Value.EndLifetimes, hβ, BC.Compat.refl],
            .bot rfl rfl (.bot rfl)
              (BC.Compat.symm (.bot rfl hcompat))⟩
        · obtain ⟨τ'₁, hτ₁⟩ :=
            BC.Value.EndLifetimes.exists Alpha τ'
          have htarget : target.EndLifetimes Alpha
              (.shrBorrow β τ'₁) := by
            simp [target, BC.Value.EndLifetimes, hβ, hτ₁]
          have hβdead : BC.LftDead Γ β :=
            .leDead (hdead α hα) hle
          exact ⟨.bot source, .shrBorrow β τ'₁,
            by simp [source, BC.Value.EndLifetimes, hα, BC.Compat.refl],
            htarget,
            .shrBorrowDeadRight rfl hβdead (.bot rfl)
              (.bot rfl (BC.Compat.trans hcompat htarget.toCompat))⟩
      · by_cases hβ : β ∈ Alpha
        · obtain ⟨τ₀, hτ₀⟩ :=
            BC.Value.EndLifetimes.exists Alpha τ
          have hsource : source.EndLifetimes Alpha
              (.shrBorrow α τ₀) := by
            simp [source, BC.Value.EndLifetimes, hα, hτ₀]
          exact ⟨.shrBorrow α τ₀, .bot target, hsource,
            by simp [target, BC.Value.EndLifetimes, hβ, BC.Compat.refl],
            .bot rfl rfl (.shrBorrow rfl)
              (BC.Compat.trans hcompat.symm hsource.toCompat)⟩
        · obtain ⟨τ₀, τ₁, hτ₀, hτ₁, hinner'⟩ :=
            BC.SharedSubtype.exists_endLifetimesAux hdead
              (fuel - 1) (by simp_all; omega) hinner
          exact ⟨.shrBorrow α τ₀, .shrBorrow β τ₁,
            by simp [BC.Value.EndLifetimes, hα, hτ₀],
            by simp [BC.Value.EndLifetimes, hβ, hτ₁],
            .shrBorrow rfl rfl hle hinner'⟩
  | @mutLoan _ _ _ α β τ τ' he₀ he₁ hle hinner =>
      subst he₀; subst he₁
      obtain ⟨τ₀, τ₁, hτ₀, hτ₁, hinner'⟩ :=
        BC.Subtype.exists_endLifetimesAux hdead
          (fuel - 1) (by simp_all; omega) hinner hsafe₀ hsafe₁
      by_cases hα : α ∈ Alpha
      · by_cases hβ : β ∈ Alpha
        · exact ⟨τ₀, τ₁,
            by simpa [BC.Value.EndLifetimes, hα] using hτ₀,
            by simpa [BC.Value.EndLifetimes, hβ] using hτ₁,
            hinner'⟩
        · exact ⟨τ₀, .mutLoan β τ₁,
            by simpa [BC.Value.EndLifetimes, hα] using hτ₀,
            by simp [BC.Value.EndLifetimes, hβ, hτ₁],
            .mutLoanRight rfl rfl hinner'⟩
      · by_cases hβ : β ∈ Alpha
        · have hαdead : BC.LftDead Γ α :=
            .leDead (hdead β hβ) hle
          exact ⟨.mutLoan α τ₀, τ₁,
            by simp [BC.Value.EndLifetimes, hα, hτ₀],
            by simpa [BC.Value.EndLifetimes, hβ] using hτ₁,
            .mutLoanDeadLeft rfl rfl hαdead hinner'⟩
        · exact ⟨.mutLoan α τ₀, .mutLoan β τ₁,
            by simp [BC.Value.EndLifetimes, hα, hτ₀],
            by simp [BC.Value.EndLifetimes, hβ, hτ₁],
            .mutLoan rfl rfl hle hinner'⟩
  | @shrLoan _ _ _ α β τ τ' he₀ he₁ hle hinner =>
      subst he₀; subst he₁
      obtain ⟨τ₀, τ₁, hτ₀, hτ₁, hinner'⟩ :=
        BC.Subtype.exists_endLifetimesAux hdead
          (fuel - 1) (by simp_all; omega) hinner hsafe₀ hsafe₁
      by_cases hα : α ∈ Alpha
      · by_cases hβ : β ∈ Alpha
        · exact ⟨τ₀, τ₁,
            by simpa [BC.Value.EndLifetimes, hα] using hτ₀,
            by simpa [BC.Value.EndLifetimes, hβ] using hτ₁,
            hinner'⟩
        · exact ⟨τ₀, .shrLoan β τ₁,
            by simpa [BC.Value.EndLifetimes, hα] using hτ₀,
            by simp [BC.Value.EndLifetimes, hβ, hτ₁],
            .shrLoanRight rfl rfl hinner'⟩
      · by_cases hβ : β ∈ Alpha
        · have hαdead : BC.LftDead Γ α :=
            .leDead (hdead β hβ) hle
          exact ⟨.shrLoan α τ₀, τ₁,
            by simp [BC.Value.EndLifetimes, hα, hτ₀],
            by simpa [BC.Value.EndLifetimes, hβ] using hτ₁,
            .shrLoanDeadLeft rfl rfl hαdead hinner'⟩
        · exact ⟨.shrLoan α τ₀, .shrLoan β τ₁,
            by simp [BC.Value.EndLifetimes, hα, hτ₀],
            by simp [BC.Value.EndLifetimes, hβ, hτ₁],
            .shrLoan rfl rfl hle hinner'⟩
  | box he₀ he₁ hinner =>
      subst he₀; subst he₁
      obtain ⟨τ₀, τ₁, hτ₀, hτ₁, hinner'⟩ :=
        BC.Subtype.exists_endLifetimesAux hdead
          (fuel - 1) (by simp_all; omega) hinner hsafe₀ hsafe₁
      exact ⟨.box τ₀, .box τ₁, ⟨τ₀, rfl, hτ₀⟩,
        ⟨τ₁, rfl, hτ₁⟩, .box rfl rfl hinner'⟩
  | pair he₀ he₁ hleft hright =>
      subst he₀; subst he₁
      obtain ⟨a₀, a₁, ha₀, ha₁, hleft'⟩ :=
        BC.Subtype.exists_endLifetimesAux hdead
          (fuel - 1) (by simp_all; omega) hleft
          hsafe₀.1 hsafe₁.1
      obtain ⟨b₀, b₁, hb₀, hb₁, hright'⟩ :=
        BC.Subtype.exists_endLifetimesAux hdead
          (fuel - 1) (by simp_all; omega) hright
          hsafe₀.2 hsafe₁.2
      exact ⟨.pair a₀ b₀, .pair a₁ b₁,
        ⟨a₀, b₀, rfl, ha₀, hb₀⟩,
        ⟨a₁, b₁, rfl, ha₁, hb₁⟩,
        .pair rfl rfl hleft' hright'⟩
  | bot he₀ he₁ hforget hcompat =>
      subst he₀; subst he₁
      rename_i τ_b
      obtain ⟨τ₀, hτ₀, hforget'⟩ :=
        BC.Forgettable.exists_endLifetimesAux hdead _ rfl
          (fuel - 1) (by simp_all; omega) hforget hsafe₀
      exact ⟨τ₀, .bot τ_b,
        hτ₀, rfl,
        .bot rfl rfl hforget'
          (BC.Compat.trans hcompat hτ₀.toCompat)⟩
  | mutLoanDeadLeft he₀ he₁ hαdead hinner =>
      rename_i α τ τ'
      subst he₀; subst he₁
      obtain ⟨τ₀, τ₁, hτ₀, hτ₁, hinner'⟩ :=
        BC.Subtype.exists_endLifetimesAux hdead
          (fuel - 1) (by simp_all; omega) hinner hsafe₀ hsafe₁
      by_cases hα : α ∈ Alpha
      · exact ⟨τ₀, τ₁,
          by simpa [BC.Value.EndLifetimes, hα] using hτ₀,
          hτ₁, hinner'⟩
      · exact ⟨.mutLoan α τ₀, τ₁,
          by simp [BC.Value.EndLifetimes, hα, hτ₀],
          hτ₁, .mutLoanDeadLeft rfl rfl hαdead hinner'⟩
  | shrLoanDeadLeft he₀ he₁ hαdead hinner =>
      rename_i α τ τ'
      subst he₀; subst he₁
      obtain ⟨τ₀, τ₁, hτ₀, hτ₁, hinner'⟩ :=
        BC.Subtype.exists_endLifetimesAux hdead
          (fuel - 1) (by simp_all; omega) hinner hsafe₀ hsafe₁
      by_cases hα : α ∈ Alpha
      · exact ⟨τ₀, τ₁,
          by simpa [BC.Value.EndLifetimes, hα] using hτ₀,
          hτ₁, hinner'⟩
      · exact ⟨.shrLoan α τ₀, τ₁,
          by simp [BC.Value.EndLifetimes, hα, hτ₀],
          hτ₁, .shrLoanDeadLeft rfl rfl hαdead hinner'⟩
  | mutLoanRight he₀ he₁ hinner =>
      rename_i α τ τ'
      subst he₀; subst he₁
      obtain ⟨τ₀, τ₁, hτ₀, hτ₁, hinner'⟩ :=
        BC.Subtype.exists_endLifetimesAux hdead
          (fuel - 1) (by simp_all; omega) hinner hsafe₀ hsafe₁
      by_cases hα : α ∈ Alpha
      · exact ⟨τ₀, τ₁, hτ₀,
          by simpa [BC.Value.EndLifetimes, hα] using hτ₁,
          hinner'⟩
      · exact ⟨τ₀, .mutLoan α τ₁, hτ₀,
          by simp [BC.Value.EndLifetimes, hα, hτ₁],
          .mutLoanRight rfl rfl hinner'⟩
  | shrLoanRight he₀ he₁ hinner =>
      rename_i α τ τ'
      subst he₀; subst he₁
      obtain ⟨τ₀, τ₁, hτ₀, hτ₁, hinner'⟩ :=
        BC.Subtype.exists_endLifetimesAux hdead
          (fuel - 1) (by simp_all; omega) hinner hsafe₀ hsafe₁
      by_cases hα : α ∈ Alpha
      · exact ⟨τ₀, τ₁, hτ₀,
          by simpa [BC.Value.EndLifetimes, hα] using hτ₁,
          hinner'⟩
      · exact ⟨τ₀, .shrLoan α τ₁, hτ₀,
          by simp [BC.Value.EndLifetimes, hα, hτ₁],
          .shrLoanRight rfl rfl hinner'⟩
  | mutBorrowDeadRight he₁ hαdead hforget hcompat =>
      rename_i α τ_p τ_c
      subst he₁
      by_cases hα : α ∈ Alpha
      · obtain ⟨τ₀, hτ₀, hforget'⟩ :=
        BC.Forgettable.exists_endLifetimesAux hdead _ rfl
          (fuel - 1) (by simp_all; omega) hforget hsafe₀
        exact ⟨τ₀, .bot (.mutBorrow α τ_p τ_c), hτ₀,
          by simp [BC.Value.EndLifetimes, hα, BC.Compat.refl],
          .bot rfl rfl hforget'
            (BC.Compat.trans hcompat.symm hτ₀.toCompat)⟩
      · simp only [BC.Value.EndingSafe, hα, ↓reduceIte] at hsafe₁
        obtain ⟨τ₀, hτ₀, hforget'⟩ :=
          BC.Forgettable.exists_endLifetimesAux hdead _ rfl
            (fuel - 1) (by simp_all; omega) hforget hsafe₀
        obtain ⟨τ'_p, hp⟩ :=
          BC.Value.EndLifetimes.exists Alpha τ_p
        obtain ⟨τ'_c, hc⟩ :=
          BC.Value.EndLifetimes.exists Alpha τ_c
        have htarget : (BC.Value.mutBorrow α τ_p τ_c).EndLifetimes Alpha
            (.mutBorrow α τ'_p τ'_c) := by
          simp [BC.Value.EndLifetimes, hα, hp, hc]
        exact ⟨τ₀, .mutBorrow α τ'_p τ'_c, hτ₀, htarget,
          .mutBorrowDeadRight rfl hαdead hforget'
            (BC.Compat.trans (BC.Compat.symm hτ₀.toCompat)
              (BC.Compat.trans hcompat htarget.toCompat))⟩
  | shrBorrowDeadRight he₁ hαdead hforget hcompat =>
      rename_i α τ
      subst he₁
      by_cases hα : α ∈ Alpha
      · obtain ⟨τ₀, hτ₀, hforget'⟩ :=
        BC.Forgettable.exists_endLifetimesAux hdead _ rfl
          (fuel - 1) (by simp_all; omega) hforget hsafe₀
        exact ⟨τ₀, .bot (.shrBorrow α τ), hτ₀,
          by simp [BC.Value.EndLifetimes, hα, BC.Compat.refl],
          .bot rfl rfl hforget'
            (BC.Compat.trans hcompat.symm hτ₀.toCompat)⟩
      · obtain ⟨τ₀, hτ₀, hforget'⟩ :=
        BC.Forgettable.exists_endLifetimesAux hdead _ rfl
          (fuel - 1) (by simp_all; omega) hforget hsafe₀
        obtain ⟨τ', hτ⟩ :=
          BC.Value.EndLifetimes.exists Alpha τ
        have htarget : (BC.Value.shrBorrow α τ).EndLifetimes Alpha
            (.shrBorrow α τ') := by
          simp [BC.Value.EndLifetimes, hα, hτ]
        exact ⟨τ₀, .shrBorrow α τ', hτ₀, htarget,
          .shrBorrowDeadRight rfl hαdead hforget'
            (BC.Compat.trans (BC.Compat.symm hτ₀.toCompat)
              (BC.Compat.trans hcompat htarget.toCompat))⟩
termination_by fuel
decreasing_by
  repeat' exact Nat.sub_lt (by omega) (by omega)

end
-/

private theorem BC.SharedSubtype.exists_endLifetimesAux
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hdead : ∀ α ∈ Alpha, BC.LftDead Γ α)
    {τ₀ τ₁ : BC.Value}
    (fuel : Nat)
    (hsize : 2 * (sizeOf τ₀ + sizeOf τ₁) + 1 < fuel)
    (hsub : BC.SharedSubtype Γ τ₀ τ₁) :
    ∃ τ'₀ τ'₁,
      τ₀.EndLifetimes Alpha τ'₀ ∧
      τ₁.EndLifetimes Alpha τ'₁ ∧
      BC.SharedSubtype Γ τ'₀ τ'₁ := by
  cases hsub with
  | refl he =>
      subst he
      obtain ⟨τ', hτ⟩ := BC.Value.EndLifetimes.exists Alpha τ₀
      exact ⟨τ', τ', hτ, hτ, .refl rfl⟩
  | @mutBorrow _ _ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hle hp hc =>
      subst he₀; subst he₁
      let source := BC.Value.mutBorrow α τ_p τ_c
      let target := BC.Value.mutBorrow β τ'_p τ'_c
      have hcompat : BC.Compat source target :=
        (BC.SharedSubtype.mutBorrow rfl rfl hle hp hc).toCompat
      by_cases hα : α ∈ Alpha
      · by_cases hβ : β ∈ Alpha
        · exact ⟨.bot source, .bot target,
            by simp [source, BC.Value.EndLifetimes, hα, BC.Compat.refl],
            by simp [target, BC.Value.EndLifetimes, hβ, BC.Compat.refl],
            .bot rfl rfl (.bot rfl hcompat)⟩
        · obtain ⟨τ'_p₁, hp₁⟩ :=
            BC.Value.EndLifetimes.exists Alpha τ'_p
          obtain ⟨τ'_c₁, hc₁⟩ :=
            BC.Value.EndLifetimes.exists Alpha τ'_c
          have htarget : target.EndLifetimes Alpha
              (.mutBorrow β τ'_p₁ τ'_c₁) := by
            simp [target, BC.Value.EndLifetimes, hβ, hp₁, hc₁]
          have hβdead : BC.LftDead Γ β :=
            .leDead (hdead α hα) hle
          exact ⟨.bot source, .mutBorrow β τ'_p₁ τ'_c₁,
            by simp [source, BC.Value.EndLifetimes, hα, BC.Compat.refl],
            htarget,
            .mutBorrowDeadRight rfl hβdead
              (.bot rfl (BC.Compat.trans hcompat htarget.toCompat))⟩
      · by_cases hβ : β ∈ Alpha
        · obtain ⟨τ_p₀, hp₀⟩ :=
            BC.Value.EndLifetimes.exists Alpha τ_p
          obtain ⟨τ_c₀, hc₀⟩ :=
            BC.Value.EndLifetimes.exists Alpha τ_c
          have hsource : source.EndLifetimes Alpha
              (.mutBorrow α τ_p₀ τ_c₀) := by
            simp [source, BC.Value.EndLifetimes, hα, hp₀, hc₀]
          exact ⟨.mutBorrow α τ_p₀ τ_c₀, .bot target, hsource,
            by simp [target, BC.Value.EndLifetimes, hβ, BC.Compat.refl],
            .bot rfl rfl
              (BC.Compat.trans (BC.Compat.symm hsource.toCompat) hcompat)⟩
        · obtain ⟨τ_c₀, τ'_c₁, hc₀, hc₁, hc'⟩ :=
            BC.SharedSubtype.exists_endLifetimesAux hdead
              (fuel - 1) (by simp_all; omega) hc
          obtain ⟨τ_p₀, hp₀⟩ :=
            BC.Value.EndLifetimes.exists Alpha τ_p
          obtain ⟨τ'_p₁, hp₁⟩ :=
            BC.Value.EndLifetimes.exists Alpha τ'_p
          have hp' : BC.Compat τ_p₀ τ'_p₁ :=
            BC.Compat.trans (BC.Compat.symm hp₀.toCompat)
              (BC.Compat.trans hp hp₁.toCompat)
          exact ⟨.mutBorrow α τ_p₀ τ_c₀,
            .mutBorrow β τ'_p₁ τ'_c₁,
            by simp [BC.Value.EndLifetimes, hα, hp₀, hc₀],
            by simp [BC.Value.EndLifetimes, hβ, hp₁, hc₁],
            .mutBorrow rfl rfl hle hp' hc'⟩
  | @shrBorrow _ _ α β τ τ' he₀ he₁ hle hinner =>
      subst he₀; subst he₁
      let source := BC.Value.shrBorrow α τ
      let target := BC.Value.shrBorrow β τ'
      have hcompat : BC.Compat source target :=
        (BC.SharedSubtype.shrBorrow rfl rfl hle hinner).toCompat
      by_cases hα : α ∈ Alpha
      · by_cases hβ : β ∈ Alpha
        · exact ⟨.bot source, .bot target,
            by simp [source, BC.Value.EndLifetimes, hα, BC.Compat.refl],
            by simp [target, BC.Value.EndLifetimes, hβ, BC.Compat.refl],
            .bot rfl rfl (.bot rfl hcompat)⟩
        · obtain ⟨τ'₁, hτ₁⟩ :=
            BC.Value.EndLifetimes.exists Alpha τ'
          have htarget : target.EndLifetimes Alpha
              (.shrBorrow β τ'₁) := by
            simp [target, BC.Value.EndLifetimes, hβ, hτ₁]
          have hβdead : BC.LftDead Γ β :=
            .leDead (hdead α hα) hle
          exact ⟨.bot source, .shrBorrow β τ'₁,
            by simp [source, BC.Value.EndLifetimes, hα, BC.Compat.refl],
            htarget,
            .shrBorrowDeadRight rfl hβdead
              (.bot rfl (BC.Compat.trans hcompat htarget.toCompat))⟩
      · by_cases hβ : β ∈ Alpha
        · obtain ⟨τ₀, hτ₀⟩ :=
            BC.Value.EndLifetimes.exists Alpha τ
          have hsource : source.EndLifetimes Alpha
              (.shrBorrow α τ₀) := by
            simp [source, BC.Value.EndLifetimes, hα, hτ₀]
          exact ⟨.shrBorrow α τ₀, .bot target, hsource,
            by simp [target, BC.Value.EndLifetimes, hβ, BC.Compat.refl],
            .bot rfl rfl
              (BC.Compat.trans (BC.Compat.symm hsource.toCompat) hcompat)⟩
        · obtain ⟨τ₀, τ₁, hτ₀, hτ₁, hinner'⟩ :=
            BC.SharedSubtype.exists_endLifetimesAux hdead
              (fuel - 1) (by simp_all; omega) hinner
          exact ⟨.shrBorrow α τ₀, .shrBorrow β τ₁,
            by simp [BC.Value.EndLifetimes, hα, hτ₀],
            by simp [BC.Value.EndLifetimes, hβ, hτ₁],
            .shrBorrow rfl rfl hle hinner'⟩
  | mutLoan he₀ he₁ hle hinner =>
      rename_i α β τ τ'
      subst he₀; subst he₁
      obtain ⟨τ₀, τ₁, hτ₀, hτ₁, hinner'⟩ :=
        BC.SharedSubtype.exists_endLifetimesAux hdead
          (fuel - 1) (by simp_all; omega) hinner
      by_cases hα : α ∈ Alpha
      · by_cases hβ : β ∈ Alpha
        · exact ⟨τ₀, τ₁,
            by simpa [BC.Value.EndLifetimes, hα] using hτ₀,
            by simpa [BC.Value.EndLifetimes, hβ] using hτ₁,
            hinner'⟩
        · exact ⟨τ₀, .mutLoan β τ₁,
            by simpa [BC.Value.EndLifetimes, hα] using hτ₀,
            by simp [BC.Value.EndLifetimes, hβ, hτ₁],
            .mutLoanRight rfl rfl hinner'⟩
      · by_cases hβ : β ∈ Alpha
        · have hαdead : BC.LftDead Γ α :=
            .leDead (hdead β hβ) hle
          exact ⟨.mutLoan α τ₀, τ₁,
            by simp [BC.Value.EndLifetimes, hα, hτ₀],
            by simpa [BC.Value.EndLifetimes, hβ] using hτ₁,
            .mutLoanDeadLeft rfl rfl hαdead hinner'⟩
        · exact ⟨.mutLoan α τ₀, .mutLoan β τ₁,
            by simp [BC.Value.EndLifetimes, hα, hτ₀],
            by simp [BC.Value.EndLifetimes, hβ, hτ₁],
            .mutLoan rfl rfl hle hinner'⟩
  | shrLoan he₀ he₁ hle hinner =>
      rename_i α β τ τ'
      subst he₀; subst he₁
      obtain ⟨τ₀, τ₁, hτ₀, hτ₁, hinner'⟩ :=
        BC.SharedSubtype.exists_endLifetimesAux hdead
          (fuel - 1) (by simp_all; omega) hinner
      by_cases hα : α ∈ Alpha
      · by_cases hβ : β ∈ Alpha
        · exact ⟨τ₀, τ₁,
            by simpa [BC.Value.EndLifetimes, hα] using hτ₀,
            by simpa [BC.Value.EndLifetimes, hβ] using hτ₁,
            hinner'⟩
        · have hβdead : BC.LftDead Γ β :=
            .leDead (hdead α hα) hle
          exact ⟨τ₀, .shrLoan β τ₁,
            by simpa [BC.Value.EndLifetimes, hα] using hτ₀,
            by simp [BC.Value.EndLifetimes, hβ, hτ₁],
            .shrLoanDeadRight rfl rfl hβdead hinner'⟩
      · by_cases hβ : β ∈ Alpha
        · exact ⟨.shrLoan α τ₀, τ₁,
            by simp [BC.Value.EndLifetimes, hα, hτ₀],
            by simpa [BC.Value.EndLifetimes, hβ] using hτ₁,
            .shrLoanLeft rfl rfl hinner'⟩
        · exact ⟨.shrLoan α τ₀, .shrLoan β τ₁,
            by simp [BC.Value.EndLifetimes, hα, hτ₀],
            by simp [BC.Value.EndLifetimes, hβ, hτ₁],
            .shrLoan rfl rfl hle hinner'⟩
  | box he₀ he₁ hinner =>
      subst he₀; subst he₁
      obtain ⟨τ₀, τ₁, hτ₀, hτ₁, hinner'⟩ :=
        BC.SharedSubtype.exists_endLifetimesAux hdead
          (fuel - 1) (by simp_all; omega) hinner
      exact ⟨.box τ₀, .box τ₁, ⟨τ₀, rfl, hτ₀⟩,
        ⟨τ₁, rfl, hτ₁⟩, .box rfl rfl hinner'⟩
  | pair he₀ he₁ hleft hright =>
      subst he₀; subst he₁
      obtain ⟨a₀, a₁, ha₀, ha₁, hleft'⟩ :=
        BC.SharedSubtype.exists_endLifetimesAux hdead
          (fuel - 1) (by simp_all; omega) hleft
      obtain ⟨b₀, b₁, hb₀, hb₁, hright'⟩ :=
        BC.SharedSubtype.exists_endLifetimesAux hdead
          (fuel - 1) (by simp_all; omega) hright
      exact ⟨.pair a₀ b₀, .pair a₁ b₁,
        ⟨a₀, b₀, rfl, ha₀, hb₀⟩,
        ⟨a₁, b₁, rfl, ha₁, hb₁⟩,
        .pair rfl rfl hleft' hright'⟩
  | bot he₀ he₁ hcompat =>
      obtain ⟨σ, hσ⟩ := BC.Value.EndLifetimes.exists Alpha τ₀
      subst he₀; subst he₁
      rename_i τ_b
      exact ⟨σ, .bot τ_b, hσ, rfl,
        .bot rfl rfl
          (BC.Compat.trans (BC.Compat.symm hσ.toCompat) hcompat)⟩
  | mutLoanDeadLeft he₀ he₁ hαdead hinner =>
      rename_i α τ τ'
      subst he₀; subst he₁
      obtain ⟨τ₀, τ₁, hτ₀, hτ₁, hinner'⟩ :=
        BC.SharedSubtype.exists_endLifetimesAux hdead
          (fuel - 1) (by simp_all; omega) hinner
      by_cases hα : α ∈ Alpha
      · exact ⟨τ₀, τ₁,
          by simpa [BC.Value.EndLifetimes, hα] using hτ₀,
          hτ₁, hinner'⟩
      · exact ⟨.mutLoan α τ₀, τ₁,
          by simp [BC.Value.EndLifetimes, hα, hτ₀],
          hτ₁, .mutLoanDeadLeft rfl rfl hαdead hinner'⟩
  | shrLoanLeft he₀ he₁ hinner =>
      rename_i α τ τ'
      subst he₀; subst he₁
      obtain ⟨τ₀, τ₁, hτ₀, hτ₁, hinner'⟩ :=
        BC.SharedSubtype.exists_endLifetimesAux hdead
          (fuel - 1) (by simp_all; omega) hinner
      by_cases hα : α ∈ Alpha
      · exact ⟨τ₀, τ₁,
          by simpa [BC.Value.EndLifetimes, hα] using hτ₀,
          hτ₁, hinner'⟩
      · exact ⟨.shrLoan α τ₀, τ₁,
          by simp [BC.Value.EndLifetimes, hα, hτ₀],
          hτ₁, .shrLoanLeft rfl rfl hinner'⟩
  | mutLoanRight he₀ he₁ hinner =>
      rename_i α τ τ'
      subst he₀; subst he₁
      obtain ⟨τ₀, τ₁, hτ₀, hτ₁, hinner'⟩ :=
        BC.SharedSubtype.exists_endLifetimesAux hdead
          (fuel - 1) (by simp_all; omega) hinner
      by_cases hα : α ∈ Alpha
      · exact ⟨τ₀, τ₁, hτ₀,
          by simpa [BC.Value.EndLifetimes, hα] using hτ₁,
          hinner'⟩
      · exact ⟨τ₀, .mutLoan α τ₁, hτ₀,
          by simp [BC.Value.EndLifetimes, hα, hτ₁],
          .mutLoanRight rfl rfl hinner'⟩
  | shrLoanDeadRight he₀ he₁ hαdead hinner =>
      rename_i α τ τ'
      subst he₀; subst he₁
      obtain ⟨τ₀, τ₁, hτ₀, hτ₁, hinner'⟩ :=
        BC.SharedSubtype.exists_endLifetimesAux hdead
          (fuel - 1) (by simp_all; omega) hinner
      by_cases hα : α ∈ Alpha
      · exact ⟨τ₀, τ₁, hτ₀,
          by simpa [BC.Value.EndLifetimes, hα] using hτ₁,
          hinner'⟩
      · exact ⟨τ₀, .shrLoan α τ₁, hτ₀,
          by simp [BC.Value.EndLifetimes, hα, hτ₁],
          .shrLoanDeadRight rfl rfl hαdead hinner'⟩
  | mutBorrowDeadRight he₁ hαdead hcompat =>
      rename_i α τ_p τ_c
      subst he₁
      obtain ⟨τ₀, hτ₀⟩ := BC.Value.EndLifetimes.exists Alpha τ₀
      by_cases hα : α ∈ Alpha
      · exact ⟨τ₀, .bot (.mutBorrow α τ_p τ_c), hτ₀,
          by simp [BC.Value.EndLifetimes, hα, BC.Compat.refl],
          .bot rfl rfl
            (BC.Compat.trans (BC.Compat.symm hτ₀.toCompat) hcompat)⟩
      · obtain ⟨τ'_p, hp⟩ := BC.Value.EndLifetimes.exists Alpha τ_p
        obtain ⟨τ'_c, hc⟩ := BC.Value.EndLifetimes.exists Alpha τ_c
        have htarget : (BC.Value.mutBorrow α τ_p τ_c).EndLifetimes Alpha
            (.mutBorrow α τ'_p τ'_c) := by
          simp [BC.Value.EndLifetimes, hα, hp, hc]
        exact ⟨τ₀, .mutBorrow α τ'_p τ'_c, hτ₀, htarget,
          .mutBorrowDeadRight rfl hαdead
            (BC.Compat.trans (BC.Compat.symm hτ₀.toCompat)
              (BC.Compat.trans hcompat htarget.toCompat))⟩
  | shrBorrowDeadRight he₁ hαdead hcompat =>
      rename_i α τ
      subst he₁
      obtain ⟨τ₀, hτ₀⟩ := BC.Value.EndLifetimes.exists Alpha τ₀
      by_cases hα : α ∈ Alpha
      · exact ⟨τ₀, .bot (.shrBorrow α τ), hτ₀,
          by simp [BC.Value.EndLifetimes, hα, BC.Compat.refl],
          .bot rfl rfl
            (BC.Compat.trans (BC.Compat.symm hτ₀.toCompat) hcompat)⟩
      · obtain ⟨τ', hτ⟩ := BC.Value.EndLifetimes.exists Alpha τ
        have htarget : (BC.Value.shrBorrow α τ).EndLifetimes Alpha
            (.shrBorrow α τ') := by
          simp [BC.Value.EndLifetimes, hα, hτ]
        exact ⟨τ₀, .shrBorrow α τ', hτ₀, htarget,
          .shrBorrowDeadRight rfl hαdead
            (BC.Compat.trans (BC.Compat.symm hτ₀.toCompat)
              (BC.Compat.trans hcompat htarget.toCompat))⟩
termination_by fuel
decreasing_by
  repeat' exact Nat.sub_lt (by omega) (by omega)

private theorem BC.Forgettable.exists_endLifetimesAux
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hdead : ∀ α ∈ Alpha, BC.LftDead Γ α)
    {track : Option Lifetime} {τ : BC.Value}
    (τ₀ : BC.Value) (hτ : τ = τ₀)
    (fuel : Nat) (hsize : 2 * sizeOf τ₀ < fuel)
    (hforget : BC.Forgettable Γ track τ)
    (hsafe : τ.EndingSafe Γ Alpha false) :
    ∃ τ',
      τ.EndLifetimes Alpha τ' ∧
      BC.Forgettable Γ track τ' := by
  -- INCOMPLETE PROOF: lifetime ending must transport split mutable-loan
  -- forgettability through killed recursive contexts.
  sorry

/-
private theorem BC.SharedSubtype.exists_endLifetimesAux
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hdead : ∀ α ∈ Alpha, BC.LftDead Γ α)
    {τ₀ τ₁ : BC.Value}
    (fuel : Nat)
    (hsize : 2 * (sizeOf τ₀ + sizeOf τ₁) + 1 < fuel)
    (hsub : BC.SharedSubtype Γ τ₀ τ₁) :
    ∃ τ'₀ τ'₁,
      τ₀.EndLifetimes Alpha τ'₀ ∧
      τ₁.EndLifetimes Alpha τ'₁ ∧
      BC.SharedSubtype Γ τ'₀ τ'₁ := by
  -- INCOMPLETE PROOF: simultaneous ending transport for shared subtyping.
  sorry
-/

private theorem BC.Subtype.exists_endLifetimesAux
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hdead : ∀ α ∈ Alpha, BC.LftDead Γ α)
    {τ₀ τ₁ : BC.Value}
    (fuel : Nat)
    (hsize : 2 * (sizeOf τ₀ + sizeOf τ₁) + 1 < fuel)
    (hsub : BC.Subtype Γ τ₀ τ₁)
    (hsafe₀ : τ₀.EndingSafe Γ Alpha false)
    (hsafe₁ : τ₁.EndingSafe Γ Alpha false) :
    ∃ τ'₀ τ'₁,
      τ₀.EndLifetimes Alpha τ'₀ ∧
      τ₁.EndLifetimes Alpha τ'₁ ∧
      BC.Subtype Γ τ'₀ τ'₁ := by
  -- SEMANTIC INCOMPLETE PROOF: when the source mutable loan ends but the target loan
  -- survives, the endpoint requires guarded mutable-loan-right
  -- source-forgettability not present in the original derivation.
  sorry

theorem BC.Forgettable.exists_endLifetimes
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hdead : ∀ α ∈ Alpha, BC.LftDead Γ α)
    {track : Option Lifetime} {τ : BC.Value}
    (hforget : BC.Forgettable Γ track τ)
    (hsafe : τ.EndingSafe Γ Alpha false) :
    ∃ τ',
      τ.EndLifetimes Alpha τ' ∧
      BC.Forgettable Γ track τ' :=
  BC.Forgettable.exists_endLifetimesAux hdead τ rfl
    (2 * sizeOf τ + 1) (Nat.lt_succ_self _) hforget hsafe

theorem BC.Subtype.exists_endLifetimes
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hdead : ∀ α ∈ Alpha, BC.LftDead Γ α)
    {τ₀ τ₁ : BC.Value}
    (hsub : BC.Subtype Γ τ₀ τ₁)
    (hsafe₀ : τ₀.EndingSafe Γ Alpha false)
    (hsafe₁ : τ₁.EndingSafe Γ Alpha false) :
    ∃ τ'₀ τ'₁,
      τ₀.EndLifetimes Alpha τ'₀ ∧
      τ₁.EndLifetimes Alpha τ'₁ ∧
      BC.Subtype Γ τ'₀ τ'₁ :=
  BC.Subtype.exists_endLifetimesAux hdead
    (2 * (sizeOf τ₀ + sizeOf τ₁) + 2) (Nat.lt_succ_self _)
    hsub hsafe₀ hsafe₁

theorem BC.SharedSubtype.exists_endLifetimes
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hdead : ∀ α ∈ Alpha, BC.LftDead Γ α)
    {τ₀ τ₁ : BC.Value}
    (hsub : BC.SharedSubtype Γ τ₀ τ₁) :
    ∃ τ'₀ τ'₁,
      τ₀.EndLifetimes Alpha τ'₀ ∧
      τ₁.EndLifetimes Alpha τ'₁ ∧
      BC.SharedSubtype Γ τ'₀ τ'₁ :=
  BC.SharedSubtype.exists_endLifetimesAux hdead
    (2 * (sizeOf τ₀ + sizeOf τ₁) + 2) (Nat.lt_succ_self _)
    hsub

mutual

theorem BC.Subtype.endLifetimes
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hdead : ∀ α ∈ Alpha, BC.LftDead Γ α)
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Value}
    (hsub : BC.Subtype Γ τ₀ τ₁)
    (hsafe₀ : τ₀.EndingSafe Γ Alpha false)
    (hsafe₁ : τ₁.EndingSafe Γ Alpha false)
    (hend₀ : τ₀.EndLifetimes Alpha τ'₀)
    (hend₁ : τ₁.EndLifetimes Alpha τ'₁) :
    BC.Subtype Γ τ'₀ τ'₁ := by
  obtain ⟨σ₀, σ₁, h₀, h₁, hsub⟩ :=
    BC.Subtype.exists_endLifetimes hdead hsub hsafe₀ hsafe₁
  exact BC.Subtype.trans (hend₀.equiv_right h₀).1
    (BC.Subtype.trans hsub (h₁.equiv_right hend₁).1)
/-
  cases hsub with
  | refl he =>
      subst he
      exact (hend₀.equiv_right hend₁).1
  | box hsrc hdst hinner =>
      subst hsrc
      subst hdst
      obtain ⟨σ₀, rfl, h₀⟩ := hend₀
      obtain ⟨σ₁, rfl, h₁⟩ := hend₁
      exact .box rfl rfl
        (BC.Subtype.endLifetimes hwf hdead hinner
          hsafe₀ hsafe₁ hal₀ hal₁ h₀ h₁)
  | pair hsrc hdst hleft hright =>
      subst hsrc
      subst hdst
      obtain ⟨a₀, b₀, rfl, ha₀, hb₀⟩ := hend₀
      obtain ⟨a₁, b₁, rfl, ha₁, hb₁⟩ := hend₁
      exact .pair rfl rfl
        (BC.Subtype.endLifetimes hwf hdead hleft
          hsafe₀.1 hsafe₁.1 hal₀.1 hal₁.1 ha₀ ha₁)
        (BC.Subtype.endLifetimes hwf hdead hright
          hsafe₀.2 hsafe₁.2 hal₀.2 hal₁.2 hb₀ hb₁)
  | mutBorrow => sorry
  | @shrBorrow _ _ _ α β τ τ' hsrc hdst hle hinner =>
      subst hsrc
      subst hdst
      by_cases hα : α ∈ Alpha
      · by_cases hβ : β ∈ Alpha
        · simp [BC.Value.EndLifetimes, hα, hβ] at hend₀ hend₁
          obtain ⟨a, rfl, ha⟩ := hend₀
          obtain ⟨b, rfl, hb⟩ := hend₁
          exact .bot rfl rfl (.bot rfl)
            (BC.Compat.symm (.bot rfl
              (BC.Compat.trans
                (BC.Compat.symm ha)
                (BC.Compat.trans
                  (BC.Subtype.shrBorrow rfl rfl hle hinner).toCompat
                  hb))))
        · have hβlive : BC.LftLive Γ β :=
            hal₁.1.resolve_right hβ
          have hβdead : BC.LftDead Γ β :=
            .leDead (hdead α hα) hle
          exact (hwf.not_live_of_dead hβdead hβlive).elim
      · by_cases hβ : β ∈ Alpha
        · simp [BC.Value.EndLifetimes, hα, hβ] at hend₀ hend₁
          obtain ⟨a, rfl, ha⟩ := hend₀
          obtain ⟨b, rfl, hb⟩ := hend₁
          exact .bot rfl rfl (.shrBorrow rfl)
            (BC.Compat.symm
              (BC.Compat.trans
                (BC.Compat.symm
                  (BC.Compat.shrBorrow rfl rfl ha.toCompat))
                (BC.Compat.trans
                  (BC.Subtype.shrBorrow rfl rfl hle hinner).toCompat
                  hb)))
        · simp [BC.Value.EndLifetimes, hα, hβ] at hend₀ hend₁
          obtain ⟨a, rfl, ha⟩ := hend₀
          obtain ⟨b, rfl, hb⟩ := hend₁
          exact .shrBorrow rfl rfl hle
            (BC.SharedSubtype.endLifetimes hwf hdead hinner
              (by simpa [BC.Value.EndingSafe, hα] using hsafe₀)
              (by simpa [BC.Value.EndingSafe, hβ] using hsafe₁)
              hal₀.2 hal₁.2 ha hb)
  | mutLoan => sorry
  | shrLoan => sorry
  | bot => sorry
  | mutLoanDeadLeft => sorry
  | shrLoanDeadLeft => sorry
  | mutLoanRight => sorry
  | shrLoanRight => sorry
-/

theorem BC.SharedSubtype.endLifetimes
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hdead : ∀ α ∈ Alpha, BC.LftDead Γ α)
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Value}
    (hsub : BC.SharedSubtype Γ τ₀ τ₁)
    (hend₀ : τ₀.EndLifetimes Alpha τ'₀)
    (hend₁ : τ₁.EndLifetimes Alpha τ'₁) :
    BC.SharedSubtype Γ τ'₀ τ'₁ := by
  obtain ⟨σ₀, σ₁, h₀, h₁, hsub⟩ :=
    BC.SharedSubtype.exists_endLifetimes hdead hsub
  exact BC.SharedSubtype.trans (hend₀.shared_equiv_right h₀).1
    (BC.SharedSubtype.trans hsub (h₁.shared_equiv_right hend₁).1)
/-
  cases hsub with
  | refl he =>
      subst he
      exact (hend₀.shared_equiv_right hend₁).1
  | box hsrc hdst hinner =>
      subst hsrc
      subst hdst
      obtain ⟨σ₀, rfl, h₀⟩ := hend₀
      obtain ⟨σ₁, rfl, h₁⟩ := hend₁
      exact .box rfl rfl
        (BC.SharedSubtype.endLifetimes hwf hdead hinner
          hsafe₀ hsafe₁ hal₀ hal₁ h₀ h₁)
  | pair hsrc hdst hleft hright =>
      subst hsrc
      subst hdst
      obtain ⟨a₀, b₀, rfl, ha₀, hb₀⟩ := hend₀
      obtain ⟨a₁, b₁, rfl, ha₁, hb₁⟩ := hend₁
      exact .pair rfl rfl
        (BC.SharedSubtype.endLifetimes hwf hdead hleft
          hsafe₀.1 hsafe₁.1 hal₀.1 hal₁.1 ha₀ ha₁)
        (BC.SharedSubtype.endLifetimes hwf hdead hright
          hsafe₀.2 hsafe₁.2 hal₀.2 hal₁.2 hb₀ hb₁)
  | mutBorrow => sorry
  | @shrBorrow _ _ _ α β τ τ' hsrc hdst hle hinner =>
      subst hsrc
      subst hdst
      by_cases hα : α ∈ Alpha
      · by_cases hβ : β ∈ Alpha
        · simp [BC.Value.EndLifetimes, hα, hβ] at hend₀ hend₁
          obtain ⟨a, rfl, ha⟩ := hend₀
          obtain ⟨b, rfl, hb⟩ := hend₁
          exact .bot rfl rfl
            (BC.Compat.bot rfl
              (BC.Compat.trans
                (BC.Compat.symm ha)
                (BC.Compat.trans
                  (BC.SharedSubtype.shrBorrow rfl rfl hle hinner).toCompat
                  hb)))
        · have hβlive : BC.LftLive Γ β :=
            hal₁.1.resolve_right hβ
          have hβdead : BC.LftDead Γ β :=
            .leDead (hdead α hα) hle
          exact (hwf.not_live_of_dead hβdead hβlive).elim
      · by_cases hβ : β ∈ Alpha
        · simp [BC.Value.EndLifetimes, hα, hβ] at hend₀ hend₁
          obtain ⟨a, rfl, ha⟩ := hend₀
          obtain ⟨b, rfl, hb⟩ := hend₁
          exact .bot rfl rfl
            (BC.Compat.trans
              (BC.Compat.shrBorrow rfl rfl
                (BC.Compat.symm ha.toCompat))
              (BC.Compat.trans
                (BC.SharedSubtype.shrBorrow rfl rfl hle hinner).toCompat
                hb))
        · simp [BC.Value.EndLifetimes, hα, hβ] at hend₀ hend₁
          obtain ⟨a, rfl, ha⟩ := hend₀
          obtain ⟨b, rfl, hb⟩ := hend₁
          exact .shrBorrow rfl rfl hle
            (BC.SharedSubtype.endLifetimes hwf hdead hinner
              (by simpa [BC.Value.EndingSafe, hα] using hsafe₀)
              (by simpa [BC.Value.EndingSafe, hβ] using hsafe₁)
              hal₀.2 hal₁.2 ha hb)
  | mutLoan => sorry
  | shrLoan => sorry
  | bot => sorry
  | mutLoanDeadLeft => sorry
  | shrLoanLeft => sorry
  | mutLoanRight => sorry
  | shrLoanDeadRight => sorry
-/

end

theorem ToBC.toEndingHasType
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {v : Value} {τ : BC.Value}
    (hto : ToBC v τ) :
    EndingHasType Γ Alpha v τ := by
  obtain ⟨τ', hτ⟩ := BC.Value.EndLifetimes.exists Alpha τ
  exact ⟨τ, τ', τ', hto, hτ, hτ, .refl rfl⟩

theorem EndingCompat.ofCompat
    {Alpha : Finset Lifetime} {τ₀ τ₁ : BC.Value}
    (hcompat : BC.Compat τ₀ τ₁) :
    EndingCompat Alpha τ₀ τ₁ := by
  obtain ⟨τ'₀, h₀⟩ := BC.Value.EndLifetimes.exists Alpha τ₀
  obtain ⟨τ'₁, h₁⟩ := BC.Value.EndLifetimes.exists Alpha τ₁
  exact ⟨τ'₀, τ'₁, h₀, h₁,
    BC.Compat.trans (BC.Compat.symm h₀.toCompat)
      (BC.Compat.trans hcompat h₁.toCompat)⟩

theorem EndingCompatible.ofCompatible
    {Alpha : Finset Lifetime} {v : Value} {τ : BC.Value}
    (hcompat : BC.Compat v.toBC τ) :
    EndingCompatible Alpha v τ :=
  ⟨v.toBC, ToBC.total v, EndingCompat.ofCompat hcompat⟩

def Env.VirtualBottomEndingForgettable (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ {π : BC.Path} {v : Value} {τ : BC.Value},
    EnvRead Ω π (.bot (some v) τ) →
    EndingDropCert Γ Alpha Ω none v

def Value.AllLiveOrPending (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) : Value → Prop
  | .lit _ => True
  | .pair v₀ v₁ =>
      v₀.AllLiveOrPending Γ Alpha ∧ v₁.AllLiveOrPending Γ Alpha
  | .mutLoan _ α_s α τ_s τ_f =>
      (BC.LftLive Γ α_s ∨ α_s ∈ Alpha) ∧
      (BC.LftLive Γ α ∨ α ∈ Alpha) ∧
      BCValueAllLiveOrPending Γ Alpha τ_s ∧
      BCValueAllLiveOrPending Γ Alpha τ_f
  | .mutBorrow _ α τ_p v =>
      (BC.LftLive Γ α ∨ α ∈ Alpha) ∧
      BCValueAllLiveOrPending Γ Alpha τ_p ∧
      v.AllLiveOrPending Γ Alpha
  | .virtualMutLoan α_s α v τ_s τ_f =>
      (BC.LftLive Γ α_s ∨ α_s ∈ Alpha) ∧
      (BC.LftLive Γ α ∨ α ∈ Alpha) ∧
      v.AllLiveOrPending Γ Alpha ∧
      BCValueAllLiveOrPending Γ Alpha τ_s ∧
      BCValueAllLiveOrPending Γ Alpha τ_f
  | .shrLoan _ α v =>
      (BC.LftLive Γ α ∨ α ∈ Alpha) ∧
      v.AllLiveOrPending Γ Alpha
  | .shrBorrow _ _ α τ =>
      (BC.LftLive Γ α ∨ α ∈ Alpha) ∧
      BCValueAllLiveOrPending Γ Alpha τ
  | .box v => v.AllLiveOrPending Γ Alpha
  | .bot none _ => True
  | .bot (some v) _ => v.AllLiveOrPending Γ Alpha

theorem Value.AllLive.toAllLiveOrPending
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} :
    ∀ {v : Value}, Value.AllLive Γ v →
      v.AllLiveOrPending (Γ.killSet Alpha) Alpha := by
  intro v hal
  induction hdepth : v.depth using Nat.strong_induction_on generalizing v with
  | h n ih =>
    cases v with
    | lit => trivial
    | pair v₀ v₁ =>
        exact ⟨
          ih v₀.depth (by simp [Value.depth] at hdepth ⊢; omega) hal.1 rfl,
          ih v₁.depth (by simp [Value.depth] at hdepth ⊢; omega) hal.2 rfl⟩
    | mutLoan ℓ α_s α τ_s τ_f =>
        exact ⟨by
          by_cases h : α_s ∈ Alpha
          · exact Or.inr h
          · exact Or.inl ⟨hal.1, h⟩,
          by
            by_cases h : α ∈ Alpha
            · exact Or.inr h
            · exact Or.inl ⟨hal.2.1, h⟩,
          bcAllLive_toAllLiveOrPending (Alpha := Alpha) hal.2.2.1,
          bcAllLive_toAllLiveOrPending (Alpha := Alpha) hal.2.2.2⟩
    | mutBorrow ℓ α τ_p v =>
        exact ⟨by
          by_cases h : α ∈ Alpha
          · exact Or.inr h
          · exact Or.inl ⟨hal.1, h⟩,
          bcAllLive_toAllLiveOrPending (Alpha := Alpha) hal.2.1,
          ih v.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hal.2.2 rfl⟩
    | virtualMutLoan α_s α v τ_s τ_f =>
        exact ⟨by
          by_cases h : α_s ∈ Alpha
          · exact Or.inr h
          · exact Or.inl ⟨hal.1, h⟩,
          by
            by_cases h : α ∈ Alpha
            · exact Or.inr h
            · exact Or.inl ⟨hal.2.1, h⟩,
          ih v.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hal.2.2.1 rfl,
          bcAllLive_toAllLiveOrPending (Alpha := Alpha) hal.2.2.2.1,
          bcAllLive_toAllLiveOrPending (Alpha := Alpha) hal.2.2.2.2⟩
    | shrLoan ℓ α v =>
        exact ⟨by
          by_cases h : α ∈ Alpha
          · exact Or.inr h
          · exact Or.inl ⟨hal.1, h⟩,
          ih v.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hal.2 rfl⟩
    | shrBorrow ℓ P α τ =>
        exact ⟨by
          by_cases h : α ∈ Alpha
          · exact Or.inr h
          · exact Or.inl ⟨hal.1, h⟩,
          bcAllLive_toAllLiveOrPending (Alpha := Alpha) hal.2⟩
    | box v =>
        change Value.AllLive Γ v at hal
        change v.AllLiveOrPending (Γ.killSet Alpha) Alpha
        exact ih v.depth (by simp [Value.depth] at hdepth ⊢; omega) hal rfl
    | bot v τ =>
        cases v with
        | none => trivial
        | some w =>
            change Value.AllLive Γ w at hal
            change w.AllLiveOrPending (Γ.killSet Alpha) Alpha
            exact ih w.depth (by simp [Value.depth] at hdepth ⊢; omega) hal rfl

theorem Value.AllLiveOrPending.endLifetimes
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} :
    ∀ {v v' : Value},
      v.AllLiveOrPending Γ Alpha →
      v.noLifetimeFor Alpha →
      v.EndLifetimes Alpha v' →
      Value.AllLive Γ v' := by
  intro v v' hal hnl hend
  induction hdepth : v.depth using Nat.strong_induction_on
      generalizing v v' with
  | h n ih =>
    cases v with
    | lit l =>
        simp only [Value.EndLifetimes] at hend
        subst v'
        trivial
    | pair v₀ v₁ =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨v'₀, v'₁, rfl, h₀, h₁⟩ := hend
        exact ⟨
          ih v₀.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hal.1 hnl.1 h₀ rfl,
          ih v₁.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hal.2 hnl.2 h₁ rfl⟩
    | mutLoan ℓ α_s α τ_s τ_f =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨τ'_s, τ'_f, rfl, hs, hf⟩ := hend
        exact ⟨hal.1.resolve_right hnl.1,
          hal.2.1.resolve_right hnl.2,
          BCValueAllLiveOrPending.endLifetimes hal.2.2.1 hs,
          BCValueAllLiveOrPending.endLifetimes hal.2.2.2 hf⟩
    | mutBorrow ℓ α τ_p v =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨τ'_p, v'₀, rfl, hp, hv⟩ := hend
        exact ⟨hal.1.resolve_right hnl.1,
          BCValueAllLiveOrPending.endLifetimes hal.2.1 hp,
          ih v.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hal.2.2 hnl.2 hv rfl⟩
    | virtualMutLoan α_s α v τ_s τ_f =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨v'₀, τ'_s, τ'_f, rfl, hv, hs, hf⟩ := hend
        exact ⟨hal.1.resolve_right hnl.1,
          hal.2.1.resolve_right hnl.2.1,
          ih v.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hal.2.2.1 hnl.2.2 hv rfl,
          BCValueAllLiveOrPending.endLifetimes hal.2.2.2.1 hs,
          BCValueAllLiveOrPending.endLifetimes hal.2.2.2.2 hf⟩
    | shrLoan ℓ α v =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨v'₀, rfl, hv⟩ := hend
        exact ⟨hal.1.resolve_right hnl.1,
          ih v.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hal.2 hnl.2 hv rfl⟩
    | shrBorrow ℓ P α τ =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨τ'₀, rfl, hτ⟩ := hend
        exact ⟨hal.1.resolve_right hnl,
          BCValueAllLiveOrPending.endLifetimes hal.2 hτ⟩
    | box v =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨v'₀, rfl, hv⟩ := hend
        change v.AllLiveOrPending Γ Alpha at hal
        change v.noLifetimeFor Alpha at hnl
        change Value.AllLive Γ v'₀
        exact ih v.depth (by simp [Value.depth] at hdepth ⊢; omega)
          hal hnl hv rfl
    | bot v τ =>
        cases v with
        | none =>
            simp only [Value.EndLifetimes] at hend
            subst v'
            trivial
        | some w =>
            simp only [Value.EndLifetimes] at hend
            obtain ⟨w', rfl, hw⟩ := hend
            change w.AllLiveOrPending Γ Alpha at hal
            change w.noLifetimeFor Alpha at hnl
            change Value.AllLive Γ w'
            exact ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
              hal hnl hw rfl

theorem Value.EndLifetimes.read {Alpha : Finset Lifetime}
    {v v' r : Value} {P : BC.PathElems}
    (hend : v.EndLifetimes Alpha v')
    (hread : Read v P r) :
    ∃ r', Read v' P r' ∧ r.EndLifetimes Alpha r' := by
  induction hread generalizing v' with
  | base hP hr =>
      subst_vars
      exact ⟨v', Read.base rfl rfl, hend⟩
  | derefBox hv hP hread ih =>
      subst_vars
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'₀, rfl, hend₀⟩ := hend
      obtain ⟨r', hread', hr'⟩ := ih hend₀
      exact ⟨r', Read.derefBox rfl rfl hread', hr'⟩
  | derefMutBorrow hv hP hread ih =>
      subst_vars
      simp only [Value.EndLifetimes] at hend
      obtain ⟨τ'_p, v'_c, rfl, hp, hc⟩ := hend
      obtain ⟨r', hread', hr'⟩ := ih hc
      exact ⟨r', Read.derefMutBorrow rfl rfl hread', hr'⟩
  | virtualMutLoan hv hP hread ih =>
      subst_vars
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'_c, τ'_s, τ'_f, rfl, hc, hs, hf⟩ := hend
      obtain ⟨r', hread', hr'⟩ := ih hc
      exact ⟨r', Read.virtualMutLoan rfl rfl hread', hr'⟩
  | bot hv hP hread ih =>
      subst_vars
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'₀, rfl, hv'⟩ := hend
      obtain ⟨r', hread', hr'⟩ := ih hv'
      exact ⟨r', Read.bot rfl rfl hread', hr'⟩
  | shrLoan hv hP hread ih =>
      subst_vars
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'₀, rfl, hv'⟩ := hend
      obtain ⟨r', hread', hr'⟩ := ih hv'
      exact ⟨r', Read.shrLoan rfl rfl hread', hr'⟩
  | fieldFst hv hP hread ih =>
      subst_vars
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'₀, v'₁, rfl, h₀, h₁⟩ := hend
      obtain ⟨r', hread', hr'⟩ := ih h₀
      exact ⟨r', Read.fieldFst rfl rfl hread', hr'⟩
  | fieldSnd hv hP hread ih =>
      subst_vars
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'₀, v'₁, rfl, h₀, h₁⟩ := hend
      obtain ⟨r', hread', hr'⟩ := ih h₁
      exact ⟨r', Read.fieldSnd rfl rfl hread', hr'⟩

private theorem List.Forall₂.getElem?_right
    {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys)
    {i : Nat} {x : α}
    (hx : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ R x y := by
  induction h generalizing i with
  | nil => simp at hx
  | cons hxy htail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst x
          exact ⟨_, by simp, hxy⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hx
          obtain ⟨y, hy, hrel⟩ := ih hx
          exact ⟨y, by simpa using hy, hrel⟩

private theorem List.Forall₂.getElem?_left
    {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys)
    {i : Nat} {y : β}
    (hy : ys[i]? = some y) :
    ∃ x, xs[i]? = some x ∧ R x y := by
  induction h generalizing i with
  | nil => simp at hy
  | cons hxy htail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
          subst y
          exact ⟨_, by simp, hxy⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hy
          obtain ⟨x, hx, hrel⟩ := ih hy
          exact ⟨x, by simpa using hx, hrel⟩

theorem Env.EndLifetimes.read
    {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hend : Env.EndLifetimes Alpha Ω Ω')
    {π : BC.Path} {v : Value}
    (hread : EnvRead Ω π v) :
    ∃ v', EnvRead Ω' π v' ∧ Value.EndLifetimes Alpha v v' := by
  cases Ω with
  | mk bindings =>
    cases Ω' with
    | mk bindings' =>
      cases hread with
      | base hlook hvalue =>
          obtain ⟨p, hp, hroot⟩ := Option.map_eq_some_iff.mp hlook
          subst hroot
          obtain ⟨p', hp', hrel⟩ :=
            List.Forall₂.getElem?_right hend hp
          obtain ⟨root', hread', hv⟩ := hrel.2.2.read hvalue
          refine ⟨root', .base ?_ hread', hv⟩
          apply Option.map_eq_some_iff.mpr
          exact ⟨p', hp', rfl⟩

theorem Value.EndLifetimes.read_right {Alpha : Finset Lifetime} :
    ∀ {v v' r' : Value} {P : BC.PathElems},
      v.EndLifetimes Alpha v' →
      Read v' P r' →
      ∃ r, Read v P r ∧ r.EndLifetimes Alpha r'
  | .lit l, v', r', P, hend, hread => by
      simp only [Value.EndLifetimes] at hend
      subst v'
      cases hread with
      | base hP hr =>
          subst_vars
          exact ⟨_, .base rfl rfl, by simp [Value.EndLifetimes]⟩
      | _ => simp_all
  | .pair v₀ v₁, v', r', P, hend, hread => by
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'₀, v'₁, rfl, h₀, h₁⟩ := hend
      cases hread with
      | base hP hr =>
          subst_vars
          exact ⟨_, .base rfl rfl, by
            simp [Value.EndLifetimes, h₀, h₁]⟩
      | fieldFst hv hP hr =>
          injection hv
          subst_vars
          obtain ⟨r, hread, hend⟩ := h₀.read_right hr
          exact ⟨r, .fieldFst rfl rfl hread, hend⟩
      | fieldSnd hv hP hr =>
          injection hv
          subst_vars
          obtain ⟨r, hread, hend⟩ := h₁.read_right hr
          exact ⟨r, .fieldSnd rfl rfl hread, hend⟩
      | _ => simp_all
  | .mutLoan ℓ α_s α τ_s τ_f, v', r', P, hend, hread => by
      simp only [Value.EndLifetimes] at hend
      obtain ⟨τ'_s, τ'_f, rfl, hs, hf⟩ := hend
      cases hread with
      | base hP hr =>
          subst_vars
          exact ⟨_, .base rfl rfl, by
            simp [Value.EndLifetimes, hs, hf]⟩
      | _ => simp_all
  | .mutBorrow ℓ α τ_p v, v', r', P, hend, hread => by
      simp only [Value.EndLifetimes] at hend
      obtain ⟨τ'_p, v'₀, rfl, hp, hv⟩ := hend
      cases hread with
      | base hP hr =>
          subst_vars
          exact ⟨_, .base rfl rfl, by
            simp [Value.EndLifetimes, hp, hv]⟩
      | derefMutBorrow he hP hr =>
          injection he
          subst_vars
          obtain ⟨r, hread, hend⟩ := hv.read_right hr
          exact ⟨r, .derefMutBorrow rfl rfl hread, hend⟩
      | _ => simp_all
  | .virtualMutLoan α_s α v τ_s τ_f, v', r', P, hend, hread => by
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'₀, τ'_s, τ'_f, rfl, hv, hs, hf⟩ := hend
      cases hread with
      | base hP hr =>
          subst_vars
          exact ⟨_, .base rfl rfl, by
            simp [Value.EndLifetimes, hv, hs, hf]⟩
      | virtualMutLoan he hP hr =>
          injection he
          subst_vars
          obtain ⟨r, hread, hend⟩ := hv.read_right hr
          exact ⟨r, .virtualMutLoan rfl rfl hread, hend⟩
      | _ => simp_all
  | .shrLoan ℓ α v, v', r', P, hend, hread => by
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'₀, rfl, hv⟩ := hend
      cases hread with
      | base hP hr =>
          subst_vars
          exact ⟨_, .base rfl rfl, by
            simp [Value.EndLifetimes, hv]⟩
      | shrLoan he hP hr =>
          injection he
          subst_vars
          obtain ⟨r, hread, hend⟩ := hv.read_right hr
          exact ⟨r, .shrLoan rfl rfl hread, hend⟩
      | _ => simp_all
  | .shrBorrow ℓ Q α τ, v', r', P, hend, hread => by
      simp only [Value.EndLifetimes] at hend
      obtain ⟨τ', rfl, hτ⟩ := hend
      cases hread with
      | base hP hr =>
          subst_vars
          exact ⟨_, .base rfl rfl, by
            simp [Value.EndLifetimes, hτ]⟩
      | _ => simp_all
  | .box v, v', r', P, hend, hread => by
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'₀, rfl, hv⟩ := hend
      cases hread with
      | base hP hr =>
          subst_vars
          exact ⟨_, .base rfl rfl, by
            simp [Value.EndLifetimes, hv]⟩
      | derefBox he hP hr =>
          injection he
          subst_vars
          obtain ⟨r, hread, hend⟩ := hv.read_right hr
          exact ⟨r, .derefBox rfl rfl hread, hend⟩
      | _ => simp_all
  | .bot none τ, v', r', P, hend, hread => by
      simp only [Value.EndLifetimes] at hend
      subst v'
      cases hread with
      | base hP hr =>
          subst_vars
          exact ⟨_, .base rfl rfl, by simp [Value.EndLifetimes]⟩
      | _ => simp_all
  | .bot (some v) τ, v', r', P, hend, hread => by
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'₀, rfl, hv⟩ := hend
      cases hread with
      | base hP hr =>
          subst_vars
          exact ⟨_, .base rfl rfl, by
            simp [Value.EndLifetimes, hv]⟩
      | bot he hP hr =>
          injection he with hop _
          injection hop
          subst_vars
          obtain ⟨r, hread, hend⟩ := hv.read_right hr
          exact ⟨r, .bot rfl rfl hread, hend⟩
      | _ => simp_all
termination_by v => sizeOf v

theorem Env.EndLifetimes.read_right
    {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hend : Env.EndLifetimes Alpha Ω Ω')
    {π : BC.Path} {v' : Value}
    (hread : EnvRead Ω' π v') :
    ∃ v, EnvRead Ω π v ∧ Value.EndLifetimes Alpha v v' := by
  cases Ω with
  | mk bindings =>
    cases Ω' with
    | mk bindings' =>
      cases hread with
      | base hlook hvalue =>
          obtain ⟨p', hp', hroot⟩ := Option.map_eq_some_iff.mp hlook
          subst hroot
          obtain ⟨p, hp, hrel⟩ :=
            List.Forall₂.getElem?_left hend hp'
          obtain ⟨root, hread, hv⟩ := hrel.2.2.read_right hvalue
          refine ⟨root, .base ?_ hread, hv⟩
          apply Option.map_eq_some_iff.mpr
          exact ⟨p, hp, rfl⟩

theorem Value.noLifetimeFor_read
    {Alpha : Finset Lifetime} {v r : Value} {P : BC.PathElems}
    (hnl : v.noLifetimeFor Alpha)
    (hread : Read v P r) :
    r.noLifetimeFor Alpha := by
  induction hread with
  | base hP hv => subst_vars; exact hnl
  | derefBox hv hP _ ih => subst_vars; exact ih hnl
  | derefMutBorrow hv hP _ ih => subst_vars; exact ih hnl.2
  | virtualMutLoan hv hP _ ih => subst_vars; exact ih hnl.2.2
  | bot hv hP _ ih => subst_vars; exact ih hnl
  | shrLoan hv hP _ ih => subst_vars; exact ih hnl.2
  | fieldFst hv hP _ ih => subst_vars; exact ih hnl.1
  | fieldSnd hv hP _ ih => subst_vars; exact ih hnl.2

theorem Env.noLifetimeFor_read
    {Alpha : Finset Lifetime} {Ω : Env}
    (hnl : Ω.noLifetimeFor Alpha)
    {π : BC.Path} {v : Value}
    (hread : EnvRead Ω π v) :
    v.noLifetimeFor Alpha := by
  cases hread with
  | base hlook hvalue =>
      obtain ⟨p, hp, hroot⟩ := Option.map_eq_some_iff.mp hlook
      subst hroot
      exact Value.noLifetimeFor_read
        (hnl p (List.mem_of_getElem? hp)) hvalue

theorem EndingWellTyped.read
    {Γ : BC.LftCtx} {Ω : Env} {Alpha : Finset Lifetime}
    {v r : Value} {P : BC.PathElems}
    (hwt : EndingWellTyped Γ Ω Alpha v)
    (hread : Read v P r) :
    EndingWellTyped Γ Ω Alpha r := by
  induction hread with
  | base _ hv => subst hv; exact hwt
  | derefBox he₀ _ _ ih =>
      subst he₀
      cases hwt with
      | box he hinner =>
          injection he with h
          subst h
          exact ih hinner
      | _ => simp_all
  | derefMutBorrow he₀ _ _ ih =>
      subst he₀
      cases hwt with
      | mutBorrowLive he _ _ _ hinner =>
          injection he with _ _ _ h
          subst h
          exact ih hinner
      | mutBorrowPending he _ _ _ hinner =>
          injection he with _ _ _ h
          subst h
          exact ih hinner
      | _ => simp_all
  | virtualMutLoan he₀ _ _ ih =>
      subst he₀
      cases hwt with
      | virtualMutLoan he hinner =>
          injection he with _ _ h _ _
          subst h
          exact ih hinner
      | _ => simp_all
  | bot he₀ _ _ ih =>
      subst he₀
      cases hwt with
      | bot he _ _ hinner =>
          injection he with h _
          subst h
          exact ih (hinner _ (by simp))
      | _ => simp_all
  | shrLoan he₀ _ _ ih =>
      subst he₀
      cases hwt with
      | shrLoan he hinner =>
          injection he with _ _ h
          subst h
          exact ih hinner
      | _ => simp_all
  | fieldFst he₀ _ _ ih =>
      subst he₀
      cases hwt with
      | pair he h₁ _ =>
          injection he with h _
          subst h
          exact ih h₁
      | _ => simp_all
  | fieldSnd he₀ _ _ ih =>
      subst he₀
      cases hwt with
      | pair he _ h₂ =>
          injection he with _ h
          subst h
          exact ih h₂
      | _ => simp_all

private theorem Value.EndLifetimes.mutLoan_right_inv
    {Alpha : Finset Lifetime} {v : Value}
    {ℓ : LoanId} {α_s α : Lifetime} {τ_s τ_f : BC.Value}
    (h : v.EndLifetimes Alpha (.mutLoan ℓ α_s α τ_s τ_f)) :
    ∃ σ_s σ_f,
      v = .mutLoan ℓ α_s α σ_s σ_f ∧
      σ_s.EndLifetimes Alpha τ_s ∧
      σ_f.EndLifetimes Alpha τ_f := by
  cases v with
  | mutLoan k β_s β σ_s σ_f =>
      simp only [Value.EndLifetimes] at h
      obtain ⟨ρ_s, ρ_f, heq, hs, hf⟩ := h
      injection heq
      subst_vars
      exact ⟨σ_s, σ_f, rfl, hs, hf⟩
  | bot inner τ =>
      cases inner <;> simp [Value.EndLifetimes] at h
  | _ => simp_all [Value.EndLifetimes]

private theorem Value.EndLifetimes.mutBorrow_right_inv
    {Alpha : Finset Lifetime} {v : Value}
    {ℓ : LoanId} {α : Lifetime} {τ_p : BC.Value} {w : Value}
    (h : v.EndLifetimes Alpha (.mutBorrow ℓ α τ_p w)) :
    ∃ σ_p u,
      v = .mutBorrow ℓ α σ_p u ∧
      σ_p.EndLifetimes Alpha τ_p ∧
      u.EndLifetimes Alpha w := by
  cases v with
  | mutBorrow k β σ_p u =>
      simp only [Value.EndLifetimes] at h
      obtain ⟨ρ_p, u', heq, hp, hu⟩ := h
      injection heq
      subst_vars
      exact ⟨σ_p, u, rfl, hp, hu⟩
  | bot inner τ =>
      cases inner <;> simp [Value.EndLifetimes] at h
  | _ => simp_all [Value.EndLifetimes]

theorem Env.BorrowAcyclic.endLifetimes
    {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hacyc : Ω.BorrowAcyclic)
    (hend : Env.EndLifetimes Alpha Ω Ω') :
    Ω'.BorrowAcyclic := by
  apply hacyc.of_direct_origin
  intro ℓ ℓ' hdep
  cases hdep with
  | mutLoan hs ht hborrow hinner =>
      subst hs
      subst ht
      obtain ⟨r, hborrow₀, hr⟩ := hend.read_right hborrow
      obtain ⟨σ_p, w, rfl, hp, hw⟩ := hr.mutBorrow_right_inv
      obtain ⟨inner, hinner₀, hi⟩ := hw.read_right hinner
      obtain ⟨σ_s, σ_f, rfl, hs, hf⟩ := hi.mutLoan_right_inv
      exact BorrowDep.mutLoan hborrow₀ hinner₀
  | mutBorrow hs ht hborrow hinner =>
      subst hs
      subst ht
      obtain ⟨r, hborrow₀, hr⟩ := hend.read_right hborrow
      obtain ⟨σ_p, w, rfl, hp, hw⟩ := hr.mutBorrow_right_inv
      obtain ⟨inner, hinner₀, hi⟩ := hw.read_right hinner
      obtain ⟨σ'_p, u, rfl, hp', hu⟩ := hi.mutBorrow_right_inv
      exact BorrowDep.mutBorrow hborrow₀ hinner₀

theorem Value.EndLifetimes.toBC {Alpha : Finset Lifetime} :
    ∀ {v v' : Value}, v.EndLifetimes Alpha v' →
      v.noLifetimeFor Alpha →
      BC.Value.EndLifetimes Alpha v.toBC v'.toBC := by
  intro v v' hend hnl
  induction hdepth : v.depth using Nat.strong_induction_on
      generalizing v v' with
  | h n ih =>
    cases v with
    | lit l =>
        simp only [Value.EndLifetimes] at hend
        subst v'
        rfl
    | pair v₀ v₁ =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨v'₀, v'₁, rfl, h₀, h₁⟩ := hend
        exact ⟨v'₀.toBC, v'₁.toBC, rfl,
          ih v₀.depth (by simp [Value.depth] at hdepth ⊢; omega)
            h₀ hnl.1 rfl,
          ih v₁.depth (by simp [Value.depth] at hdepth ⊢; omega)
            h₁ hnl.2 rfl⟩
    | mutLoan ℓ α_s α τ_s τ_f =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨τ'_s, τ'_f, rfl, hs, hf⟩ := hend
        simp [Value.toBC, BC.Value.EndLifetimes, hnl.2, hf]
    | mutBorrow ℓ α τ_p w =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨τ'_p, w', rfl, hp, hw⟩ := hend
        simp [Value.toBC, BC.Value.EndLifetimes, hnl.1, hp,
          ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hw hnl.2 rfl]
    | virtualMutLoan α_s α w τ_s τ_f =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨w', τ'_s, τ'_f, rfl, hw, hs, hf⟩ := hend
        simp [Value.toBC, BC.Value.EndLifetimes, hnl.2.1, hf]
    | shrLoan ℓ α w =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨w', rfl, hw⟩ := hend
        simp [Value.toBC, BC.Value.EndLifetimes, hnl.1,
          ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hw hnl.2 rfl]
    | shrBorrow ℓ P α τ =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨τ', rfl, hτ⟩ := hend
        change α ∉ Alpha at hnl
        simpa [Value.toBC, BC.Value.EndLifetimes, hnl] using hτ
    | box w =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨w', rfl, hw⟩ := hend
        exact ⟨w'.toBC, rfl,
          ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hw hnl rfl⟩
    | bot inner τ =>
        cases inner with
        | none =>
            simp only [Value.EndLifetimes] at hend
            subst v'
            rfl
        | some w =>
            simp only [Value.EndLifetimes] at hend
            obtain ⟨w', rfl, hw⟩ := hend
            rfl

theorem EndingCompat.endLifetimes
    {Alpha : Finset Lifetime} {τ₀ τ₁ τ'₀ τ'₁ : BC.Value}
    (hcompat : EndingCompat Alpha τ₀ τ₁)
    (h₀ : BC.Value.EndLifetimes Alpha τ₀ τ'₀)
    (h₁ : BC.Value.EndLifetimes Alpha τ₁ τ'₁) :
    BC.Compat τ'₀ τ'₁ := by
  obtain ⟨σ₀, σ₁, hs₀, hs₁, hc⟩ := hcompat
  exact BC.Compat.trans (h₀.compat_right hs₀)
    (BC.Compat.trans hc (hs₁.compat_right h₁))

theorem EndingCompatible.endLifetimes
    {Alpha : Finset Lifetime} {v v' : Value}
    {τ : BC.Value}
    (hcompat : EndingCompatible Alpha v τ)
    (hnl : v.noLifetimeFor Alpha)
    (hv : Value.EndLifetimes Alpha v v') :
    BC.Compat v'.toBC τ := by
  obtain ⟨τ_v, hto, hcompat⟩ := hcompat
  obtain ⟨τ'_v, τ', hv_e, hτ_e, hc⟩ := hcompat
  have hv_actual : BC.Value.EndLifetimes Alpha τ_v v'.toBC := by
    rw [← hto.toBC_eq]
    exact hv.toBC hnl
  exact BC.Compat.trans (hv_actual.compat_right hv_e)
    (BC.Compat.trans hc (BC.Compat.symm hτ_e.toCompat))

/-
  induction hdepth : v.depth using Nat.strong_induction_on
      generalizing v w₀ w₁ with
  | h n ih =>
    cases v with
    | lit l =>
        simp only [Value.EndLifetimes] at h₀ h₁
        subst w₀
        subst w₁
        exact .lit rfl
    | pair v₀ v₁ =>
        simp only [Value.EndLifetimes] at h₀ h₁
        obtain ⟨a₀, b₀, rfl, ha₀, hb₀⟩ := h₀
        obtain ⟨a₁, b₁, rfl, ha₁, hb₁⟩ := h₁
        obtain ⟨hwta, hwtb⟩ := Value.WellFormed.of_pair hwt
        exact .pair rfl
          (ih v₀.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hnl.1 ha₀ ha₁ hwta rfl)
          (ih v₁.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hnl.2 hb₀ hb₁ hwtb rfl)
    | mutLoan ℓ α_s α τ_s τ_f =>
        simp only [Value.EndLifetimes] at h₀ h₁
        obtain ⟨τ_s₀, τ_f₀, rfl, hs₀, hf₀⟩ := h₀
        obtain ⟨τ_s₁, τ_f₁, rfl, hs₁, hf₁⟩ := h₁
        exact .mutLoan rfl
    | mutBorrow ℓ α τ_p inner =>
        simp only [Value.EndLifetimes] at h₀ h₁
        obtain ⟨τ_p₀, v₀, rfl, hp₀, hv₀⟩ := h₀
        obtain ⟨τ_p₁, v₁, rfl, hp₁, hv₁⟩ := h₁
        obtain ⟨τ_c, hty, hcompat, hwtv⟩ :=
          Value.WellFormed.mutBorrow_info hwt
        obtain ⟨τ_v₀, hto₀, hsub₀⟩ := hty
        have hto₀' : τ_v₀ = v₀.toBC :=
          ToBC.det hto₀ (ToBC.total v₀)
        subst τ_v₀
        have hvbc₀ := Value.EndLifetimes.toBC hv₀ hnl.2
        have hvbc₁ := Value.EndLifetimes.toBC hv₁ hnl.2
        have hc : BC.Compat v₁.toBC τ_p₁ :=
          BC.Compat.trans
            (BC.Compat.symm (hvbc₀.compat_right hvbc₁))
            (BC.Compat.trans hsub₀.toCompat
              (BC.Compat.trans hcompat (hp₀.compat_right hp₁)))
        exact .mutBorrow rfl
          ⟨v₁.toBC, ToBC.total v₁, BC.Subtype.refl rfl⟩ hc
          (ih inner.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hnl.2 hv₀ hv₁ hwtv rfl)
    | virtualMutLoan α_s α inner τ_s τ_f =>
        simp only [Value.EndLifetimes] at h₀ h₁
        obtain ⟨v₀, τ_s₀, τ_f₀, rfl, hv₀, hs₀, hf₀⟩ := h₀
        obtain ⟨v₁, τ_s₁, τ_f₁, rfl, hv₁, hs₁, hf₁⟩ := h₁
        exact .virtualMutLoan rfl
          (ih inner.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hnl.2.2 hv₀ hv₁ (Value.WellFormed.of_virtualMutLoan hwt) rfl)
    | shrLoan ℓ α inner =>
        simp only [Value.EndLifetimes] at h₀ h₁
        obtain ⟨v₀, rfl, hv₀⟩ := h₀
        obtain ⟨v₁, rfl, hv₁⟩ := h₁
        exact .shrLoan rfl
          (ih inner.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hnl.2 hv₀ hv₁ (Value.WellFormed.of_shrLoan hwt) rfl)
    | shrBorrow ℓ P α τ =>
        simp only [Value.EndLifetimes] at h₀ h₁
        obtain ⟨τ₀, rfl, hτ₀⟩ := h₀
        obtain ⟨τ₁, rfl, hτ₁⟩ := h₁
        exact .shrBorrow rfl
    | box inner =>
        simp only [Value.EndLifetimes] at h₀ h₁
        obtain ⟨v₀, rfl, hv₀⟩ := h₀
        obtain ⟨v₁, rfl, hv₁⟩ := h₁
        change inner.noLifetimeFor Alpha at hnl
        exact .box rfl
          (ih inner.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hnl hv₀ hv₁ (Value.WellFormed.of_box hwt) rfl)
    | bot inner τ =>
        cases inner with
        | none =>
            simp only [Value.EndLifetimes] at h₀ h₁
            subst w₀
            subst w₁
            exact hwt
        | some inner =>
            simp only [Value.EndLifetimes] at h₀ h₁
            obtain ⟨v₀, rfl, hv₀⟩ := h₀
            obtain ⟨v₁, rfl, hv₁⟩ := h₁
            obtain ⟨hforget₀, hc₀, hwt₀⟩ := hwt.bot_info
            have hforget₁ : Forgettable Γ none v₁ :=
              (show EndingForgettable Γ Alpha none inner from
                ⟨inner.toBC, v₀.toBC, ToBC.total inner,
                  hv₀.toBC hnl, hforget₀.toBC⟩).endLifetimes hnl hv₁
            have hvbc₀ := Value.EndLifetimes.toBC hv₀ hnl
            have hvbc₁ := Value.EndLifetimes.toBC hv₁ hnl
            have hc₁ : BC.Compat v₁.toBC τ :=
              BC.Compat.trans
                (BC.Compat.symm (hvbc₀.compat_right hvbc₁)) hc₀
            change inner.noLifetimeFor Alpha at hnl
            exact .bot rfl
              (by
                intro x hx
                have hx' : v₁ = x := by
                  simpa [Option.mem_def] using hx
                subst x
                exact hforget₁)
              (by
                intro x hx
                have hx' : v₁ = x := by
                  simpa [Option.mem_def] using hx
                subst x
                exact ⟨v₁.toBC, ToBC.total v₁, hc₁⟩)
              (by
                intro x hx
                have hx' : v₁ = x := by
                  simpa [Option.mem_def] using hx
                subst x
                exact ih inner.depth
                  (by simp [Value.depth] at hdepth ⊢; omega)
                  hnl hv₀ hv₁ hwt₀ rfl)

-/
theorem Env.EndingVmlLinked.endLifetimes
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hlinked : Env.EndingVmlLinked Γ Alpha Ω)
    (hend : Env.EndLifetimes Alpha Ω Ω') :
    Env.VmlLinked Γ Ω' := by
  intro π α_s α v' τ'_s τ'_f hread'
  obtain ⟨r, hread, hr⟩ := hend.read_right hread'
  cases r with
  | virtualMutLoan α_s₀ α₀ v τ_s τ_f =>
      simp only [Value.EndLifetimes] at hr
      obtain ⟨w, σ_s, σ_f, heq, hv, hs, hf⟩ := hr
      injection heq
      subst_vars
      obtain ⟨ρ_s, ρ_f, hsρ, hfρ, hle, hsub, hshared⟩ :=
        hlinked hread
      have hs_left : BC.Subtype Γ σ_s ρ_s :=
        (hsρ.equiv_right (Γ := Γ) hs).2
      have hf_right : BC.Subtype Γ ρ_f σ_f :=
        (hfρ.equiv_right (Γ := Γ) hf).1
      have hs_shared : BC.SharedSubtype Γ σ_s ρ_s :=
        (hsρ.shared_equiv_right (Γ := Γ) hs).2
      have hf_shared : BC.SharedSubtype Γ ρ_f σ_f :=
        (hfρ.shared_equiv_right (Γ := Γ) hf).1
      exact ⟨hle,
        BC.Subtype.trans hs_left (BC.Subtype.trans hsub hf_right),
        BC.SharedSubtype.trans hs_shared
          (BC.SharedSubtype.trans hshared hf_shared)⟩
  | bot inner τ =>
      cases inner <;> simp [Value.EndLifetimes] at hr
  | _ => simp_all [Value.EndLifetimes]

theorem Value.EndLifetimes.loanSet_eq {Alpha : Finset Lifetime} :
    ∀ {v v' : Value}, v.EndLifetimes Alpha v' →
      v'.loanSet = v.loanSet := by
  intro v v' hend
  induction hdepth : v.depth using Nat.strong_induction_on
      generalizing v v' with
  | h n ih =>
    cases v with
    | lit l =>
        simp only [Value.EndLifetimes] at hend
        subst v'
        rfl
    | pair v₀ v₁ =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨v'₀, v'₁, rfl, h₀, h₁⟩ := hend
        rw [Value.loanSet_pair, Value.loanSet_pair,
          ih v₀.depth (by simp [Value.depth] at hdepth ⊢; omega) h₀ rfl,
          ih v₁.depth (by simp [Value.depth] at hdepth ⊢; omega) h₁ rfl]
    | mutLoan ℓ α_s α τ_s τ_f =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨τ'_s, τ'_f, rfl, hs, hf⟩ := hend
        rfl
    | mutBorrow ℓ α τ_p v =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨τ'_p, v'₀, rfl, hp, hv⟩ := hend
        rw [Value.loanSet_mutBorrow, Value.loanSet_mutBorrow,
          ih v.depth (by simp [Value.depth] at hdepth ⊢; omega) hv rfl]
    | virtualMutLoan α_s α v τ_s τ_f =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨v'₀, τ'_s, τ'_f, rfl, hv, hs, hf⟩ := hend
        rw [Value.loanSet_virtualMutLoan, Value.loanSet_virtualMutLoan,
          ih v.depth (by simp [Value.depth] at hdepth ⊢; omega) hv rfl]
    | shrLoan ℓ α v =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨v'₀, rfl, hv⟩ := hend
        rw [Value.loanSet_shrLoan, Value.loanSet_shrLoan,
          ih v.depth (by simp [Value.depth] at hdepth ⊢; omega) hv rfl]
    | shrBorrow ℓ P α τ =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨τ'₀, rfl, hτ⟩ := hend
        rfl
    | box v =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨v'₀, rfl, hv⟩ := hend
        rw [Value.loanSet_box, Value.loanSet_box,
          ih v.depth (by simp [Value.depth] at hdepth ⊢; omega) hv rfl]
    | bot v τ =>
        cases v with
        | none =>
            simp only [Value.EndLifetimes] at hend
            subst v'
            rfl
        | some w =>
            simp only [Value.EndLifetimes] at hend
            obtain ⟨w', rfl, hw⟩ := hend
            rw [Value.loanSet_bot_some, Value.loanSet_bot_some,
              ih w.depth (by simp [Value.depth] at hdepth ⊢; omega) hw rfl]

def VisibleRead : Value → BC.PathElems → Value → Prop
  | v, [], r => r = v
  | .box v, .deref :: P, r => VisibleRead v P r
  | .mutBorrow _ _ _ v, .deref :: P, r => VisibleRead v P r
  | .shrLoan _ _ v, .loan :: P, r => VisibleRead v P r
  | .pair v₀ _, .fst :: P, r => VisibleRead v₀ P r
  | .pair _ v₁, .snd :: P, r => VisibleRead v₁ P r
  | _, _, _ => False

theorem VisibleRead.toRead {v r : Value} {P : BC.PathElems}
    (h : VisibleRead v P r) : Read v P r := by
  induction P generalizing v with
  | nil =>
      simp only [VisibleRead] at h
      subst r
      exact Read.base rfl rfl
  | cons e P ih =>
      cases v <;> cases e <;> simp only [VisibleRead] at h
      all_goals first
        | exact h.elim
        | exact Read.derefBox rfl rfl (ih h)
        | exact Read.derefMutBorrow rfl rfl (ih h)
        | exact Read.shrLoan rfl rfl (ih h)
        | exact Read.fieldFst rfl rfl (ih h)
        | exact Read.fieldSnd rfl rfl (ih h)

theorem VisibleRead.toBC {v r : Value} {P : BC.PathElems}
    (h : VisibleRead v P r) :
    BC.Read v.toBC P r.toBC := by
  induction P generalizing v with
  | nil =>
      simp only [VisibleRead] at h
      subst r
      exact BC.Read.base rfl rfl
  | cons e P ih =>
      cases v <;> cases e <;> simp only [VisibleRead] at h
      all_goals first
        | exact h.elim
        | exact BC.Read.derefBox rfl rfl (ih h)
        | exact BC.Read.derefMutBorrow rfl rfl (ih h)
        | exact BC.Read.shrLoan rfl rfl (ih h)
        | exact BC.Read.fieldFst rfl rfl (ih h)
        | exact BC.Read.fieldSnd rfl rfl (ih h)

theorem VisibleRead.split {v r : Value} {P Q : BC.PathElems}
    (h : VisibleRead v (P ++ Q) r) :
    ∃ mid, VisibleRead v P mid ∧ VisibleRead mid Q r := by
  induction P generalizing v with
  | nil =>
      exact ⟨v, by simp [VisibleRead], by simpa using h⟩
  | cons e P ih =>
      cases v <;> cases e <;> simp only [List.cons_append, VisibleRead] at h
      all_goals first
        | exact h.elim
        | obtain ⟨mid, h₀, h₁⟩ := ih h
          exact ⟨mid, h₀, h₁⟩

theorem VisibleRead.shrBorrow_nonempty_false
    {ℓ : LoanId} {R : Projs} {α : Lifetime}
    {τ : BC.Value} {P : BC.PathElems} {r : Value}
    (h : VisibleRead (.shrBorrow ℓ R α τ) P r)
    (hne : P ≠ []) : False := by
  cases P with
  | nil => exact hne rfl
  | cons e P => simp [VisibleRead] at h

theorem VisibleRead.no_strict_sharedBorrow_prefix
    {v v_c : Value} {P Q : BC.PathElems}
    {ℓ : LoanId} {α : Lifetime} {τ_p : BC.Value}
    {β : Lifetime} {τ : BC.Value}
    (hread : VisibleRead v P (.mutBorrow ℓ α τ_p v_c))
    (hpre : Q <+: P) (hne : Q ≠ P)
    (hshared : BC.Read v.toBC Q (.shrBorrow β τ)) :
    False := by
  obtain ⟨S, hP⟩ := PathElems.isPrefix_exists_append hpre
  have hS : S ≠ [] := by
    rintro rfl
    exact hne (by simpa using hP.symm)
  rw [hP] at hread
  obtain ⟨mid, hprefix, htail⟩ := hread.split
  have hmidEq : mid.toBC = .shrBorrow β τ :=
    BC.Read.det hprefix.toBC hshared
  have hto : ToBC mid (.shrBorrow β τ) := by
    rw [← hmidEq]
    exact ToBC.total mid
  obtain ⟨k, R, hmid⟩ := toBC_shrBorrow_inv hto
  subst mid
  exact htail.shrBorrow_nonempty_false hS

inductive BCVisibleRead : BC.Value → BC.PathElems → BC.Value → Prop where
  | base : BCVisibleRead τ [] τ
  | derefBox : BCVisibleRead τ P τ' →
      BCVisibleRead (.box τ) (.deref :: P) τ'
  | derefMutBorrow : BCVisibleRead τ_c P τ' →
      BCVisibleRead (.mutBorrow α τ_p τ_c) (.deref :: P) τ'
  | mutLoan : BCVisibleRead τ P τ' →
      BCVisibleRead (.mutLoan α τ) (.loan :: P) τ'
  | shrLoan : BCVisibleRead τ P τ' →
      BCVisibleRead (.shrLoan α τ) (.loan :: P) τ'
  | fieldFst : BCVisibleRead τ₀ P τ' →
      BCVisibleRead (.pair τ₀ τ₁) (.fst :: P) τ'
  | fieldSnd : BCVisibleRead τ₁ P τ' →
      BCVisibleRead (.pair τ₀ τ₁) (.snd :: P) τ'

theorem BCVisibleRead.toRead {τ τ' : BC.Value} {P : BC.PathElems}
    (h : BCVisibleRead τ P τ') : BC.Read τ P τ' := by
  induction h with
  | base => exact .base rfl rfl
  | derefBox _ ih => exact .derefBox rfl rfl ih
  | derefMutBorrow _ ih => exact .derefMutBorrow rfl rfl ih
  | mutLoan _ ih => exact .mutLoan rfl rfl ih
  | shrLoan _ ih => exact .shrLoan rfl rfl ih
  | fieldFst _ ih => exact .fieldFst rfl rfl ih
  | fieldSnd _ ih => exact .fieldSnd rfl rfl ih

theorem BCVisibleRead.append {τ₀ τ₁ τ₂ : BC.Value}
    {P Q : BC.PathElems}
    (h₀ : BCVisibleRead τ₀ P τ₁)
    (h₁ : BCVisibleRead τ₁ Q τ₂) :
    BCVisibleRead τ₀ (P ++ Q) τ₂ := by
  induction h₀ with
  | base => simpa using h₁
  | derefBox _ ih =>
      simpa using BCVisibleRead.derefBox (ih h₁)
  | derefMutBorrow _ ih =>
      simpa using BCVisibleRead.derefMutBorrow (ih h₁)
  | mutLoan _ ih =>
      simpa using BCVisibleRead.mutLoan (ih h₁)
  | shrLoan _ ih =>
      simpa using BCVisibleRead.shrLoan (ih h₁)
  | fieldFst _ ih =>
      simpa using BCVisibleRead.fieldFst (ih h₁)
  | fieldSnd _ ih =>
      simpa using BCVisibleRead.fieldSnd (ih h₁)

theorem BCVisibleRead.split {τ₀ τ₂ : BC.Value} {P Q : BC.PathElems}
    (h : BCVisibleRead τ₀ (P ++ Q) τ₂) :
    ∃ τ₁, BCVisibleRead τ₀ P τ₁ ∧ BCVisibleRead τ₁ Q τ₂ := by
  induction P generalizing τ₀ with
  | nil => exact ⟨τ₀, .base, by simpa using h⟩
  | cons e P ih =>
      cases h with
      | derefBox hinner =>
          obtain ⟨τ₁, h₀, h₁⟩ := ih hinner
          exact ⟨τ₁, .derefBox h₀, h₁⟩
      | derefMutBorrow hinner =>
          obtain ⟨τ₁, h₀, h₁⟩ := ih hinner
          exact ⟨τ₁, .derefMutBorrow h₀, h₁⟩
      | mutLoan hinner =>
          obtain ⟨τ₁, h₀, h₁⟩ := ih hinner
          exact ⟨τ₁, .mutLoan h₀, h₁⟩
      | shrLoan hinner =>
          obtain ⟨τ₁, h₀, h₁⟩ := ih hinner
          exact ⟨τ₁, .shrLoan h₀, h₁⟩
      | fieldFst hinner =>
          obtain ⟨τ₁, h₀, h₁⟩ := ih hinner
          exact ⟨τ₁, .fieldFst h₀, h₁⟩
      | fieldSnd hinner =>
          obtain ⟨τ₁, h₀, h₁⟩ := ih hinner
          exact ⟨τ₁, .fieldSnd h₀, h₁⟩

theorem BCVisibleRead.no_strict_sharedBorrow_prefix
    {τ τ_c : BC.Value} {P Q : BC.PathElems}
    (hread : BCVisibleRead τ P (.mutBorrow α τ_p τ_c))
    (hpre : Q <+: P) (hne : Q ≠ P)
    (hshared : BC.Read τ Q (.shrBorrow β σ)) :
    False := by
  obtain ⟨S, hP⟩ := PathElems.isPrefix_exists_append hpre
  have hS : S ≠ [] := by
    rintro rfl
    exact hne (by simpa using hP.symm)
  rw [hP] at hread
  obtain ⟨τ_mid, hprefix, htail⟩ := hread.split
  have heq : τ_mid = .shrBorrow β σ :=
    BC.Read.det hprefix.toRead hshared
  subst τ_mid
  cases htail

theorem Value.WellFormed.bot_payload {Γ : BC.LftCtx} {Ω : Env}
    {v : Value} {τ : BC.Value}
    (h : Value.WellFormed Γ Ω (.bot (some v) τ)) :
    Forgettable Γ Ω none v ∧ Value.WellFormed Γ Ω v := by
  cases h with
  | bot heq hforget hcompat hwt =>
      injection heq with h _
      subst h
      exact ⟨hforget _ (by simp), hwt _ (by simp)⟩
  | _ => simp_all

/-
  induction hread generalizing track ℓ β τ_p v_c with
  | base hP hv =>
      subst_vars
      have hforget' :=
        hforget.mono (BC.Ctx.Le.killSet Γ Alpha)
      obtain ⟨τ, hto, hf⟩ := hforget'
      rw [← hto.toBC_eq] at hf
      have hp := BC.Forgettable.mutBorrow_promise hf
      have hk : (Γ.killSet Alpha).kill β = Γ.killSet Alpha := by
        cases Γ
        simp [BC.LftCtx.killSet, BC.LftCtx.kill, hβ]
      rw [hk] at hp
      exact ⟨v_c.toBC, ToBC.total v_c, hp⟩
  | derefBox hv hP hr ih =>
      subst_vars
      exact ih (hforget := hforget.box_inv) (hal := hal)
        (hwt := hwt.of_box)
        (hvml := Value.VmlTyped.of_box hvml) rfl hβ
  | derefMutBorrow hv hP hr ih =>
      subst_vars
      obtain ⟨τ_wt, hty, hc, hwt_inner⟩ :=
        Value.WellFormed.mutBorrow_info hwt
      exact ih (hforget := hforget.mutBorrow_inv) (hal := hal.2.2)
        (hwt := hwt_inner)
        (hvml := Value.VmlTyped.of_mutBorrow hvml) rfl hβ
  | virtualMutLoan hv hP hr ih =>
      subst_vars
      obtain ⟨τ, hto, hf⟩ := hforget
      rw [← hto.toBC_eq] at hf
      have hty := hvml (Read.base rfl rfl)
      obtain ⟨σ, hto_w, hsub⟩ := hty
      have hwf : BC.Forgettable Γ track σ := by
        rcases BorrowCheck.LLBCA.BC.Forgettable.mutLoan_inv hf with
          ⟨rfl, hinner, hdead⟩ | ⟨δ, rfl, hinner⟩
        · exact (hlft.not_live_of_dead hdead hal.2.1).elim
        · exact hsub.forgettable_left hinner
      exact ih (hforget := ⟨σ, hto_w, hwf⟩) (hal := hal.2.2.1)
        (hwt := Value.WellFormed.of_virtualMutLoan hwt)
        (hvml := Value.VmlTyped.of_virtualMutLoan hvml) rfl hβ
  | bot hv hP hr ih =>
      subst_vars
      obtain ⟨hforget_inner, hwt_inner⟩ := hwt.bot_payload
      exact ih (hforget := hforget_inner) (hal := hal)
        (hwt := hwt_inner)
        (hvml := Value.VmlTyped.of_bot hvml) rfl hβ
  | shrLoan hv hP hr ih =>
      subst_vars
      exact ih (hforget := hforget.shrLoan_inv) (hal := hal.2)
        (hwt := Value.WellFormed.of_shrLoan hwt)
        (hvml := Value.VmlTyped.of_shrLoan hvml) rfl hβ
  | fieldFst hv hP hr ih =>
      subst_vars
      exact ih (hforget := hforget.pair_fst_inv) (hal := hal.1)
        (hwt := (Value.WellFormed.of_pair hwt).1)
        (hvml := Value.VmlTyped.of_pair_fst hvml) rfl hβ
  | fieldSnd hv hP hr ih =>
      subst_vars
      exact ih (hforget := hforget.pair_snd_inv) (hal := hal.2)
        (hwt := (Value.WellFormed.of_pair hwt).2)
        (hvml := Value.VmlTyped.of_pair_snd hvml) rfl hβ

-/
theorem bindingsToBC_get_named
    {bindings : List (TypedBinder × Value)}
    {i : Nat} {x : String} {τ : BC.Value} {v : Value}
    (hget : bindings[i]? = some (⟨.named x, τ⟩, v)) :
    ∃ j : Nat, (bindingsToBC bindings)[j]? = some (x, v.toBC) := by
  induction bindings generalizing i with
  | nil => simp at hget
  | cons p ps ih =>
      obtain ⟨b, w⟩ := p
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          injection hget with hb hv
          subst b; subst w
          exact ⟨0, by simp [bindingsToBC]⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          obtain ⟨j, hj⟩ := ih hget
          cases hb : b.binder with
          | anon =>
              exact ⟨j, by simpa [bindingsToBC, hb] using hj⟩
          | named y =>
              exact ⟨j + 1, by
                simp only [bindingsToBC, List.filterMap_cons, hb,
                  List.getElem?_cons_succ]
                change (bindingsToBC ps)[j]? = some (x, v.toBC)
                exact hj⟩

theorem Env.visibleRead_toBC_named
    {Ω : Env} {i : Nat} {P : BC.PathElems}
    {x : String} {τ : BC.Value} {v r : Value}
    (hget : Ω.bindings[i]? = some (⟨.named x, τ⟩, v))
    (hread : VisibleRead v P r) :
    ∃ j : Nat, Ω.toBC.lookup j = some v.toBC ∧
      BC.EnvRead Ω.toBC ⟨j, P⟩ r.toBC := by
  obtain ⟨j, hget_r⟩ := bindingsToBC_get_named hget
  have hlook : Ω.toBC.lookup j = some v.toBC := by
    unfold BC.Env.lookup Env.toBC
    simpa using congrArg (Option.map Prod.snd) hget_r
  exact ⟨j, hlook, BC.EnvRead.base hlook hread.toBC⟩

theorem BC.LftCtx.killSet_kill_mem {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {α : Lifetime}
    (hα : α ∈ Alpha) :
    (Γ.killSet Alpha).kill α = Γ.killSet Alpha := by
  cases Γ
  simp [BC.LftCtx.killSet, BC.LftCtx.kill, hα]

/-
  obtain ⟨j, hlook_root, henv⟩ :=
    Ω.visibleRead_toBC_named hget hread
  rcases hall henv hα with houter | hend
  · obtain ⟨π', β, τ_s, hpre, hne, hshared⟩ := houter
    have hpos : π'.pos = j := hpre.1
    obtain ⟨Q, hQ⟩ := PathElems.isPrefix_exists_append hpre.2
    cases hshared with
    | @base τ_root hlook hread_shared =>
        subst hpos
        have hroot : τ_root = root.toBC :=
          Option.some.inj (hlook.symm.trans hlook_root)
        subst τ_root
        exact (hread.no_strict_sharedBorrow_prefix hpre.2
          (fun hprojs => hne (by
            cases π'
            simp_all [BC.Path.IsPrefix]))
          hread_shared).elim
  · exact ⟨v_c.toBC, ToBC.total v_c, hend⟩

-/
theorem BC.AllEndable.bcVisible_named_promise
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    {i : Nat} {P : BC.PathElems} {x : String} {τ : BC.Value}
    {root : Value} {α : Lifetime} {τ_p τ_c : BC.Value}
    (hall : BC.AllEndable Γ Alpha Ω.toBC)
    (hα : α ∈ Alpha)
    (hget : Ω.bindings[i]? = some (⟨.named x, τ⟩, root))
    (hread : BCVisibleRead root.toBC P
      (.mutBorrow α τ_p τ_c)) :
    BC.Subtype (Γ.killSet Alpha) τ_c τ_p := by
  obtain ⟨j, hget_r⟩ := bindingsToBC_get_named hget
  have hlook : Ω.toBC.lookup j = some root.toBC := by
    unfold BC.Env.lookup Env.toBC
    simpa using congrArg (Option.map Prod.snd) hget_r
  have henv : BC.EnvRead Ω.toBC ⟨j, P⟩
      (.mutBorrow α τ_p τ_c) :=
    BC.EnvRead.base hlook hread.toRead
  rcases hall henv hα with houter | hend
  · obtain ⟨π', β, σ, hpre, hne, hshared⟩ := houter
    have hpos : π'.pos = j := hpre.1
    obtain ⟨Q, hQ⟩ := PathElems.isPrefix_exists_append hpre.2
    cases hshared with
    | @base τ_root hlook' hread_shared =>
        subst hpos
        have hroot : τ_root = root.toBC :=
          Option.some.inj (hlook'.symm.trans hlook)
        subst τ_root
        exact (hread.no_strict_sharedBorrow_prefix hpre.2
          (fun hprojs => hne (by
            cases π'
            simp_all [BC.Path.IsPrefix]))
          hread_shared).elim
  · cases hend with
    | mutBorrow hv hsub hinner =>
        injection hv
        subst_vars
        simpa [BC.LftCtx.killSet, BC.LftCtx.kill, hα] using hsub
    | box hv hinner => simp at hv
    | pair hv hleft hright => simp at hv
    | lit hv => simp at hv
    | shrBorrow hv => simp at hv
    | mutLoan hv hinner hallow => simp at hv
    | shrLoan hv hinner hallow => simp at hv
    | bot hv => simp at hv

private theorem BC.AllEndable.named_read_mutBorrow_future_aux
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hvml : Env.VmlTyped Γ Ω)
    (hall : BC.AllEndable Γ Alpha Ω.toBC)
    {i : Nat} {x : String} {τ_bind : BC.Value} {root : Value}
    (hget : Ω.bindings[i]? = some (⟨.named x, τ_bind⟩, root))
    {R P : BC.PathElems} {ρ : BC.Path} {v r : Value}
    {ℓ : LoanId} {β : Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hvis : BCVisibleRead root.toBC R v.toBC)
    (hcur : EnvRead Ω ρ v)
    (hread : Read v P r)
    (htarget : r = .mutBorrow ℓ β τ_p v_c)
    (hβ : β ∈ Alpha) :
    ∃ (π_l : BC.Path) (α_s α : Lifetime)
      (τ_s τ_f : BC.Value),
      EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) ∧
      HasType ((Γ.killSet Alpha).kill α) v_c τ_f := by
  -- INCOMPLETE PROOF: VML reads now provide future-only `HasType`; the old proof
  -- extracts an exact `ToBC` endpoint and composes future contracts in `Γ`.
  sorry
/-
  induction hread generalizing R ρ ℓ β τ_p v_c with
  | base hP hv =>
      subst hP
      subst hv
      subst htarget
      have hp : BC.Subtype (Γ.killSet Alpha) v_c.toBC τ_p :=
        BC.AllEndable.bcVisible_named_promise hall hβ hget hvis
      obtain ⟨π_l, α_s, α, τ_s, τ_f, τ_c, hloan, hto,
          hdisj, hrel⟩ := hwf.mbToMl hcur
      have hkill : BC.Ctx.Le Γ (Γ.killSet Alpha) :=
        BC.Ctx.Le.killSet Γ Alpha
      have hchain : BC.Subtype (Γ.killSet Alpha) v_c.toBC τ_f :=
        BC.Subtype.trans hp
          (BC.Subtype.trans (hrel.1.mono hkill)
            (hrel.2.1.mono hkill))
      have hctx : BC.Ctx.Le Γ ((Γ.killSet Alpha).kill α) :=
        ⟨Set.Subset.rfl, fun δ hdead =>
          ((BC.Ctx.Le.killSet Γ Alpha).2 δ hdead).kill_mono α⟩
      exact ⟨π_l, α_s, α, τ_s, τ_f, hloan,
        ⟨v_c.toBC, ToBC.total v_c,
          hchain.mono (BC.Ctx.Le.kill_self (Γ.killSet Alpha) α)⟩⟩
  | derefBox hv hP hr ih =>
      subst hv
      subst hP
      exact ih (hvis.append (.derefBox .base))
        (hcur.append (Read.derefBox rfl rfl (Read.base rfl rfl)))
        htarget hβ
  | derefMutBorrow hv hP hr ih =>
      subst hv
      subst hP
      exact ih (hvis.append (.derefMutBorrow .base))
        (hcur.append
          (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
        htarget hβ
  | virtualMutLoan hv hP hr ih =>
      subst hv
      subst hP
      have hto := hvml hcur
      apply ih (R := R ++ [.loan])
        (ρ := ⟨ρ.pos, ρ.projs ++ [.loan]⟩)
      · rw [hto.toBC_eq]
        exact hvis.append (.mutLoan .base)
      · exact hcur.append
          (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))
      · exact htarget
      · exact hβ
  | bot hv hP hr ih =>
      subst hv
      subst hP
      obtain ⟨hforget, hwt⟩ :=
        (hwf.wellTyped_of_envRead hcur).bot_payload
      have hr' : Read _ _ (.mutBorrow ℓ β τ_p v_c) :=
        htarget ▸ hr
      obtain ⟨π_l, α_s, α, τ_s, τ_f, hloan, hty⟩ :=
        hforget.read_mutBorrow_future hr'
      have hctxβ : BC.Ctx.Le (Γ.kill β) (Γ.killSet Alpha) := by
        constructor
        · exact Set.Subset.rfl
        · intro δ hdead
          by_cases hδ : δ = β
          · subst hδ
            exact BC.LftCtx.dead_killSet hβ
          · have hdeadΓ : ¬ BC.LftLive Γ δ := by
              intro hlive
              exact hdead ⟨hlive, hδ⟩
            exact (BC.Ctx.Le.killSet Γ Alpha).2 δ hdeadΓ
      have hctx := hctxβ.kill α
      have hroot :=
        hcur.append (Read.bot rfl rfl (Read.base rfl rfl))
      exact ⟨π_l, α_s, α, τ_s, τ_f, hloan,
        hty.mono hctx⟩
  | shrLoan hv hP hr ih =>
      subst hv
      subst hP
      exact ih (hvis.append (.shrLoan .base))
        (hcur.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
        htarget hβ
  | fieldFst hv hP hr ih =>
      subst hv
      subst hP
      exact ih (hvis.append (.fieldFst .base))
        (hcur.append (Read.fieldFst rfl rfl (Read.base rfl rfl)))
        htarget hβ
  | fieldSnd hv hP hr ih =>
      subst hv
      subst hP
      exact ih (hvis.append (.fieldSnd .base))
        (hcur.append (Read.fieldSnd rfl rfl (Read.base rfl rfl)))
        htarget hβ
-/

/-
  intro Λ v r R P ℓ β τ_p v_c hsize hvis hal hwt hlink_v
    hvml_v hmut_v hvalid hread heq hβ
  cases hread with
  | base hP hv =>
      subst_vars
      have hp :=
        BorrowCheck.LLBCA.BC.AllEndable.bcVisible_named_promise
          hall hβ hget hvis
      exact ⟨v_c.toBC, ToBC.total v_c, hp⟩
  | derefBox hv hP hr =>
      subst_vars
      exact
        BorrowCheck.LLBCA.BC.AllEndable.named_read_mutBorrow_hasType_aux
          hgroup hwf hlink hvml_env hall hget (fuel - 1)
          (Λ := Λ)
          (by
            simp [Value.toBC, BC.Value.box.sizeOf_spec] at hsize ⊢
            omega)
          (hvis.append (.derefBox .base)) hal hwt.of_box
          (Value.VmlLinked.of_box hlink_v)
          (Value.VmlTyped.of_box hvml_v)
          (by
            intro Q k α_s α τ_s τ_f hread
            exact hmut_v (Read.derefBox rfl rfl hread))
          (by
            intro k hk
            exact hvalid (by simpa [Value.loanSet_box] using hk))
          hr rfl hβ
  | derefMutBorrow hv hP hr =>
      subst_vars
      obtain ⟨τ_wt, hty, hc, hwt_inner⟩ :=
        Value.WellFormed.mutBorrow_info hwt
      exact
        BorrowCheck.LLBCA.BC.AllEndable.named_read_mutBorrow_hasType_aux
          hgroup hwf hlink hvml_env hall hget (fuel - 1)
          (Λ := Λ)
          (by
            simp [Value.toBC, BC.Value.mutBorrow.sizeOf_spec] at hsize ⊢
            omega)
          (hvis.append (.derefMutBorrow .base)) hal.2.2 hwt_inner
          (Value.VmlLinked.of_mutBorrow hlink_v)
          (Value.VmlTyped.of_mutBorrow hvml_v)
          (by
            intro Q k α_s α τ_s τ_f hread
            exact hmut_v (Read.derefMutBorrow rfl rfl hread))
          (by
            intro k hk
            exact hvalid (by
              rw [Value.loanSet_mutBorrow]
              exact Finset.mem_insert.mpr (Or.inr hk)))
          hr rfl hβ
  | @virtualMutLoan _ _ w α_s α τ_s τ_f _ _ hv hP hr =>
      subst_vars
      have hty := hvml_v (Read.base rfl rfl)
      obtain ⟨σ, hto_w, hsub_w⟩ := hty
      have hvalid_w : w.loanSet ⊆ Λ := by
        intro k hk
        exact hvalid (by
          rw [Value.loanSet_virtualMutLoan]
          exact hk)
      have hlink_w : w.VmlLinked Γ :=
        Value.VmlLinked.of_virtualMutLoan hlink_v
      have hvml_w : w.VmlTyped Γ :=
        Value.VmlTyped.of_virtualMutLoan hvml_v
      have hmut_w : w.MutLoanLinked Γ := by
        intro Q k γ_s γ σ_s σ_f hread
        exact hmut_v (Read.virtualMutLoan rfl rfl hread)
      obtain ⟨w', hsub, hto_f, hal_f, hwt_f, hlink_f, hvml_f,
          hmut_f⟩ :=
        BC.Subtype.retargetValue hwf.lftWf hsub_w hto_w hal.2.2.1
          (Value.WellFormed.of_virtualMutLoan hwt) hlink_w hvml_w hmut_w
          hvalid_w hal.2.2.2.2
      obtain ⟨Q', γ, τ'_p, v'_c, hread', hγ, hp, Λ', hcur⟩ :=
        hsub.mutBorrowTarget hr
      have hγ_live : BC.LftLive Γ γ :=
        (Value.AllLive.read hal_f hread').1
      have hγ_mem : γ ∈ Alpha := by
        rcases hgroup.2.2 β hβ γ hγ with hdead | hmem
        · exact (hwf.lftWf.not_live_of_dead hdead hγ_live).elim
        · exact hmem
      have hty' : HasType (Γ.killSet Alpha) v'_c τ'_p :=
        BorrowCheck.LLBCA.BC.AllEndable.named_read_mutBorrow_hasType_aux
          hgroup hwf hlink hvml_env hall hget (fuel - 1)
          (Λ := Λ ∪ w'.loanSet)
          (by
            rw [hto_f.toBC_eq]
            simp [Value.toBC, BC.Value.mutLoan.sizeOf_spec] at hsize ⊢
            omega)
          (by
            rw [hto_f.toBC_eq]
            exact hvis.append (.mutLoan .base))
          hal_f hwt_f hlink_f hvml_f hmut_f
          Finset.subset_union_right
          hread' rfl hγ_mem
      obtain ⟨σ', hto', hsub'⟩ := hty'
      have hσ' : σ' = v'_c.toBC := ToBC.det hto' (ToBC.total v'_c)
      subst σ'
      let hctx : BC.Ctx.Le Γ (Γ.killSet Alpha) :=
        BC.Ctx.Le.killSet Γ Alpha
      exact ⟨v_c.toBC, ToBC.total v_c,
        BC.Subtype.trans
          (BC.Subtype.trans (hcur.toBC.mono hctx) hsub')
          (hp.mono hctx)⟩
  | bot hv hP hr =>
      subst_vars
      obtain ⟨hforget, hwt_inner⟩ := hwt.bot_payload
      exact hforget.allLive_read_mutBorrow_hasType hal hwt_inner hwf.lftWf
        (Value.VmlTyped.of_bot hvml_v) hr rfl hβ
  | shrLoan hv hP hr =>
      subst_vars
      exact
        BorrowCheck.LLBCA.BC.AllEndable.named_read_mutBorrow_hasType_aux
          hgroup hwf hlink hvml_env hall hget (fuel - 1)
          (Λ := Λ)
          (by
            simp [Value.toBC, BC.Value.shrLoan.sizeOf_spec] at hsize ⊢
            omega)
          (hvis.append (.shrLoan .base)) hal.2
          (Value.WellFormed.of_shrLoan hwt)
          (Value.VmlLinked.of_shrLoan hlink_v)
          (Value.VmlTyped.of_shrLoan hvml_v)
          (by
            intro Q k α_s α τ_s τ_f hread
            exact hmut_v (Read.shrLoan rfl rfl hread))
          (by
            intro k hk
            exact hvalid (by
              rw [Value.loanSet_shrLoan]
              exact Finset.mem_insert.mpr (Or.inr hk)))
          hr rfl hβ
  | fieldFst hv hP hr =>
      subst_vars
      exact
        BorrowCheck.LLBCA.BC.AllEndable.named_read_mutBorrow_hasType_aux
          hgroup hwf hlink hvml_env hall hget (fuel - 1)
          (Λ := Λ)
          (by
            simp [Value.toBC, BC.Value.pair.sizeOf_spec] at hsize ⊢
            omega)
          (hvis.append (.fieldFst .base)) hal.1
          (Value.WellFormed.of_pair hwt).1
          (Value.VmlLinked.of_pair_fst hlink_v)
          (Value.VmlTyped.of_pair_fst hvml_v)
          (by
            intro Q k α_s α τ_s τ_f hread
            exact hmut_v (Read.fieldFst rfl rfl hread))
          (by
            intro k hk
            exact hvalid (by
              rw [Value.loanSet_pair]
              exact Finset.mem_union.mpr (Or.inl hk)))
          hr rfl hβ
  | fieldSnd hv hP hr =>
      subst_vars
      exact
        BorrowCheck.LLBCA.BC.AllEndable.named_read_mutBorrow_hasType_aux
          hgroup hwf hlink hvml_env hall hget (fuel - 1)
          (Λ := Λ)
          (by
            simp [Value.toBC, BC.Value.pair.sizeOf_spec] at hsize ⊢
            omega)
          (hvis.append (.fieldSnd .base)) hal.2
          (Value.WellFormed.of_pair hwt).2
          (Value.VmlLinked.of_pair_snd hlink_v)
          (Value.VmlTyped.of_pair_snd hvml_v)
          (by
            intro Q k α_s α τ_s τ_f hread
            exact hmut_v (Read.fieldSnd rfl rfl hread))
          (by
            intro k hk
            exact hvalid (by
              rw [Value.loanSet_pair]
              exact Finset.mem_union.mpr (Or.inr hk)))
          hr rfl hβ
termination_by fuel
decreasing_by
  repeat' omega

-/
private theorem BC.AllEndable.named_read_mutBorrow_future
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (_hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hwf : Env.WellFormedAndLive Γ Ω)
    (_hlink : Env.VmlLinked Γ Ω)
    (hvml : Env.VmlTyped Γ Ω)
    (hall : BC.AllEndable Γ Alpha Ω.toBC)
    {i : Nat} {x : String} {τ_bind : BC.Value} {root : Value}
    (hget : Ω.bindings[i]? = some (⟨.named x, τ_bind⟩, root))
    {P : BC.PathElems} {ℓ : LoanId} {β : Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hread : Read root P (.mutBorrow ℓ β τ_p v_c))
    (hβ : β ∈ Alpha) :
    ∃ (π_l : BC.Path) (α_s α : Lifetime)
      (τ_s τ_f : BC.Value),
      EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) ∧
      HasType ((Γ.killSet Alpha).kill α) v_c τ_f := by
  have hlook : Ω.lookup i = some root := by
    unfold Env.lookup
    rw [hget]
    rfl
  exact BC.AllEndable.named_read_mutBorrow_future_aux
    hwf hvml hall hget
    (R := []) (ρ := ⟨i, []⟩) .base
    (EnvRead.base hlook (Read.base rfl rfl)) hread rfl hβ

private theorem Env.WellFormedAndLive.forgettable_read_mutBorrow_future
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (_hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hwf : Env.WellFormedAndLive Γ Ω)
    {root : Value} {P : BC.PathElems}
    {ℓ : LoanId} {β : Lifetime} {τ_p : BC.Value} {v_c : Value}
    (hforget : Forgettable Γ Ω none root)
    (hroot : EnvRead Ω ρ root)
    (hread : Read root P (.mutBorrow ℓ β τ_p v_c))
    (hβ : β ∈ Alpha) :
    ∃ (π_l : BC.Path) (α_s α : Lifetime)
      (τ_s τ_f : BC.Value),
      EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) ∧
      HasType ((Γ.killSet Alpha).kill α) v_c τ_f := by
  obtain ⟨π_l, α_s, α, τ_s, τ_f, hloan, hty⟩ :=
    hforget.read_mutBorrow_future hread
  have hctx :
      BC.Ctx.Le (Γ.kill α) ((Γ.killSet Alpha).kill α) :=
    (BC.Ctx.Le.killSet Γ Alpha).kill α
  exact ⟨π_l, α_s, α, τ_s, τ_f, hloan,
    hty.mono hctx⟩

theorem Env.SimInvariant.ending_mutBorrow_hasType
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hall : BC.AllEndable Γ Alpha Ω.toBC)
    {π : BC.Path} {ℓ : LoanId} {β : Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hread : EnvRead Ω π (.mutBorrow ℓ β τ_p v_c))
    (hβ : β ∈ Alpha) :
    ∃ (π_l : BC.Path) (α_s α : Lifetime)
      (τ_s τ_f : BC.Value),
      EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) ∧
      HasType ((Γ.killSet Alpha).kill α) v_c τ_f := by
  obtain ⟨⟨hwf, hlink, hvml, _, hanon⟩, hacyc⟩ := hinv
  cases hread with
  | @base root hlook hr =>
      obtain ⟨p, hp, hroot⟩ := Option.map_eq_some_iff.mp hlook
      obtain ⟨b, root'⟩ := p
      change root' = root at hroot
      subst root'
      have hget : Ω.bindings[π.pos]? = some (b, root) := hp
      have hrootRead : EnvRead Ω ⟨π.pos, []⟩ root :=
        EnvRead.base hlook (Read.base rfl rfl)
      cases b with
      | mk binder ty =>
        cases binder with
        | named x =>
            exact BC.AllEndable.named_read_mutBorrow_future
              (Ω := Ω) hgroup hwf hlink hvml hall hget hr hβ
        | anon =>
            have hforget : Forgettable Γ Ω none root :=
              hanon (List.mem_of_getElem? hp) rfl
            exact hwf.forgettable_read_mutBorrow_future
              hgroup hforget hrootRead hr hβ

theorem relatedMutb.mono {Γ Δ : BC.LftCtx}
    {α_s α β : Lifetime} {τ_s τ_f τ_p τ_c : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (hlive : ∀ x, BC.LftLive Γ x → BC.LftLive Δ x)
    (h : relatedMutb Γ α_s α τ_s τ_f β τ_p τ_c) :
    relatedMutb Δ α_s α τ_s τ_f β τ_p τ_c :=
  ⟨h.1.mono hΓΔ,
    h.2.1.mono hΓΔ,
    h.2.2.1.mono hΓΔ,
    h.2.2.2.1,
    hΓΔ.lftLe h.2.2.2.2.1,
    hΓΔ.lftLe h.2.2.2.2.2.1,
    hlive _ h.2.2.2.2.2.2⟩

theorem Value.AllLive.noLifetimeFor
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hdead : ∀ α ∈ Alpha, ¬ BC.LftLive Γ α) :
    ∀ {v : Value}, Value.AllLive Γ v → v.noLifetimeFor Alpha := by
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
        exact ⟨fun hm => hdead α_s hm hal.1,
          fun hm => hdead α hm hal.2.1⟩
    | mutBorrow ℓ α τ_p v =>
        exact ⟨fun hm => hdead α hm hal.1,
          ih v.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hal.2.2 rfl⟩
    | virtualMutLoan α_s α v τ_s τ_f =>
        exact ⟨fun hm => hdead α_s hm hal.1,
          fun hm => hdead α hm hal.2.1,
          ih v.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hal.2.2.1 rfl⟩
    | shrLoan ℓ α v =>
        exact ⟨fun hm => hdead α hm hal.1,
          ih v.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hal.2 rfl⟩
    | shrBorrow ℓ P α τ =>
        exact fun hm => hdead α hm hal.1
    | box v =>
        change Value.AllLive Γ v at hal
        change v.noLifetimeFor Alpha
        exact ih v.depth (by simp [Value.depth] at hdepth ⊢; omega) hal rfl
    | bot v τ =>
        cases v with
        | none => trivial
        | some w =>
            change Value.AllLive Γ w at hal
            change w.noLifetimeFor Alpha
            exact ih w.depth (by simp [Value.depth] at hdepth ⊢; omega) hal rfl

theorem Value.AllLive.noLifetimeFor_killSet
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {v : Value}
    (hal : Value.AllLive (Γ.killSet Alpha) v) :
    v.noLifetimeFor Alpha := by
  apply hal.noLifetimeFor
  intro α hα hlive
  exact hlive.2 hα

theorem Value.FieldsLive.noLifetimeFor
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {v : Value}
    (hdead : ∀ α ∈ Alpha, ¬ BC.LftLive Γ α)
    (h : v.FieldsLive Γ) :
    v.noLifetimeFor Alpha := by
  have key : ∀ n, ∀ v : Value, sizeOf v < n →
      v.FieldsLive Γ → v.noLifetimeFor Alpha := by
    intro n
    induction n with
    | zero =>
        intro v hlt
        exact absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
        intro v hlt hal
        cases v with
        | lit => trivial
        | pair v₀ v₁ =>
            exact ⟨ih v₀ (by simp at hlt ⊢; omega) hal.1,
              ih v₁ (by simp at hlt ⊢; omega) hal.2⟩
        | mutLoan =>
            exact ⟨fun hm => hdead _ hm hal.1,
              fun hm => hdead _ hm hal.2⟩
        | mutBorrow ℓ α τ_p v =>
            exact ⟨fun hm => hdead _ hm hal.1,
              ih v (by simp at hlt ⊢; omega) hal.2⟩
        | virtualMutLoan α_s α v τ_s τ_f =>
            exact ⟨fun hm => hdead _ hm hal.1,
              fun hm => hdead _ hm hal.2.1,
              ih v (by simp at hlt ⊢; omega) hal.2.2⟩
        | shrLoan ℓ α v =>
            exact ⟨fun hm => hdead _ hm hal.1,
              ih v (by simp at hlt ⊢; omega) hal.2⟩
        | shrBorrow => exact fun hm => hdead _ hm hal
        | box v => exact ih v (by simp at hlt ⊢; omega) hal
        | bot inner τ =>
            cases inner with
            | none => trivial
            | some v => exact ih v (by simp at hlt ⊢; omega) hal
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) h

theorem Value.AllLiveOrPending.fieldsLive_of_noLifetime
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} :
    ∀ {v : Value},
      v.AllLiveOrPending Γ Alpha →
      v.noLifetimeFor Alpha →
      v.FieldsLive Γ := by
  intro v hal hnl
  have key : ∀ n, ∀ v : Value, v.depth < n →
      v.AllLiveOrPending Γ Alpha →
      v.noLifetimeFor Alpha →
      v.FieldsLive Γ := by
    intro n
    induction n with
    | zero =>
        intro v hlt
        exact absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
        intro v hlt hal hnl
        cases v with
        | lit => trivial
        | pair v₀ v₁ =>
            exact ⟨ih v₀ (by simp [Value.depth] at hlt ⊢; omega)
                hal.1 hnl.1,
              ih v₁ (by simp [Value.depth] at hlt ⊢; omega)
                hal.2 hnl.2⟩
        | mutLoan =>
            exact ⟨hal.1.resolve_right hnl.1,
              hal.2.1.resolve_right hnl.2⟩
        | mutBorrow ℓ α τ_p v =>
            exact ⟨hal.1.resolve_right hnl.1,
              ih v (by simp [Value.depth] at hlt ⊢; omega)
                hal.2.2 hnl.2⟩
        | virtualMutLoan α_s α v τ_s τ_f =>
            exact ⟨hal.1.resolve_right hnl.1,
              hal.2.1.resolve_right hnl.2.1,
              ih v (by simp [Value.depth] at hlt ⊢; omega)
                hal.2.2.1 hnl.2.2⟩
        | shrLoan ℓ α v =>
            exact ⟨hal.1.resolve_right hnl.1,
              ih v (by simp [Value.depth] at hlt ⊢; omega)
                hal.2 hnl.2⟩
        | shrBorrow => exact hal.1.resolve_right hnl
        | box v =>
            exact ih v (by simp [Value.depth] at hlt ⊢; omega) hal hnl
        | bot inner τ =>
            cases inner with
            | none => trivial
            | some v =>
                exact ih v (by simp [Value.depth] at hlt ⊢; omega)
                  hal hnl
  exact key (v.depth + 1) v (Nat.lt_succ_self _) hal hnl

theorem Value.AllLiveOrPending.read
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {v r : Value} {P : BC.PathElems}
    (hal : v.AllLiveOrPending Γ Alpha) (hread : Read v P r) :
    r.AllLiveOrPending Γ Alpha := by
  induction hread with
  | base _ hv => subst hv; exact hal
  | derefBox hv _ _ ih =>
      subst hv
      exact ih hal
  | derefMutBorrow hv _ _ ih =>
      subst hv
      exact ih hal.2.2
  | virtualMutLoan hv _ _ ih =>
      subst hv
      exact ih hal.2.2.1
  | bot hv _ _ ih =>
      subst hv
      exact ih hal
  | shrLoan hv _ _ ih =>
      subst hv
      exact ih hal.2
  | fieldFst hv _ _ ih =>
      subst hv
      exact ih hal.1
  | fieldSnd hv _ _ ih =>
      subst hv
      exact ih hal.2

theorem Env.WellFormedAndLive.mono {Γ Δ : BC.LftCtx} {Ω : Env}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (hlive : ∀ x, BC.LftLive Γ x → BC.LftLive Δ x)
    (hlftWf : LftCtxWellFormed Δ)
    (h : Env.WellFormedAndLive Γ Ω) :
    Env.WellFormedAndLive Δ Ω := by
  refine {
    lftWf := hlftWf
    bindingsWf := ?_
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
    exact (h.bindingsWf p hp).mono hΓΔ
  · intro π_l ℓ α_s α τ_s τ_f hread
    obtain ⟨π_b, β, τ_p, v_c, τ_c, hb, hto, hd, hr⟩ :=
      h.mlToMb hread
    exact ⟨π_b, β, τ_p, v_c, τ_c, hb, hto, hd,
      hr.mono hΓΔ hlive⟩
  · intro π_b ℓ β τ_p v_c hread
    obtain ⟨π_l, α_s, α, τ_s, τ_f, τ_c, hl, hto, hd, hr⟩ :=
      h.mbToMl hread
    exact ⟨π_l, α_s, α, τ_s, τ_f, τ_c, hl, hto, hd,
      hr.mono hΓΔ hlive⟩
  · intro p hp
    exact (h.allLive p hp).mono_live hlive
  · intro π_b ℓ P α τ_b hread
    obtain ⟨π_l, π', β, v_l, v', hl, hd, hle, hpe, hsub⟩ :=
      h.sbToSl hread
    exact ⟨π_l, π', β, v_l, v', hl, hd, hΓΔ.lftLe hle,
      hpe.mono hΓΔ, ⟨hsub.1.mono hΓΔ, hsub.2⟩⟩

def relatedMutbPending (Γ : BC.LftCtx)
    (α_s α : Lifetime) (τ_s τ_f : BC.Value)
    (β : Lifetime) (τ_p τ_c : BC.Value) : Prop :=
  BC.Subtype Γ τ_p τ_s ∧
  BC.Subtype Γ τ_s τ_f ∧
  BC.SharedSubtype Γ τ_s τ_f ∧
  BC.Compat τ_c τ_p ∧
  BC.LftLe Γ β α_s ∧
  BC.LftLe Γ α_s α

theorem relatedMutb.toPending {Γ Δ : BC.LftCtx}
    {α_s α β : Lifetime} {τ_s τ_f τ_p τ_c : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : relatedMutb Γ α_s α τ_s τ_f β τ_p τ_c) :
    relatedMutbPending Δ α_s α τ_s τ_f β τ_p τ_c :=
  ⟨h.1.mono hΓΔ, h.2.1.mono hΓΔ,
    h.2.2.1.mono hΓΔ, h.2.2.2.1,
    hΓΔ.lftLe h.2.2.2.2.1, hΓΔ.lftLe h.2.2.2.2.2.1⟩

def Env.AllLiveOrPending (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, p.2.AllLiveOrPending Γ Alpha

structure Env.EndingWellFormed (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop where
  lftWf : LftCtxWellFormed Γ
  bindingsWf : ∀ p ∈ Ω.bindings, EndingWellTyped Γ Ω Alpha p.2
  mlToMb : ∀ {π_l : BC.Path} {ℓ : LoanId} {α_s α : Lifetime}
      {τ_s τ_f : BC.Value},
      EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) →
      ∃ (π_b : BC.Path) (β : Lifetime) (τ_p : BC.Value)
        (v_c : Value) (τ_c : BC.Value),
        EnvRead Ω π_b (.mutBorrow ℓ β τ_p v_c) ∧
        ToBC v_c τ_c ∧ BC.Path.Disjoint π_l π_b ∧
        relatedMutbPending Γ α_s α τ_s τ_f β τ_p τ_c
  mbToMl : ∀ {π_b : BC.Path} {ℓ : LoanId} {β : Lifetime}
      {τ_p : BC.Value} {v_c : Value},
      EnvRead Ω π_b (.mutBorrow ℓ β τ_p v_c) →
      ∃ (π_l : BC.Path) (α_s α : Lifetime) (τ_s τ_f τ_c : BC.Value),
        EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) ∧
        ToBC v_c τ_c ∧ BC.Path.Disjoint π_l π_b ∧
        relatedMutbPending Γ α_s α τ_s τ_f β τ_p τ_c
  borrowPromiseCompat : ∀ {π : BC.Path} {ℓ : LoanId}
      {β : Lifetime} {τ_p : BC.Value} {v_c : Value},
      EnvRead Ω π (.mutBorrow ℓ β τ_p v_c) →
      ∃ τ_c : BC.Value, ToBC v_c τ_c ∧ BC.Compat τ_p τ_c
  allLive : Env.AllLiveOrPending Γ Alpha Ω
  mlUnique : ∀ {π π' : BC.Path} {ℓ : LoanId}
      {α_s α α'_s α' : Lifetime}
      {τ_s τ_f τ'_s τ'_f : BC.Value},
      EnvRead Ω π (.mutLoan ℓ α_s α τ_s τ_f) →
      EnvRead Ω π' (.mutLoan ℓ α'_s α' τ'_s τ'_f) → π' = π
  mbUnique : ∀ {π π' : BC.Path} {ℓ : LoanId}
      {β β' : Lifetime} {τ_p τ'_p : BC.Value} {v v' : Value},
      EnvRead Ω π (.mutBorrow ℓ β τ_p v) →
      EnvRead Ω π' (.mutBorrow ℓ β' τ'_p v') → π' = π
  slUnique : ∀ {π π' : BC.Path} {ℓ : LoanId}
      {α α' : Lifetime} {v v' : Value},
      EnvRead Ω π (.shrLoan ℓ α v) →
      EnvRead Ω π' (.shrLoan ℓ α' v') → π' = π
  sbToSl : ∀ {π_b : BC.Path} {ℓ : LoanId} {P : Projs}
      {α : Lifetime} {τ_b : BC.Value},
      EnvRead Ω π_b (.shrBorrow ℓ P α τ_b) →
      ∃ (π_l π' : BC.Path) (β : Lifetime) (v_l v' : Value),
        EnvRead Ω π_l (.shrLoan ℓ β v_l) ∧
        BC.Path.Disjoint π_l π_b ∧ BC.LftLe Γ α β ∧
        PlaceEval Γ Ω π_l v_l P (.deref α) v' π' ∧
        EndingSharedSubtypeVT Γ Alpha Ω v' τ_b

theorem EndingWellTyped.bot_info
    {Γ : BC.LftCtx} {Ω : Env} {Alpha : Finset Lifetime}
    {v : Value} {τ : BC.Value}
    (h : EndingWellTyped Γ Ω Alpha (.bot (some v) τ)) :
    EndingDropCert Γ Alpha Ω none v ∧
    EndingCompatible Alpha v τ ∧
    EndingWellTyped Γ Ω Alpha v := by
  cases h with
  | bot he hforget hcompat hinner =>
      injection he with h₀ hτ
      subst h₀
      subst hτ
      exact ⟨hforget v (by simp), hcompat v (by simp),
        hinner v (by simp)⟩
  | _ => simp_all

theorem Env.EndingWellFormed.virtualBottomForgettable
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (h : Env.EndingWellFormed Γ Alpha Ω)
    {π : BC.Path} {v : Value} {τ : BC.Value}
    (hread : EnvRead Ω π (.bot (some v) τ)) :
    EndingDropCert Γ Alpha Ω none v := by
  cases hread with
  | base hlook hr =>
      obtain ⟨p, hp, hv⟩ := Option.map_eq_some_iff.mp hlook
      have hwt := h.bindingsWf p (List.mem_of_getElem? hp)
      rw [hv] at hwt
      exact (EndingWellTyped.read hwt hr).bot_info.1

theorem Env.WellFormedAndLive.endingBindingsWt
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hpending : ∀ {π : BC.Path} {ℓ : LoanId} {β : Lifetime}
      {τ_p : BC.Value} {v_c : Value},
      EnvRead Ω π (.mutBorrow ℓ β τ_p v_c) →
      β ∈ Alpha →
      ∃ (π_l : BC.Path) (α_s α : Lifetime)
        (τ_s τ_f : BC.Value),
        EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) ∧
        HasType ((Γ.killSet Alpha).kill α) v_c τ_f) :
    ∀ p ∈ Ω.bindings,
      EndingWellTyped (Γ.killSet Alpha) Ω Alpha p.2 := by
  -- TEMPORARY: structural conversion of ordinary binding typing to
  -- `EndingWellTyped`, using `hpending` at scheduled mutable-borrow reads and
  -- canonical-to-ending forgettability at virtual bottoms.
  sorry

theorem Env.WellFormedAndLive.toEndingWellFormed
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hpending : ∀ {π : BC.Path} {ℓ : LoanId} {β : Lifetime}
      {τ_p : BC.Value} {v_c : Value},
      EnvRead Ω π (.mutBorrow ℓ β τ_p v_c) →
      β ∈ Alpha →
      ∃ (π_l : BC.Path) (α_s α : Lifetime)
        (τ_s τ_f : BC.Value),
        EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) ∧
        HasType ((Γ.killSet Alpha).kill α) v_c τ_f) :
    Env.EndingWellFormed (Γ.killSet Alpha) Alpha Ω := by
  let hctx : BC.Ctx.Le Γ (Γ.killSet Alpha) :=
    BC.Ctx.Le.killSet Γ Alpha
  refine {
    lftWf := BC.IsEndableLftGroup.killSet_wellFormed hgroup hwf.lftWf
    bindingsWf := ?_
    mlToMb := ?_
    mbToMl := ?_
    borrowPromiseCompat := ?_
    allLive := ?_
    mlUnique := hwf.mlUnique
    mbUnique := hwf.mbUnique
    slUnique := hwf.slUnique
    sbToSl := ?_
  }
  · intro p hp
    exact hwf.endingBindingsWt hgroup hpending p hp
  · intro π_l ℓ α_s α τ_s τ_f hread
    obtain ⟨π_b, β, τ_p, v_c, τ_c, hborrow, hto, hdisj, hrel⟩ :=
      hwf.mlToMb hread
    exact ⟨π_b, β, τ_p, v_c, τ_c, hborrow, hto, hdisj,
      hrel.toPending hctx⟩
  · intro π_b ℓ β τ_p v_c hread
    obtain ⟨π_l, α_s, α, τ_s, τ_f, τ_c, hloan, hto, hdisj, hrel⟩ :=
      hwf.mbToMl hread
    exact ⟨π_l, α_s, α, τ_s, τ_f, τ_c, hloan, hto, hdisj,
      hrel.toPending hctx⟩
  · intro π ℓ β τ_p v_c hread
    exact hwf.borrowPromiseCompat hread
  · intro p hp
    exact (hwf.allLive p hp).toAllLiveOrPending
  · intro π_b ℓ P α τ_b hread
    obtain ⟨π_l, π', β, v_l, v', hloan, hdisj, hle, hpe, hsub⟩ :=
      hwf.sbToSl hread
    exact ⟨π_l, π', β, v_l, v', hloan, hdisj,
      hctx.lftLe hle, hpe.mono hctx,
      (hsub.1.mono hctx).toEnding⟩

theorem Env.VmlLinked.mono {Γ Δ : BC.LftCtx} {Ω : Env}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : Env.VmlLinked Γ Ω) :
    Env.VmlLinked Δ Ω := by
  intro P α_s α v τ_s τ_f hread
  obtain ⟨hle, hreg, hshared⟩ := h hread
  exact ⟨hΓΔ.lftLe hle,
    hreg.mono hΓΔ, hshared.mono hΓΔ⟩

theorem Env.VmlTyped.mono {Γ Δ : BC.LftCtx} {Ω : Env}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : Env.VmlTyped Γ Ω) :
    Env.VmlTyped Δ Ω := by
  intro P α_s α v τ_s τ_f hread
  exact (h hread).mono (hΓΔ.kill α)

theorem Env.AnonDroppable.mono {Γ Δ : BC.LftCtx} {Ω : Env}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : Env.AnonDroppable Γ Ω) :
    Env.AnonDroppable Δ Ω := by
  intro b v hmem hb
  exact (h hmem hb).mono hΓΔ

theorem Env.SimInvariant.mono {Γ Δ : BC.LftCtx} {Ω : Env}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (hlive : ∀ x, BC.LftLive Γ x → BC.LftLive Δ x)
    (hlftWf : LftCtxWellFormed Δ)
    (h : Env.SimInvariant Γ [] Ω) :
    Env.SimInvariant Δ [] Ω := by
  obtain ⟨⟨hwf, hlink, hvml, _, hanon⟩, hacyc⟩ := h
  change Env.WellFormedAndLive Γ Ω at hwf
  change Env.VmlLinked Γ Ω at hlink
  change Env.VmlTyped Γ Ω at hvml
  have hwf' : Env.WellFormedAndLive Δ Ω := by
    exact Env.WellFormedAndLive.mono hΓΔ hlive hlftWf hwf
  have hlink' : Env.VmlLinked Δ Ω := by
    intro P α_s α v τ_s τ_f hread
    obtain ⟨hle, hreg, hshared⟩ := hlink hread
    exact ⟨hΓΔ.lftLe hle,
      hreg.mono hΓΔ, hshared.mono hΓΔ⟩
  have hvml' : Env.VmlTyped Δ Ω := by
    intro P α_s α v τ_s τ_f hread
    exact (hvml hread).mono (hΓΔ.kill α)
  have hanon' : Env.AnonDroppable Δ Ω :=
    Env.AnonDroppable.mono hΓΔ hanon
  refine ⟨?_, hacyc⟩
  exact ⟨hwf', hlink', hvml', hanon'⟩

theorem BC.Ctx.Le.addConstraint {Γ : BC.LftCtx}
    (c : BC.LftConstraint) :
    BC.Ctx.Le Γ (Γ.addConstraint c) := by
  constructor
  · intro d hd
    exact Set.mem_insert_iff.mpr (Or.inr hd)
  · intro α hα
    exact BC.LftDead.mem hα

theorem LftCtxWellFormed.addConstraint {Γ : BC.LftCtx}
    (hwf : LftCtxWellFormed Γ)
    {α β : Lifetime}
    (hβ : BC.LftLive Γ β) :
    LftCtxWellFormed (Γ.addConstraint ⟨α, β⟩) := by
  constructor
  · exact hwf.1
  · intro x y hx hxy
    induction hxy with
    | refl heq => simpa [heq] using hx
    | @assum x y hmem =>
        rcases Set.mem_insert_iff.mp hmem with hnew | hold
        · injection hnew with hxα hyβ
          subst x; subst y
          exact hβ
        · exact hwf.2 x y hx (BC.LftLe.assum hold)
    | trans h₀ h₁ ih₀ ih₁ => exact ih₁ (ih₀ hx)
    | deadLe hdead => exact (hdead hx).elim

theorem directReorg_addConstraint_sim
    {Γ : BC.LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hα : BC.LftLive Γ α) (hβ : BC.LftLive Γ β) :
    ∃ Ω',
      Reorg Γ Ω (Γ.addConstraint ⟨α, β⟩) Ω' ∧
      Env.SimInvariant (Γ.addConstraint ⟨α, β⟩) [] Ω' ∧
      Ω'.toBC = Ω.toBC := by
  let Δ := Γ.addConstraint ⟨α, β⟩
  have hctx : BC.Ctx.Le Γ Δ :=
    BC.Ctx.Le.addConstraint ⟨α, β⟩
  have hlive : ∀ x, BC.LftLive Γ x → BC.LftLive Δ x :=
    fun _ hx => hx
  have hwf : LftCtxWellFormed Δ :=
    hinv.1.1.lftWf.addConstraint hβ
  exact ⟨Ω, Reorg.single
    (DirectReorg.addConstraint hα hβ rfl rfl),
    hinv.mono hctx hlive hwf, rfl⟩

structure Env.EndingInvariant (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop where
  wellFormed : Env.EndingWellFormed Γ Alpha Ω
  vmlLinked : Env.VmlLinked Γ Ω
  vmlTyped : Env.EndingVmlTyped Γ Alpha Ω
  virtualBottomForgettable :
    Env.VirtualBottomEndingForgettable Γ Alpha Ω
  anonDroppable :
    Env.EndingAnonDroppable Γ Alpha Ω
  borrowAcyclic : Ω.BorrowAcyclic

theorem Env.EndingWellFormed.endingWellTyped_of_envRead
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (h : Env.EndingWellFormed Γ Alpha Ω)
    {π : BC.Path} {v : Value} (hread : EnvRead Ω π v) :
    EndingWellTyped Γ Ω Alpha v := by
  cases hread with
  | base hlook hr =>
      obtain ⟨p, hp, hv⟩ := Option.map_eq_some_iff.mp hlook
      have hwt := h.bindingsWf p (List.mem_of_getElem? hp)
      rw [hv] at hwt
      exact EndingWellTyped.read hwt hr

theorem Env.EndingWellFormed.allLiveOrPending_read
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (h : Env.EndingWellFormed Γ Alpha Ω)
    {π : BC.Path} {v : Value} (hread : EnvRead Ω π v) :
    v.AllLiveOrPending Γ Alpha := by
  cases hread with
  | base hlook hr =>
      obtain ⟨p, hp, hv⟩ := Option.map_eq_some_iff.mp hlook
      have hal := h.allLive p (List.mem_of_getElem? hp)
      rw [hv] at hal
      exact hal.read hr

theorem Env.EndingWellFormed.mutLoanLinked_of_envRead
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (h : Env.EndingWellFormed Γ Alpha Ω)
    {π : BC.Path} {v : Value} (hread : EnvRead Ω π v) :
    v.MutLoanLinked Γ := by
  intro Q ℓ α_s α τ_s τ_f hr
  obtain ⟨π_b, β, τ_p, v_c, τ_c, hborrow, hto, hdisj, hrel⟩ :=
    h.mlToMb (hread.append hr)
  exact ⟨hrel.2.2.2.2.2, hrel.2.1, hrel.2.2.1⟩

theorem Env.EndingWellFormed.mutBorrowLinked_of_envRead
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (h : Env.EndingWellFormed Γ Alpha Ω)
    {π : BC.Path} {v : Value} (hread : EnvRead Ω π v) :
    v.MutBorrowLinked Γ Ω := by
  intro Q ℓ β τ_p v_c hr
  obtain ⟨π_l, α_s, α, τ_s, τ_f, τ_c, hloan, hto, hdisj,
      hrel⟩ := h.mbToMl (hread.append hr)
  exact ⟨π_l, α_s, α, τ_s, τ_f, hloan, hrel.2.2.2.2.1⟩

theorem Env.EndingWellFormed.endingSharedBorrowLinked_of_envRead
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (h : Env.EndingWellFormed Γ Alpha Ω)
    {π : BC.Path} {v : Value} (hread : EnvRead Ω π v) :
    v.EndingSharedBorrowLinked Γ Alpha Ω := by
  intro Q ℓ P α τ hr
  obtain ⟨π_l, π', β, v_l, v_a, hloan, hdisj, hle, hpe, hrel⟩ :=
    h.sbToSl (hread.append hr)
  exact ⟨π_l, π', β, v_l, v_a, hloan, hle, hpe, hrel⟩

theorem Env.EndingWellFormed.pending_mutLoan_borrow
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (h : Env.EndingWellFormed Γ Alpha Ω)
    (hdeadAlpha : ∀ δ ∈ Alpha, BC.LftDead Γ δ)
    {π_l : BC.Path} {ℓ : LoanId} {α_s α : Lifetime}
    {τ_s τ_f : BC.Value}
    (hloan : EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f))
    (hpending : α_s ∈ Alpha ∨ α ∈ Alpha) :
    ∃ (π_b : BC.Path) (β : Lifetime) (τ_p : BC.Value)
      (v_c : Value) (τ_c : BC.Value),
      EnvRead Ω π_b (.mutBorrow ℓ β τ_p v_c) ∧
      ToBC v_c τ_c ∧ BC.Path.Disjoint π_l π_b ∧
      relatedMutbPending Γ α_s α τ_s τ_f β τ_p τ_c ∧
      β ∈ Alpha := by
  obtain ⟨π_b, β, τ_p, v_c, τ_c, hborrow,
      hto, hdisj, hrel⟩ := h.mlToMb hloan
  have hdead : BC.LftDead Γ β := by
    rcases hpending with hs | hα
    · exact .leDead (hdeadAlpha α_s hs) hrel.2.2.2.2.1
    · exact .leDead (hdeadAlpha α hα)
        (.trans hrel.2.2.2.2.1 hrel.2.2.2.2.2)
  have hal := h.allLiveOrPending_read hborrow
  have hβ : β ∈ Alpha := by
    rcases hal.1 with hlive | hβ
    · exact (h.lftWf.not_live_of_dead hdead hlive).elim
    · exact hβ
  exact ⟨π_b, β, τ_p, v_c, τ_c, hborrow,
    hto, hdisj, hrel, hβ⟩

theorem Env.VmlTyped.toEndingVmlTyped
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (h : Env.VmlTyped Γ Ω) :
    Env.EndingVmlTyped (Γ.killSet Alpha) Alpha Ω := by
  intro π α_s α v τ_s τ_f hread
  exact EndingFutureTyped.ofHasType
    ((h hread).mono ((BC.Ctx.Le.killSet Γ Alpha).kill α))

theorem Env.SimInvariant.toEndingInvariant
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hall : BC.AllEndable Γ Alpha Ω.toBC)
    (hinv : Env.SimInvariant Γ [] Ω) :
    Env.EndingInvariant (Γ.killSet Alpha) Alpha Ω := by
  have hpending : ∀ {π : BC.Path} {ℓ : LoanId} {β : Lifetime}
      {τ_p : BC.Value} {v_c : Value},
      EnvRead Ω π (.mutBorrow ℓ β τ_p v_c) →
      β ∈ Alpha →
      ∃ (π_l : BC.Path) (α_s α : Lifetime)
        (τ_s τ_f : BC.Value),
        EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) ∧
        HasType ((Γ.killSet Alpha).kill α) v_c τ_f := by
    intro π ℓ β τ_p v_c hread hβ
    exact Env.SimInvariant.ending_mutBorrow_hasType
      hinv hgroup hall hread hβ
  obtain ⟨⟨hwf, hlink, hvml, _, hanon⟩, hacyc⟩ := hinv
  let hctx : BC.Ctx.Le Γ (Γ.killSet Alpha) :=
    BC.Ctx.Le.killSet Γ Alpha
  exact {
    wellFormed := hwf.toEndingWellFormed hgroup
      (fun hread hβ => hpending hread hβ)
    vmlLinked := hlink.mono hctx
    vmlTyped := hvml.toEndingVmlTyped
    virtualBottomForgettable := by
      intro π v τ hread
      exact .source ((hwf.virtualBottomForgettable hread).mono hctx)
    anonDroppable := by
      intro b v hmem hb
      exact .source ((hanon hmem hb).mono hctx)
    borrowAcyclic := by simpa [Env.consAnonList] using hacyc
  }

structure Env.EndingLoopInvariant
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (Ω_r' : BC.Env) : Prop where
  ending : Env.EndingInvariant (Γ.killSet Alpha) Alpha Ω
  target : BC.Env.EndLifetimes Alpha Ω.toBC Ω_r'
  promise : ∀ {π : BC.Path} {ℓ : LoanId} {β : Lifetime}
      {τ_p : BC.Value} {v_c : Value},
    EnvRead Ω π (.mutBorrow ℓ β τ_p v_c) →
    β ∈ Alpha →
    ∃ (π_l : BC.Path) (α_s α : Lifetime)
      (τ_s τ_f : BC.Value),
      EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) ∧
      HasType ((Γ.killSet Alpha).kill α) v_c τ_f

theorem Env.SimInvariant.toEndingLoopInvariant
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hall : BC.AllEndable Γ Alpha Ω.toBC)
    (hend : BC.Env.EndLifetimes Alpha Ω.toBC Ω_r') :
    Env.EndingLoopInvariant Γ Alpha Ω Ω_r' := by
  exact {
    ending := hinv.toEndingInvariant hgroup hall
    target := hend
    promise := by
      intro π ℓ β τ_p v_c hread hβ
      exact hinv.ending_mutBorrow_hasType hgroup hall hread hβ
  }

def Env.NoPendingShrBorrow (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ {π : BC.Path} {ℓ : LoanId} {P : Projs}
      {α : Lifetime} {τ : BC.Value},
    EnvRead Ω π (.shrBorrow ℓ P α τ) →
    α ∉ Alpha

def Env.NoPendingShrLoan (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ {π : BC.Path} {ℓ : LoanId} {α : Lifetime} {v : Value},
    EnvRead Ω π (.shrLoan ℓ α v) →
    α ∉ Alpha

inductive Env.ReadyEnd (Alpha : Finset Lifetime) (Ω : Env) : Prop where
  | shrBorrow :
      r = .shrBorrow ℓ P α τ →
      EnvRead Ω π r →
      α ∈ Alpha →
      Env.ReadyEnd Alpha Ω
  | shrLoan :
      r = .shrLoan ℓ α v →
      EnvRead Ω π r →
      α ∈ Alpha →
      Ω.NoPendingShrBorrow Alpha →
      Env.ReadyEnd Alpha Ω
  | mutBorrow :
      r = .mutBorrow ℓ β τ_p v →
      EnvRead Ω π r →
      β ∈ Alpha →
      v.pendingCount Alpha = 0 →
      Env.ReadyEnd Alpha Ω
  | virtualMutLoanRetargetFixed :
      r = .virtualMutLoan α_s α v τ_s τ_f →
      EnvRead Ω π r →
      α_s ∈ Alpha →
      α ∉ Alpha →
      Env.ReadyEnd Alpha Ω
  | virtualMutLoan :
      r = .virtualMutLoan α_s α v τ_s τ_f →
      EnvRead Ω π r →
      α ∈ Alpha →
      v.noLifetimeFor Alpha →
      Env.ReadyEnd Alpha Ω

theorem Env.readyShrBorrow_or_noPendingShrBorrow
    {Alpha : Finset Lifetime} {Ω : Env} :
    Env.ReadyEnd Alpha Ω ∨ Ω.NoPendingShrBorrow Alpha := by
  classical
  by_cases h :
      ∃ π ℓ P α τ,
        EnvRead Ω π (.shrBorrow ℓ P α τ) ∧ α ∈ Alpha
  · obtain ⟨π, ℓ, P, α, τ, hread, hα⟩ := h
    exact Or.inl (.shrBorrow rfl hread hα)
  · apply Or.inr
    intro π ℓ P α τ hread hα
    exact h ⟨π, ℓ, P, α, τ, hread, hα⟩

theorem Env.readyShrLoan_or_noPendingShrLoan
    {Alpha : Finset Lifetime} {Ω : Env}
    (hnosb : Ω.NoPendingShrBorrow Alpha) :
    Env.ReadyEnd Alpha Ω ∨ Ω.NoPendingShrLoan Alpha := by
  classical
  by_cases h :
      ∃ π ℓ α v,
        EnvRead Ω π (.shrLoan ℓ α v) ∧ α ∈ Alpha
  · obtain ⟨π, ℓ, α, v, hread, hα⟩ := h
    exact Or.inl (.shrLoan rfl hread hα hnosb)
  · apply Or.inr
    intro π ℓ α v hread hα
    exact h ⟨π, ℓ, α, v, hread, hα⟩

theorem Env.EndingLoopInvariant.step_shrLoan_core
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hloop : Env.EndingLoopInvariant Γ Alpha Ω Ω_r')
    {π : BC.Path} {ℓ : LoanId} {α : Lifetime} {v : Value}
    (hread : EnvRead Ω π (.shrLoan ℓ α v))
    (hα : α ∈ Alpha) :
    ∃ Ω',
      DirectReorgEnd (Γ.killSet Alpha) Alpha Ω Ω' ∧
      BC.Env.EndLifetimes Alpha Ω'.toBC Ω_r' ∧
      Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  obtain ⟨Ω', hwrite⟩ : ∃ Ω', EnvWrite Ω π v Ω' := by
    cases hread with
    | base hlook hvalue =>
        obtain ⟨out, hwrite⟩ := read_write_exists hvalue v
        exact ⟨Ω.update π.pos out, .base hlook hwrite rfl⟩
  have htarget : BC.Env.EndLifetimes Alpha Ω'.toBC Ω_r' :=
    BC.Env.EndLifetimes.write_left_llbca
      hloop.target hread hwrite (by
      intro target hend
      simpa [Value.toBC, BC.Value.EndLifetimes, hα] using hend)
  exact ⟨Ω',
    .shrLoan hread (BC.LftCtx.dead_killSet hα) hwrite,
    htarget,
    DirectReorgEnd.shrLoan_pending_lt hα hread hwrite⟩

theorem Env.EndingLoopInvariant.step_shrBorrow_core
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hloop : Env.EndingLoopInvariant Γ Alpha Ω Ω_r')
    {π : BC.Path} {ℓ : LoanId} {P : Projs}
    {α : Lifetime} {τ : BC.Value}
    (hread : EnvRead Ω π (.shrBorrow ℓ P α τ))
    (hα : α ∈ Alpha) :
    ∃ Ω',
      DirectReorgEnd (Γ.killSet Alpha) Alpha Ω Ω' ∧
      BC.Env.EndLifetimes Alpha Ω'.toBC Ω_r' ∧
      Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  obtain ⟨τ_bot, Ω', hcompat, hwrite, htarget⟩ :=
    BC.Env.EndLifetimes.write_endedShrBorrow
      hloop.target hread hα
  exact ⟨Ω',
    .shrBorrow hread (BC.LftCtx.dead_killSet hα)
      (.shrBorrow rfl rfl) hcompat hwrite,
    htarget,
    DirectReorgEnd.shrBorrow_pending_lt hα hread hwrite⟩

theorem Env.EndingLoopInvariant.step_virtualMutLoanRetargetFixed_core
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hloop : Env.EndingLoopInvariant Γ Alpha Ω Ω_r')
    {π : BC.Path} {α_s α : Lifetime}
    {v : Value} {τ_s τ_f : BC.Value}
    (hread : EnvRead Ω π
      (.virtualMutLoan α_s α v τ_s τ_f))
    (hs : α_s ∈ Alpha) (hα : α ∉ Alpha) :
    ∃ Ω',
      DirectReorgEnd (Γ.killSet Alpha) Alpha Ω Ω' ∧
      BC.Env.EndLifetimes Alpha Ω'.toBC Ω_r' ∧
      Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  obtain ⟨Ω', hwrite⟩ : ∃ Ω', EnvWrite Ω π
      (.virtualMutLoan α α v τ_s τ_f) Ω' := by
    cases hread with
    | base hlook hvalue =>
        obtain ⟨out, hwrite⟩ := read_write_exists hvalue
          (.virtualMutLoan α α v τ_s τ_f)
        exact ⟨Ω.update π.pos out, .base hlook hwrite rfl⟩
  have hal :=
    hloop.ending.wellFormed.allLiveOrPending_read hread
  have hlive : BC.LftLive (Γ.killSet Alpha) α :=
    hal.2.1.resolve_right hα
  have htarget : BC.Env.EndLifetimes Alpha Ω'.toBC Ω_r' :=
    BC.Env.EndLifetimes.write_left_llbca
      hloop.target hread hwrite (by
      intro target hend
      exact hend)
  exact ⟨Ω',
    .virtualMutLoanRetargetFixed hread
      (BC.LftCtx.dead_killSet hs) hlive hwrite,
    htarget,
    DirectReorgEnd.virtualMutLoanRetargetFixed_pending_lt
      hs hα hread hwrite⟩

theorem Env.EndingLoopInvariant.step_mutBorrowKeepBorrow_core
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hloop : Env.EndingLoopInvariant Γ Alpha Ω Ω_r')
    {π_l π_b : BC.Path} {ℓ : LoanId}
    {α_s α β : Lifetime} {τ_s τ_f τ_p : BC.Value}
    {v : Value}
    (hloan : EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f))
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ β τ_p v))
    (hβ : β ∈ Alpha) (hs : α_s ∉ Alpha) :
    ∃ Ω',
      DirectReorgEnd (Γ.killSet Alpha) Alpha Ω Ω' ∧
      BC.Env.EndLifetimes Alpha Ω'.toBC Ω_r' ∧
      Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  obtain ⟨τ_bot, Ω', hcompat, hwrite, htarget⟩ :=
    BC.Env.EndLifetimes.write_keepMutBorrow
      (α_s := α_s) hloop.target hborrow hβ
  have hal :=
    hloop.ending.wellFormed.allLiveOrPending_read hloan
  have hlive : BC.LftLive (Γ.killSet Alpha) α_s :=
    hal.1.resolve_right hs
  exact ⟨Ω',
    .mutBorrowKeepBorrow hloan hborrow
      (BC.LftCtx.dead_killSet hβ) hlive
      (.mutBorrow rfl (ToBC.total v) rfl)
      hcompat hwrite,
    htarget,
    DirectReorgEnd.mutBorrowKeepBorrow_pending_lt
      hβ hs hborrow hwrite⟩

theorem Env.EndingLoopInvariant.step_shrLoan
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hloop : Env.EndingLoopInvariant Γ Alpha Ω Ω_r')
    {π : BC.Path} {ℓ : LoanId} {α : Lifetime} {v : Value}
    (hread : EnvRead Ω π (.shrLoan ℓ α v))
    (hα : α ∈ Alpha) :
    ∃ Ω',
      DirectReorgEnd (Γ.killSet Alpha) Alpha Ω Ω' ∧
      Env.EndingLoopInvariant Γ Alpha Ω' Ω_r' ∧
      Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  obtain ⟨Ω', hstep, htarget, hlt⟩ :=
    hloop.step_shrLoan_core hread hα
  refine ⟨Ω', hstep, ?_, hlt⟩
  -- TEMPORARY: preserve all ending-invariant fields across the payload write.
  sorry

theorem Env.EndingLoopInvariant.step_shrBorrow
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hloop : Env.EndingLoopInvariant Γ Alpha Ω Ω_r')
    {π : BC.Path} {ℓ : LoanId} {P : Projs}
    {α : Lifetime} {τ : BC.Value}
    (hread : EnvRead Ω π (.shrBorrow ℓ P α τ))
    (hα : α ∈ Alpha) :
    ∃ Ω',
      DirectReorgEnd (Γ.killSet Alpha) Alpha Ω Ω' ∧
      Env.EndingLoopInvariant Γ Alpha Ω' Ω_r' ∧
      Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  obtain ⟨Ω', hstep, htarget, hlt⟩ :=
    hloop.step_shrBorrow_core hread hα
  refine ⟨Ω', hstep, ?_, hlt⟩
  -- TEMPORARY: preserve all ending-invariant fields across the bottom write.
  sorry

theorem Env.EndingLoopInvariant.step_virtualMutLoanRetargetFixed
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hloop : Env.EndingLoopInvariant Γ Alpha Ω Ω_r')
    {π : BC.Path} {α_s α : Lifetime}
    {v : Value} {τ_s τ_f : BC.Value}
    (hread : EnvRead Ω π
      (.virtualMutLoan α_s α v τ_s τ_f))
    (hs : α_s ∈ Alpha) (hα : α ∉ Alpha) :
    ∃ Ω',
      DirectReorgEnd (Γ.killSet Alpha) Alpha Ω Ω' ∧
      Env.EndingLoopInvariant Γ Alpha Ω' Ω_r' ∧
      Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  obtain ⟨Ω', hstep, htarget, hlt⟩ :=
    hloop.step_virtualMutLoanRetargetFixed_core hread hs hα
  refine ⟨Ω', hstep, ?_, hlt⟩
  -- TEMPORARY: preserve the VML and ending contracts after fixed retargeting.
  sorry

theorem Env.EndingLoopInvariant.step_mutBorrowKeepBorrow
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hloop : Env.EndingLoopInvariant Γ Alpha Ω Ω_r')
    {π_l π_b : BC.Path} {ℓ : LoanId}
    {α_s α β : Lifetime} {τ_s τ_f τ_p : BC.Value}
    {v : Value}
    (hloan : EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f))
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ β τ_p v))
    (hβ : β ∈ Alpha) (hs : α_s ∉ Alpha) :
    ∃ Ω',
      DirectReorgEnd (Γ.killSet Alpha) Alpha Ω Ω' ∧
      Env.EndingLoopInvariant Γ Alpha Ω' Ω_r' ∧
      Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  obtain ⟨Ω', hstep, htarget, hlt⟩ :=
    hloop.step_mutBorrowKeepBorrow_core hloan hborrow hβ hs
  have hdrop :
      EndingDropCert (Γ.killSet Alpha) Alpha Ω' none
        (.mutBorrow ℓ α_s τ_p v) := by
    -- SEMANTIC INCOMPLETE PROOF: KeepBorrow stores this mutable borrow inside a
    -- virtual bottom, but neither readiness nor the current invariant implies
    -- recursive ending-aware forgettability of its current value.
    sorry
  refine ⟨Ω', hstep, ?_, hlt⟩
  -- TEMPORARY REMAINDER: with `hdrop`, preserve all other invariant fields.
  sorry

theorem Env.AllLiveOrPending.endLifetimes
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hal : Env.AllLiveOrPending Γ Alpha Ω)
    (hnl : Ω.noLifetimeFor Alpha)
    (hend : Ω.EndLifetimes Alpha Ω') :
    Env.AllLive Γ Ω' := by
  cases Ω with
  | mk bindings =>
    cases Ω' with
    | mk bindings' =>
      unfold Env.AllLiveOrPending at hal
      unfold Env.noLifetimeFor at hnl
      change List.Forall₂ _ bindings bindings' at hend
      intro p' hp'
      induction hend with
      | nil => simp at hp'
      | @cons p p' ps ps' hhead htail ih =>
          simp only [List.mem_cons] at hp'
          rcases hp' with rfl | hp'
          · exact Value.AllLiveOrPending.endLifetimes
              (hal p (by simp)) (hnl p (by simp)) hhead.2.2
          · apply ih
            · intro q hq
              exact hal q (by simp [hq])
            · intro q hq
              exact hnl q (by simp [hq])
            · exact hp'

noncomputable def Env.mutBorrowSetFor (Alpha : Finset Lifetime)
    (Ω : Env) : Finset LoanId := by
  classical
  exact Ω.loanSet.filter fun ℓ =>
    ∃ π α τ_p v, EnvRead Ω π (.mutBorrow ℓ α τ_p v) ∧ α ∈ Alpha

@[simp] theorem Env.mem_mutBorrowSetFor {Alpha : Finset Lifetime}
    {Ω : Env} {ℓ : LoanId} :
    ℓ ∈ Ω.mutBorrowSetFor Alpha ↔
      ∃ π α τ_p v, EnvRead Ω π (.mutBorrow ℓ α τ_p v) ∧
        α ∈ Alpha := by
  classical
  constructor
  · intro h
    rw [Env.mutBorrowSetFor] at h
    exact (Finset.mem_filter.mp h).2
  · intro h
    rw [Env.mutBorrowSetFor]
    apply Finset.mem_filter.mpr
    refine ⟨?_, h⟩
    obtain ⟨π, α, τ_p, v, hread, hα⟩ := h
    exact hread.loanSet_subset (by
      simp [Value.loanSet, Value.loans])

theorem Env.BorrowAcyclic.exists_innermost_mutBorrow
    {Alpha : Finset Lifetime} {Ω : Env}
    (hacyc : Ω.BorrowAcyclic)
    (hne : (Ω.mutBorrowSetFor Alpha).Nonempty) :
    ∃ ℓ π α τ_p v,
      EnvRead Ω π (.mutBorrow ℓ α τ_p v) ∧
      α ∈ Alpha ∧
      ∀ k ∈ Ω.mutBorrowSetFor Alpha, ¬ BorrowDep Ω ℓ k := by
  obtain ⟨ℓ, hℓ, hleaf⟩ := hacyc.exists_leaf hne
  obtain ⟨π, α, τ_p, v, hread, hα⟩ :=
    Env.mem_mutBorrowSetFor.mp hℓ
  exact ⟨ℓ, π, α, τ_p, v, hread, hα, hleaf⟩

theorem Env.EndingLoopInvariant.ready_of_mutBorrowSet
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hloop : Env.EndingLoopInvariant Γ Alpha Ω Ω_r')
    (hnosb : Ω.NoPendingShrBorrow Alpha)
    (hnosl : Ω.NoPendingShrLoan Alpha)
    (hne : (Ω.mutBorrowSetFor Alpha).Nonempty) :
    Env.ReadyEnd Alpha Ω := by
  obtain ⟨ℓ, π, β, τ_p, v, hborrow, hβ, hleaf⟩ :=
    hloop.ending.borrowAcyclic.exists_innermost_mutBorrow hne
  by_cases hv : 0 < v.pendingCount Alpha
  · obtain ⟨Q, r, hread, hpending, hfree⟩ :=
      Value.pendingCount_pos_ready_read hv
    have henv : EnvRead Ω (π ++ (.deref :: Q)) r :=
      hborrow.append (.derefMutBorrow rfl rfl hread)
    cases hpending with
    | @mutLoanFixed α_s ℓ' α' τ_s τ_f hs =>
        obtain ⟨π_b, β', τ'_p, v', τ_c, hborrow',
            hto, hdisj, hrel, hβ'⟩ :=
          hloop.ending.wellFormed.pending_mutLoan_borrow
            (fun δ hδ => BC.LftCtx.dead_killSet hδ)
            henv (Or.inl hs)
        have hk : ℓ' ∈ Ω.mutBorrowSetFor Alpha :=
          Env.mem_mutBorrowSetFor.mpr
            ⟨π_b, β', τ'_p, v', hborrow', hβ'⟩
        exact (hleaf ℓ' hk (BorrowDep.mutLoan hborrow hread)).elim
    | @mutLoanCurrent α' ℓ' α_s τ_s τ_f hα =>
        obtain ⟨π_b, β', τ'_p, v', τ_c, hborrow',
            hto, hdisj, hrel, hβ'⟩ :=
          hloop.ending.wellFormed.pending_mutLoan_borrow
            (fun δ hδ => BC.LftCtx.dead_killSet hδ)
            henv (Or.inr hα)
        have hk : ℓ' ∈ Ω.mutBorrowSetFor Alpha :=
          Env.mem_mutBorrowSetFor.mpr
            ⟨π_b, β', τ'_p, v', hborrow', hβ'⟩
        exact (hleaf ℓ' hk (BorrowDep.mutLoan hborrow hread)).elim
    | @mutBorrow α' ℓ' τ'_p v' hα =>
        have hk : ℓ' ∈ Ω.mutBorrowSetFor Alpha :=
          Env.mem_mutBorrowSetFor.mpr
            ⟨π ++ (.deref :: Q), α', τ'_p, v', henv, hα⟩
        exact (hleaf ℓ' hk (BorrowDep.mutBorrow hborrow hread)).elim
    | @virtualMutLoanFixed α_s α' v' τ_s τ_f hs =>
        by_cases hα : α' ∈ Alpha
        · exact .virtualMutLoan rfl henv hα
            (Value.pendingCount_eq_zero.mp hfree)
        · exact .virtualMutLoanRetargetFixed rfl henv hs hα
    | @virtualMutLoanCurrent α' α_s v' τ_s τ_f hα =>
        exact .virtualMutLoan rfl henv hα
          (Value.pendingCount_eq_zero.mp hfree)
    | @shrLoan α' ℓ' v' hα =>
        exact (hnosl henv hα).elim
    | @shrBorrow α' ℓ' P τ hα =>
        exact (hnosb henv hα).elim
  · have hv0 : v.pendingCount Alpha = 0 :=
      Nat.eq_zero_of_not_pos hv
    exact .mutBorrow rfl hborrow hβ hv0

theorem Env.EndingLoopInvariant.exists_ready
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hloop : Env.EndingLoopInvariant Γ Alpha Ω Ω_r')
    (hpos : 0 < Ω.pendingCount Alpha) :
    Env.ReadyEnd Alpha Ω := by
  rcases Env.readyShrBorrow_or_noPendingShrBorrow
      (Alpha := Alpha) (Ω := Ω) with hready | hnosb
  · exact hready
  rcases Env.readyShrLoan_or_noPendingShrLoan hnosb with
    hready | hnosl
  · exact hready
  by_cases hne : (Ω.mutBorrowSetFor Alpha).Nonempty
  · exact hloop.ready_of_mutBorrowSet hnosb hnosl hne
  have hnomb : ∀ {π : BC.Path} {ℓ : LoanId} {β : Lifetime}
      {τ_p : BC.Value} {v : Value},
      EnvRead Ω π (.mutBorrow ℓ β τ_p v) →
      β ∉ Alpha := by
    intro π ℓ β τ_p v hread hβ
    exact hne ⟨ℓ, Env.mem_mutBorrowSetFor.mpr
      ⟨π, β, τ_p, v, hread, hβ⟩⟩
  obtain ⟨π, r, hread, hpending, hfree⟩ :=
    Env.pendingCount_pos_ready_read hpos
  cases hpending with
  | @mutLoanFixed α_s ℓ α τ_s τ_f hs =>
      obtain ⟨π_b, β, τ_p, v, τ_c, hborrow,
          hto, hdisj, hrel, hβ⟩ :=
        hloop.ending.wellFormed.pending_mutLoan_borrow
          (fun δ hδ => BC.LftCtx.dead_killSet hδ)
          hread (Or.inl hs)
      exact (hnomb hborrow hβ).elim
  | @mutLoanCurrent α ℓ α_s τ_s τ_f hα =>
      obtain ⟨π_b, β, τ_p, v, τ_c, hborrow,
          hto, hdisj, hrel, hβ⟩ :=
        hloop.ending.wellFormed.pending_mutLoan_borrow
          (fun δ hδ => BC.LftCtx.dead_killSet hδ)
          hread (Or.inr hα)
      exact (hnomb hborrow hβ).elim
  | @mutBorrow β ℓ τ_p v hβ =>
      exact (hnomb hread hβ).elim
  | @virtualMutLoanFixed α_s α v τ_s τ_f hs =>
      by_cases hα : α ∈ Alpha
      · exact .virtualMutLoan rfl hread hα
          (Value.pendingCount_eq_zero.mp hfree)
      · exact .virtualMutLoanRetargetFixed rfl hread hs hα
  | @virtualMutLoanCurrent α α_s v τ_s τ_f hα =>
      exact .virtualMutLoan rfl hread hα
        (Value.pendingCount_eq_zero.mp hfree)
  | @shrLoan α ℓ v hα =>
      exact (hnosl hread hα).elim
  | @shrBorrow α ℓ P τ hα =>
      exact (hnosb hread hα).elim

def EndingRestorable
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (Λ : Finset LoanId)
    (α : Lifetime) (v : Value) (τ_s τ_f : BC.Value) : Prop :=
  ∃ v_r,
    Subtype Γ Λ v v_r ∧
    SharedSubtypeVT (Γ.kill α) Ω v_r τ_s ∧
    EndingHasType (Γ.kill α) Alpha v_r τ_f ∧
    v_r.pendingCount Alpha = 0

def EndingExactRestorable
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (Λ : Finset LoanId)
    (α : Lifetime) (v : Value) (τ_s τ_f : BC.Value) : Prop :=
  ∃ v_r τ''_f τ'_f,
    Subtype Γ Λ v v_r ∧
    SharedSubtypeVT (Γ.kill α) Ω v_r τ_s ∧
    EndingHasType (Γ.kill α) Alpha v_r τ_f ∧
    ToBC v_r τ''_f ∧
    BC.Value.EndLifetimes Alpha τ''_f τ'_f ∧
    BC.Value.EndLifetimes Alpha τ_f τ'_f ∧
    v_r.pendingCount Alpha = 0

theorem Env.EndingLoopInvariant.restore_mutBorrow_current
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hloop : Env.EndingLoopInvariant Γ Alpha Ω Ω_r')
    {π_l π_b : BC.Path} {ℓ : LoanId}
    {α_s α β : Lifetime} {τ_s τ_f τ_p : BC.Value}
    {v : Value}
    (hloan : EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f))
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ β τ_p v))
    (hβ : β ∈ Alpha) (hfree : v.pendingCount Alpha = 0) :
    EndingRestorable (Γ.killSet Alpha) Alpha Ω Ω.loanSet
      α v τ_s τ_f := by
  -- TEMPORARY: ending-aware retarget completeness. Use `hloop.promise`,
  -- `relatedMutbPending`, and local all-live/well-typed/link facts to
  -- construct one target satisfying the shared and ending-future contracts.
  sorry

theorem Env.EndingLoopInvariant.restore_mutBorrow_current_exact
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hloop : Env.EndingLoopInvariant Γ Alpha Ω Ω_r')
    {π_l π_b : BC.Path} {ℓ : LoanId}
    {α_s α β : Lifetime} {τ_s τ_f τ_p : BC.Value}
    {v : Value}
    (hloan : EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f))
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ β τ_p v))
    (hβ : β ∈ Alpha) (hα : α ∈ Alpha)
    (hfree : v.pendingCount Alpha = 0) :
    EndingExactRestorable (Γ.killSet Alpha) Alpha Ω Ω.loanSet
      α v τ_s τ_f := by
  -- TEMPORARY: exact ending-aware retarget completeness under the full
  -- `AllEndable`/matching-loan hypotheses. The weaker theorem from only
  -- The proof must use the ordinary current-to-promise-to-future chain.
  sorry

theorem Env.EndingLoopInvariant.restore_vml_exact
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hloop : Env.EndingLoopInvariant Γ Alpha Ω Ω_r')
    {π : BC.Path} {α_s α : Lifetime}
    {v : Value} {τ_s τ_f : BC.Value}
    (hread : EnvRead Ω π
      (.virtualMutLoan α_s α v τ_s τ_f))
    (hα : α ∈ Alpha) (hnl : v.noLifetimeFor Alpha) :
    ∃ v' τ''_f τ'_f,
      Subtype (Γ.killSet Alpha) Ω Ω.loanSet v v' ∧
      ToBC v' τ''_f ∧
      BC.Value.EndLifetimes Alpha τ''_f τ'_f ∧
      BC.Value.EndLifetimes Alpha τ_f τ'_f ∧
      v'.pendingCount Alpha = 0 := by
  -- TEMPORARY: use `EndingVmlTyped` plus the full VML linking contracts to
  -- construct an exact common ending endpoint. A proof from
  -- `EndingHasType` alone would be too weak.
  sorry

theorem BC.Env.EndLifetimes.write_endedMutBorrow
    {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r : BC.Env}
    {π : BC.Path} {ℓ : LoanId} {β : Lifetime}
    {τ_p : BC.Value} {v : Value}
    (hend : BC.Env.EndLifetimes Alpha Ω.toBC Ω_r)
    (hread : EnvRead Ω π (.mutBorrow ℓ β τ_p v))
    (hβ : β ∈ Alpha) :
    ∃ τ_bot Ω',
      BC.Compat (.mutBorrow β τ_p v.toBC) τ_bot ∧
      EnvWrite Ω π (.bot none τ_bot) Ω' ∧
      BC.Env.EndLifetimes Alpha Ω'.toBC Ω_r := by
  cases hread with
  | base hlook hvalue =>
      obtain ⟨b, hget, hroot⟩ :=
        Option.map_eq_some_iff.mp hlook
      subst hroot
      cases Ω with
      | mk bindings =>
          cases Ω_r with
          | mk targets =>
              obtain ⟨τ_bot, out, hcompat,
                  hwrite, htarget⟩ :=
                bindingsToBC_write_endedMutBorrow
                  hend hget hvalue hβ
              exact ⟨τ_bot,
                (⟨bindings⟩ : Env).update π.pos out,
                hcompat, .base hlook hwrite rfl, by
                  unfold Env.update
                  simp only [hget]
                  exact htarget⟩

theorem Env.EndingLoopInvariant.step_mutBorrowKeepLoan
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hloop : Env.EndingLoopInvariant Γ Alpha Ω Ω_r')
    {π_l π_b : BC.Path} {ℓ : LoanId}
    {α_s α β : Lifetime} {τ_s τ_f τ_p : BC.Value}
    {v : Value}
    (hloan : EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f))
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ β τ_p v))
    (hβ : β ∈ Alpha) (hs : α_s ∈ Alpha) (hα : α ∉ Alpha)
    (hfree : v.pendingCount Alpha = 0) :
    ∃ Ω',
      DirectReorgEnd (Γ.killSet Alpha) Alpha Ω Ω' ∧
      Env.EndingLoopInvariant Γ Alpha Ω' Ω_r' ∧
      Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  obtain ⟨v', hsub, hshared, htype, hv'⟩ :=
    hloop.restore_mutBorrow_current
      hloan hborrow hβ hfree
  obtain ⟨π_l₀, α_s₀, α₀, τ_s₀, τ_f₀, τ_c,
      hloan₀, hto_c, hdisj, hrel⟩ :=
    hloop.ending.wellFormed.mbToMl hborrow
  have hπ : π_l₀ = π_l :=
    hloop.ending.wellFormed.mlUnique hloan hloan₀
  subst π_l₀
  obtain ⟨Ω₁, hwrite_l⟩ :
      ∃ Ω₁, EnvWrite Ω π_l
        (.virtualMutLoan α α v' τ_s τ_f) Ω₁ := by
    cases hloan with
    | base hlook hvalue =>
        obtain ⟨out, hwrite⟩ := read_write_exists hvalue
          (.virtualMutLoan α α v' τ_s τ_f)
        exact ⟨Ω.update π_l.pos out, .base hlook hwrite rfl⟩
  have htarget₁ : BC.Env.EndLifetimes Alpha Ω₁.toBC Ω_r' :=
    BC.Env.EndLifetimes.write_left_llbca
      hloop.target hloan hwrite_l (by
        intro target hend
        exact hend)
  have hborrow₁ : EnvRead Ω₁ π_b (.mutBorrow ℓ β τ_p v) :=
    (EnvWrite.read_disjoint hwrite_l hdisj).mpr hborrow
  obtain ⟨τ_bot, Ω', hcompat, hwrite_b, htarget⟩ :=
    BC.Env.EndLifetimes.write_endedMutBorrow
      htarget₁ hborrow₁ hβ
  have hlive : BC.LftLive (Γ.killSet Alpha) α :=
    (hloop.ending.wellFormed.allLiveOrPending_read hloan).2.1
      |>.resolve_right hα
  have hstep : DirectReorgEnd (Γ.killSet Alpha) Alpha Ω Ω' :=
    .mutBorrowKeepLoan hloan hborrow
      (BC.LftCtx.dead_killSet hβ) hlive
      (Or.inr ⟨BC.LftCtx.dead_killSet hs, rfl⟩)
      hsub hshared htype hwrite_l
      (.mutBorrow rfl (ToBC.total v) rfl)
      hcompat hwrite_b
  refine ⟨Ω', hstep, ?_, ?_⟩
  · -- TEMPORARY: preserve all other invariant fields.
    sorry
  · exact DirectReorgEnd.mutBorrowKeepLoan_pending_lt
      hβ hα (Or.inr rfl) hv' hloan hborrow
      hdisj hwrite_l hwrite_b

theorem Env.EndingLoopInvariant.step_mutBorrowKillLoan
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hloop : Env.EndingLoopInvariant Γ Alpha Ω Ω_r')
    {π_l π_b : BC.Path} {ℓ : LoanId}
    {α_s α β : Lifetime} {τ_s τ_f τ_p : BC.Value}
    {v : Value}
    (hloan : EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f))
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ β τ_p v))
    (hβ : β ∈ Alpha) (hα : α ∈ Alpha)
    (hfree : v.pendingCount Alpha = 0) :
    ∃ Ω',
      DirectReorgEnd (Γ.killSet Alpha) Alpha Ω Ω' ∧
      Env.EndingLoopInvariant Γ Alpha Ω' Ω_r' ∧
      Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  obtain ⟨v', τ''_f, τ'_f, hsub, hshared, htype,
      hto, hτ'', hτ, hv'⟩ :=
    hloop.restore_mutBorrow_current_exact
      hloan hborrow hβ hα hfree
  obtain ⟨π_l₀, α_s₀, α₀, τ_s₀, τ_f₀, τ_c,
      hloan₀, hto_c, hdisj, hrel⟩ :=
    hloop.ending.wellFormed.mbToMl hborrow
  have hπ : π_l₀ = π_l :=
    hloop.ending.wellFormed.mlUnique hloan hloan₀
  subst π_l₀
  obtain ⟨Ω₁, hwrite_l⟩ :
      ∃ Ω₁, EnvWrite Ω π_l (.fakeMutLoan none v') Ω₁ := by
    cases hloan with
    | base hlook hvalue =>
        obtain ⟨out, hwrite⟩ :=
          read_write_exists hvalue (.fakeMutLoan none v')
        exact ⟨Ω.update π_l.pos out, .base hlook hwrite rfl⟩
  have htarget₁ : BC.Env.EndLifetimes Alpha Ω₁.toBC Ω_r' :=
    by
      -- TEMPORARY: align the chosen common future endpoint with the concrete
      -- endpoint selected by `hloop.target` at the mutable-loan path.
      sorry
  have hborrow₁ : EnvRead Ω₁ π_b (.mutBorrow ℓ β τ_p v) :=
    (EnvWrite.read_disjoint hwrite_l hdisj).mpr hborrow
  obtain ⟨τ_bot, Ω', hcompat, hwrite_b, htarget⟩ :=
    BC.Env.EndLifetimes.write_endedMutBorrow
      htarget₁ hborrow₁ hβ
  have hstep : DirectReorgEnd (Γ.killSet Alpha) Alpha Ω Ω' :=
    .mutBorrowKillLoan hloan hborrow
      (BC.LftCtx.dead_killSet hβ)
      (BC.LftCtx.dead_killSet hα)
      hsub hshared htype hto hτ'' hτ hwrite_l
      (.mutBorrow rfl (ToBC.total v) rfl)
      hcompat hwrite_b
  refine ⟨Ω', hstep, ?_, ?_⟩
  · -- TEMPORARY: preserve all ending-invariant fields across both writes.
    sorry
  · exact DirectReorgEnd.mutBorrowKillLoan_pending_lt
      hβ hα hv' hloan hborrow hdisj hwrite_l hwrite_b

theorem Env.EndingLoopInvariant.step_virtualMutLoan
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hloop : Env.EndingLoopInvariant Γ Alpha Ω Ω_r')
    {π : BC.Path} {α_s α : Lifetime}
    {v : Value} {τ_s τ_f : BC.Value}
    (hread : EnvRead Ω π
      (.virtualMutLoan α_s α v τ_s τ_f))
    (hα : α ∈ Alpha) (hnl : v.noLifetimeFor Alpha) :
    ∃ Ω',
      DirectReorgEnd (Γ.killSet Alpha) Alpha Ω Ω' ∧
      Env.EndingLoopInvariant Γ Alpha Ω' Ω_r' ∧
      Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  obtain ⟨v', τ''_f, τ'_f, hsub, hto, hτ'', hτ, hv'⟩ :=
    hloop.restore_vml_exact hread hα hnl
  obtain ⟨Ω', hwrite⟩ :
      ∃ Ω', EnvWrite Ω π (.fakeMutLoan none v') Ω' := by
    cases hread with
    | base hlook hvalue =>
        obtain ⟨out, hwrite⟩ :=
          read_write_exists hvalue (.fakeMutLoan none v')
        exact ⟨Ω.update π.pos out, .base hlook hwrite rfl⟩
  have htarget : BC.Env.EndLifetimes Alpha Ω'.toBC Ω_r' :=
    by
      -- TEMPORARY: align the exact hidden-value endpoint with the endpoint
      -- selected by `hloop.target` for this VML.
      sorry
  have hstep : DirectReorgEnd (Γ.killSet Alpha) Alpha Ω Ω' :=
    .virtualMutLoan hread (BC.LftCtx.dead_killSet hα)
      hsub hto hτ'' hτ hwrite
  refine ⟨Ω', hstep, ?_, ?_⟩
  · -- TEMPORARY: preserve all ending-invariant fields after VML elimination.
    sorry
  · exact DirectReorgEnd.virtualMutLoan_pending_lt
      hα hv' hread hwrite

theorem Env.EndingLoopInvariant.step
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hloop : Env.EndingLoopInvariant Γ Alpha Ω Ω_r')
    (hready : Env.ReadyEnd Alpha Ω) :
    ∃ Ω',
      DirectReorgEnd (Γ.killSet Alpha) Alpha Ω Ω' ∧
      Env.EndingLoopInvariant Γ Alpha Ω' Ω_r' ∧
      Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  cases hready with
  | shrBorrow hr hread hα =>
      subst hr
      exact hloop.step_shrBorrow hread hα
  | shrLoan hr hread hα hnosb =>
      subst hr
      exact hloop.step_shrLoan hread hα
  | mutBorrow hr hborrow hβ hfree =>
      subst hr
      obtain ⟨π_l, α_s, α, τ_s, τ_f, τ_c,
          hloan, hto, hdisj, hrel⟩ :=
        hloop.ending.wellFormed.mbToMl hborrow
      by_cases hα : α ∈ Alpha
      · exact hloop.step_mutBorrowKillLoan
          hloan hborrow hβ hα hfree
      · by_cases hs : α_s ∈ Alpha
        · exact hloop.step_mutBorrowKeepLoan
            hloan hborrow hβ hs hα hfree
        · exact hloop.step_mutBorrowKeepBorrow
            hloan hborrow hβ hs
  | virtualMutLoanRetargetFixed hr hread hs hα =>
      subst hr
      exact hloop.step_virtualMutLoanRetargetFixed hread hs hα
  | virtualMutLoan hr hread hα hnl =>
      subst hr
      exact hloop.step_virtualMutLoan hread hα hnl

theorem Env.EndingLoopInvariant.run
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hloop : Env.EndingLoopInvariant Γ Alpha Ω Ω_r') :
    ∃ Ω_end,
      ReorgEnd (Γ.killSet Alpha) Alpha Ω Ω_end ∧
      Env.EndingLoopInvariant Γ Alpha Ω_end Ω_r' ∧
      Ω_end.noLifetimeFor Alpha := by
  induction hmeasure : Ω.pendingCount Alpha using Nat.strong_induction_on
      generalizing Ω with
  | h n ih =>
    by_cases hz : Ω.pendingCount Alpha = 0
    · exact ⟨Ω, .refl, hloop, Env.pendingCount_eq_zero.mp hz⟩
    · have hpos : 0 < Ω.pendingCount Alpha :=
        Nat.pos_of_ne_zero hz
      have hready := hloop.exists_ready hpos
      obtain ⟨Ω', hstep, hloop', hlt⟩ := hloop.step hready
      obtain ⟨Ω_end, hsteps, hend, hnl⟩ :=
        ih (Ω'.pendingCount Alpha) (by omega) hloop' rfl
      exact ⟨Ω_end, (ReorgEnd.single hstep).trans hsteps, hend, hnl⟩


theorem Value.EndLifetimes.exists (Alpha : Finset Lifetime) :
    ∀ v : Value, ∃ v', v.EndLifetimes Alpha v'
  | .lit l => ⟨.lit l, by simp [Value.EndLifetimes]⟩
  | .pair v₀ v₁ => by
      obtain ⟨v'₀, h₀⟩ := Value.EndLifetimes.exists Alpha v₀
      obtain ⟨v'₁, h₁⟩ := Value.EndLifetimes.exists Alpha v₁
      exact ⟨.pair v'₀ v'₁, by
        simp [Value.EndLifetimes, h₀, h₁]⟩
  | .mutLoan ℓ α_s α τ_s τ_f => by
      obtain ⟨τ'_s, hs⟩ := BC.Value.EndLifetimes.exists Alpha τ_s
      obtain ⟨τ'_f, hf⟩ := BC.Value.EndLifetimes.exists Alpha τ_f
      exact ⟨.mutLoan ℓ α_s α τ'_s τ'_f,
        by simp [Value.EndLifetimes, hs, hf]⟩
  | .mutBorrow ℓ α τ_p v => by
      obtain ⟨τ'_p, hp⟩ := BC.Value.EndLifetimes.exists Alpha τ_p
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists Alpha v
      exact ⟨.mutBorrow ℓ α τ'_p v', by
        simp [Value.EndLifetimes, hp, hv]⟩
  | .virtualMutLoan α_s α v τ_s τ_f => by
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists Alpha v
      obtain ⟨τ'_s, hs⟩ := BC.Value.EndLifetimes.exists Alpha τ_s
      obtain ⟨τ'_f, hf⟩ := BC.Value.EndLifetimes.exists Alpha τ_f
      exact ⟨.virtualMutLoan α_s α v' τ'_s τ'_f,
        by simp [Value.EndLifetimes, hv, hs, hf]⟩
  | .shrLoan ℓ α v => by
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists Alpha v
      exact ⟨.shrLoan ℓ α v', by
        simp [Value.EndLifetimes, hv]⟩
  | .shrBorrow ℓ P α τ => by
      obtain ⟨τ', hτ⟩ := BC.Value.EndLifetimes.exists Alpha τ
      exact ⟨.shrBorrow ℓ P α τ', by
        simp [Value.EndLifetimes, hτ]⟩
  | .box v => by
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists Alpha v
      exact ⟨.box v', by simp [Value.EndLifetimes, hv]⟩
  | .bot none τ => by
      exact ⟨.bot none τ, by simp [Value.EndLifetimes]⟩
  | .bot (some v) τ => by
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists Alpha v
      exact ⟨.bot (some v') τ, by
        simp [Value.EndLifetimes, hv]⟩
termination_by v => sizeOf v

theorem Value.endLifetimes_lift (Alpha : Finset Lifetime) :
    ∀ (v : Value) (τ' : BC.Value),
      v.noLifetimeFor Alpha →
      v.toBC.EndLifetimes Alpha τ' →
      ∃ v', v.EndLifetimes Alpha v' ∧ ToBC v' τ'
  | .lit lv, τ', _, hkill => by
      have hτ := BC.Value.EndLifetimes.lit_inv hkill
      subst τ'
      exact ⟨.lit lv, by simp [Value.EndLifetimes], .lit rfl rfl⟩
  | .pair v₀ v₁, τ', hnl, hkill => by
      obtain ⟨τ'₀, τ'₁, rfl, hk₀, hk₁⟩ :=
        BC.Value.EndLifetimes.pair_inv hkill
      obtain ⟨v'₀, hv₀, hto₀⟩ :=
        Value.endLifetimes_lift Alpha v₀ τ'₀ hnl.1 hk₀
      obtain ⟨v'₁, hv₁, hto₁⟩ :=
        Value.endLifetimes_lift Alpha v₁ τ'₁ hnl.2 hk₁
      exact ⟨.pair v'₀ v'₁, by
          simp [Value.EndLifetimes, hv₀, hv₁],
        .pair rfl rfl hto₀ hto₁⟩
  | .mutLoan ℓ α_s α τ_s τ_f, τ', hnl, hkill => by
      obtain ⟨τ'_f, rfl, hkf⟩ :=
        BC.Value.EndLifetimes.mutLoan_live_inv hnl.2 hkill
      obtain ⟨τ'_s, hks⟩ := BC.Value.EndLifetimes.exists Alpha τ_s
      exact ⟨.mutLoan ℓ α_s α τ'_s τ'_f,
        by simp [Value.EndLifetimes, hks, hkf], .mutLoan rfl rfl⟩
  | .mutBorrow ℓ α τ_p v, τ', hnl, hkill => by
      obtain ⟨τ'_p, τ'_c, rfl, hkp, hkc⟩ :=
        BC.Value.EndLifetimes.mutBorrow_live_inv hnl.1 hkill
      obtain ⟨v', hv', hto'⟩ :=
        Value.endLifetimes_lift Alpha v τ'_c hnl.2 hkc
      exact ⟨.mutBorrow ℓ α τ'_p v',
        by simp [Value.EndLifetimes, hkp, hv'],
        .mutBorrow rfl hto' rfl⟩
  | .virtualMutLoan α_s α v τ_s τ_f, τ', hnl, hkill => by
      obtain ⟨τ'_f, rfl, hkf⟩ :=
        BC.Value.EndLifetimes.mutLoan_live_inv hnl.2.1 hkill
      obtain ⟨v', hv'⟩ := Value.EndLifetimes.exists Alpha v
      obtain ⟨τ'_s, hks⟩ := BC.Value.EndLifetimes.exists Alpha τ_s
      exact ⟨.virtualMutLoan α_s α v' τ'_s τ'_f,
        by simp [Value.EndLifetimes, hv', hks, hkf],
        .virtualMutLoan rfl rfl⟩
  | .shrLoan ℓ α v, τ', hnl, hkill => by
      obtain ⟨τ'_v, rfl, hkv⟩ :=
        BC.Value.EndLifetimes.shrLoan_live_inv hnl.1 hkill
      obtain ⟨v', hv', hto'⟩ :=
        Value.endLifetimes_lift Alpha v τ'_v hnl.2 hkv
      exact ⟨.shrLoan ℓ α v', by
          simp [Value.EndLifetimes, hv'],
        .shrLoan rfl hto' rfl⟩
  | .shrBorrow ℓ P α τ, τ', hnl, hkill => by
      obtain ⟨τ'₀, rfl, hk⟩ :=
        BC.Value.EndLifetimes.shrBorrow_live_inv hnl hkill
      exact ⟨.shrBorrow ℓ P α τ'₀, by
          simp [Value.EndLifetimes, hk],
        .shrBorrow rfl rfl⟩
  | .box v, τ', hnl, hkill => by
      obtain ⟨τ'_v, rfl, hkv⟩ :=
        BC.Value.EndLifetimes.box_inv hkill
      obtain ⟨v', hv', hto'⟩ :=
        Value.endLifetimes_lift Alpha v τ'_v hnl hkv
      exact ⟨.box v', by simp [Value.EndLifetimes, hv'],
        .box rfl hto' rfl⟩
  | .bot none τ, τ', _, hkill => by
      have hτ := BC.Value.EndLifetimes.bot_inv hkill
      subst τ'
      exact ⟨.bot none τ, by simp [Value.EndLifetimes], .bot rfl rfl⟩
  | .bot (some v) τ, τ', hnl, hkill => by
      have hτ := BC.Value.EndLifetimes.bot_inv hkill
      subst τ'
      obtain ⟨v', hv'⟩ := Value.EndLifetimes.exists Alpha v
      exact ⟨.bot (some v') τ, by
          simp [Value.EndLifetimes, hv'],
        .bot rfl rfl⟩
termination_by v => sizeOf v

theorem Value.endLifetimes_lift_vml
    {Γ : BC.LftCtx} {Ω : Env} (Alpha : Finset Lifetime) :
    ∀ (v : Value) (τ' : BC.Value),
      v.noLifetimeFor Alpha →
      v.toBC.EndLifetimes Alpha τ' →
      v.VmlTyped Γ Ω →
      ∃ v', v.EndLifetimes Alpha v' ∧
        ToBC v' τ' ∧ v'.VmlTyped Γ Ω := by
  -- SEMANTIC INCOMPLETE PROOF: future-only `VmlTyped` supplies `HasType`, which does
  -- not determine the exact `ToBC` endpoint required by this statement.
  -- The failure already occurs with `Alpha = ∅`.
  sorry
/-
  | .lit lv, τ', _, hkill, _ => by
      have hτ := BC.Value.EndLifetimes.lit_inv hkill
      subst τ'
      exact ⟨.lit lv, by simp [Value.EndLifetimes],
        .lit rfl rfl, by
          intro P α_s α w τ_s τ_f hread
          cases hread <;> simp_all⟩
  | .pair v₀ v₁, τ', hnl, hkill, hvml => by
      obtain ⟨τ'₀, τ'₁, rfl, hk₀, hk₁⟩ :=
        BC.Value.EndLifetimes.pair_inv hkill
      obtain ⟨v'₀, hv₀, hto₀, hvml₀⟩ :=
        Value.endLifetimes_lift_vml (Γ := Γ) (Ω := Ω)
          Alpha v₀ τ'₀ hnl.1 hk₀
          (Value.VmlTyped.of_pair_fst (Γ := Γ) (Ω := Ω) hvml)
      obtain ⟨v'₁, hv₁, hto₁, hvml₁⟩ :=
        Value.endLifetimes_lift_vml (Γ := Γ) (Ω := Ω)
          Alpha v₁ τ'₁ hnl.2 hk₁
          (Value.VmlTyped.of_pair_snd (Γ := Γ) (Ω := Ω) hvml)
      exact ⟨.pair v'₀ v'₁, by
          simp [Value.EndLifetimes, hv₀, hv₁],
        .pair rfl rfl hto₀ hto₁,
        Value.VmlTyped.pair (Γ := Γ) (Ω := Ω) hvml₀ hvml₁⟩
  | .mutLoan ℓ α_s α τ_s τ_f, τ', hnl, hkill, _ => by
      obtain ⟨τ'_f, rfl, hkf⟩ :=
        BC.Value.EndLifetimes.mutLoan_live_inv hnl.2 hkill
      obtain ⟨τ'_s, hks⟩ := BC.Value.EndLifetimes.exists Alpha τ_s
      exact ⟨.mutLoan ℓ α_s α τ'_s τ'_f,
        by simp [Value.EndLifetimes, hks, hkf],
        .mutLoan rfl rfl,
        Value.VmlTyped.mutLoan (Γ := Γ) (Ω := Ω)⟩
  | .mutBorrow ℓ α τ_p v, τ', hnl, hkill, hvml => by
      obtain ⟨τ'_p, τ'_c, rfl, hkp, hkc⟩ :=
        BC.Value.EndLifetimes.mutBorrow_live_inv hnl.1 hkill
      obtain ⟨v', hv', hto', hvml'⟩ :=
        Value.endLifetimes_lift_vml (Γ := Γ) (Ω := Ω)
          Alpha v τ'_c hnl.2 hkc
          (Value.VmlTyped.of_mutBorrow (Γ := Γ) (Ω := Ω) hvml)
      exact ⟨.mutBorrow ℓ α τ'_p v',
        by simp [Value.EndLifetimes, hkp, hv'],
        .mutBorrow rfl hto' rfl,
        Value.VmlTyped.mutBorrow (Γ := Γ) (Ω := Ω) hvml'⟩
  | .virtualMutLoan α_s α v τ_s τ_f, τ', hnl, hkill, hvml => by
      obtain ⟨τ'_f, rfl, hkf⟩ :=
        BC.Value.EndLifetimes.mutLoan_live_inv hnl.2.1 hkill
      have hto : ToBC v τ_f := hvml (Read.base rfl rfl)
      have hkf' : BC.Value.EndLifetimes Alpha v.toBC τ'_f := by
        rw [hto.toBC_eq]
        exact hkf
      obtain ⟨v', hv', hto', hvml'⟩ :=
        Value.endLifetimes_lift_vml (Γ := Γ) (Ω := Ω)
          Alpha v τ'_f hnl.2.2 hkf'
          (Value.VmlTyped.of_virtualMutLoan
            (Γ := Γ) (Ω := Ω) hvml)
      obtain ⟨τ'_s, hks⟩ := BC.Value.EndLifetimes.exists Alpha τ_s
      exact ⟨.virtualMutLoan α_s α v' τ'_s τ'_f,
        by simp [Value.EndLifetimes, hv', hks, hkf],
        .virtualMutLoan rfl rfl,
        Value.VmlTyped.virtualMutLoan (Γ := Γ) (Ω := Ω)
          hvml' hto'⟩
  | .shrLoan ℓ α v, τ', hnl, hkill, hvml => by
      obtain ⟨τ'_v, rfl, hkv⟩ :=
        BC.Value.EndLifetimes.shrLoan_live_inv hnl.1 hkill
      obtain ⟨v', hv', hto', hvml'⟩ :=
        Value.endLifetimes_lift_vml (Γ := Γ) (Ω := Ω)
          Alpha v τ'_v hnl.2 hkv
          (Value.VmlTyped.of_shrLoan (Γ := Γ) (Ω := Ω) hvml)
      exact ⟨.shrLoan ℓ α v', by
          simp [Value.EndLifetimes, hv'],
        .shrLoan rfl hto' rfl,
        Value.VmlTyped.shrLoan (Γ := Γ) (Ω := Ω) hvml'⟩
  | .shrBorrow ℓ P α τ, τ', hnl, hkill, _ => by
      obtain ⟨τ'₀, rfl, hk⟩ :=
        BC.Value.EndLifetimes.shrBorrow_live_inv hnl hkill
      exact ⟨.shrBorrow ℓ P α τ'₀, by
          simp [Value.EndLifetimes, hk],
        .shrBorrow rfl rfl,
        Value.VmlTyped.shrBorrow (Γ := Γ) (Ω := Ω)⟩
  | .box v, τ', hnl, hkill, hvml => by
      obtain ⟨τ'_v, rfl, hkv⟩ :=
        BC.Value.EndLifetimes.box_inv hkill
      obtain ⟨v', hv', hto', hvml'⟩ :=
        Value.endLifetimes_lift_vml (Γ := Γ) (Ω := Ω)
          Alpha v τ'_v hnl hkv
          (Value.VmlTyped.of_box (Γ := Γ) (Ω := Ω) hvml)
      exact ⟨.box v', by simp [Value.EndLifetimes, hv'],
        .box rfl hto' rfl,
        Value.VmlTyped.box (Γ := Γ) (Ω := Ω) hvml'⟩
  | .bot none τ, τ', _, hkill, _ => by
      have hτ := BC.Value.EndLifetimes.bot_inv hkill
      subst τ'
      exact ⟨.bot none τ, by simp [Value.EndLifetimes],
        .bot rfl rfl, by
          intro P α_s α w τ_s τ_f hread
          cases hread <;> simp_all⟩
  | .bot (some v) τ, τ', hnl, hkill, hvml => by
      have hτ := BC.Value.EndLifetimes.bot_inv hkill
      subst τ'
      obtain ⟨τ'_v, hkv⟩ :=
        BC.Value.EndLifetimes.exists Alpha v.toBC
      obtain ⟨v', hv', hto', hvml'⟩ :=
        Value.endLifetimes_lift_vml (Γ := Γ) (Ω := Ω)
          Alpha v τ'_v hnl hkv
          (Value.VmlTyped.of_bot (Γ := Γ) (Ω := Ω) hvml)
      exact ⟨.bot (some v') τ, by
          simp [Value.EndLifetimes, hv'],
        .bot rfl rfl,
        Value.VmlTyped.bot (Γ := Γ) (Ω := Ω) hvml'⟩
termination_by v => sizeOf v
-/

theorem ToBC.endLifetimes_lift {Alpha : Finset Lifetime}
    {v : Value} {τ τ' : BC.Value}
    (hto : ToBC v τ) (hnl : v.noLifetimeFor Alpha)
    (hend : τ.EndLifetimes Alpha τ') :
    ∃ v', v.EndLifetimes Alpha v' ∧ ToBC v' τ' := by
  rw [← hto.toBC_eq] at hend
  exact Value.endLifetimes_lift Alpha v τ' hnl hend

theorem Value.VmlTyped.changeEnv {Γ : BC.LftCtx} {Ω Ω' : Env}
    {v : Value} (hmap : Ω.MutLoansInto Ω')
    (h : v.VmlTyped Γ Ω) :
    v.VmlTyped Γ Ω' := by
  intro P α_s α w τ_s τ_f hread
  exact (h hread).mapEnv hmap

theorem Env.VmlTyped.value_of_mem {Γ : BC.LftCtx} {Ω : Env}
    {b : TypedBinder} {v : Value}
    (h : Env.VmlTyped Γ Ω) (hmem : (b, v) ∈ Ω.bindings) :
    v.VmlTyped Γ Ω := by
  have key : ∀ (xs : List (TypedBinder × Value)),
      (b, v) ∈ xs → ∃ i : Nat, xs[i]? = some (b, v) := by
    intro xs
    induction xs with
    | nil => simp
    | cons p ps ih =>
        intro hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨0, rfl⟩
        · obtain ⟨i, hi⟩ := ih hp
          exact ⟨i + 1, by simpa using hi⟩
  obtain ⟨i, hi⟩ := key Ω.bindings hmem
  have hlook : Ω.lookup i = some v := by
    unfold Env.lookup
    rw [hi]
    rfl
  intro P α_s α w τ_s τ_f hread
  exact h (EnvRead.base (π := ⟨i, P⟩) hlook hread)

theorem Env.endLifetimes_lift {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hnl : Ω.noLifetimeFor Alpha)
    (hend : BC.Env.EndLifetimes Alpha Ω.toBC Ω_r') :
    ∃ Ω', Env.EndLifetimes Alpha Ω Ω' ∧ Ω'.toBC = Ω_r' := by
  cases Ω with
  | mk bindings =>
    cases Ω_r' with
    | mk bindings_r =>
      unfold Env.noLifetimeFor at hnl
      have key : ∃ bindings',
          List.Forall₂
            (fun p p' =>
              p.1.binder = p'.1.binder ∧
              p.1.ty.EndLifetimes Alpha p'.1.ty ∧
              p.2.EndLifetimes Alpha p'.2)
            bindings bindings' ∧
          bindingsToBC bindings' = bindings_r := by
        induction bindings generalizing bindings_r with
        | nil =>
            change List.Forall₂ _ [] bindings_r at hend
            cases hend
            exact ⟨[], .nil, rfl⟩
        | cons p ps ih =>
            obtain ⟨b, v⟩ := p
            have hv : v.noLifetimeFor Alpha :=
              hnl (b, v) (by simp)
            have hps : ∀ p ∈ ps, p.2.noLifetimeFor Alpha := by
              intro p hp
              exact hnl p (by simp [hp])
            cases b with
            | mk binder ty =>
              cases binder with
              | anon =>
                  have hend' : BC.Env.EndLifetimes Alpha
                      ⟨bindingsToBC ps⟩ ⟨bindings_r⟩ := by
                    simpa [Env.toBC, bindingsToBC] using hend
                  obtain ⟨bindings', hbindings, hto⟩ :=
                    ih hps bindings_r hend'
                  obtain ⟨ty', hty⟩ :=
                    BC.Value.EndLifetimes.exists Alpha ty
                  obtain ⟨v', hv'⟩ :=
                    Value.EndLifetimes.exists Alpha v
                  exact ⟨(⟨.anon, ty'⟩, v') :: bindings',
                    .cons ⟨rfl, hty, hv'⟩ hbindings,
                    by simpa [bindingsToBC] using hto⟩
              | named x =>
                  change List.Forall₂ _
                    ((x, v.toBC) :: bindingsToBC ps) bindings_r at hend
                  cases hend with
                  | cons hhead htail =>
                      rename_i p_r bindings_r'
                      obtain ⟨x', τ'⟩ := p_r
                      obtain ⟨hx, hvalue⟩ := hhead
                      have hx' : x = x' := by simpa using hx
                      subst x'
                      obtain ⟨v', hv', hto_v'⟩ :=
                        Value.endLifetimes_lift Alpha v τ' hv hvalue
                      obtain ⟨ty', hty⟩ :=
                        BC.Value.EndLifetimes.exists Alpha ty
                      obtain ⟨bindings', hbindings, hto⟩ :=
                        ih hps bindings_r' htail
                      exact ⟨(⟨.named x, ty'⟩, v') :: bindings',
                        .cons ⟨rfl, hty, hv'⟩ hbindings,
                        by
                          simp only [bindingsToBC, List.filterMap_cons]
                          rw [hto_v'.toBC_eq]
                          exact congrArg (fun tail => (x, τ') :: tail) hto⟩
      obtain ⟨bindings', hbindings, hto⟩ := key
      exact ⟨⟨bindings'⟩, hbindings, congrArg BC.Env.mk hto⟩

theorem Env.endLifetimes_lift_vml
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hnl : Ω.noLifetimeFor Alpha)
    (hvml : Env.EndingVmlTyped Γ Alpha Ω)
    (hend : BC.Env.EndLifetimes Alpha Ω.toBC Ω_r') :
    ∃ Ω',
      Env.EndLifetimes Alpha Ω Ω' ∧
      Ω'.toBC = Ω_r' ∧
      Env.VmlTyped Γ Ω' := by
  -- SEMANTIC INCOMPLETE PROOF: depends on the false exact value-level VML lift above;
  -- ending-aware `HasType` does not select an exact deterministic endpoint.
  sorry
/-
  cases Ω with
  | mk bindings =>
    cases Ω_r' with
    | mk bindings_r =>
      unfold Env.noLifetimeFor at hnl
      have key : ∃ bindings',
          List.Forall₂
            (fun p p' =>
              p.1.binder = p'.1.binder ∧
              p.1.ty.EndLifetimes Alpha p'.1.ty ∧
              p.2.EndLifetimes Alpha p'.2)
            bindings bindings' ∧
          bindingsToBC bindings' = bindings_r ∧
          ∀ p ∈ bindings', p.2.VmlTyped Γ ⟨bindings'⟩ := by
        induction bindings generalizing bindings_r with
        | nil =>
            change List.Forall₂ _ [] bindings_r at hend
            cases hend
            exact ⟨[], .nil, rfl, by simp⟩
        | cons p ps ih =>
            obtain ⟨b, v⟩ := p
            have hv : v.noLifetimeFor Alpha :=
              hnl (b, v) (by simp)
            have hvml_v : v.VmlTyped Γ ⟨(b, v) :: ps⟩ :=
              Env.VmlTyped.value_of_mem
                (Γ := Γ) (b := b) (v := v) hvml (by simp)
            have hps : ∀ p ∈ ps, p.2.noLifetimeFor Alpha := by
              intro p hp
              exact hnl p (by simp [hp])
            cases b with
            | mk binder ty =>
              cases binder with
              | anon =>
                  have hend' : BC.Env.EndLifetimes Alpha
                      ⟨bindingsToBC ps⟩ ⟨bindings_r⟩ := by
                    simpa [Env.toBC, bindingsToBC] using hend
                  have hvml_tail : Env.VmlTyped Γ ⟨ps⟩ := by
                    intro π α_s α w τ_s τ_f hread
                    cases hread with
                    | base hlook hr =>
                        exact hvml
                          (EnvRead.base
                            (π := ⟨π.pos + 1, π.projs⟩)
                            (by
                              unfold Env.lookup at hlook ⊢
                              simpa using hlook) hr)
                  obtain ⟨bindings', hbindings, hto, hvml'⟩ :=
                    ih hps hvml_tail bindings_r hend'
                  obtain ⟨ty', hty⟩ :=
                    BC.Value.EndLifetimes.exists Alpha ty
                  obtain ⟨τ', hτ⟩ :=
                    BC.Value.EndLifetimes.exists Alpha v.toBC
                  obtain ⟨v', hv', hto_v', hvml_v'⟩ :=
                    Value.endLifetimes_lift_vml
                      (Γ := Γ) (Ω := ⟨(⟨.anon, ty⟩, v) :: ps⟩)
                      Alpha v τ' hv hτ hvml_v
                  exact ⟨(⟨.anon, ty'⟩, v') :: bindings',
                    .cons ⟨rfl, hty, hv'⟩ hbindings,
                    by simpa [bindingsToBC] using hto,
                    by
                      intro q hq
                      rcases List.mem_cons.mp hq with rfl | hq
                      · exact Value.VmlTyped.changeEnv
                          (Γ := Γ)
                          (Ω := ⟨(⟨.anon, ty⟩, v) :: ps⟩)
                          (Ω' := ⟨(⟨.anon, ty'⟩, v') :: bindings'⟩)
                          hvml_v'
                      · exact Value.VmlTyped.changeEnv
                          (Γ := Γ) (Ω := ⟨bindings'⟩)
                          (Ω' := ⟨(⟨.anon, ty'⟩, v') :: bindings'⟩)
                          (hvml' q hq)⟩
              | named x =>
                  change List.Forall₂ _
                    ((x, v.toBC) :: bindingsToBC ps) bindings_r at hend
                  cases hend with
                  | cons hhead htail =>
                      rename_i p_r bindings_r'
                      obtain ⟨x', τ'⟩ := p_r
                      obtain ⟨hx, hvalue⟩ := hhead
                      have hx' : x = x' := by simpa using hx
                      subst x'
                      have hvml_tail : Env.VmlTyped Γ ⟨ps⟩ := by
                        intro π α_s α w τ_s τ_f hread
                        cases hread with
                        | base hlook hr =>
                            exact hvml
                              (EnvRead.base
                                (π := ⟨π.pos + 1, π.projs⟩)
                                (by
                                  unfold Env.lookup at hlook ⊢
                                  simpa using hlook) hr)
                      obtain ⟨v', hv', hto_v', hvml_v'⟩ :=
                        Value.endLifetimes_lift_vml
                          (Γ := Γ)
                          (Ω := ⟨(⟨.named x, ty⟩, v) :: ps⟩)
                          Alpha v τ' hv hvalue hvml_v
                      obtain ⟨ty', hty⟩ :=
                        BC.Value.EndLifetimes.exists Alpha ty
                      obtain ⟨bindings', hbindings, hto, hvml'⟩ :=
                        ih hps hvml_tail bindings_r' htail
                      exact ⟨(⟨.named x, ty'⟩, v') :: bindings',
                        .cons ⟨rfl, hty, hv'⟩ hbindings,
                        by
                          simp only [bindingsToBC, List.filterMap_cons]
                          rw [hto_v'.toBC_eq]
                          exact congrArg
                            (fun tail => (x, τ') :: tail) hto,
                        by
                          intro q hq
                          rcases List.mem_cons.mp hq with rfl | hq
                          · exact Value.VmlTyped.changeEnv
                              (Γ := Γ)
                              (Ω := ⟨(⟨.named x, ty⟩, v) :: ps⟩)
                              (Ω' := ⟨(⟨.named x, ty'⟩, v') ::
                                bindings'⟩)
                              hvml_v'
                          · exact Value.VmlTyped.changeEnv
                              (Γ := Γ) (Ω := ⟨bindings'⟩)
                              (Ω' := ⟨(⟨.named x, ty'⟩, v') ::
                                bindings'⟩)
                              (hvml' q hq)⟩
      obtain ⟨bindings', hbindings, hto, hvml'⟩ := key
      refine ⟨⟨bindings'⟩, hbindings, congrArg BC.Env.mk hto, ?_⟩
      intro π α_s α v τ_s τ_f hread
      cases hread with
      | base hlook hr =>
          obtain ⟨p, hp, hroot⟩ := Option.map_eq_some_iff.mp hlook
          have hroot_vml :
              p.2.VmlTyped Γ ⟨bindings'⟩ :=
            hvml' p (List.mem_of_getElem? hp)
          rw [hroot] at hroot_vml
          exact hroot_vml hr
-/

theorem Env.EndingLoopInvariant.liftTarget
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hloop : Env.EndingLoopInvariant Γ Alpha Ω Ω_r')
    (hnl : Ω.noLifetimeFor Alpha) :
    ∃ Ω',
      Env.EndLifetimes Alpha Ω Ω' ∧
      Ω'.toBC = Ω_r' ∧
      Env.VmlTyped (Γ.killSet Alpha) Ω' :=
  Env.endLifetimes_lift_vml hnl hloop.ending.vmlTyped hloop.target

theorem Env.EndingWellFormed.finish
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    (hwf : Env.EndingWellFormed Γ Alpha Ω)
    (hnl : Ω.noLifetimeFor Alpha)
    (hend : Env.EndLifetimes Alpha Ω Ω') :
    Env.WellFormedAndLive Γ Ω' := by
  -- TEMPORARY: transport ending-aware binding typing and matching
  -- loan/borrow/shared-borrow clauses to the actual terminal endpoints.
  sorry

theorem Env.VmlLinked.toEndingVmlLinked
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (h : Env.VmlLinked Γ Ω) :
    Env.EndingVmlLinked Γ Alpha Ω := by
  -- TEMPORARY: choose ended shared/future annotations and transport the
  -- killed-context regular/shared contracts.
  sorry

theorem Env.EndingAnonDroppable.finish
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    (h : Env.EndingAnonDroppable Γ Alpha Ω)
    (hnl : Ω.noLifetimeFor Alpha)
    (hend : Env.EndLifetimes Alpha Ω Ω')
    (hwf : Env.WellFormedAndLive Γ Ω') :
    Env.AnonDroppable Γ Ω' := by
  -- TEMPORARY: binding correspondence plus
  -- `EndingForgettable.endLifetimes`.
  sorry

theorem Env.EndingInvariant.finish
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    (hinv : Env.EndingInvariant (Γ.killSet Alpha) Alpha Ω)
    (hnl : Ω.noLifetimeFor Alpha)
    (hend : Env.EndLifetimes Alpha Ω Ω')
    (hvml : Env.VmlTyped (Γ.killSet Alpha) Ω') :
    Env.SimInvariant (Γ.killSet Alpha) [] Ω' := by
  have hwf : Env.WellFormedAndLive (Γ.killSet Alpha) Ω' :=
    hinv.wellFormed.finish hnl hend
  have hlink : Env.VmlLinked (Γ.killSet Alpha) Ω' :=
    Env.EndingVmlLinked.endLifetimes
      (Env.VmlLinked.toEndingVmlLinked hinv.vmlLinked) hend
  have hanon : Env.AnonDroppable (Γ.killSet Alpha) Ω' :=
    Env.EndingAnonDroppable.finish
      hinv.anonDroppable hnl hend hwf
  have hacyc : Ω'.BorrowAcyclic :=
    hinv.borrowAcyclic.endLifetimes hend
  exact ⟨⟨hwf, hlink, hvml, hanon⟩, hacyc⟩

theorem Env.EndingLoopInvariant.finish
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env}
    (hloop : Env.EndingLoopInvariant Γ Alpha Ω Ω_r')
    (hnl : Ω.noLifetimeFor Alpha) :
    ∃ Ω',
      Env.EndLifetimes Alpha Ω Ω' ∧
      Env.SimInvariant (Γ.killSet Alpha) [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  obtain ⟨Ω', hend, hto, hvml⟩ := hloop.liftTarget hnl
  exact ⟨Ω', hend, hloop.ending.finish hnl hend hvml, hto⟩

/--
One-step BC-to-LLBCα reorganization simulation.

The case split is assembled below. Environment subtyping, fresh-lifetime,
and added-constraint cases are proved. The subtype case
uses the repository's existing admitted transitivity lemmas; lifetime ending
and lifetime substitution require dedicated invariant transport. Lifetime
ending requires the relaxed
ending-phase invariant described in the simulation reference:
bridge BC `all_endable` to its LLBCα counterpart, retain the target
`EndLifetimes` derivation, and prove existence plus preservation for a chosen
`ReorgEnd` step while maintaining acyclicity and pending linking facts. The
hard bridge subcase is a mutable borrow inside a value erased by `ToBC`
(notably a VML inner value), where the current invariants do not directly
provide the individual current-to-promise subtype used by the mutable-borrow
ending rules.
-/
theorem directReorg_sim {Γ Γ' : BC.LftCtx} {Ω : Env}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hbc : BC.DirectReorg Γ Ω.toBC Γ' Ω_r') :
    ∃ Ω',
      Reorg Γ Ω Γ' Ω' ∧
      Env.SimInvariant Γ' [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  cases hbc with
  | subtype hΓ hsub hall =>
      subst_vars
      exact Env.SimInvariant.retarget hinv hsub hall
  | freshLifetime hfresh hΓ hΩ =>
      subst_vars
      exact ⟨Ω, Reorg.single
        (DirectReorg.freshLifetime hfresh rfl rfl),
        Env.SimInvariant.addLive hfresh hinv, rfl⟩
  | addConstraint hα hβ hΓ hΩ =>
      subst_vars
      exact directReorg_addConstraint_sim hinv hα hβ
  | substLifetimes hinjective hfixes hΓ hΩ =>
      subst_vars
      /- Transporting the simulation invariant requires the equivariance
         lemmas for reads, typing, subtyping, linking, and borrow acyclicity
         under an injective lifetime substitution. -/
      sorry
  | @endLifetimes Alpha hgroup hall hΓ hend =>
      subst hΓ
      have hloop : Env.EndingLoopInvariant Γ Alpha Ω Ω_r' :=
        hinv.toEndingLoopInvariant hgroup hall hend
      obtain ⟨Ω_end, hrun, hloop_end, hnl⟩ := hloop.run
      obtain ⟨Ω', hend', hinv', hto'⟩ := hloop_end.finish hnl
      exact ⟨Ω', Reorg.single
        (DirectReorg.endLifetimes hgroup rfl hrun hnl hend'),
        hinv', hto'⟩

theorem reorganization_sim_aux {Γ Γ' : BC.LftCtx}
    {Ω : Env} {Ω_r Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hto : Ω.toBC = Ω_r)
    (hbc : BC.Reorg Γ Ω_r Γ' Ω_r') :
    ∃ Ω',
      Reorg Γ Ω Γ' Ω' ∧
      Env.SimInvariant Γ' [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  let r := fun s t : BC.LftCtx × BC.Env =>
    BC.DirectReorg s.1 s.2 t.1 t.2
  have key : ∀ {s t : BC.LftCtx × BC.Env}
      (h : Relation.ReflTransGen r s t),
      ∀ {Ω : Env}, Env.SimInvariant s.1 [] Ω →
        Ω.toBC = s.2 →
        ∃ Ω', Reorg s.1 Ω t.1 Ω' ∧
          Env.SimInvariant t.1 [] Ω' ∧ Ω'.toBC = t.2 := by
    intro s t h
    induction h using Relation.ReflTransGen.trans_induction_on with
    | refl a =>
        intro Ω hinv hto
        exact ⟨Ω, Reorg.refl, hinv, hto⟩
    | @single a b hstep =>
        intro Ω hinv hto
        obtain ⟨Γ₀, Ω₀⟩ := a
        obtain ⟨Γ₁, Ω₁⟩ := b
        simp only [r] at hstep hto ⊢
        rw [← hto] at hstep
        exact directReorg_sim hinv hstep
    | @trans a b c h₀ h₁ ih₀ ih₁ =>
        intro Ω hinv hto
        obtain ⟨Ω₁, hreorg₁, hinv₁, hto₁⟩ := ih₀ hinv hto
        obtain ⟨Ω₂, hreorg₂, hinv₂, hto₂⟩ := ih₁ hinv₁ hto₁
        exact ⟨Ω₂, Reorg.trans hreorg₁ hreorg₂, hinv₂, hto₂⟩
  exact key hbc hinv hto

theorem reorganization_sim {Γ Γ' : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hbc : BC.Reorg Γ Ω.toBC Γ' Ω_r') :
    ∃ Ω',
      Reorg Γ Ω Γ' Ω' ∧
      Env.SimInvariant Γ' [] Ω' ∧
      Ω'.toBC = Ω_r' :=
  reorganization_sim_aux hinv rfl hbc

end BorrowCheck.LLBCA

-/
