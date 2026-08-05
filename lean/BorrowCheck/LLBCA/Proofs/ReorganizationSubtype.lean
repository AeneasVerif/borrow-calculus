import BorrowCheck.LLBCA.Proofs.ReorganizationFresh
import BorrowCheck.LLBCA.Proofs.RetargetComplete
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc

namespace BorrowCheck.LLBCA

theorem Env.WellFormedAndLive.root_mutLoanUnique {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive Γ Ω) {i : Nat} {v : Value}
    (hlook : Ω.lookup i = some v) :
    v.MutLoanUnique := by
  intro Q Q' ℓ α_s α α'_s α' τ_s τ_f τ'_s τ'_f h₀ h₁
  have heq := h.mlUnique
    (EnvRead.base (π := ⟨i, Q⟩) hlook h₀)
    (EnvRead.base (π := ⟨i, Q'⟩) hlook h₁)
  exact congrArg BC.Path.projs heq

theorem Env.WellFormedAndLive.root_mutBorrowUnique {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive Γ Ω) {i : Nat} {v : Value}
    (hlook : Ω.lookup i = some v) :
    v.MutBorrowUnique := by
  intro Q Q' ℓ β β' τ_p τ'_p w w' h₀ h₁
  have heq := h.mbUnique
    (EnvRead.base (π := ⟨i, Q⟩) hlook h₀)
    (EnvRead.base (π := ⟨i, Q'⟩) hlook h₁)
  exact congrArg BC.Path.projs heq

theorem Env.WellFormedAndLive.root_sharedLoanUnique {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive Γ Ω) {i : Nat} {v : Value}
    (hlook : Ω.lookup i = some v) :
    v.SharedLoanUnique := by
  intro Q Q' ℓ α α' w w' h₀ h₁
  have heq := h.slUnique
    (EnvRead.base (π := ⟨i, Q⟩) hlook h₀)
    (EnvRead.base (π := ⟨i, Q'⟩) hlook h₁)
  exact congrArg BC.Path.projs heq

theorem EnvRead.update_subtype_mutLoan_origin {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out : Value}
    (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    {ρ : BC.Path} {ℓ : LoanId} {α_s α : Lifetime}
    {τ_s τ_f : BC.Value}
    (hread : EnvRead (Ω.update i out) ρ
      (.mutLoan ℓ α_s α τ_s τ_f)) :
    ∃ ρ₀ β σ_s σ_f,
      EnvRead Ω ρ₀ (.mutLoan ℓ α_s β σ_s σ_f) ∧
      BC.LftLe Γ β α ∧
      EqSharedSubtype Γ σ_s τ_s ∧
      BC.Subtype Γ σ_f τ_f := by
  obtain ⟨j, Q⟩ := ρ
  by_cases hj : j = i
  · subst j
    cases hread with
    | base hlook' hr =>
        rw [Env.lookup_update_self hlook] at hlook'
        injection hlook' with hout
        subst out
        obtain ⟨Q₀, β, σ_s, σ_f, hr₀, hβ, heq, hfuture⟩ :=
          hsub.mutLoanOrigin hr
        exact ⟨⟨i, Q₀⟩, β, σ_s, σ_f,
          EnvRead.base hlook hr₀, hβ, heq, hfuture⟩
  · cases hread with
    | base hlook' hr =>
        rw [Env.lookup_update_ne (fun heq => hj heq.symm)] at hlook'
        exact ⟨⟨j, Q⟩, α, τ_s, τ_f, EnvRead.base hlook' hr,
          BC.LftLe.refl rfl, EqSharedSubtype.refl rfl,
          BC.Subtype.refl rfl⟩

theorem EnvRead.update_subtype_mutLoan_target {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out : Value}
    (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    {ρ : BC.Path} {ℓ : LoanId} {α_s α : Lifetime}
    {τ_s τ_f : BC.Value}
    (hread : EnvRead Ω ρ (.mutLoan ℓ α_s α τ_s τ_f)) :
    ∃ ρ' β τ'_s τ'_f,
      EnvRead (Ω.update i out) ρ'
        (.mutLoan ℓ α_s β τ'_s τ'_f) ∧
      ρ'.pos = ρ.pos ∧
      BC.LftLe Γ α β ∧
      EqSharedSubtype Γ τ_s τ'_s ∧
      BC.Subtype Γ τ_f τ'_f := by
  obtain ⟨j, Q⟩ := ρ
  by_cases hj : j = i
  · subst j
    cases hread with
    | base hlook' hr =>
        rw [hlook] at hlook'
        injection hlook' with hv
        subst v₀
        obtain ⟨Q', β, τ'_s, τ'_f, hr', hβ, heq, hfuture⟩ :=
          hsub.mutLoanTarget hr
        exact ⟨⟨i, Q'⟩, β, τ'_s, τ'_f,
          EnvRead.base (Env.lookup_update_self hlook) hr',
          rfl, hβ, heq, hfuture⟩
  · cases hread with
    | base hlook' hr =>
        exact ⟨⟨j, Q⟩, α, τ_s, τ_f,
          EnvRead.base (by
            rw [Env.lookup_update_ne (fun heq => hj heq.symm)]
            exact hlook') hr,
          rfl, BC.LftLe.refl rfl, EqSharedSubtype.refl rfl,
          BC.Subtype.refl rfl⟩

theorem Value.PartialMutBorrowLinked.update_subtype
    {Γ Δ : BC.LftCtx} {Ω : Env} {i : Nat} {v₀ out v : Value}
    (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    (h : v.PartialMutBorrowLinked Δ Ω) :
    v.PartialMutBorrowLinked Δ (Ω.update i out) := by
  intro Q ℓ β τ_p v_c hread
  obtain ⟨π_l, α_s, α, τ_s, τ_f, hloan, hle⟩ := h hread
  obtain ⟨π'_l, α', τ'_s, τ'_f, hloan', _, _, _, _⟩ :=
    EnvRead.update_subtype_mutLoan_target hlook hsub hloan
  exact ⟨π'_l, α_s, α', τ'_s, τ'_f, hloan', hle⟩

theorem Forgettable.update_subtype {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out v : Value}
    {track : Option Lifetime}
    (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    (h : Forgettable Γ Ω track v) :
    Forgettable Γ (Ω.update i out) track v := by
  -- MIGRATION: split VML forgettability requires killed-context transport
  -- through the updated environment.
  sorry
/-
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v track with
  | h n ih =>
    cases h with
    | lit hv => exact .lit hv
    | pair hv h₀ h₁ =>
        subst hv
        exact .pair rfl
          (ih _ (by simp at hsize ⊢; omega) h₀ rfl)
          (ih _ (by simp at hsize ⊢; omega) h₁ rfl)
    | mutLoan hv hforget =>
        exact .mutLoan hv hforget
    | mutBorrow hv hloan hty hinner =>
        rename_i v_c ℓ α_s α β τ_s τ_f τ_p π
        subst hv
        obtain ⟨π'_l, α', τ'_s, τ'_f, hloan', _, hα,
            _, hfuture⟩ :=
          EnvRead.update_subtype_mutLoan_target hlook hsub hloan
        have hctx :
            BC.Ctx.Le ((Γ.kill β).kill α) ((Γ.kill β).kill α') :=
          BC.Ctx.Le.kill_le (hα.kill_mono β)
        have hctxΓ : BC.Ctx.Le Γ ((Γ.kill β).kill α') :=
          ⟨Set.Subset.rfl, fun δ hdead =>
            ((BC.LftDead.mem hdead).kill_mono β).kill_mono α'⟩
        have hpartial :
            BC.Subtype ((Γ.kill β).kill α')
              v_c.toBC τ'_f :=
          BC.Subtype.trans
            (hty.1.mono hctx)
            (hfuture.toPartial.mono hctxΓ)
        have hlinked :
            v_c.PartialMutBorrowLinked ((Γ.kill β).kill α')
              (Ω.update i out) :=
          Value.PartialMutBorrowLinked.update_subtype hlook hsub
            (Value.PartialMutBorrowLinked.mono hctx hty.2)
        exact .mutBorrow rfl hloan' ⟨hpartial, hlinked⟩
          (ih _ (by simp at hsize ⊢; omega) hinner rfl)
    | virtualMutLoan hv hforget hinner =>
        subst hv
        exact .virtualMutLoan rfl hforget
          (ih _ (by simp at hsize ⊢; omega) hinner rfl)
    | shrLoan hv hto hforget hinner =>
        subst hv
        exact .shrLoan rfl hto hforget
          (ih _ (by simp at hsize ⊢; omega) hinner rfl)
    | shrBorrow hv => exact .shrBorrow hv
    | box hv hinner =>
        subst hv
        exact .box rfl
          (ih _ (by simp at hsize ⊢; omega) hinner rfl)
    | botNone hv => exact .botNone hv
    | botSome hv hinner =>
        subst hv
        exact .botSome rfl
          (ih _ (by simp at hsize ⊢; omega) hinner rfl)
-/

theorem Value.WellFormed.update_subtype {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out v : Value}
    (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    (h : Value.WellFormed Γ Ω v) :
    Value.WellFormed Γ (Ω.update i out) v := by
  induction h with
  | lit hv => exact .lit hv
  | pair hv _ _ ih₀ ih₁ => exact .pair hv ih₀ ih₁
  | mutLoan hv => exact .mutLoan hv
  | mutBorrow hv hty hcompat _ ih =>
      exact .mutBorrow hv
        (.intro (.refl rfl) (ToBC.total _))
        (BC.Compat.trans hty.toBCCompatible hcompat) ih
  | virtualMutLoan hv _ ih => exact .virtualMutLoan hv ih
  | shrLoan hv _ ih => exact .shrLoan hv ih
  | shrBorrow hv => exact .shrBorrow hv
  | box hv _ ih => exact .box hv ih
  | bot hv hforget hcompat _ ih =>
      exact .bot hv
        (fun w hw => (hforget w hw).update_subtype hlook hsub)
        hcompat
        (fun w hw => ih w hw)

theorem EnvRead.update_subtype_mutBorrow_origin {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out : Value}
    (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    {ρ : BC.Path} {ℓ : LoanId} {β : Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hread : EnvRead (Ω.update i out) ρ
      (.mutBorrow ℓ β τ_p v_c)) :
    ∃ ρ₀ γ σ_p w_c,
      EnvRead Ω ρ₀ (.mutBorrow ℓ γ σ_p w_c) ∧
      BC.LftGe Γ γ β ∧ BC.Subtype Γ τ_p σ_p ∧
      ∃ Λ, Subtype Γ Ω Λ w_c v_c := by
  obtain ⟨j, Q⟩ := ρ
  by_cases hj : j = i
  · subst j
    cases hread with
    | base hlook' hr =>
        rw [Env.lookup_update_self hlook] at hlook'
        injection hlook' with hout
        subst out
        obtain ⟨Q₀, γ, σ_p, w_c, hr₀, hγ, hp, hcur⟩ :=
          hsub.mutBorrowOrigin hr
        exact ⟨⟨i, Q₀⟩, γ, σ_p, w_c,
          EnvRead.base hlook hr₀, hγ, hp, Ω.loanSet, hcur⟩
  · cases hread with
    | base hlook' hr =>
        rw [Env.lookup_update_ne (fun heq => hj heq.symm)] at hlook'
        exact ⟨⟨j, Q⟩, β, τ_p, v_c, EnvRead.base hlook' hr,
          BC.LftLe.refl rfl, BC.Subtype.refl rfl, Ω.loanSet,
          Subtype.refl rfl⟩

theorem EnvRead.update_subtype_mutBorrow_target {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out : Value}
    (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    {ρ : BC.Path} {ℓ : LoanId} {β : Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hread : EnvRead Ω ρ (.mutBorrow ℓ β τ_p v_c)) :
    ∃ ρ' γ τ'_p v'_c,
      EnvRead (Ω.update i out) ρ'
        (.mutBorrow ℓ γ τ'_p v'_c) ∧
      ρ'.pos = ρ.pos ∧
      BC.LftGe Γ β γ ∧ BC.Subtype Γ τ'_p τ_p ∧
      ∃ Λ, Subtype Γ Ω Λ v_c v'_c := by
  obtain ⟨j, Q⟩ := ρ
  by_cases hj : j = i
  · subst j
    cases hread with
    | base hlook' hr =>
        rw [hlook] at hlook'
        injection hlook' with hv
        subst v₀
        obtain ⟨Q', γ, τ'_p, v'_c, hr', hγ, hp, Λ, hcur⟩ :=
          hsub.mutBorrowTarget hr
        exact ⟨⟨i, Q'⟩, γ, τ'_p, v'_c,
          EnvRead.base (Env.lookup_update_self hlook) hr',
          rfl, hγ, hp, Λ, hcur⟩
  · cases hread with
    | base hlook' hr =>
        exact ⟨⟨j, Q⟩, β, τ_p, v_c,
          EnvRead.base (by
            rw [Env.lookup_update_ne (fun heq => hj heq.symm)]
            exact hlook') hr,
          rfl, BC.LftLe.refl rfl, BC.Subtype.refl rfl,
          Ω.loanSet, Subtype.refl rfl⟩

theorem Env.WellFormedAndLive.update_subtype_mlUnique {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out : Value}
    (h : Env.WellFormedAndLive Γ Ω) (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out) :
    ∀ {π π' : BC.Path} {ℓ : LoanId}
      {α_s α α'_s α' : Lifetime}
      {τ_s τ_f τ'_s τ'_f : BC.Value},
      EnvRead (Ω.update i out) π (.mutLoan ℓ α_s α τ_s τ_f) →
      EnvRead (Ω.update i out) π' (.mutLoan ℓ α'_s α' τ'_s τ'_f) →
      π' = π := by
  intro π π' ℓ α_s α α'_s α' τ_s τ_f τ'_s τ'_f hr hr'
  obtain ⟨p, Q⟩ := π
  obtain ⟨p', Q'⟩ := π'
  cases hr with
  | base hp hread =>
    cases hr' with
    | base hp' hread' =>
      by_cases hpi : p = i
      · subst p
        have huniq : v₀.MutLoanUnique := h.root_mutLoanUnique hlook
        have huniq' : Value.MutLoanUnique out :=
          hsub.mutLoanUnique huniq
        rw [Env.lookup_update_self hlook] at hp
        injection hp with hout
        subst out
        by_cases hp'i : p' = i
        · subst p'
          rw [Env.lookup_update_self hlook] at hp'
          injection hp' with hout
          subst hout
          have hQ : Q' = Q := huniq' hread hread'
          subst Q'
          rfl
        · rw [Env.lookup_update_ne (fun heq => hp'i heq.symm)] at hp'
          obtain ⟨Q₀, β, σ_s, σ_f, hread₀, _, _, _⟩ :=
            hsub.mutLoanOrigin hread
          have hold := h.mlUnique
            (EnvRead.base (π := ⟨i, Q₀⟩) hlook hread₀)
            (EnvRead.base (π := ⟨p', Q'⟩) hp' hread')
          cases hold
          exact (hp'i rfl).elim
      · rw [Env.lookup_update_ne (fun heq => hpi heq.symm)] at hp
        by_cases hp'i : p' = i
        · subst p'
          rw [Env.lookup_update_self hlook] at hp'
          injection hp' with hout
          subst out
          obtain ⟨Q₀, β, σ_s, σ_f, hread₀, _, _, _⟩ :=
            hsub.mutLoanOrigin hread'
          have hold := h.mlUnique
            (EnvRead.base (π := ⟨p, Q⟩) hp hread)
            (EnvRead.base (π := ⟨i, Q₀⟩) hlook hread₀)
          cases hold
          exact (hpi rfl).elim
        · rw [Env.lookup_update_ne (fun heq => hp'i heq.symm)] at hp'
          exact h.mlUnique (EnvRead.base hp hread)
            (EnvRead.base hp' hread')

theorem Env.WellFormedAndLive.update_subtype_mbUnique {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out : Value}
    (h : Env.WellFormedAndLive Γ Ω) (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out) :
    ∀ {π π' : BC.Path} {ℓ : LoanId}
      {β β' : Lifetime} {τ_p τ'_p : BC.Value} {v v' : Value},
      EnvRead (Ω.update i out) π (.mutBorrow ℓ β τ_p v) →
      EnvRead (Ω.update i out) π' (.mutBorrow ℓ β' τ'_p v') →
      π' = π := by
  intro π π' ℓ β β' τ_p τ'_p v v' hr hr'
  obtain ⟨p, Q⟩ := π
  obtain ⟨p', Q'⟩ := π'
  cases hr with
  | base hp hread =>
    cases hr' with
    | base hp' hread' =>
      by_cases hpi : p = i
      · subst p
        have huniq' : Value.MutBorrowUnique out :=
          hsub.mutBorrowUnique (h.root_mutBorrowUnique hlook)
        rw [Env.lookup_update_self hlook] at hp
        injection hp with hout
        subst out
        by_cases hp'i : p' = i
        · subst p'
          rw [Env.lookup_update_self hlook] at hp'
          injection hp' with hout
          subst hout
          have hQ : Q' = Q := huniq' hread hread'
          subst Q'
          rfl
        · rw [Env.lookup_update_ne (fun heq => hp'i heq.symm)] at hp'
          obtain ⟨Q₀, γ, σ_p, w, hread₀, _, _, _⟩ :=
            hsub.mutBorrowOrigin hread
          have hold := h.mbUnique
            (EnvRead.base (π := ⟨i, Q₀⟩) hlook hread₀)
            (EnvRead.base (π := ⟨p', Q'⟩) hp' hread')
          cases hold
          exact (hp'i rfl).elim
      · rw [Env.lookup_update_ne (fun heq => hpi heq.symm)] at hp
        by_cases hp'i : p' = i
        · subst p'
          rw [Env.lookup_update_self hlook] at hp'
          injection hp' with hout
          subst out
          obtain ⟨Q₀, γ, σ_p, w, hread₀, _, _, _⟩ :=
            hsub.mutBorrowOrigin hread'
          have hold := h.mbUnique
            (EnvRead.base (π := ⟨p, Q⟩) hp hread)
            (EnvRead.base (π := ⟨i, Q₀⟩) hlook hread₀)
          cases hold
          exact (hpi rfl).elim
        · rw [Env.lookup_update_ne (fun heq => hp'i heq.symm)] at hp'
          exact h.mbUnique (EnvRead.base hp hread)
            (EnvRead.base hp' hread')

theorem Env.WellFormedAndLive.update_subtype_slUnique {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out : Value}
    (h : Env.WellFormedAndLive Γ Ω) (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out) :
    ∀ {π π' : BC.Path} {ℓ : LoanId}
      {α α' : Lifetime} {v v' : Value},
      EnvRead (Ω.update i out) π (.shrLoan ℓ α v) →
      EnvRead (Ω.update i out) π' (.shrLoan ℓ α' v') →
      π' = π := by
  intro π π' ℓ α α' v v' hr hr'
  obtain ⟨p, Q⟩ := π
  obtain ⟨p', Q'⟩ := π'
  cases hr with
  | base hp hread =>
    cases hr' with
    | base hp' hread' =>
      by_cases hpi : p = i
      · subst p
        have huniq' : Value.SharedLoanUnique out := hsub.sharedLoanUnique
          (h.root_sharedLoanUnique hlook)
          (EnvRead.base (π := ⟨i, []⟩) hlook
            (Read.base rfl rfl)).loanSet_subset
        rw [Env.lookup_update_self hlook] at hp
        injection hp with hout
        subst out
        by_cases hp'i : p' = i
        · subst p'
          rw [Env.lookup_update_self hlook] at hp'
          injection hp' with hout
          subst hout
          have hQ : Q' = Q := huniq' hread hread'
          subst Q'
          rfl
        · rw [Env.lookup_update_ne (fun heq => hp'i heq.symm)] at hp'
          rcases hsub.sharedLoanOriginOrFresh hread with
            ⟨Q₀, γ, w, hread₀⟩ | hfresh
          · have hold := h.slUnique
              (EnvRead.base (π := ⟨i, Q₀⟩) hlook hread₀)
              (EnvRead.base (π := ⟨p', Q'⟩) hp' hread')
            cases hold
            exact (hp'i rfl).elim
          · exact (hfresh
              ((EnvRead.base hp' hread').loanSet_subset
                (by simp [Value.loanSet, Value.loans]))).elim
      · rw [Env.lookup_update_ne (fun heq => hpi heq.symm)] at hp
        by_cases hp'i : p' = i
        · subst p'
          rw [Env.lookup_update_self hlook] at hp'
          injection hp' with hout
          subst out
          rcases hsub.sharedLoanOriginOrFresh hread' with
            ⟨Q₀, γ, w, hread₀⟩ | hfresh
          · have hold := h.slUnique
              (EnvRead.base (π := ⟨p, Q⟩) hp hread)
              (EnvRead.base (π := ⟨i, Q₀⟩) hlook hread₀)
            cases hold
            exact (hpi rfl).elim
          · exact (hfresh
              ((EnvRead.base hp hread).loanSet_subset
                (by simp [Value.loanSet, Value.loans]))).elim
        · rw [Env.lookup_update_ne (fun heq => hp'i heq.symm)] at hp'
          exact h.slUnique (EnvRead.base hp hread)
            (EnvRead.base hp' hread')

theorem Env.VmlLinked.update_subtype {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out : Value}
    (h : Env.VmlLinked Γ Ω)
    (hlook : Ω.lookup i = some v₀)
    (hout : out.VmlLinked Γ) :
    Env.VmlLinked Γ (Ω.update i out) := by
  intro π α_s α v τ_s τ_f hread
  obtain ⟨p, Q⟩ := π
  cases hread with
  | base hp hr =>
    by_cases hpi : p = i
    · subst p
      rw [Env.lookup_update_self hlook] at hp
      injection hp with heq
      subst out
      exact hout hr
    · rw [Env.lookup_update_ne (fun heq => hpi heq.symm)] at hp
      exact h (EnvRead.base hp hr)

theorem Env.VmlTyped.update_subtype {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out : Value}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (h : Env.VmlTyped Γ Ω)
    (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    (hout : out.VmlTyped Γ (Ω.update i out)) :
    Env.VmlTyped Γ (Ω.update i out) := by
  -- TEMPORARY BLOCKER: unchanged reads provide `HasType (Γ.kill α) Ω`; transport to
  -- `Ω.update i out` requires killed-context environment preservation.
  sorry
/-
  intro π α_s α v τ_s τ_f hread
  obtain ⟨p, Q⟩ := π
  cases hread with
  | base hp hr =>
    by_cases hpi : p = i
    · subst p
      rw [Env.lookup_update_self hlook] at hp
      injection hp with heq
      subst out
      exact hout hr
    · rw [Env.lookup_update_ne (fun heq => hpi heq.symm)] at hp
      exact h (EnvRead.base hp hr)
-/

theorem Env.WellFormedAndLive.update_subtype_borrowPromiseCompat
    {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {v₀ out : Value}
    (h : Env.WellFormedAndLive Γ Ω)
    (hlook : Ω.lookup i = some v₀)
    (hwt : Value.WellFormed Γ (Ω.update i out) out) :
    ∀ {π : BC.Path} {ℓ : LoanId} {β : Lifetime}
      {τ_p : BC.Value} {v_c : Value},
      EnvRead (Ω.update i out) π (.mutBorrow ℓ β τ_p v_c) →
      ∃ τ_c, ToBC v_c τ_c ∧ BC.Compat τ_p τ_c := by
  intro π ℓ β τ_p v_c hread
  obtain ⟨p, Q⟩ := π
  cases hread with
  | base hp hr =>
    by_cases hpi : p = i
    · subst p
      rw [Env.lookup_update_self hlook] at hp
      injection hp with heq
      subst out
      have hwtb := Value.WellFormed.read hwt hr
      obtain ⟨τ_c, hty, hc, hinner⟩ :=
        Value.WellFormed.mutBorrow_info hwtb
      cases hty with
      | intro hsub hto =>
          have hcompat := hsub.toBCCompatible
          rw [hto.toBC_eq] at hcompat
          exact ⟨v_c.toBC, ToBC.total v_c,
            BC.Compat.symm (BC.Compat.trans hcompat hc)⟩
    · rw [Env.lookup_update_ne (fun heq => hpi heq.symm)] at hp
      exact h.borrowPromiseCompat (EnvRead.base hp hr)

theorem Env.WellFormedAndLive.update_subtype_relatedMutb
    {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {v₀ out : Value}
    (h : Env.WellFormedAndLive Γ Ω)
    (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    (hal_out : Value.AllLive Γ out)
    (hmut_out : out.MutLoanLinked Γ)
    {π_l π_b : BC.Path} {ℓ : LoanId}
    {α_s α β : Lifetime} {τ_s τ_f τ_p τ_c : BC.Value}
    {v_c : Value}
    (hloan : EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f))
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ β τ_p v_c))
    (hto_c : ToBC v_c τ_c)
    (hdisj : BC.Path.Disjoint π_l π_b)
    (hrel : relatedMutb Γ α_s α τ_s τ_f β τ_p τ_c) :
    ∃ π'_l π'_b α' β' τ'_s τ'_f τ'_p τ'_c v'_c,
      EnvRead (Ω.update i out) π'_l
        (.mutLoan ℓ α_s α' τ'_s τ'_f) ∧
      EnvRead (Ω.update i out) π'_b
        (.mutBorrow ℓ β' τ'_p v'_c) ∧
      ToBC v'_c τ'_c ∧
      BC.Path.Disjoint π'_l π'_b ∧
      relatedMutb Γ α_s α' τ'_s τ'_f β' τ'_p τ'_c := by
  -- TEMPORARY BLOCKER: matching-loan future contracts now live in `Γ.kill α`; the
  -- origin/target link interfaces currently return outer-context evidence.
  sorry
/-
  obtain ⟨π'_l, α', τ'_s, τ'_f, hloan', hpos_l,
      hα, heq, hfuture⟩ :=
    EnvRead.update_subtype_mutLoan_target hlook hsub hloan
  obtain ⟨π'_b, β', τ'_p, v'_c, hborrow', hpos_b,
      hβ, hp, Λ', hcur⟩ :=
    EnvRead.update_subtype_mutBorrow_target hlook hsub hborrow
  let τ'_c := v'_c.toBC
  have hto'_c : ToBC v'_c τ'_c := ToBC.total v'_c
  have hcur_bc : BC.Compat τ_c τ'_c := by
    simpa [τ'_c, hto_c.toBC_eq] using hcur.toBCCompatible
  have hshape : τ'_c.shape = τ_c.shape :=
    (BC.Compat_iff_shape.mp hcur_bc).symm
  have hlive_b : BC.LftLive Γ β' := by
    obtain ⟨p, Q⟩ := π'_b
    cases hborrow' with
    | base hlook' hr =>
      by_cases hpi : p = i
      · subst p
        rw [Env.lookup_update_self hlook] at hlook'
        injection hlook' with hout
        subst out
        exact (Value.AllLive.read hal_out hr).1
      · rw [Env.lookup_update_ne (fun heq => hpi heq.symm)] at hlook'
        exact (h.allLive_of_envRead (EnvRead.base hlook' hr)).1
  obtain ⟨htarget, hshared⟩ :
      BC.Subtype Γ τ'_s τ'_f ∧
      BC.SharedSubtype Γ τ'_s τ'_f := by
    obtain ⟨p, Q⟩ := π'_l
    cases hloan' with
    | base hlook' hr =>
      by_cases hpi : p = i
      · subst p
        rw [Env.lookup_update_self hlook] at hlook'
        injection hlook' with hout
        subst out
        exact (hmut_out hr).2
      · rw [Env.lookup_update_ne (fun heq => hpi heq.symm)] at hlook'
        exact (h.mutLoanLinked_of_envRead
          (EnvRead.base hlook' hr)) (Read.base rfl rfl) |>.2
  have hdisj' : BC.Path.Disjoint π'_l π'_b := by
    by_cases hsame : π_l.pos = π_b.pos
    · obtain ⟨p_l, Q_l⟩ := π_l
      obtain ⟨p_b, Q_b⟩ := π_b
      simp only at hsame
      subst p_b
      cases hloan with
      | base hlook_l hread_l =>
        cases hborrow with
        | base hlook_b hread_b =>
          have hlocal : BC.PathElems.Disjoint Q_l Q_b :=
            ⟨fun hp => hdisj.1 ⟨rfl, hp⟩,
              fun hp => hdisj.2 ⟨rfl, hp⟩⟩
          by_cases hpi : p_l = i
          · subst p_l
            rw [hlook] at hlook_l hlook_b
            injection hlook_l with hv_l
            injection hlook_b with hv_b
            subst v₀
            subst hv_b
            obtain ⟨Q_l₂, Q_b₂, α_s₂, α₂, β₂,
                σ_s, σ_f, σ_p, σ_c, w_c,
                hloan₂, hborrow₂, hto₂, hdisj₂, hrel₂⟩ :=
              hsub.relatedMutbTarget hal_out hmut_out
                hread_l hread_b hto_c hlocal hrel
            have hloan₂E : EnvRead (Ω.update i out) ⟨i, Q_l₂⟩
                (.mutLoan ℓ α_s₂ α₂ σ_s σ_f) :=
              EnvRead.base (Env.lookup_update_self hlook) hloan₂
            have hborrow₂E : EnvRead (Ω.update i out) ⟨i, Q_b₂⟩
                (.mutBorrow ℓ β₂ σ_p w_c) :=
              EnvRead.base (Env.lookup_update_self hlook) hborrow₂
            have heql := h.update_subtype_mlUnique hlook hsub
              hloan' hloan₂E
            have heqb := h.update_subtype_mbUnique hlook hsub
              hborrow' hborrow₂E
            rw [← heql, ← heqb]
            exact ⟨fun hp => hdisj₂.1 hp.2,
              fun hp => hdisj₂.2 hp.2⟩
          · obtain ⟨q_l, R_l⟩ := π'_l
            obtain ⟨q_b, R_b⟩ := π'_b
            simp only at hpos_l hpos_b
            subst q_l
            subst q_b
            have hloanOld : EnvRead Ω ⟨p_l, R_l⟩
                (.mutLoan ℓ α_s α' τ'_s τ'_f) := by
              cases hloan' with
              | base hlook' hr =>
                  rw [Env.lookup_update_ne
                    (fun heq => hpi heq.symm)] at hlook'
                  exact EnvRead.base hlook' hr
            have hborrowOld : EnvRead Ω ⟨p_l, R_b⟩
                (.mutBorrow ℓ β' τ'_p v'_c) := by
              cases hborrow' with
              | base hlook' hr =>
                  rw [Env.lookup_update_ne
                    (fun heq => hpi heq.symm)] at hlook'
                  exact EnvRead.base hlook' hr
            have heql := h.mlUnique
              (EnvRead.base hlook_l hread_l) hloanOld
            have heqb := h.mbUnique
              (EnvRead.base hlook_b hread_b) hborrowOld
            rw [heql, heqb]
            exact hdisj
    · obtain ⟨q_l, R_l⟩ := π'_l
      obtain ⟨q_b, R_b⟩ := π'_b
      simp only at hpos_l hpos_b
      have hne : q_l ≠ q_b := by
        intro heq
        apply hsame
        rw [← hpos_l, ← hpos_b, heq]
      exact ⟨fun hp => hne hp.1,
        fun hp => hne hp.1.symm⟩
  exact ⟨π'_l, π'_b, α', β', τ'_s, τ'_f, τ'_p,
    τ'_c, v'_c, hloan', hborrow', hto'_c, hdisj',
    hrel.transport hα heq htarget hfuture hshared
      hβ hp hshape hlive_b⟩
-/

theorem Env.SimInvariant.updateSubtypeNamed {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {b : TypedBinder} {v₀ out : Value}
    {x : String}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hget : Ω.bindings[i]? = some (b, v₀))
    (hb : b.binder = .named x)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    (hal_out : Value.AllLive Γ out)
    (hwt_out : Value.WellFormed Γ Ω out)
    (hlink_out : out.VmlLinked Γ)
    (hvml_out : out.VmlTyped Γ Ω)
    (hmut_out : out.MutLoanLinked Γ) :
    Env.SimInvariant Γ [] (Ω.update i out) := by
  -- MIGRATION: composes the context-sensitive write-preservation obligations
  -- for VML typing, related mutable loans, and acyclicity.
  sorry
/-
  obtain ⟨⟨hwf, hlink, hvml, hpartial, hanon⟩, hacyc⟩ := hinv
  change Env.WellFormedAndLive Γ Ω at hwf
  change Env.VmlLinked Γ Ω at hlink
  change Env.VmlTyped Γ Ω at hvml
  change Env.BorrowAcyclic Ω at hacyc
  have hlook : Ω.lookup i = some v₀ := by
    unfold Env.lookup
    rw [hget]
    rfl
  have hmlUnique : ∀ {π π' : BC.Path} {ℓ : LoanId}
      {α_s α α'_s α' : Lifetime}
      {τ_s τ_f τ'_s τ'_f : BC.Value},
      EnvRead (Ω.update i out) π (.mutLoan ℓ α_s α τ_s τ_f) →
      EnvRead (Ω.update i out) π' (.mutLoan ℓ α'_s α' τ'_s τ'_f) →
      π' = π :=
    hwf.update_subtype_mlUnique hlook hsub
  have hmbUnique : ∀ {π π' : BC.Path} {ℓ : LoanId}
      {β β' : Lifetime} {τ_p τ'_p : BC.Value} {v v' : Value},
      EnvRead (Ω.update i out) π (.mutBorrow ℓ β τ_p v) →
      EnvRead (Ω.update i out) π' (.mutBorrow ℓ β' τ'_p v') →
      π' = π :=
    hwf.update_subtype_mbUnique hlook hsub
  have hslUnique : ∀ {π π' : BC.Path} {ℓ : LoanId}
      {α α' : Lifetime} {v v' : Value},
      EnvRead (Ω.update i out) π (.shrLoan ℓ α v) →
      EnvRead (Ω.update i out) π' (.shrLoan ℓ α' v') →
      π' = π :=
    hwf.update_subtype_slUnique hlook hsub
  have hsep₀ : v₀.SharedSeparated := by
    intro Q_l Q_b k α β u P σ hloan hborrow
    obtain ⟨π_l, π', γ, u_l, u', hread_l, hdisj,
        hγ, hpe, hrel⟩ :=
      hwf.sbToSl (EnvRead.base (π := ⟨i, Q_b⟩) hlook hborrow)
    have hread_l₀ : EnvRead Ω ⟨i, Q_l⟩ (.shrLoan k α u) :=
      EnvRead.base hlook hloan
    have heq := hwf.slUnique hread_l hread_l₀
    rw [← heq] at hdisj
    exact ⟨fun hp => hdisj.1 ⟨rfl, hp⟩,
      fun hp => hdisj.2 ⟨rfl, hp⟩⟩
  have hids₀ : v₀.SharedBorrowIdsIn Ω.loanSet := by
    intro Q k P α σ hborrow
    obtain ⟨π_l, π', γ, u_l, u', hread_l, hdisj,
        hγ, hpe, hrel⟩ :=
      hwf.sbToSl (EnvRead.base (π := ⟨i, Q⟩) hlook hborrow)
    exact hread_l.loanSet_subset
      (by simp [Value.loanSet, Value.loans])
  have hsep_out : out.SharedSeparated :=
    hsub.sharedSeparated hsep₀ hids₀
  have hwf' : Env.WellFormedAndLive Γ (Ω.update i out) := by
    refine {
      lftWf := hwf.lftWf
      bindingsWf := update_forall hget
        (fun p hp =>
          (hwf.bindingsWf p hp).update_subtype hlook hsub)
        (hwt_out.update_subtype hlook hsub)
      mlToMb := ?_
      mbToMl := ?_
      borrowPromiseCompat :=
        hwf.update_subtype_borrowPromiseCompat hlook
          (hwt_out.update_subtype hlook hsub)
      allLive := update_forall hget hwf.allLive hal_out
      mlUnique := hmlUnique
      mbUnique := hmbUnique
      slUnique := hslUnique
      sbToSl := ?_
    }
    · intro π_l ℓ α_s α τ_s τ_f hloan
      obtain ⟨π₀_l, β, σ_s, σ_f, hloan₀, hβ, heq,
          hfuture⟩ :=
        EnvRead.update_subtype_mutLoan_origin hlook hsub hloan
      obtain ⟨π₀_b, γ, τ_p, v_c, τ_c, hborrow₀,
          hto_c, hdisj₀, hrel₀⟩ := hwf.mlToMb hloan₀
      obtain ⟨π'_l, π'_b, α', γ', τ'_s, τ'_f,
          τ'_p, τ'_c, v'_c, hloan', hborrow', hto'_c,
          hdisj', hrel'⟩ :=
        hwf.update_subtype_relatedMutb hlook hsub hal_out hmut_out
          hloan₀ hborrow₀ hto_c hdisj₀ hrel₀
      have heq_l := hmlUnique hloan hloan'
      rw [heq_l] at hloan'
      have hvalue := EnvRead.det hloan hloan'
      injection hvalue with _ _ hα hτs hτf
      subst α'
      subst τ'_s
      subst τ'_f
      rw [heq_l] at hdisj'
      exact ⟨π'_b, γ', τ'_p, v'_c, τ'_c,
        hborrow', hto'_c, hdisj', hrel'⟩
    · intro π_b ℓ β τ_p v_c hborrow
      obtain ⟨π₀_b, γ, σ_p, w_c, hborrow₀, hγ, hp,
          Λ, hcur⟩ :=
        EnvRead.update_subtype_mutBorrow_origin hlook hsub hborrow
      obtain ⟨π₀_l, α_s, α, τ_s, τ_f, τ_c, hloan₀,
          hto_c, hdisj₀, hrel₀⟩ := hwf.mbToMl hborrow₀
      obtain ⟨π'_l, π'_b, α', γ', τ'_s, τ'_f,
          τ'_p, τ'_c, v'_c, hloan', hborrow', hto'_c,
          hdisj', hrel'⟩ :=
        hwf.update_subtype_relatedMutb hlook hsub hal_out hmut_out
          hloan₀ hborrow₀ hto_c hdisj₀ hrel₀
      have heq_b := hmbUnique hborrow hborrow'
      rw [heq_b] at hborrow'
      have hvalue := EnvRead.det hborrow hborrow'
      injection hvalue with _ hβ hτp hvc
      subst γ'
      subst τ'_p
      subst v'_c
      have htoeq := ToBC.det hto'_c (ToBC.total v_c)
      subst τ'_c
      rw [heq_b] at hdisj'
      exact ⟨π'_l, α_s, α', τ'_s, τ'_f, v_c.toBC,
        hloan', ToBC.total v_c, hdisj', hrel'⟩
    · intro π_b ℓ P β τ_b hborrow
      obtain ⟨π₀_b, α, τ₀, hborrow₀, hβα, hss⟩ :=
        sharedWrite_sharedBorrow_origin hlook hsub hborrow
      obtain ⟨π₀_l, π₀', γ, v_l, v_a, hloan₀,
          hdisj₀, hαγ, hpe₀, hrel₀⟩ := hwf.sbToSl hborrow₀
      obtain ⟨π_l, δ, v'_l, Λ_l, hloan, hγδ, hsub_l⟩ :=
        sharedWrite_sharedLoan_target hlook hsub hloan₀
      have hpeβ := hpe₀.deref_mono hβα
      obtain ⟨v'_a, π', Λ_a, hpe, hsub_a⟩ :=
        PlaceEval.sharedWrite_subtype hlook hsub hpeβ
          (Or.inr ⟨β, rfl⟩) hsub_l π_l
      have hrel : SharedSubtypeVT Γ (Ω.update i out) v'_a τ_b :=
        (((hrel₀.1.subtype hsub_a).sharedWrite hlook hsub).trans hss)
      have hdisj : BC.Path.Disjoint π_l π_b := by
        obtain ⟨p_l, Q_l⟩ := π_l
        obtain ⟨p_b, Q_b⟩ := π_b
        by_cases hp : p_l = p_b
        · subst p_b
          cases hloan with
          | base hlook_l hread_l =>
            cases hborrow with
            | base hlook_b hread_b =>
              by_cases hpi : p_l = i
              · subst p_l
                rw [Env.lookup_update_self hlook] at hlook_l hlook_b
                injection hlook_l with hout_l
                injection hlook_b with hout_b
                subst out
                subst hout_b
                have hd := hsep_out hread_l hread_b
                exact ⟨fun hpre => hd.1 hpre.2,
                  fun hpre => hd.2 hpre.2⟩
              · rw [Env.lookup_update_ne
                    (fun heq => hpi heq.symm)] at hlook_l hlook_b
                have hloanOld : EnvRead Ω ⟨p_l, Q_l⟩
                    (.shrLoan ℓ δ v'_l) :=
                  EnvRead.base hlook_l hread_l
                have hborrowOld : EnvRead Ω ⟨p_l, Q_b⟩
                    (.shrBorrow ℓ P β τ_b) :=
                  EnvRead.base hlook_b hread_b
                obtain ⟨π_old, π_a, ε, w_l, w_a,
                    hloanMatch, hdisjOld, hleOld, hpeOld, hrelOld⟩ :=
                  hwf.sbToSl hborrowOld
                have heq_l := hwf.slUnique hloanMatch hloanOld
                rw [← heq_l] at hdisjOld
                exact hdisjOld
        · exact ⟨fun hpre => hp hpre.1,
            fun hpre => hp hpre.1.symm⟩
      exact ⟨π_l, π', δ, v'_l, v'_a, hloan, hdisj,
        BC.LftLe.trans (BC.LftLe.trans hβα hαγ) hγδ,
        hpe, hrel, by
          exact BC.Compat.trans
            (BC.Compat.symm hsub_a.toBCCompatible)
            (BC.Compat.trans hrel₀.2 hss.toCompat)⟩
  exact ⟨⟨hwf',
    hlink.update_subtype hlook hlink_out,
    hvml.update_subtype hwf hlook hsub hvml_out,
    (by
      intro π v τ hread
      exact (hwf'.virtualBottomForgettable hread).toPartial),
    hanon.update_named hget hb⟩,
    hacyc.update_subtype hlook hsub⟩
-/

theorem Subtype.forall₂_refl {Γ : BC.LftCtx} (Ω : Env)
    (Λ : Finset LoanId) :
    ∀ bindings : List (TypedBinder × Value),
      List.Forall₂
        (fun p p' => p.1 = p'.1 ∧ Subtype Γ Ω Λ p.2 p'.2)
        bindings bindings
  | [] => .nil
  | _ :: ps =>
      .cons ⟨rfl, .refl rfl⟩ (Subtype.forall₂_refl Ω Λ ps)

theorem EnvSubtype.update {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {b : TypedBinder} {v out : Value}
    (hget : Ω.bindings[i]? = some (b, v))
    (hsub : Subtype Γ Ω Ω.loanSet v out) :
    EnvSubtype Γ Ω (Ω.update i out) := by
  have key : ∀ {bindings : List (TypedBinder × Value)}
      {i : Nat} {b : TypedBinder} {v out : Value}
      {Λ : Finset LoanId},
      bindings[i]? = some (b, v) →
      Subtype Γ Ω Λ v out →
      List.Forall₂
        (fun p p' => p.1 = p'.1 ∧ Subtype Γ Ω Λ p.2 p'.2)
        bindings (bindings.set i (b, out)) := by
    intro bindings
    induction bindings with
    | nil => intro i; simp
    | cons head tail ih =>
      intro i b v out Λ hget hsub
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst head
          simp only [List.set_cons_zero]
          exact .cons ⟨rfl, hsub⟩
            (Subtype.forall₂_refl Ω Λ tail)
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ]
          exact .cons ⟨rfl, .refl rfl⟩ (ih hget hsub)
  unfold EnvSubtype
  cases Ω with
  | mk bindings =>
    unfold Env.update
    simp only [hget]
    exact key hget hsub

theorem Env.update_prefix_head
    (pre tail : List (TypedBinder × Value))
    (b : TypedBinder) (v out : Value) :
    (⟨pre ++ (b, v) :: tail⟩ : Env).update pre.length out =
      ⟨pre ++ (b, out) :: tail⟩ := by
  unfold Env.update
  simp

private theorem retargetEnvAux {Γ : BC.LftCtx}
    (pre suffix : List (TypedBinder × Value))
    (targets : List (String × BC.Value))
    (hinv : Env.SimInvariant Γ []
      (⟨pre ++ suffix⟩ : Env))
    (hbc : List.Forall₂
      (fun p p' => p.1 = p'.1 ∧ BC.Subtype Γ p.2 p'.2)
      (bindingsToBC suffix) targets)
    (hall : ∀ p ∈ targets, BC.Value.AllLive Γ p.2) :
    ∃ Ω',
      Reorg Γ (⟨pre ++ suffix⟩ : Env) Γ Ω' ∧
      Env.SimInvariant Γ [] Ω' ∧
      Ω'.toBC.bindings = bindingsToBC pre ++ targets := by
  induction suffix generalizing pre targets with
  | nil =>
      simp only [bindingsToBC] at hbc
      cases hbc
      exact ⟨⟨pre⟩, by simpa using
          (Reorg.refl (Γ := Γ) (Ω := (⟨pre⟩ : Env))),
        by simpa using hinv, by simp [Env.toBC]⟩
  | cons head tail ih =>
      obtain ⟨b, v⟩ := head
      cases hb : b.binder with
      | anon =>
          have hinv' : Env.SimInvariant Γ []
              (⟨(pre ++ [(b, v)]) ++ tail⟩ : Env) := by
            simpa [List.append_assoc] using hinv
          have hbc' : List.Forall₂
              (fun p p' => p.1 = p'.1 ∧ BC.Subtype Γ p.2 p'.2)
              (bindingsToBC tail) targets := by
            simpa [bindingsToBC, hb] using hbc
          obtain ⟨Ω', hreorg, hinv'', hto⟩ :=
            ih (pre ++ [(b, v)]) targets hinv' hbc' hall
          exact ⟨Ω', by simpa [List.append_assoc] using hreorg,
            hinv'', by simpa [bindingsToBC, hb, List.append_assoc] using hto⟩
      | named x =>
          simp only [bindingsToBC, List.filterMap_cons, hb] at hbc
          change List.Forall₂ _
            ((x, v.toBC) :: bindingsToBC tail) targets at hbc
          cases hbc with
          | cons hhead htail =>
            rename_i target targets
            obtain ⟨x', τ'⟩ := target
            obtain ⟨hx, hsub_bc⟩ := hhead
            have hx' : x = x' := by simpa using hx
            subst x'
            have htarget_live : BC.Value.AllLive Γ τ' :=
              hall (x, τ') (by simp)
            let Ωcur : Env := ⟨pre ++ (b, v) :: tail⟩
            have hget : Ωcur.bindings[pre.length]? = some (b, v) := by
              simp [Ωcur]
            have hread : EnvRead Ωcur ⟨pre.length, []⟩ v :=
              EnvRead.base (by
                unfold Env.lookup
                rw [hget]
                rfl) (Read.base rfl rfl)
            have hwf : Env.WellFormedAndLive Γ Ωcur := by
              simpa [Ωcur] using hinv.1.1
            have hal_v : Value.AllLive Γ v := hwf.allLive_of_envRead hread
            have hwt_v : Value.WellFormed Γ Ωcur v :=
              hwf.wellTyped_of_envRead hread
            have hlink_v : v.VmlLinked Γ := by
              intro P α_s α w τ_s τ_f hr
              exact hinv.1.2.1 (hread.append hr)
            have hvml_v : v.VmlTyped Γ Ωcur :=
              Env.VmlTyped.value_of_envRead (Γ := Γ)
                hinv.1.2.2.1 hread
            have hmut_v : v.MutLoanLinked Γ :=
              hwf.mutLoanLinked_of_envRead hread
            have hborrow_v : v.MutBorrowLinked Γ Ωcur :=
              hwf.mutBorrowLinked_of_envRead hread
            obtain ⟨out, hsub, hto_out, hal_out, hwt_out,
                hlink_out, hvml_out, hmut_out⟩ :=
              BC.Subtype.retargetValue hwf.lftWf hsub_bc hwf hread
                (ToBC.total v) hal_v hwt_v hlink_v hvml_v hmut_v
                hborrow_v hread.loanSet_subset htarget_live
            have hinv_upd : Env.SimInvariant Γ []
                (Ωcur.update pre.length out) :=
              Env.SimInvariant.updateSubtypeNamed hinv hget hb hsub
                hal_out hwt_out hlink_out hvml_out hmut_out
            have henvSub : EnvSubtype Γ Ωcur
                (Ωcur.update pre.length out) :=
              EnvSubtype.update hget hsub
            have hstep : Reorg Γ Ωcur Γ
                (Ωcur.update pre.length out) :=
              Reorg.single (DirectReorg.subtype rfl henvSub
                hinv_upd.1.1.allLive)
            have hcurEq : Ωcur.update pre.length out =
                (⟨(pre ++ [(b, out)]) ++ tail⟩ : Env) := by
              rw [Env.update_prefix_head]
              simp [List.append_assoc]
            have hall_tail : ∀ p ∈ targets,
                BC.Value.AllLive Γ p.2 := by
              intro p hp
              exact hall p (by simp [hp])
            have hinv_tail : Env.SimInvariant Γ []
                (⟨(pre ++ [(b, out)]) ++ tail⟩ : Env) := by
              rw [← hcurEq]
              exact hinv_upd
            obtain ⟨Ω', hreorg, hinv', hto⟩ :=
              ih (pre ++ [(b, out)]) targets
                hinv_tail htail hall_tail
            have hstep' : Reorg Γ Ωcur Γ
                (⟨(pre ++ [(b, out)]) ++ tail⟩ : Env) := by
              rw [← hcurEq]
              exact hstep
            refine ⟨Ω', Reorg.trans (by simpa [Ωcur] using hstep')
              hreorg, hinv', ?_⟩
            rw [hto]
            simp [bindingsToBC, hb, hto_out.toBC_eq, List.append_assoc,
              List.filterMap_append]

theorem Env.SimInvariant.retarget {Γ : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hsub : BC.EnvSubtype Γ Ω.toBC Ω_r')
    (hall : BC.Env.AllLive Γ Ω_r') :
    ∃ Ω',
      Reorg Γ Ω Γ Ω' ∧
      Env.SimInvariant Γ [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  cases Ω with
  | mk bindings =>
    cases Ω_r' with
    | mk targets =>
      change List.Forall₂
        (fun p p' => p.1 = p'.1 ∧ BC.Subtype Γ p.2 p'.2)
        (bindingsToBC bindings) targets at hsub
      obtain ⟨Ω', hreorg, hinv', hto⟩ :=
        retargetEnvAux [] bindings targets (by simpa using hinv)
          hsub hall
      exact ⟨Ω', by simpa using hreorg, hinv',
        congrArg BC.Env.mk (by
          simpa [Env.toBC, bindingsToBC] using hto)⟩

end BorrowCheck.LLBCA
