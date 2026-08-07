import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Basic
import BorrowCheck.LLBCA.Proofs.Typing.HasTypeEndLifetimes

namespace BorrowCheck.LLBCA

theorem Value.EndLifetimes.exists
    (Alpha : Finset Lifetime) :
    ∀ v : Value, ∃ v', v.EndLifetimes Alpha v'
  | .lit l =>
      ⟨.lit l, by simp [Value.EndLifetimes]⟩
  | .pair v₀ v₁ => by
      obtain ⟨v'₀, h₀⟩ := Value.EndLifetimes.exists Alpha v₀
      obtain ⟨v'₁, h₁⟩ := Value.EndLifetimes.exists Alpha v₁
      exact ⟨.pair v'₀ v'₁, by
        simp [Value.EndLifetimes, h₀, h₁]⟩
  | .mutLoan ℓ α₀ α τ_f τs => by
      obtain ⟨τ'_f, hf⟩ :=
        BC.Value.existsEndLifetimes Alpha τ_f
      have key : ∀ xs : List BC.Value,
          ∃ ys, List.Forall₂
            (BC.Value.EndLifetimes Alpha) xs ys := by
        intro xs
        induction xs with
        | nil => exact ⟨[], .nil⟩
        | cons τ xs ih =>
            obtain ⟨τ', hτ⟩ :=
              BC.Value.existsEndLifetimes Alpha τ
            obtain ⟨ys, hys⟩ := ih
            exact ⟨τ' :: ys, .cons hτ hys⟩
      obtain ⟨τs', hs⟩ := key τs
      exact ⟨.mutLoan ℓ α₀ α τ'_f τs', by
        simp [Value.EndLifetimes, hf, hs]⟩
  | .mutBorrow ℓ α₀ α τ_p v => by
      obtain ⟨τ'_p, hp⟩ :=
        BC.Value.existsEndLifetimes Alpha τ_p
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists Alpha v
      exact ⟨.mutBorrow ℓ α₀ α τ'_p v', by
        simp [Value.EndLifetimes, hp, hv]⟩
  | .deadMutBorrow α τ_p τ_c inner => by
      obtain ⟨τ'_p, hp⟩ :=
        BC.Value.existsEndLifetimes Alpha τ_p
      obtain ⟨τ'_c, hc⟩ :=
        BC.Value.existsEndLifetimes Alpha τ_c
      cases inner with
      | none =>
          exact ⟨.deadMutBorrow α τ'_p τ'_c none, by
            simp [Value.EndLifetimes, hp, hc]⟩
      | some v =>
          obtain ⟨v', hv⟩ := Value.EndLifetimes.exists Alpha v
          exact ⟨.deadMutBorrow α τ'_p τ'_c (some v'), by
            simp [Value.EndLifetimes, hp, hc, hv]⟩
  | .virtualMutLoan α₀ α v τ_f τs => by
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists Alpha v
      obtain ⟨τ'_f, hf⟩ :=
        BC.Value.existsEndLifetimes Alpha τ_f
      have key : ∀ xs : List BC.Value,
          ∃ ys, List.Forall₂
            (BC.Value.EndLifetimes Alpha) xs ys := by
        intro xs
        induction xs with
        | nil => exact ⟨[], .nil⟩
        | cons τ xs ih =>
            obtain ⟨τ', hτ⟩ :=
              BC.Value.existsEndLifetimes Alpha τ
            obtain ⟨ys, hys⟩ := ih
            exact ⟨τ' :: ys, .cons hτ hys⟩
      obtain ⟨τs', hs⟩ := key τs
      exact ⟨.virtualMutLoan α₀ α v' τ'_f τs', by
        simp [Value.EndLifetimes, hv, hf, hs]⟩
  | .fakeMutLoan α v => by
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists Alpha v
      exact ⟨.fakeMutLoan α v', by
        simp [Value.EndLifetimes, hv]⟩
  | .shrLoan ℓ α v => by
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists Alpha v
      exact ⟨.shrLoan ℓ α v', by
        simp [Value.EndLifetimes, hv]⟩
  | .shrBorrow ℓ P α₀ τ₀ α τ => by
      obtain ⟨τ'₀, h₀⟩ :=
        BC.Value.existsEndLifetimes Alpha τ₀
      obtain ⟨τ', hτ⟩ :=
        BC.Value.existsEndLifetimes Alpha τ
      exact ⟨.shrBorrow ℓ P α₀ τ'₀ α τ', by
        simp [Value.EndLifetimes, h₀, hτ]⟩
  | .deadShrBorrow α τ inner => by
      obtain ⟨τ', hτ⟩ :=
        BC.Value.existsEndLifetimes Alpha τ
      cases inner with
      | none =>
          exact ⟨.deadShrBorrow α τ' none, by
            simp [Value.EndLifetimes, hτ]⟩
      | some v =>
          obtain ⟨v', hv⟩ := Value.EndLifetimes.exists Alpha v
          exact ⟨.deadShrBorrow α τ' (some v'), by
            simp [Value.EndLifetimes, hτ, hv]⟩
  | .box v => by
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists Alpha v
      exact ⟨.box v', by simp [Value.EndLifetimes, hv]⟩
  | .bot none τ =>
      ⟨.bot none τ, by simp [Value.EndLifetimes]⟩
  | .bot (some v) τ => by
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists Alpha v
      exact ⟨.bot (some v') τ, by
        simp [Value.EndLifetimes, hv]⟩
termination_by v => sizeOf v

private theorem List.EndLifetimes.liftLatest
    (Alpha : Finset Lifetime) :
    ∀ (τ_f : BC.Value) (τs : List BC.Value) (τ' : BC.Value),
      BC.Value.EndLifetimes Alpha
        (latestFuture τ_f τs) τ' →
      ∃ τ'_f τs',
        BC.Value.EndLifetimes Alpha τ_f τ'_f ∧
        List.Forall₂ (BC.Value.EndLifetimes Alpha) τs τs' ∧
        latestFuture τ'_f τs' = τ' := by
  intro τ_f τs
  induction τs generalizing τ_f with
  | nil =>
      intro τ' hend
      exact ⟨τ', [], hend, .nil, rfl⟩
  | cons τ τs ih =>
      intro τ' hend
      obtain ⟨τ'', τs', hτ, hs, hlatest⟩ :=
        ih τ τ' hend
      obtain ⟨τ'_f, hf⟩ :=
        BC.Value.existsEndLifetimes Alpha τ_f
      exact ⟨τ'_f, τ'' :: τs', hf, .cons hτ hs,
        hlatest⟩

theorem Value.endLifetimes_lift
    (Alpha : Finset Lifetime) :
    ∀ (v : Value) (τ' : BC.Value),
      v.noLifetimeFor Alpha →
      v.toBC.EndLifetimes Alpha τ' →
      ∃ v', v.EndLifetimes Alpha v' ∧ ToBC v' τ'
  | .lit lv, τ', hnone, hend => by
      cases lv with
      | bool b =>
          simp [Value.toBC, BC.Literal.Val.toType,
            BC.Literal.Val.ty, BC.Value.EndLifetimes] at hend
          subst τ'
          exact ⟨.lit (.bool b), by simp [Value.EndLifetimes],
            .lit rfl rfl⟩
      | u32 n =>
          simp [Value.toBC, BC.Literal.Val.toType,
            BC.Literal.Val.ty, BC.Value.EndLifetimes] at hend
          subst τ'
          exact ⟨.lit (.u32 n), by simp [Value.EndLifetimes],
            .lit rfl rfl⟩
      | i32 n =>
          simp [Value.toBC, BC.Literal.Val.toType,
            BC.Literal.Val.ty, BC.Value.EndLifetimes] at hend
          subst τ'
          exact ⟨.lit (.i32 n), by simp [Value.EndLifetimes],
            .lit rfl rfl⟩
  | .pair v₀ v₁, τ', hnone, hend => by
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend
      obtain ⟨τ'₀, τ'₁, rfl, h₀, h₁⟩ := hend
      obtain ⟨v'₀, hv₀, hto₀⟩ :=
        Value.endLifetimes_lift Alpha v₀ τ'₀ hnone.1 h₀
      obtain ⟨v'₁, hv₁, hto₁⟩ :=
        Value.endLifetimes_lift Alpha v₁ τ'₁ hnone.2 h₁
      exact ⟨.pair v'₀ v'₁, by
          simp [Value.EndLifetimes, hv₀, hv₁],
        .pair rfl rfl hto₀ hto₁⟩
  | .mutLoan ℓ α₀ α τ_f τs, τ', hnone, hend => by
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend
      have hα : ¬ BC.LftMem (some α) Alpha := by
        simpa [BC.LftMem] using hnone.2
      simp only [hα, ↓reduceIte] at hend
      obtain ⟨τ'_latest, rfl, hlatest⟩ := hend
      obtain ⟨τ'_f, τs', hf, hs, hlatest'⟩ :=
        List.EndLifetimes.liftLatest Alpha τ_f τs
          τ'_latest hlatest
      exact ⟨.mutLoan ℓ α₀ α τ'_f τs',
        by simp [Value.EndLifetimes, hf, hs],
        .mutLoan rfl (by simp [hlatest'])⟩
  | .mutBorrow ℓ α₀ α τ_p v, τ', hnone, hend => by
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend
      have hα : ¬ BC.LftMem α Alpha := hnone.2.1
      simp only [hα, ↓reduceIte] at hend
      obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := hend
      obtain ⟨v', hv, hto⟩ :=
        Value.endLifetimes_lift Alpha v τ'_c
          hnone.2.2 hc
      exact ⟨.mutBorrow ℓ α₀ α τ'_p v',
        by simp [Value.EndLifetimes, hp, hv],
        .mutBorrow rfl hto rfl⟩
  | .deadMutBorrow α τ_p τ_c inner, τ', hnone, hend => by
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend
      have hα : ¬ BC.LftMem α Alpha := by
        cases inner with
        | none => exact hnone
        | some v => exact hnone.1
      simp only [hα, ↓reduceIte] at hend
      obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := hend
      cases inner with
      | none =>
          exact ⟨.deadMutBorrow α τ'_p τ'_c none,
            by simp [Value.EndLifetimes, hp, hc],
            .deadMutBorrow rfl rfl⟩
      | some v =>
          obtain ⟨v', hv⟩ := Value.EndLifetimes.exists Alpha v
          exact ⟨.deadMutBorrow α τ'_p τ'_c (some v'),
            by simp [Value.EndLifetimes, hp, hc, hv],
            .deadMutBorrow rfl rfl⟩
  | .virtualMutLoan α₀ α v τ_f τs, τ', hnone, hend => by
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend
      have hα : ¬ BC.LftMem (some α) Alpha := hnone.2.1
      simp only [hα, ↓reduceIte] at hend
      obtain ⟨τ'_latest, rfl, hlatest⟩ := hend
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists Alpha v
      obtain ⟨τ'_f, τs', hf, hs, hlatest'⟩ :=
        List.EndLifetimes.liftLatest Alpha τ_f τs
          τ'_latest hlatest
      exact ⟨.virtualMutLoan α₀ α v' τ'_f τs',
        by simp [Value.EndLifetimes, hv, hf, hs],
        .virtualMutLoan rfl (by simp [hlatest'])⟩
  | .fakeMutLoan α v, τ', hnone, hend => by
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend
      simp only [hnone.1, ↓reduceIte] at hend
      obtain ⟨τ'_v, rfl, hv⟩ := hend
      obtain ⟨v', hendv, hto⟩ :=
        Value.endLifetimes_lift Alpha v τ'_v
          hnone.2 hv
      exact ⟨.fakeMutLoan α v',
        by simp [Value.EndLifetimes, hendv],
        .fakeMutLoan rfl hto rfl⟩
  | .shrLoan ℓ α v, τ', hnone, hend => by
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend
      simp only [hnone.1, ↓reduceIte] at hend
      obtain ⟨τ'_v, rfl, hv⟩ := hend
      obtain ⟨v', hendv, hto⟩ :=
        Value.endLifetimes_lift Alpha v τ'_v
          hnone.2 hv
      exact ⟨.shrLoan ℓ α v',
        by simp [Value.EndLifetimes, hendv],
        .shrLoan rfl hto rfl⟩
  | .shrBorrow ℓ P α₀ τ₀ α τ, τ', hnone, hend => by
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend
      simp only [hnone.2, ↓reduceIte] at hend
      obtain ⟨τ', rfl, hτ⟩ := hend
      obtain ⟨τ'₀, h₀⟩ :=
        BC.Value.existsEndLifetimes Alpha τ₀
      exact ⟨.shrBorrow ℓ P α₀ τ'₀ α τ',
        by simp [Value.EndLifetimes, h₀, hτ],
        .shrBorrow rfl rfl⟩
  | .deadShrBorrow α τ inner, τ', hnone, hend => by
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend
      have hα : ¬ BC.LftMem α Alpha := by
        cases inner with
        | none => exact hnone
        | some v => exact hnone.1
      simp only [hα, ↓reduceIte] at hend
      obtain ⟨τ', rfl, hτ⟩ := hend
      cases inner with
      | none =>
          exact ⟨.deadShrBorrow α τ' none,
            by simp [Value.EndLifetimes, hτ],
            .deadShrBorrow rfl rfl⟩
      | some v =>
          obtain ⟨v', hv⟩ := Value.EndLifetimes.exists Alpha v
          exact ⟨.deadShrBorrow α τ' (some v'),
            by simp [Value.EndLifetimes, hτ, hv],
            .deadShrBorrow rfl rfl⟩
  | .box v, τ', hnone, hend => by
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend
      obtain ⟨τ'_v, rfl, hv⟩ := hend
      obtain ⟨v', hendv, hto⟩ :=
        Value.endLifetimes_lift Alpha v τ'_v hnone hv
      exact ⟨.box v', by simp [Value.EndLifetimes, hendv],
        .box rfl hto rfl⟩
  | .bot none τ, τ', hnone, hend => by
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend
      subst τ'
      exact ⟨.bot none τ, by simp [Value.EndLifetimes],
        .bot rfl rfl⟩
  | .bot (some v) τ, τ', hnone, hend => by
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend
      subst τ'
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists Alpha v
      exact ⟨.bot (some v') τ,
        by simp [Value.EndLifetimes, hv],
        .bot rfl rfl⟩
termination_by v => sizeOf v

theorem Env.endLifetimes_lift
    {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hnone : Ω.noLifetimeFor Alpha)
    (hend : BC.Env.EndLifetimes Alpha Ω.toBC Ω'_r) :
    ∃ Ω', Env.EndLifetimes Alpha Ω Ω' ∧
      Ω'.toBC = Ω'_r := by
  cases Ω with
  | mk bindings =>
      cases Ω'_r with
      | mk bindings_r =>
        unfold Env.noLifetimeFor at hnone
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
                hnone (b, v) (by simp)
              have hps : ∀ p ∈ ps,
                  p.2.noLifetimeFor Alpha := by
                intro p hp
                exact hnone p (by simp [hp])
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
                        BC.Value.existsEndLifetimes Alpha ty
                      obtain ⟨v', hv'⟩ :=
                        Value.EndLifetimes.exists Alpha v
                      exact ⟨(⟨.anon, ty'⟩, v') :: bindings',
                        .cons ⟨rfl, hty, hv'⟩ hbindings,
                        by simpa [bindingsToBC] using hto⟩
                  | named x =>
                      change List.Forall₂ _
                        ((x, v.toBC) :: bindingsToBC ps)
                        bindings_r at hend
                      cases hend with
                      | cons hhead htail =>
                          rename_i p_r bindings_r'
                          obtain ⟨x', τ'⟩ := p_r
                          obtain ⟨hx, hvalue⟩ := hhead
                          have hx' : x = x' := by simpa using hx
                          subst x'
                          obtain ⟨v', hv', hto_v'⟩ :=
                            Value.endLifetimes_lift
                              Alpha v τ' hv hvalue
                          obtain ⟨ty', hty⟩ :=
                            BC.Value.existsEndLifetimes Alpha ty
                          obtain ⟨bindings', hbindings, hto⟩ :=
                            ih hps bindings_r' htail
                          exact
                            ⟨(⟨.named x, ty'⟩, v') :: bindings',
                              .cons ⟨rfl, hty, hv'⟩ hbindings,
                              by
                                simp only [bindingsToBC,
                                  List.filterMap_cons]
                                rw [hto_v'.toBC_eq]
                                exact congrArg
                                  (fun tail => (x, τ') :: tail) hto⟩
        obtain ⟨bindings', hbindings, hto⟩ := key
        exact ⟨⟨bindings'⟩, hbindings,
          congrArg BC.Env.mk hto⟩

end BorrowCheck.LLBCA
