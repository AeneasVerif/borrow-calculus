module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Instantiation
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForget
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem lftSubst_eq_lftArg (f_d : BC.FunDecl) (αs : List Lifetime) (α : Lifetime) :
    f_d.lftSubst αs α = f_d.binders.lftArg (αs.map some) α := by
  simp only [BC.FunDecl.lftSubst, BC.FunDecl.binders, BC.TypeDecl.lftArg,
    List.findIdx?_map, Function.comp_def]
  cases h : f_d.lifetimes.findIdx? (fun β => β = α) with
  | none => rfl
  | some i =>
      simp only [List.getElem?_map]
      cases αs[i]? with
      | none => rfl
      | some β => rfl

/-- The actual fresh substitution transports all semantic lifetime ordering
    and deadness, including unbound body names, into the frozen caller context. -/
theorem callee_context_morphism {D : BC.DeclCtx} {f_d : BC.FunDecl}
    {Γ : BC.LftCtx} {αs : List Lifetime} {τs : List BC.Ty} {Ω : Env}
    {σ : BC.RenSubst} (hwf : f_d.WellFormed D)
    (hσ : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α →
      αs[i]? = some (σ.applyLft α))
    (hconstraints : ∀ c ∈ f_d.lifetimeConstraints,
      BC.LftLe Γ (f_d.lftSubst αs c.shorter) (f_d.lftSubst αs c.longer))
    (hfresh : SubstFresh σ.applyLft f_d Γ αs τs Ω) :
    FrozenForget.LftMorphism (Option.map σ.applyLft)
      (f_d.lftCtx hwf.validLftCtx) Γ.freeze := by
  have hΓ : BC.Ctx.Le Γ Γ.freeze :=
    ⟨fun _ hc => .assum hc, fun _ hn => .dead rfl hn⟩
  have hdead : ∀ {β}, BC.LftDead (f_d.lftCtx hwf.validLftCtx) β →
      BC.LftDead Γ.freeze (Option.map σ.applyLft β) := by
    intro β hd
    cases hd with
    | @dead b hmem₀ hb =>
        subst hmem₀
        have hbound : b ∉ f_d.lifetimes := by
          simpa [BC.LftLive, BC.FunDecl.lftCtx] using hb
        exact .dead rfl (hfresh.2 b hbound).1
    | emptyDead hempty₀ =>
        subst hempty₀
        exact (.emptyDead rfl)
  have hsubst : ∀ x ∈ f_d.lifetimes, f_d.lftSubst αs x = some (σ.applyLft x) := by
    intro x hx
    have hm := BC.TypeDecl.lftArg_map (T_d := f_d.binders) (αs := αs.map some)
      (f := Option.map BC.LftVar.free) rfl (α := x)
    rw [List.map_map] at hm
    have hfun : (Option.map BC.LftVar.free ∘ some : Lifetime → Option BC.LftVar) =
        fun α => some (BC.LftVar.free α) := rfl
    rw [hfun, lftArg_of_signature hwf.1 hσ hx] at hm
    rw [lftSubst_eq_lftArg]
    cases hc : f_d.binders.lftArg (αs.map some) x with
    | none =>
        rw [hc] at hm
        cases hm
    | some y =>
        rw [hc] at hm
        injection hm with hm
        injection hm with hm
        rw [hm]
  refine ⟨rfl, ?_, hdead⟩
  intro α β hle
  induction hle with
  | refl heq => exact .reflOld (congrArg _ heq)
  | @assum a b hc =>
      have hstored : (⟨a, b⟩ : BC.LftConstraint) ∈ f_d.lifetimeConstraints :=
        List.mem_toFinset.mp hc
      have hab := hwf.validLftCtx ⟨a, b⟩ hstored
      have horder := hconstraints ⟨a, b⟩ hstored
      rw [hsubst a hab.1, hsubst b hab.2] at horder
      exact hΓ.lftLe horder
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hdead hd)

/-- Every signature lifetime becomes frozen; duplicate actual arguments are
    allowed and no injectivity of the signature substitution is required. -/
theorem callee_frozen_lifetimes {D : BC.DeclCtx} {f_d : BC.FunDecl}
    {Γ : BC.LftCtx} {αs : List Lifetime} {σ : BC.RenSubst}
    (hwf : f_d.WellFormed D)
    (hσ : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α →
      αs[i]? = some (σ.applyLft α))
    (hαs : ∀ α ∈ αs, BC.LftLive Γ α) :
    ∀ α ∈ (f_d.lftCtx hwf.validLftCtx).frozen,
      σ.applyLft α ∈ Γ.freeze.frozen := by
  intro α hα
  have hbound : α ∈ f_d.lifetimes := List.mem_toFinset.mp hα
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hbound
  have hactual := hσ i f_d.lifetimes[i] (List.getElem?_eq_getElem hi)
  have hlive := hαs _ (List.mem_of_getElem? hactual)
  exact Finset.mem_union_left _ hlive

/-- The evaluated arguments have the actual total-substituted input types in
    the frozen caller context, not merely the declaration-substitution types. -/
theorem arguments_have_instantiated_types {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.RenSubst}
    {αs : List Lifetime} {τs : List BC.Ty} {m : Nat}
    {υs : Nat → Value} {υr : Nat → BC.Ty}
    (hD : D.WellFormed) (hwf : f_d.WellFormed D)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α →
      αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a →
      τs[j]? = some (σ.applyTy a))
    (hlenτ : τs.length = f_d.typeVars.length)
    (hargsWF : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (htypes : ∀ k < m, (υs k).toBC = υr k)
    (hargs : ∀ k < m, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
      BC.Subtype D Δ.toBC Γ ∅ (υr k) (τ.substFunDecl f_d αs τs)) :
    ∀ k < m, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
      HasType D Δ Γ.freeze ∅ (υs k) (τ.subst σ) := by
  have hΓ : BC.Ctx.Le Γ Γ.freeze :=
    ⟨fun _ hc => .assum hc, fun _ hn => .dead rfl hn⟩
  intro k hk x τ hget
  show BC.Subtype D Δ.toBC Γ.freeze ∅ (υs k).toBC (τ.subst σ)
  rw [htypes k hk]
  obtain ⟨hLE, hw₁, hw₂⟩ := subst_layoutEquivalent_substFunDecl_of_signature hD hwf hσlft hσty
    hlenτ hargsWF (List.mem_append_left _ (List.mem_map.mpr
      ⟨(x, τ), List.mem_of_getElem? hget, rfl⟩))
  exact BC.SubtypeM.trans ((hargs k hk x τ hget).mono hΓ)
    (hLE.subtypeRecCS hD .regular Δ.toBC Γ.freeze ∅ hw₁.closed hw₂.closed hw₁.toL hw₂.toL).2

end BorrowCheck.LLBCA.Call

end
