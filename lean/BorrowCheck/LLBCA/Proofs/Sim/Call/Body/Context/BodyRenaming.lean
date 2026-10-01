module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Reorganization.BodyReorganization
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.SubstitutionLifetimes

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private noncomputable def liftMap {A B : Type*} (S : Set A) (f : A → B)
    (g : A → A) (b : B) : B := by
  classical
  exact if h : ∃ a ∈ S, f a = b then f (g h.choose) else b

private theorem liftMap_image {A B : Type*} {S : Set A} {f : A → B} {g : A → A}
    (hf : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) {a : A} (ha : a ∈ S) :
    liftMap S f g (f a) = f (g a) := by
  have hx : ∃ b ∈ S, f b = f a := ⟨a, ha, rfl⟩
  have he : hx.choose = a := hf _ hx.choose_spec.1 a ha hx.choose_spec.2
  simp only [liftMap, dif_pos hx, he]

private theorem liftMap_fixed {A B : Type*} {S : Set A} {f : A → B} {g : A → A}
    {b : B} (h : ¬ ∃ a ∈ S, f a = b) : liftMap S f g b = b := by
  simp only [liftMap, dif_neg h]

private theorem liftMap_injective {A B : Type*} {S : Set A} {f : A → B} {g : A → A}
    (hf : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    (hg : Function.Injective g) (hS : ∀ a ∈ S, g a ∈ S) :
    Function.Injective (liftMap S f g) := by
  classical
  intro x y he
  by_cases hx : ∃ a ∈ S, f a = x
  · obtain ⟨a, ha, rfl⟩ := hx
    by_cases hy : ∃ b ∈ S, f b = y
    · obtain ⟨b, hb, rfl⟩ := hy
      rw [liftMap_image hf ha, liftMap_image hf hb] at he
      exact congrArg f (hg (hf _ (hS a ha) _ (hS b hb) he))
    · rw [liftMap_image hf ha, liftMap_fixed hy] at he
      exact (hy ⟨g a, hS a ha, he⟩).elim
  · by_cases hy : ∃ b ∈ S, f b = y
    · obtain ⟨b, hb, rfl⟩ := hy
      rw [liftMap_fixed hx, liftMap_image hf hb] at he
      exact (hx ⟨g b, hS b hb, he.symm⟩).elim
    · simpa only [liftMap_fixed hx, liftMap_fixed hy] using he

/-- Lift a source renaming only on the off-signature image. Signature aliases
and every caller/type-argument/retained-environment lifetime remain fixed. -/
theorem exists_renaming_lift {Γ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {Ω : Env} {ρ : Lifetime → Lifetime}
    (hσ : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hfresh : SubstFresh σ f_d Γ αs τs Ω) (hinj : Function.Injective ρ)
    (hfixed : ∀ α ∈ f_d.lifetimes, ρ α = α) :
    ∃ ρ' : Lifetime → Lifetime,
      Function.Injective ρ' ∧
      (∀ α, ρ' (σ.applyLft α) = σ.applyLft (ρ α)) ∧
      (∀ α ∈ Γ.live, ρ' α = α) ∧
      (∀ τ ∈ τs, ∀ α ∈ τ.allLifetimes, ρ' α = α) ∧
      (∀ α ∈ Ω.lifetimeSet, ρ' α = α) := by
  let S : Set Lifetime := {α | α ∉ f_d.lifetimes}
  have hσinj : ∀ a ∈ S, ∀ b ∈ S, σ.applyLft a = σ.applyLft b → a = b :=
    fun a ha b hb he => hfresh.1 a b ha hb he
  have hS : ∀ a ∈ S, ρ a ∈ S := by
    intro a ha hb
    have he : ρ a = a := hinj (hfixed (ρ a) hb)
    exact ha (he ▸ hb)
  refine ⟨liftMap S σ.applyLft ρ, liftMap_injective hσinj hinj hS, ?_, ?_, ?_, ?_⟩
  · intro α
    by_cases ha : α ∈ f_d.lifetimes
    · rw [hfixed α ha]
      apply liftMap_fixed
      intro ⟨β, hb, he⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      have harg := List.mem_of_getElem? (hσ i _ (List.getElem?_eq_getElem hi))
      exact (hfresh.2 β hb).2.1 (he.symm ▸ harg)
    · exact liftMap_image hσinj ha
  · intro α ha
    apply liftMap_fixed
    intro ⟨β, hb, he⟩
    exact (hfresh.2 β hb).1 (he.symm ▸ ha)
  · intro τ hτ α ha
    apply liftMap_fixed
    intro ⟨β, hb, he⟩
    exact (hfresh.2 β hb).2.2.1 τ hτ (he.symm ▸ ha)
  · intro α ha
    apply liftMap_fixed
    intro ⟨β, hb, he⟩
    exact (hfresh.2 β hb).2.2.2 (he.symm ▸ ha)

theorem liftContext_substLifetimes (Γ Ξ : BC.LftCtx)
    (σ ρ ρ' : Lifetime → Lifetime)
    (hcomm : ∀ α, ρ' (σ α) = σ (ρ α))
    (hfixed : ∀ α ∈ Γ.live, ρ' α = α) :
    BC.LftCtx.substLifetimes ρ' (liftContext Γ Ξ σ) =
      liftContext Γ (BC.LftCtx.substLifetimes ρ Ξ) σ := by
  have hl : Γ.live.image ρ' = Γ.live := by
    calc
      _ = Γ.live.image id := Finset.image_congr hfixed
      _ = Γ.live := by simp
  have hc : Γ.constraints.image (BC.LftConstraint.substLifetimes ρ') = Γ.constraints := by
    calc
      _ = Γ.constraints.image id := by
        apply Finset.image_congr
        intro c hc
        obtain ⟨α, β⟩ := c
        have hab := Γ.liveValid ⟨α, β⟩ hc
        simp only [BC.LftConstraint.substLifetimes, hfixed α hab.1, hfixed β hab.2, id_eq]
      _ = Γ.constraints := by simp
  have hcc : ∀ c : BC.LftConstraint,
      BC.LftConstraint.substLifetimes ρ' (BC.LftConstraint.substLifetimes σ c) =
        BC.LftConstraint.substLifetimes σ (BC.LftConstraint.substLifetimes ρ c) := by
    intro ⟨α, β⟩
    simp only [BC.LftConstraint.substLifetimes, hcomm]
  apply BC.LftCtx.ext
  · change (Γ.live ∪ Ξ.live.image σ).image ρ' = Γ.live ∪ (Ξ.live.image ρ).image σ
    simp only [Finset.image_union, hl, Finset.image_image, Function.comp_def, hcomm]
  · change (Γ.live ∪ Ξ.frozen.image σ).image ρ' = Γ.live ∪ (Ξ.frozen.image ρ).image σ
    simp only [Finset.image_union, hl, Finset.image_image, Function.comp_def, hcomm]
  · change (Γ.constraints ∪ Ξ.constraints.image (BC.LftConstraint.substLifetimes σ)).image
        (BC.LftConstraint.substLifetimes ρ') =
      Γ.constraints ∪ (Ξ.constraints.image (BC.LftConstraint.substLifetimes ρ)).image
        (BC.LftConstraint.substLifetimes σ)
    simp only [Finset.image_union, hc, Finset.image_image, Function.comp_def, hcc]

private theorem type_variables_fixed {f_d : BC.FunDecl} {σ : BC.Subst}
    {τs : List BC.Value} {ρ : Lifetime → Lifetime}
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hargs : ∀ τ ∈ τs, ∀ α ∈ τ.allLifetimes, ρ α = α) :
    ∀ a, (σ.applyTy a).substLifetimes ρ = σ.applyTy a := by
  intro a
  by_cases ha : a ∈ f_d.typeVars
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hm := List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi))
    exact substLifetimes_fixed _ (hargs _ hm)
  · rw [hfallback a ha]
    simp only [BC.Value.substLifetimes]

theorem substEnv_substLifetimes_comm {σ : BC.Subst} {ρ ρ' : Lifetime → Lifetime}
    (hcomm : ∀ α, ρ' (σ.applyLft α) = σ.applyLft (ρ α))
    (hvars : ∀ a, (σ.applyTy a).substLifetimes ρ' = σ.applyTy a) (Ω : BC.Env) :
    BC.Env.substLifetimes ρ' (substEnv σ Ω) =
      substEnv σ (BC.Env.substLifetimes ρ Ω) := by
  unfold BC.Env.substLifetimes substEnv
  apply congrArg BC.Env.mk
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro p hp
  exact congrArg (Prod.mk p.1) (substLifetimes_subst_comm hcomm hvars p.2)

/-- Globally injective source renaming is realized by a globally injective
target renaming, without requiring injectivity of signature instantiation. -/
theorem callee_reorg_substLifetimes {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {Ω_r : Env} {Ω : BC.Env}
    {ρ : Lifetime → Lifetime}
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs Ω_r)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hinj : Function.Injective ρ) (hfixed : ∀ α ∈ Ξ.frozen, ρ α = α) :
    BC.DirectReorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (liftContext Γ (BC.LftCtx.substLifetimes ρ Ξ) σ.applyLft)
      (substEnv σ (BC.Env.substLifetimes ρ Ω)) := by
  obtain ⟨ρ', hinj', hcomm, hcaller, hargs, hretained⟩ :=
    exists_renaming_lift hσlft hfresh hinj (fun α ha => hfixed α (hsig α ha))
  have hvars := type_variables_fixed hσty hfallback hargs
  refine .substLifetimes hinj' ?_
    (liftContext_substLifetimes Γ Ξ σ.applyLft ρ ρ' hcomm hcaller)
    (substEnv_substLifetimes_comm hcomm hvars Ω)
  intro α ha
  rcases Finset.mem_union.mp ha with ha | ha
  · exact hcaller α ha
  · obtain ⟨β, hb, rfl⟩ := Finset.mem_image.mp ha
    rw [hcomm β, hfixed β hb]

private theorem off_signature_image_unique {Γ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value} {Ω : Env}
    (hσ : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hfresh : SubstFresh σ f_d Γ αs τs Ω) {α β : Lifetime}
    (ha : α ∉ f_d.lifetimes) (he : σ.applyLft β = σ.applyLft α) : β = α := by
  by_cases hb : β ∈ f_d.lifetimes
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    have hm := List.mem_of_getElem? (hσ i _ (List.getElem?_eq_getElem hi))
    exact ((hfresh.2 α ha).2.1 (he ▸ hm)).elim
  · exact hfresh.1 β α hb ha he

/-- Collapsing a nonfrozen source name only changes its unique target image.
The destination may be a frozen signature image; no injectivity is imposed. -/
theorem callee_reorg_collapseLifetimes {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {Ω_r : Env} {Ω : BC.Env}
    {ρ : Lifetime → Lifetime} {α β : Lifetime}
    (hσlft : ∀ (i : Nat) γ, f_d.lifetimes[i]? = some γ → αs[i]? = some (σ.applyLft γ))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs Ω_r)
    (hsig : ∀ γ ∈ f_d.lifetimes, γ ∈ Ξ.frozen)
    (hmap : ρ α = β) (heq : BC.LftEq Ξ (some α) (some β))
    (hnot : α ∉ Ξ.frozen) (hfixed : ∀ γ ≠ α, ρ γ = γ) :
    BC.DirectReorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (liftContext Γ (BC.LftCtx.substLifetimes ρ Ξ) σ.applyLft)
      (substEnv σ (BC.Env.substLifetimes ρ Ω)) := by
  have ha : α ∉ f_d.lifetimes := fun h => hnot (hsig α h)
  let ρ' : Lifetime → Lifetime := fun γ => if γ = σ.applyLft α then σ.applyLft β else γ
  have hcomm : ∀ γ, ρ' (σ.applyLft γ) = σ.applyLft (ρ γ) := by
    intro γ
    by_cases hg : γ = α
    · subst γ
      simp only [ρ', if_pos rfl, hmap]
    · have hne : σ.applyLft γ ≠ σ.applyLft α :=
        fun he => hg (off_signature_image_unique hσlft hfresh ha he)
      simp only [ρ', if_neg hne, hfixed γ hg]
  have hcaller : ∀ γ ∈ Γ.live, ρ' γ = γ := by
    intro γ hg
    have hne : γ ≠ σ.applyLft α := fun he => (hfresh.2 α ha).1 (he ▸ hg)
    simp only [ρ', if_neg hne]
  have hargs : ∀ τ ∈ τs, ∀ γ ∈ τ.allLifetimes, ρ' γ = γ := by
    intro τ hτ γ hg
    have hne : γ ≠ σ.applyLft α := fun he => (hfresh.2 α ha).2.2.1 τ hτ (he ▸ hg)
    simp only [ρ', if_neg hne]
  have hnot' : σ.applyLft α ∉ (liftContext Γ Ξ σ.applyLft).frozen := by
    intro hf
    rcases Finset.mem_union.mp hf with hf | hf
    · exact (hfresh.2 α ha).1 hf
    · obtain ⟨γ, hg, he⟩ := Finset.mem_image.mp hf
      exact hnot ((off_signature_image_unique hσlft hfresh ha he) ▸ hg)
  have hm := liftContext_source_morphism hσlft hfresh
    (fun γ hg => Ξ.frozenLive (hsig γ hg))
  refine .collapseLifetimes (σ := ρ') (by simp only [ρ', if_pos rfl])
    ⟨hm.le heq.1, hm.le heq.2⟩ hnot' ?_
    (liftContext_substLifetimes Γ Ξ σ.applyLft ρ ρ' hcomm hcaller).symm
    (substEnv_substLifetimes_comm hcomm (type_variables_fixed hσty hfallback hargs) Ω).symm
  intro γ hg
  simp only [ρ', if_neg hg]

private theorem reorg_substEnv_lookup (σ : BC.Subst) (Ω : BC.Env) (i : Nat) :
    (substEnv σ Ω).lookup i = (Ω.lookup i).map (BC.Value.subst σ) := by
  simp only [substEnv, BC.Env.lookup, List.getElem?_map, Option.map_map, Function.comp_def]

private theorem reorg_substEnv_update (σ : BC.Subst) (Ω : BC.Env) (i : Nat) (τ : BC.Value) :
    substEnv σ (Ω.update i τ) = (substEnv σ Ω).update i (τ.subst σ) := by
  cases h : Ω.bindings[i]? with
  | none => simp [substEnv, BC.Env.update, List.getElem?_map, h]
  | some p =>
      obtain ⟨x, υ⟩ := p
      simp [substEnv, BC.Env.update, List.getElem?_map, h, List.map_set]

private theorem reorg_write_subst {σ : BC.Subst} {v new out : BC.Value} {P : BC.PathElems}
    (h : BC.Write v P new out) :
    BC.Write (v.subst σ) P (new.subst σ) (out.subst σ) := by
  induction h with
  | base hp ho => subst hp; subst ho; exact .base rfl rfl
  | derefBox hv hp ho hi ih =>
      subst_vars; simp only [BC.Value.subst]; exact .derefBox rfl rfl rfl ih
  | derefMutBorrow hv hp ho hi ih =>
      subst_vars; simp only [BC.Value.subst]; exact .derefMutBorrow rfl rfl rfl ih
  | derefShrBorrow hv hp ho hi ih =>
      subst_vars; simp only [BC.Value.subst]; exact .derefShrBorrow rfl rfl rfl ih
  | mutLoan hv hp ho hi ih =>
      subst_vars; simp only [BC.Value.subst]; exact .mutLoan rfl rfl rfl ih
  | shrLoan hv hp ho hi ih =>
      subst_vars; simp only [BC.Value.subst]; exact .shrLoan rfl rfl rfl ih
  | resLoan hv hp ho hi ih =>
      subst_vars; simp only [BC.Value.subst]; exact .resLoan rfl rfl rfl ih
  | fieldTuple hv hg hp ho hi ih =>
      subst_vars
      simp only [BC.Value.subst, List.map_set]
      exact .fieldTuple rfl (by simp only [List.getElem?_map, hg, Option.map_some]) rfl rfl ih
  | fieldCons hv hg hp ho hi ih =>
      subst_vars
      simp only [BC.Value.subst, List.map_set]
      exact .fieldCons rfl (by simp only [List.getElem?_map, hg, Option.map_some]) rfl rfl ih

private theorem reorg_envWrite_subst {σ : BC.Subst} {Ω Ω' : BC.Env}
    {π : BC.Path} {τ : BC.Value} (h : BC.EnvWrite Ω π τ Ω') :
    BC.EnvWrite (substEnv σ Ω) π (τ.subst σ) (substEnv σ Ω') := by
  cases h with
  | base hl hw he =>
      refine .base ?_ (reorg_write_subst hw) ?_
      · rw [reorg_substEnv_lookup, hl]
        rfl
      · rw [he, reorg_substEnv_update]

private theorem reorg_access_subst {σ : BC.Subst} {Ξ Γ : BC.LftCtx}
    {v out : BC.Value} {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hk : k = .mut ∨ k = .immut) (h : BC.Access Ξ v P k out Pi) :
    BC.Access Γ (v.subst σ) P k (out.subst σ) Pi := by
  induction h with
  | base hp ho hPi => subst_vars; exact .base rfl rfl rfl
  | derefBox hv hp hPi hi ih =>
      subst_vars; simp only [BC.Value.subst]; exact .derefBox rfl rfl rfl (ih hk)
  | derefMutBorrow hv hp hPi hcap hi ih =>
      subst_vars
      simp only [BC.Value.subst, Option.map_some]
      exact .derefMutBorrow rfl rfl rfl
        (hk.elim Or.inl (fun h => Or.inr (Or.inl h))) (ih hk)
  | derefSharedBorrow hv hp hPi hcap hi ih =>
      subst_vars
      simp only [BC.Value.subst, Option.map_some]
      refine .derefSharedBorrow rfl rfl rfl ?_ (ih hk)
      rcases hcap with he | ⟨α, he, hle⟩
      · exact .inl he
      · rcases hk with hk | hk
        · cases hk.symm.trans he
        · cases hk.symm.trans he
  | enterMutableLoan hv hd hp hPi hi ih =>
      subst_vars
      simp only [BC.Value.subst]
      exact .enterMutableLoan rfl (hm.dead hd) rfl rfl (ih hk)
  | enterSharedLoan hv hn hp hPi hi ih =>
      subst_vars; simp only [BC.Value.subst]
      exact .enterSharedLoan rfl hn rfl rfl (ih hk)
  | @enterReservedLoan v out p c f α β ps P ps' Pi k hv hl hcap hp hPi hi ih =>
      subst_vars
      simp only [BC.Value.subst]
      refine .enterReservedLoan rfl ?_
        (hk.elim Or.inl (fun h => Or.inr (Or.inl h))) rfl rfl (ih hk)
      cases α with
      | none => exact hl.elim
      | some α => exact hlive α hl
  | fieldTuple hv hg hp hPi hi ih =>
      subst_vars; simp only [BC.Value.subst]
      exact .fieldTuple rfl (by simp only [List.getElem?_map, hg, Option.map_some]) rfl rfl (ih hk)
  | fieldCons hv hg hp hPi hi ih =>
      subst_vars; simp only [BC.Value.subst]
      exact .fieldCons rfl (by simp only [List.getElem?_map, hg, Option.map_some]) rfl rfl (ih hk)

private theorem reorg_envAccess_subst {σ : BC.Subst} {Ξ Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {k : BC.Capa} {v : BC.Value} {π : BC.Path}
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (liftContext Γ Ξ σ.applyLft))
    (hk : k = .mut ∨ k = .immut) (h : BC.EnvAccess Ξ Ω p k v π) :
    BC.EnvAccess (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω) p k (v.subst σ) π := by
  cases h with
  | base hf hl ha hπ =>
      refine .base ?_ ?_ (reorg_access_subst hm
        (fun α hα => (liftContext_live Γ Ξ σ.applyLft _).mpr (.inr ⟨α, hα, rfl⟩)) hk ha) hπ
      · simpa only [substEnv, BC.Env.findVarPos, List.findIdx?_map, Function.comp_def] using hf
      · rw [reorg_substEnv_lookup, hl]
        rfl

/-- Source direct rules are transported by the actual CALL
substitution and its original argument premises. -/
theorem callee_directReorg {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ Ξ' : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {Ω_r : Env} {Ω Ω' : BC.Env}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs Ω_r)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (ha : ∀ p ∈ Ω.bindings, p.2.ArityOk D)
    (h : BC.DirectReorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    BC.DirectReorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (liftContext Γ Ξ' σ.applyLft) (substEnv σ Ω') := by
  have hm := liftContext_source_morphism hσlft hfresh
    (fun α ha => Ξ.frozenLive (hsig α ha))
  have htypes : ∀ a ∈ f_d.tyVarCtx.names, (σ.applyTy a).WellFormed D Δ := by
    intro a ha
    change a ∈ f_d.typeVars at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))
  cases h with
  | freshSymbolic hf ha hw hΓ =>
      /- TODO: See `BorrowCheck.LLBCA.Call.callee_directReorg_symbolic_counterexample`
      in `BorrowCheck/LLBCA/Proofs/Tests/SymbolicSeventeenthCounterexamples.lean`.
      A type argument introduces the chosen symbol in an unchanged binding;
      lifetime-only SubstFresh does not ensure target symbol freshness. -/
      sorry
  | addIfThenElseTrue hg ha hc hl' hw' hwrite hΓ =>
      subst Ξ'
      refine .addIfThenElseTrue
        (by simpa only [BC.Value.subst] using reorg_envAccess_subst hm (.inr rfl) hg)
        (reorg_envAccess_subst hm (.inl rfl) ha)
        (compat_subst hD hw'.arityOk hc.symm).symm
        (callee_allValid_subst hσty hfallback hl hl')
        (value_subst_wellFormed hD σ htypes hw') ?_ rfl
      simpa only [BC.Value.subst] using reorg_envWrite_subst (σ := σ) hwrite
  | addIfThenElseFalse hg ha hc hl' hw' hwrite hΓ =>
      subst Ξ'
      refine .addIfThenElseFalse
        (by simpa only [BC.Value.subst] using reorg_envAccess_subst hm (.inr rfl) hg)
        (reorg_envAccess_subst hm (.inl rfl) ha)
        (compat_subst hD hw'.arityOk hc.symm).symm
        (callee_allValid_subst hσty hfallback hl hl')
        (value_subst_wellFormed hD σ htypes hw') ?_ rfl
      simpa only [BC.Value.subst] using reorg_envWrite_subst (σ := σ) hwrite
  | subtype hΓ hs hv =>
      subst Ξ'
      exact callee_reorg_subtype hD hσlft hσty hfallback hfresh
        (fun α ha => Ξ.frozenLive (hsig α ha)) hw hl hf ha hs hv
  | equiv hle hge hΩ =>
      subst hΩ
      exact callee_reorg_equiv hσlft hfresh
        (fun α ha => Ξ.frozenLive (hsig α ha)) hle hge
  | freshLifetime hnew hΓ hΩ =>
      subst hΓ; subst hΩ
      exact callee_reorg_fresh hσlft hfresh
        (fun α ha => Ξ.frozenLive (hsig α ha)) hnew
  | addConstraint hα hβ hΓ hΩ =>
      subst hΓ; subst hΩ
      exact callee_reorg_addConstraint hα hβ
  | collapseLifetimes hmap heq hnot hfixed hΓ hΩ =>
      subst hΓ; subst hΩ
      exact callee_reorg_collapseLifetimes hσlft hσty hfallback hfresh hsig hmap heq hnot hfixed
  | substLifetimes hinj hfixed hΓ hΩ =>
      subst hΓ; subst hΩ
      exact callee_reorg_substLifetimes hσlft hσty hfallback hfresh hsig hinj hfixed
  | endLifetimes hgroup he hfinish hΓ =>
      subst hΓ
      exact callee_reorg_end hD hσlft hσty hfallback hfresh hsig hw hl heargs hf ha hgroup he hfinish

theorem typeVariables_rename_fixed {f_d : BC.FunDecl} {σ : BC.Subst}
    {τs : List BC.Value} {ρ : Lifetime → Lifetime}
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hargs : ∀ τ ∈ τs, ∀ α ∈ τ.allLifetimes, ρ α = α) :
    ∀ a, (σ.applyTy a).substLifetimes ρ = σ.applyTy a :=
  type_variables_fixed hσty hfallback hargs

theorem off_signature_subst_unique {Γ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value} {Ω : Env}
    (hσ : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hfresh : SubstFresh σ f_d Γ αs τs Ω) {α β : Lifetime}
    (ha : α ∉ f_d.lifetimes) (he : σ.applyLft β = σ.applyLft α) : β = α :=
  off_signature_image_unique hσ hfresh ha he

end BorrowCheck.LLBCA.Call

end
