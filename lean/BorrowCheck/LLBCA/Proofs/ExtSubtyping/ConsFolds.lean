/-
  BorrowCheck.LLBCA.Proofs.ExtSubtyping.ConsFolds — the fold stage of a factored extended
  subtyping step whose forget nodes neither hide nor reveal (`SpineFolds` with `W = false`).

  Such forget nodes are plain (`LLBCA.ExtForgettable.erase`) and sit at positions that no fold
  node rewrites, so they move into the plain stage: what remains are Cons-Adt folds under
  congruences (`SpineConsFolds`). The intermediate type is valid wherever the folded one is and
  the binders are live (`SpineConsFolds.allValid`). Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Factor
public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.BC.Proofs.OpenClose

@[expose] public section

namespace BorrowCheck.LLBCA

open BC

/-- Cons-Adt folds at spine positions, whose binders are pairwise disjoint lifetimes of the
    pool `H`, under congruences. -/
inductive SpineConsFolds (D : DeclCtx) : Finset Lifetime → BC.Value → BC.Value → Prop where
  | refl : ∀ {H : Finset Lifetime} {τ τ' : BC.Value},
      τ' = τ →
      SpineConsFolds D H τ τ'
  | box : ∀ {H : Finset Lifetime} {τ τ' a b : BC.Value},
      τ = .box a →
      τ' = .box b →
      SpineConsFolds D H a b →
      SpineConsFolds D H τ τ'
  | mutBorrow : ∀ {H : Finset Lifetime} {τ τ' a b τ_p : BC.Value} {β : Option Lifetime},
      τ = .mutBorrow β τ_p a →
      τ' = .mutBorrow β τ_p b →
      SpineConsFolds D H a b →
      SpineConsFolds D H τ τ'
  | resLoan : ∀ {H : Finset Lifetime} {τ τ' a b τ_p τ_f : BC.Value} {α β : Option Lifetime},
      τ = .resLoan α τ_p a β τ_f →
      τ' = .resLoan α τ_p b β τ_f →
      SpineConsFolds D H a b →
      SpineConsFolds D H τ τ'
  | ifThenElse : ∀ {H : Finset Lifetime} {τ τ' a₀ a₁ b₀ b₁ : BC.Value} {s : SymbolId},
      τ = .ifThenElse s a₀ a₁ →
      τ' = .ifThenElse s b₀ b₁ →
      SpineConsFolds D H a₀ b₀ →
      SpineConsFolds D H a₁ b₁ →
      SpineConsFolds D H τ τ'
  | tuple : ∀ {H : Finset Lifetime} {τ τ' : BC.Value} {as bs : List BC.Value}
      {Hs : List (Finset Lifetime)},
      τ = .tuple as →
      τ' = .tuple bs →
      (hlen : as.length = bs.length) →
      PoolSplit H Hs →
      (hlenH : Hs.length = as.length) →
      (∀ i (hi : i < as.length), SpineConsFolds D Hs[i] as[i] bs[i]) →
      SpineConsFolds D H τ τ'
  | cons : ∀ {H : Finset Lifetime} {τ τ' : BC.Value} {T : String} {n : Nat}
      {τs as bs : List BC.Value} {Hs : List (Finset Lifetime)},
      τ = .cons T n τs as →
      τ' = .cons T n τs bs →
      (hlen : as.length = bs.length) →
      PoolSplit H Hs →
      (hlenH : Hs.length = as.length) →
      (∀ k (hk : k < as.length), SpineConsFolds D Hs[k] as[k] bs[k]) →
      SpineConsFolds D H τ τ'
  /-- A Cons-Adt fold at the binders `γ⃗` of the pool. -/
  | consAdt : ∀ {H : Finset Lifetime} {τ τ' : BC.Value}
      {T : String} {T_d : TypeDecl} {n : Nat} {αs' : List (Option Lifetime)}
      {τs τs' υs τf : List BC.Value} {γs : List Lifetime} {Hs : List (Finset Lifetime)},
      τ = .cons T n τs υs →
      τ' = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      n < T_d.constructors.length →
      γs.length = (T_d.ctorExists n).length →
      γs.toFinset ⊆ H →
      γs.Nodup →
      T_d.fieldTypes n αs' τs' (γs.map some) = τf →
      υs.length = (T_d.ctor n).fields.length →
      PoolSplit (H \ γs.toFinset) Hs →
      (hlenH : Hs.length = υs.length) →
      (∀ k (hk : k < υs.length) (hk' : k < τf.length), SpineConsFolds D Hs[k] υs[k] τf[k]) →
      SpineConsFolds D H τ τ'

/-- Choosing the intermediate list of a congruence node. -/
private theorem exists_list {n : Nat} {P : (i : Nat) → i < n → BC.Value → Prop}
    (h : ∀ i (hi : i < n), ∃ u, P i hi u) :
    ∃ us : List BC.Value, us.length = n ∧ ∀ i (hi : i < n) (h₁ : i < us.length), P i hi us[i] := by
  classical
  refine ⟨List.ofFn fun i : Fin n => Classical.choose (h i i.2), by simp, fun i hi _ => ?_⟩
  simp only [List.getElem_ofFn]
  exact Classical.choose_spec (h i hi)

/-- **Forgets first.** A fold stage whose forget nodes neither hide nor reveal, at `Α = ∅`, is
    plain subtyping in `Γ₀` followed by Cons-Adt folds. -/
theorem SpineFolds.preForget {μ : ExtMode} {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {H : Finset Lifetime} {Α : LftSet} {m : SubtypeMode} {τ τ' : BC.Value}
    (h : SpineFolds μ D Δ Γ₀ false H Α m τ τ') (hΑ : Α = ∅) :
    ∃ u, SubtypeM D Δ Γ₀ ∅ m τ u ∧ SpineConsFolds D H u τ' := by
  induction h with
  | refl hu => exact ⟨_, .refl rfl, .refl hu⟩
  | box h₀ h₁ _ ih =>
      obtain ⟨u, hu, hf⟩ := ih hΑ
      exact ⟨_, .box h₀ rfl hu, .box rfl h₁ hf⟩
  | mutBorrow h₀ h₁ _ _ ih =>
      subst hΑ
      obtain ⟨u, hu, hf⟩ := ih LftSet.filterLe_empty
      refine ⟨_, .mutBorrow h₀ rfl (.refl rfl) (.refl rfl) ?_, .mutBorrow rfl h₁ hf⟩
      rw [LftSet.filterLe_empty]
      exact hu
  | resLoan h₀ h₁ _ _ ih =>
      subst hΑ
      obtain ⟨u, hu, hf⟩ := ih LftSet.filterLe_empty
      refine ⟨_, .resLoan h₀ rfl (.refl rfl) (.refl rfl) (.refl rfl) ?_ (.refl rfl),
        .resLoan rfl h₁ hf⟩
      rw [LftSet.filterLe_empty]
      exact hu
  | ifThenElse h₀ h₁ _ _ ih₀ ih₁ =>
      obtain ⟨u₀, hu₀, hf₀⟩ := ih₀ hΑ
      obtain ⟨u₁, hu₁, hf₁⟩ := ih₁ hΑ
      exact ⟨_, .ifThenElse h₀ rfl hu₀ hu₁, .ifThenElse rfl h₁ hf₀ hf₁⟩
  | @tuple _ _ m _ _ as bs Hs h₀ h₁ hlen hP hlenH _ ih =>
      obtain ⟨us, hlus, hus⟩ := exists_list (n := as.length)
        (P := fun i hi u => SubtypeM D Δ Γ₀ ∅ m as[i] u ∧
          SpineConsFolds D (Hs[i]'(hlenH ▸ hi)) u (bs[i]'(hlen ▸ hi)))
        (fun i hi => ih i hi hΑ)
      refine ⟨.tuple us, .tuple h₀ rfl hlus.symm fun i hi => (hus i hi (by omega)).1,
        .tuple rfl h₁ (by omega) hP (by omega) fun i hi => ?_⟩
      exact (hus i (by omega) hi).2
  | @cons _ _ m _ _ _ _ τs as bs Hs h₀ h₁ hlen hP hlenH _ ih =>
      obtain ⟨us, hlus, hus⟩ := exists_list (n := as.length)
        (P := fun i hi u => SubtypeM D Δ Γ₀ ∅ m as[i] u ∧
          SpineConsFolds D (Hs[i]'(hlenH ▸ hi)) u (bs[i]'(hlen ▸ hi)))
        (fun i hi => ih i hi hΑ)
      refine ⟨.cons _ _ τs us,
        .cons h₀ rfl rfl (fun j hj => BC.Compat.refl rfl) hlus.symm
          fun i hi => (hus i hi (by omega)).1,
        .cons rfl h₁ (by omega) hP (by omega) fun i hi => ?_⟩
      exact (hus i (by omega) hi).2
  | @consAdt _ _ m _ _ _ _ _ _ τs _ υs τf _ Hs h₀ h₁ hT hlenα hlenτ hc hn hlenγ hγ hnd hτf
      hlenυ hP hlenH _ ih =>
      have hlenf : τf.length = υs.length := by
        rw [← hτf, hlenυ]
        simp [TypeDecl.fieldTypes, Constructor.types]
      obtain ⟨us, hlus, hus⟩ := exists_list (n := υs.length)
        (P := fun i hi u => SubtypeM D Δ Γ₀ ∅ m υs[i] u ∧
          SpineConsFolds D (Hs[i]'(hlenH ▸ hi)) u (τf[i]'(hlenf ▸ hi)))
        (fun i hi => ih i hi (hlenf ▸ hi) hΑ)
      refine ⟨.cons _ _ τs us,
        .cons h₀ rfl rfl (fun j hj => BC.Compat.refl rfl) hlus.symm
          fun i hi => (hus i hi (by omega)).1,
        .consAdt rfl h₁ hT hlenα hlenτ hc hn hlenγ hγ hnd hτf (by omega) hP (by omega)
          fun i hi _ => (hus i (by omega) hi).2⟩
  | bot h₀ hctx _ hW hf hc hm =>
      subst hΑ
      obtain ⟨hH, hR⟩ : _ ∧ _ := hW.resolve_left Bool.false_ne_true
      have hf' := hf.erase hH hR
      rw [hctx] at hf'
      exact ⟨_, .bot rfl h₀ hf' hc hm, .refl rfl⟩
  | mutLoanRight h₀ hm hs hctx _ hW hf =>
      subst hΑ
      obtain ⟨hH, hR⟩ : _ ∧ _ := hW.resolve_left Bool.false_ne_true
      have hf' := hf.erase hH hR
      rw [hctx] at hf'
      exact ⟨_, .mutLoanRight rfl h₀ hm hs hf', .refl rfl⟩
  | resLoanActivate h₀ h₁ hm hd hle hc hctx _ hW hf hs =>
      subst hΑ
      obtain ⟨hH, hR⟩ : _ ∧ _ := hW.resolve_left Bool.false_ne_true
      have hf' := hf.erase hH hR
      rw [hctx] at hf'
      exact ⟨_, .transRule (.resLoanActivate h₀ rfl hm hd hc hf') (.mutLoan rfl h₁ hle hs),
        .refl rfl⟩

/-- **Validity before the folds.** The intermediate type of a fold stage is valid in any
    context in which the folded type is valid and the binders are live. -/
theorem SpineConsFolds.allValid {D : DeclCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {H : Finset Lifetime} {τ τ' : BC.Value} (h : SpineConsFolds D H τ τ')
    (hH : ∀ γ ∈ H, LftLive Γ γ) (hv : Value.AllValidLifetimes Γ τ') :
    Value.AllValidLifetimes Γ τ := by
  induction h with
  | refl hu => exact hu ▸ hv
  | box h₀ h₁ _ ih =>
      subst h₀ h₁
      rw [Value.AllValidLifetimes_box] at hv ⊢
      exact ih hH hv
  | mutBorrow h₀ h₁ _ ih =>
      subst h₀ h₁
      rw [Value.AllValidLifetimes_mutBorrow] at hv ⊢
      exact ⟨hv.1, hv.2.1, ih hH hv.2.2⟩
  | resLoan h₀ h₁ _ ih =>
      subst h₀ h₁
      rw [Value.AllValidLifetimes_resLoan] at hv ⊢
      exact ⟨hv.1, hv.2.1, hv.2.2.1, ih hH hv.2.2.2.1, hv.2.2.2.2⟩
  | ifThenElse h₀ h₁ _ _ ih₀ ih₁ =>
      subst h₀ h₁
      rw [Value.AllValidLifetimes_ifThenElse] at hv ⊢
      exact ⟨ih₀ hH hv.1, ih₁ hH hv.2⟩
  | @tuple _ _ _ as bs Hs h₀ h₁ hlen hP hlenH _ ih =>
      subst h₀ h₁
      rw [Value.AllValidLifetimes_tuple] at hv ⊢
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact ih i hi (fun γ hγ => hH γ (hP.1 i (by omega) hγ))
        (hv _ (List.getElem_mem (hlen ▸ hi)))
  | @cons _ _ _ _ _ _ as bs Hs h₀ h₁ hlen hP hlenH _ ih =>
      subst h₀ h₁
      rw [Value.AllValidLifetimes_cons] at hv ⊢
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact ih i hi (fun γ hγ => hH γ (hP.1 i (by omega) hγ))
        (hv _ (List.getElem_mem (hlen ▸ hi)))
  | @consAdt _ _ _ T T_d n αs' τs τs' υs τf γs Hs h₀ h₁ hT _ _ _ _ _ hγs _ hτf hlenυ hP
      hlenH _ ih =>
      subst h₀ h₁
      have hlenf : τf.length = υs.length := by
        rw [← hτf, hlenυ]
        simp [TypeDecl.fieldTypes, Constructor.types]
      rw [Value.AllValidLifetimes_adt] at hv
      rw [Value.AllValidLifetimes_cons]
      intro a ha
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
      have hf : Value.AllValidLifetimes Γ (τf[k]'(hlenf ▸ hk)) := by
        refine TypeDecl.fieldTypes_allLive hD hT (fun α hα => ?_) hv.2 n (fun γ hγ => ?_)
          (by rw [hτf]; exact List.getElem_mem _)
        · exact LftLiveOptV_ofOpt.mp (hv.1 _ (List.mem_map_of_mem hα))
        · obtain ⟨γ', hγ', rfl⟩ := List.mem_map.mp hγ
          exact hH γ' (hγs (List.mem_toFinset.mpr hγ'))
      exact ih k hk (hlenf ▸ hk)
        (fun γ hγ => hH γ (Finset.mem_sdiff.mp (hP.1 k (by omega) hγ)).1) hf

/-! ### Environments -/

/-- The fold stage on an environment, Cons-Adt folds only: each binding folds at its own part
    of the pool `H`. -/
def EnvConsFolds (D : DeclCtx) (H : Finset Lifetime) (Ω Ω' : BC.Env) : Prop :=
  match Ω, Ω' with
  | ⟨[]⟩, ⟨[]⟩ => True
  | ⟨(x, τ) :: Ω⟩, ⟨(x', τ') :: Ω'⟩ =>
      x = x' ∧ ∃ H₁ H₂, H₁ ⊆ H ∧ H₂ ⊆ H ∧ Disjoint H₁ H₂ ∧
        SpineConsFolds D H₁ τ τ' ∧ EnvConsFolds D H₂ ⟨Ω⟩ ⟨Ω'⟩
  | _, _ => False

/-- **Forgets first**, binding by binding (`SpineFolds.preForget`). -/
theorem EnvFolds.preForget {μ : ExtMode} {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx} :
    ∀ {H : Finset Lifetime} {Ω Ω' : BC.Env}, EnvFolds μ D Δ Γ₀ false H Ω Ω' →
      ∃ Ω'' : BC.Env, EnvSubtype D Δ Γ₀ Ω Ω'' ∧ EnvConsFolds D H Ω'' Ω'
  | _, ⟨[]⟩, ⟨[]⟩, _ => ⟨⟨[]⟩, List.Forall₂.nil, by simp [EnvConsFolds]⟩
  | _, ⟨[]⟩, ⟨_ :: _⟩, h => by simp [EnvFolds] at h
  | _, ⟨_ :: _⟩, ⟨[]⟩, h => by simp [EnvFolds] at h
  | _, ⟨(x, τ) :: Ω⟩, ⟨(x', τ') :: Ω'⟩, h => by
      simp only [EnvFolds] at h
      obtain ⟨hx, H₁, H₂, hH₁, hH₂, hd, hτ, hrest⟩ := h
      obtain ⟨u, hu, hf⟩ := hτ.preForget rfl
      obtain ⟨⟨Ω''⟩, hΩ, hΩf⟩ := EnvFolds.preForget hrest
      refine ⟨⟨(x, u) :: Ω''⟩, List.Forall₂.cons ⟨rfl, hu⟩ hΩ, ?_⟩
      simp only [EnvConsFolds]
      exact ⟨hx, H₁, H₂, hH₁, hH₂, hd, hf, hΩf⟩

/-- Environment subtyping is transitive (Subtype-Trans, binding by binding). -/
theorem _root_.BorrowCheck.BC.EnvSubtype.trans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω₀ Ω₁ Ω₂ : BC.Env} (h₀ : EnvSubtype D Δ Γ Ω₀ Ω₁) (h₁ : EnvSubtype D Δ Γ Ω₁ Ω₂) :
    EnvSubtype D Δ Γ Ω₀ Ω₂ := by
  unfold EnvSubtype at *
  generalize Ω₀.bindings = l₀ at h₀
  generalize Ω₁.bindings = l₁ at h₀ h₁
  generalize Ω₂.bindings = l₂ at h₁
  induction h₀ generalizing l₂ with
  | nil => exact h₁
  | cons ha _ ih =>
      cases h₁ with
      | cons hb hr => exact .cons ⟨ha.1.trans hb.1, .transRule ha.2 hb.2⟩ (ih _ hr)

/-- `SpineConsFolds.allValid`, binding by binding. -/
theorem EnvConsFolds.allValid {D : DeclCtx} (hD : D.WellFormed) {Γ : LftCtx} :
    ∀ {H : Finset Lifetime} {Ω Ω' : BC.Env}, EnvConsFolds D H Ω Ω' →
      (∀ γ ∈ H, LftLive Γ γ) → BC.Env.AllValidLifetimes Γ Ω' → BC.Env.AllValidLifetimes Γ Ω
  | _, ⟨[]⟩, ⟨[]⟩, _, _, _ => by simp [BC.Env.AllValidLifetimes]
  | _, ⟨[]⟩, ⟨_ :: _⟩, h, _, _ => by simp [EnvConsFolds] at h
  | _, ⟨_ :: _⟩, ⟨[]⟩, h, _, _ => by simp [EnvConsFolds] at h
  | _, ⟨(x, τ) :: Ω⟩, ⟨(x', τ') :: Ω'⟩, h, hH, hv => by
      simp only [EnvConsFolds] at h
      obtain ⟨-, H₁, H₂, hH₁, hH₂, -, hτ, hrest⟩ := h
      have hv' := EnvConsFolds.allValid hD hrest (fun γ hγ => hH γ (hH₂ hγ))
        (fun p hp => hv p (List.mem_cons_of_mem _ hp))
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hτ.allValid hD (fun γ hγ => hH γ (hH₁ hγ)) (hv _ (List.mem_cons_self ..))
      · exact hv' p hp

end BorrowCheck.LLBCA

end
