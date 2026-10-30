module

public import BorrowCheck.BC.Proofs.ExtEquivCtx
public import BorrowCheck.BC.Proofs.ExtMonoGen
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.ExtLftCtx

@[expose] public section

/-! # An entailed innermost forgotten borrow `μ^?` is irrelevant

ExtForgettable-Cons-Exists may assume `μ^? ≤ γ_l` for the existential lifetimes `γ⃗` it binds.
When the context already entails `μ^? ≤ γ` for every bindable lifetime `γ`, these assumptions
add nothing (the extended context is equivalent to the unextended one), so the derivation can
be replayed at `μ^? = ∅`. Proof-only. -/

namespace BorrowCheck.BC

private theorem split_exists_sub {Γ : ExtLftCtx} {Γs : List ExtLftCtx} (hs : Γ.Split Γs)
    (k : Nat) (hk : k < Γs.length) : Γs[k].exists ⊆ Γ.exists := fun _ hy =>
  hs.2.1 (Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, hy⟩)

/-- Extending a context by constraints `μ^? ≤ γ` it already entails gives back an equivalent
    context. -/
theorem LftCtx.extend_leEach_ctxLe {Γ : LftCtx} {μ : Option Lifetime} {γs : List Lifetime}
    (h : ∀ γ ∈ γs, LftLe Γ μ (some γ)) :
    Ctx.Le (Γ.extend [] (LftOptConstraint.leEach μ γs)) Γ := by
  have hle := LftCtx.extend_ctxLe_of_satisfies Γ [] (C₁ := LftOptConstraint.leEach μ γs)
    (C₂ := LftOptConstraint.leEach none γs) (by
      rw [LftCtx.extend_nil_leEach_none]
      intro c hc
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hc
      exact h γ hγ)
  rwa [LftCtx.extend_nil_leEach_none] at hle

/-- Two mutually weakening contexts have the same live lifetimes. -/
private theorem ctxLe_live_eq {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ') (h' : Ctx.Le Γ' Γ) :
    Γ'.live = Γ.live := by
  ext x
  exact ⟨fun hx => h.live_of hx, fun hx => h'.live_of hx⟩

/-- `Γ ∪ {μ^? ≤ γ⃗}` is equivalent to `Γ ∪ {∅ ≤ γ⃗}` when `Γ` entails `μ^? ≤ γ⃗`. -/
theorem ExtLftCtx.extendC_leEach_equiv {Γ : ExtLftCtx} {μ : Option Lifetime}
    {γs : List Lifetime} (h : ∀ γ ∈ γs, LftLe Γ.ctx μ (some γ)) :
    (Γ.extendC (LftOptConstraint.leEach μ γs)).Equiv
      (Γ.extendC (LftOptConstraint.leEach none γs)) := by
  have h₁ : Ctx.Le (Γ.ctx.extend [] (LftOptConstraint.leEach μ γs)) Γ.ctx :=
    LftCtx.extend_leEach_ctxLe h
  have h₂ : Ctx.Le Γ.ctx (Γ.ctx.extend [] (LftOptConstraint.leEach μ γs)) :=
    Ctx.Le.self_extend_nil _ _
  have hlive := ctxLe_live_eq h₁ h₂
  simp only [ExtLftCtx.extendC, ExtLftCtx.extend, LftCtx.extend_nil_leEach_none]
  refine ⟨h₁, h₂, ?_, subset_rfl⟩
  show Γ.exists ∩ Γ.ctx.live = Γ.exists ∩ (Γ.ctx.extend [] (LftOptConstraint.leEach μ γs)).live
  rw [← hlive]

/-- A split transported to an equivalent context with the same bindable and consumed
    lifetimes. -/
theorem ExtLftCtx.Split.withCtx {Γ Γ' : ExtLftCtx} {Γs : List ExtLftCtx} (h : Γ.Split Γs)
    (hX : Γ'.exists = Γ.exists) (hC : Γ'.consumed = Γ.consumed) :
    Γ'.Split (Γs.map (fun Γk => ⟨Γ'.ctx, Γk.exists, Γk.consumed⟩)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨fun k => ?_, ?_, fun k j hkj => ?_, fun k => ?_⟩
  · simp
  · intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    obtain ⟨k, hk⟩ := hx
    rw [hX]
    apply h₂
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨⟨k.1, by simpa using k.2⟩, by simpa using hk⟩
  · have := h₃ ⟨k.1, by simpa using k.2⟩ ⟨j.1, by simpa using j.2⟩
      (fun he => hkj (Fin.ext (by simpa using congrArg Fin.val he)))
    simpa using this
  · have := h₄ ⟨k.1, by simpa using k.2⟩
    rw [hX, hC]
    simpa using this

open Classical in
/-- **The innermost forgotten borrow is irrelevant when its assumptions are entailed**: an
    extended forgettability derivation at `μ^?`, in a context entailing `μ^? ≤ γ` for every
    bindable `γ`, is one at `μ^? = ∅`. -/
theorem ExtForgettable.mu_none_of_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (hμ : ∀ γ ∈ Γ.exists, LftLe Γ.ctx μ (some γ)) (h : ExtForgettable D Δ Γ μ Α inside τ) :
    ExtForgettable D Δ Γ none Α inside τ := by
  suffices H : (∀ γ ∈ Γ.exists, LftLe Γ.ctx μ (some γ)) → ExtForgettable D Δ Γ none Α inside τ
    from H hμ
  apply ExtForgettable.recF
    (motive_1 := fun Γ μ Α inside τ _ =>
      (∀ γ ∈ Γ.exists, LftLe Γ.ctx μ (some γ)) → ExtForgettable D Δ Γ none Α inside τ)
    (t := h)
  case var =>
    intro _ _ _ _ _ _ hv htv _
    exact .var hv htv
  case box =>
    intro _ _ _ _ _ _ hv _ ih hμ
    exact .box hv (ih hμ)
  case lit =>
    intro _ _ _ _ _ _ hv _
    exact .lit hv
  case shrBorrow =>
    intro _ _ _ _ _ _ _ hv hnf _
    exact .shrBorrow hv hnf
  case bot =>
    intro _ _ _ _ _ _ hv _
    exact .bot hv
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ hv hnf _
    exact .fnPtr hv hnf
  case tuple =>
    intro _ _ _ _ _ _ _ hv hsplit hlenΓ _ ih hμ
    exact .tuple hv hsplit hlenΓ
      (fun i hi => ih i hi (fun γ hγ => by
        rw [hsplit.ctx_eq i (by omega)]
        exact hμ γ (split_exists_sub hsplit i (by omega) hγ)))
  case mutLoan =>
    intro _ _ _ _ _ _ _ hv hnf _ hor ih _
    exact .mutLoan hv hnf (ih (fun γ hγ => absurd hγ (Finset.notMem_empty γ))) hor
  case shrLoan =>
    intro Γ _ _ _ _ _ _ hv hnf _ hor ih hμ
    exact .shrLoan hv hnf (ih (fun γ hγ => hμ γ (Finset.mem_filter.mp hγ).1)) hor
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ hv hnf hsub hf _ _
    exact .mutBorrow hv hnf hsub hf
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ hv _ ih hμ
    exact .resBorrow hv (ih hμ)
  case resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ hv _ _ ih₁ ih₂ hμ
    exact .resLoan hv (ih₁ hμ) (ih₂ hμ)
  case adt =>
    intro _ _ _ _ _ _ _ _ _ hv hd hlenα hlenτ hnfα hnfτ hlft hforg _ _
    exact .adt hv hd hlenα hlenτ hnfα hnfτ hlft hforg
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv hd hlenτ hn hlenυ hsplit hlenΓ _ ih hμ
    exact .cons hv hd hlenτ hn hlenυ hsplit hlenΓ
      (fun k hk => ih k hk (fun γ hγ => by
        rw [hsplit.ctx_eq k (by omega)]
        exact hμ γ (split_exists_sub hsplit k (by omega) hγ)))
  case consExists =>
    intro Γ _ μ _ _ _ _ _ _ _ _ γs Γs hv hd hlenτ hn hlenυ hlenγ hsub hnodup hΓ hsplit hlenΓ _
      ih hμ
    subst hΓ
    set Γ₀ := Γ.withExists (Γ.exists \ γs.toFinset) with hΓ₀
    have hγ : ∀ γ ∈ γs, LftLe Γ₀.ctx μ (some γ) := fun γ hγ =>
      hμ γ (hsub (List.mem_toFinset.mpr hγ))
    have hE := ExtLftCtx.extendC_leEach_equiv (Γ := Γ₀) hγ
    have hle : Ctx.Le Γ₀.ctx (Γ₀.extendC (LftOptConstraint.leEach μ γs)).ctx :=
      Ctx.Le.self_extend_nil _ _
    set Γs' := Γs.map (fun Γk => (⟨(Γ₀.extendC (LftOptConstraint.leEach none γs)).ctx,
      Γk.exists, Γk.consumed⟩ : ExtLftCtx)) with hΓs'
    have hsplit' : (Γ₀.extendC (LftOptConstraint.leEach none γs)).Split Γs' :=
      hsplit.withCtx hE.2.2.1 (by simp [ExtLftCtx.extendC, ExtLftCtx.extend])
    refine .consExists hv hd hlenτ hn hlenυ hlenγ hsub hnodup rfl hsplit'
      (by simp [hΓs', hlenΓ]) (fun k hk => ?_)
    have hk' : k < Γs.length := by omega
    have hchild := ih k hk (fun γ hγ => by
      rw [hsplit.ctx_eq k hk']
      have hγ' : γ ∈ Γ₀.exists := by
        have := split_exists_sub hsplit k hk' hγ
        simp only [ExtLftCtx.extendC, ExtLftCtx.extend] at this
        exact (Finset.mem_inter.mp this).1
      exact hle.lftLe (hμ γ (by
        simp only [hΓ₀, ExtLftCtx.withExists] at hγ'
        exact (Finset.mem_sdiff.mp hγ').1)))
    refine BC.ExtSubtype.equiv_all.2 hchild _ ?_
    simp only [hΓs', List.getElem_map]
    refine ⟨?_, ?_, rfl, subset_rfl⟩
    · rw [hsplit.ctx_eq k hk']
      exact hE.1
    · rw [hsplit.ctx_eq k hk']
      exact hE.2.1
  case struct =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv hd hlenα hlenτ hone hnoex hnfα hnfτ hf hsplit hlenΓ _ ih hμ
    exact .struct hv hd hlenα hlenτ hone hnoex hnfα hnfτ hf hsplit hlenΓ
      (fun k hk hk' => ih k hk hk' (fun γ hγ => by
        rw [hsplit.ctx_eq k hk]
        exact hμ γ (split_exists_sub hsplit k hk hγ)))
  case symbolic =>
    intro _ _ _ _ _ _ _ hv _
    exact .symbolic hv
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ hv _ _ ih₀ ih₁ hμ
    exact .ifThenElse hv (ih₀ hμ) (ih₁ hμ)

end BorrowCheck.BC

end
