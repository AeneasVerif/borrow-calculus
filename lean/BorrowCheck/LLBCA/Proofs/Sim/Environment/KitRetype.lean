module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitHiddenWrap

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # The invariant kit at a leaf retyping (proof layer)

`reports/bc3-w1-ki-c.md` (KI-c, `CheckBinding.simInvariant`). The initial-view and current-view
refinements write, in one binding, a shared borrow over the shared borrow read at a path `Pi`,
changing only its annotations. Such a leaf write keeps every position, visibility, fold and
mutable borrow of the binding; it can only change the BC views of the ancestors of `Pi`.
`Value.RetypeViews` states that it changes them downwards: a mutable-borrow BC view stays one, with
the same lifetime and promise, and its current type can only decrease. `phi_fold_exists` and
`pmb_anchors_hidden` transfer by the generic write lemmas, and `Env.SimKitB.updateBinding`
assembles the conjuncts `Env.SimKitB` of the updated environment. -/

/-- The BC views of the ancestors of the write position `Pi` change downwards. -/
def Value.RetypeViews (D : BC.DeclCtx) (Δ : TyVarCtx) (K : LftCtx) (root nt : Value)
    (Pi : PathElems) : Prop :=
  ∀ (S T : PathElems) (r r' : Value) (β : Option Lifetime) (P : BC.Value), T ≠ [] →
    Pi = S ++ T → Read root S r → Write r T nt r' →
    ((∃ C', r'.toBC = .mutBorrow β P C') ↔ (∃ C, r.toBC = .mutBorrow β P C)) ∧
    ∀ C' C, r'.toBC = .mutBorrow β P C' → r.toBC = .mutBorrow β P C →
      ∀ Α, BC.Subtype D Δ.toBC K Α C' C

/-- A write whose new value has the BC view of the old one changes no BC view. -/
theorem Value.RetypeViews.of_toBC_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {K : LftCtx}
    {root nt old : Value} {Pi : PathElems} (hr : Read root Pi old) (hbc : nt.toBC = old.toBC) :
    Value.RetypeViews D Δ K root nt Pi := by
  intro S T r r' β P _ hPi hrS hw
  subst hPi
  obtain ⟨m, hm, hmT⟩ := Read.split hr
  obtain rfl : r = m := Read.det hrS hm
  have he : r'.toBC = r.toBC := Write.toBC_congr hw hmT hbc
  refine ⟨by rw [he], fun C' C h' h α => ?_⟩
  rw [he, h] at h'
  injection h' with _ _ hC
  subst hC
  exact BC.SubtypeM.refl rfl

section Retype

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {K : LftCtx} {root root' nt old : Value}
  {Pi : PathElems}

/-- A position of the target either is the write position, holding the new leaf, or does not
    extend it. -/
theorem Write.leaf_nonext (hW : Write root Pi nt root') (hlf : ∀ e, nt.childAt e = none)
    {S : PathElems} {r' : Value} (h : Read root' S r') :
    (S = Pi ∧ r' = nt) ∨ ∀ T, S ≠ Pi ++ T := by
  by_cases hx : ∃ T, S = Pi ++ T
  · obtain ⟨T, rfl⟩ := hx
    obtain ⟨m, hm, hmT⟩ := Read.split h
    obtain rfl := Read.det hm hW.readback
    obtain ⟨rfl, rfl⟩ := Read.eq_of_leaf hlf hmT
    exact .inl ⟨by simp, rfl⟩
  · exact .inr fun T hT => hx ⟨T, hT⟩

/-- Headers of the target are headers of the source, with a larger current type. -/
theorem Value.HeaderAt.retype_back (hW : Write root Pi nt root') (hr : Read root Pi old)
    (hrv : Value.RetypeViews D Δ K root nt Pi) {S : PathElems} (hS : ∀ T, S ≠ Pi ++ T)
    {β : Option Lifetime} {P C' : BC.Value} (h : root'.HeaderAt D S β P C') :
    ∃ C, root.HeaderAt D S β P C ∧ ∀ Α, BC.Subtype D Δ.toBC K Α C' C := by
  cases h with
  | visible hv hrd he =>
      obtain ⟨r, hrd₀, hrel⟩ := hW.read_back_nonext hr hS hrd
      have hv₀ := (hW.visibleAlong_nonext hS).mp hv
      rcases hrel with rfl | ⟨T, hPi, hw, -⟩
      · exact ⟨C', .visible hv₀ hrd₀ he, fun _ => BC.SubtypeM.refl rfl⟩
      · have hT : T ≠ [] := by
          rintro rfl
          exact hS [] (by simp [hPi])
        obtain ⟨hiff, hsub⟩ := hrv S T r _ β P hT hPi hrd₀ hw
        obtain ⟨C, hC⟩ := hiff.mp ⟨C', he⟩
        exact ⟨C, .visible hv₀ hrd₀ hC, hsub C' C he hC⟩
  | @folded Q_f k R T n αs θ₀ τs vs ηs φ v T_d τf hprojs hvf hrf hk hvR hd hτf hst =>
      subst hprojs
      have hQf : ∀ U, Q_f ≠ Pi ++ U := fun U hU => hS (U ++ .field k :: R.toLLBCA) (by rw [hU]; simp)
      obtain ⟨υs, υ, hrf₀, hk₀, hv₀⟩ :=
        (hW.foldField_nonext hr hS).mp ⟨vs, v, hrf, hk, hvR⟩
      exact ⟨C', .folded rfl ((hW.visibleAlongUpToFolded_nonext hQf).mp hvf) hrf₀ hk₀ hv₀ hd hτf hst,
        fun _ => BC.SubtypeM.refl rfl⟩

/-- Headers of the source are headers of the target. -/
theorem Value.HeaderAt.retype_fwd (hW : Write root Pi nt root') (hr : Read root Pi old)
    (hrv : Value.RetypeViews D Δ K root nt Pi) {S : PathElems} (hS : ∀ T, S ≠ Pi ++ T)
    {β : Option Lifetime} {P C : BC.Value} (h : root.HeaderAt D S β P C) :
    ∃ C', root'.HeaderAt D S β P C' := by
  cases h with
  | visible hv hrd he =>
      obtain ⟨r', hrd', hrel⟩ := hW.read_fwd_nonext hr hS hrd
      have hv' := (hW.visibleAlong_nonext hS).mpr hv
      rcases hrel with rfl | ⟨T, hPi, hw, -⟩
      · exact ⟨C, .visible hv' hrd' he⟩
      · have hT : T ≠ [] := by
          rintro rfl
          exact hS [] (by simp [hPi])
        obtain ⟨C', hC'⟩ := (hrv S T _ r' β P hT hPi hrd hw).1.mpr ⟨C, he⟩
        exact ⟨C', .visible hv' hrd' hC'⟩
  | @folded Q_f k R T n αs θ₀ τs vs ηs φ v T_d τf hprojs hvf hrf hk hvR hd hτf hst =>
      subst hprojs
      have hQf : ∀ U, Q_f ≠ Pi ++ U := fun U hU => hS (U ++ .field k :: R.toLLBCA) (by rw [hU]; simp)
      obtain ⟨υs, υ, hrf₁, hk₁, hv₁⟩ :=
        (hW.foldField_nonext hr hS).mpr ⟨vs, v, hrf, hk, hvR⟩
      exact ⟨C, .folded rfl ((hW.visibleAlongUpToFolded_nonext hQf).mpr hvf) hrf₁ hk₁ hv₁ hd hτf hst⟩

/-- The folds above a position not extending the write position are kept. -/
theorem Value.InsideFoldedHidingIn.retype_fwd {α₀ : Lifetime} {ch : Finset Lifetime}
    (hW : Write root Pi nt root') (hr : Read root Pi old)
    {S : PathElems} (hS : ∀ T, S ≠ Pi ++ T) (h : root.InsideFoldedHidingIn α₀ ch S) :
    root'.InsideFoldedHidingIn α₀ ch S := by
  obtain ⟨Q_f, e, S', T, n, αs, τs, υs, ηs, ζ, φ, rfl, hrf, hη⟩ := h
  have hQf : ∀ U, Q_f ≠ Pi ++ U := fun U hU => hS (U ++ e :: S') (by rw [hU]; simp)
  obtain ⟨r', hr', hrel⟩ := hW.read_fwd_nonext hr hQf hrf
  rcases hrel with rfl | ⟨T', hQ, hw, -⟩
  · exact ⟨Q_f, e, S', T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr', hη⟩
  · cases T' with
    | nil => exact absurd (by simpa using hQ.symm) (hQf [])
    | cons e₀ S₀ =>
        obtain ⟨vs', rfl⟩ := Write.adt_fwd hw (by simp)
        exact ⟨Q_f, e, S', T, n, αs, τs, vs', ηs, ζ, φ, rfl, hr', hη⟩

/-- A mutable borrow of the target is a mutable borrow of the source at the same position, with
    the same metadata and a larger current BC view. -/
theorem Write.retype_mb_back (hW : Write root Pi nt root') (hr : Read root Pi old)
    (hlf : ∀ e, nt.childAt e = none)
    (hnt : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hrv : Value.RetypeViews D Δ K root nt Pi)
    {S' : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {w' : Value} (h : Read root' S' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    ∃ w, (∀ T, S' ≠ Pi ++ T) ∧ Read root S' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      ∀ Α, BC.Subtype D Δ.toBC K Α w'.toBC w.toBC := by
  rcases hW.leaf_nonext hlf h with ⟨-, he⟩ | hS
  · exact absurd he.symm (hnt _ _ _ _ _ _)
  obtain ⟨r, hrd, hrel⟩ := hW.read_back_nonext hr hS h
  rcases hrel with he | ⟨T, hPi, hw, hrT⟩
  · subst he
    exact ⟨w', hS, hrd, fun _ => BC.SubtypeM.refl rfl⟩
  · obtain ⟨w, rfl, -⟩ := Value.WrapRel.mutBorrow_back (.inr ⟨T, hw, hrT⟩) hnt rfl
    have hT : T ≠ [] := by
      rintro rfl
      exact hS [] (by simp [hPi])
    obtain ⟨-, hsub⟩ := hrv S' T _ _ α τ_p hT hPi hrd hw
    exact ⟨w, hS, hrd, hsub _ _ (by simp [Value.toBC]) (by simp [Value.toBC])⟩

/-- Headers of the source at a position that is no prefix of the write position are headers of the
    target (no condition on the BC views). -/
theorem Value.HeaderAt.retype_fwd_np (hW : Write root Pi nt root') (hr : Read root Pi old)
    {S : PathElems} (hS : ∀ T, S ≠ Pi ++ T) (hP : ∀ T, Pi ≠ S ++ T)
    {β : Option Lifetime} {P C : BC.Value} (h : root.HeaderAt D S β P C) :
    root'.HeaderAt D S β P C := by
  cases h with
  | visible hv hrd he =>
      obtain ⟨r', hrd', hrel⟩ := hW.read_fwd_nonext hr hS hrd
      have hv' := (hW.visibleAlong_nonext hS).mpr hv
      rcases hrel with rfl | ⟨T, hPi, -, -⟩
      · exact .visible hv' hrd' he
      · exact absurd hPi (hP T)
  | @folded Q_f k R T n αs θ₀ τs vs ηs φ v T_d τf hprojs hvf hrf hk hvR hd hτf hst =>
      subst hprojs
      have hQf : ∀ U, Q_f ≠ Pi ++ U := fun U hU => hS (U ++ .field k :: R.toLLBCA) (by rw [hU]; simp)
      obtain ⟨υs, υ, hrf₁, hk₁, hv₁⟩ :=
        (hW.foldField_nonext hr hS).mpr ⟨vs, v, hrf, hk, hvR⟩
      exact .folded rfl ((hW.visibleAlongUpToFolded_nonext hQf).mpr hvf) hrf₁ hk₁ hv₁ hd hτf hst

end Retype

/-! ### The kit of an environment with one binding updated -/

/-- **The conjuncts `Env.SimKitB` after updating the value of one binding**, from the per-binding
    transfers of their forms, when the hidden lifetimes and the anchor pairs are kept. -/
theorem Env.SimKitB.updateBinding {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {i : Nat} {b : Binder} {v v' : Value} (hk : Env.SimKitB D Δ Γ Ω)
    (hget : Ω.bindings[i]? = some (b, v))
    (hH : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors)
    (hpfe : Value.PhiFoldExistsV v → Value.PhiFoldExistsV v')
    (hpmb : Value.PmbAnchorsHidden (Env.hctx Γ Ω) v → Value.PmbAnchorsHidden (Env.hctx Γ Ω) v') :
    Env.SimKitB D Δ Γ (Ω.update i v') := by
  have hK : Env.hctx Γ (Ω.update i v') = Env.hctx Γ Ω := Env.hctx_congr hH hA
  have hbind := Env.bindings_update Ω i v' hget
  have hi : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hidx : ∀ {j : Nat} {b' : Binder} {w : Value}, (Ω.update i v').bindings[j]? = some (b', w) →
      (j = i ∧ b' = b ∧ w = v') ∨ (j ≠ i ∧ Ω.bindings[j]? = some (b', w)) := by
    intro j b' w hb
    rw [hbind] at hb
    by_cases hj : j = i
    · subst hj
      simp only [List.getElem?_set_self hi, Option.some.injEq, Prod.mk.injEq] at hb
      exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
    · rw [List.getElem?_set_ne (Ne.symm hj)] at hb
      exact .inr ⟨hj, hb⟩
  have hmem : ∀ {b' : Binder} {w : Value}, (b', w) ∈ (Ω.update i v').bindings →
      (b' = b ∧ w = v') ∨ (b', w) ∈ Ω.bindings := by
    intro b' w hm
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
    rcases hidx hj with ⟨-, h₁, h₂⟩ | ⟨-, h₁⟩
    · exact .inl ⟨h₁, h₂⟩
    · exact .inr (List.mem_of_getElem? h₁)
  have hmv : (b, v) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hpfe₀ := Env.phiFoldExists_iff_in.mp hk.phiFoldExists
  have hpmb₀ := Env.pmbAnchorsHidden_iff_in.mp hk.pmbAnchorsHidden
  refine Env.SimKitB.of_parts ?_ ?_
  · intro b' w hm
    rcases hmem hm with ⟨-, rfl⟩ | h
    · exact hpfe (hpfe₀ _ _ hmv)
    · exact hpfe₀ _ _ h
  · rw [hK]
    intro b' w hm
    rcases hmem hm with ⟨-, rfl⟩ | h
    · exact hpmb (hpmb₀ _ _ hmv)
    · exact hpmb₀ _ _ h

end BorrowCheck.LLBCA

end
