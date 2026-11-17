module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RetargetOne
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndLandShape
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.P3DNext

/-!
# `loans_landed` across the leaf rewrites of the fold pass (rounds m14–m15)

Proof-only. The landing transport of a one-node rewrite `n ↦ x` below a folded value that keeps
the node's children: the **header-shape** kit (a folded value's header lifetimes and type
arguments retyped keeping the landing shapes: LOWER, P-RELAX; or any same-shape rewrite:
P-RETYPE's shared-loan view raise) and the **spine-cut** kit (the new node leaves no folded spine
and holds no live reservation: P-DEMOTE). `Value.LeafLandM14` packs either, as the leaf-landing
condition of `Env.LeafStepAtDepthF`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Landing across a header retyping (round m14)

LOWER rewrites the header lifetimes `αs₁ ↦ αs'₁` of a folded value, keeping its type arguments,
children and hidden list. Every reading of `loans_landed` sees through it (the same-shape kit of
`Call/Frame/TrackedUncrossableDSame.lean`) except a typing anchor at a field of the retyped fold,
whose field type changes in lifetimes only: it keeps its landing shape
(`BC.TypeDecl.fieldTypes_landShape`), so the landing walk to a `⊥` carries over
(`Value.StructAtD.endShape` at the reflexive End of the anchored node). -/

/-- **A typing anchor is kept by a header retyping**, with every landing walk from its node to a
    `⊥` (the field types of a retyped fold keep their landing shape; `hrefl`: the new anchored
    node ends reflexively). -/
theorem Value.TypeAnchor.write_shape_m14 {D : BC.DeclCtx} {root root' x n v : Value}
    {W Q : PathElems} {τ : BC.Ty} (h : root.TypeAnchor D Q v τ) (hw : Write root W x root')
    (hr : Read root W n) (hH : Value.WalkHeadEqTuD n x) (hA : Value.AnchorHeadShapeM14 n x)
    (hrefl : ∀ y, Read root' Q y → ∃ Γ, Value.EndLifetimes D Γ y y) :
    ∃ v' τ', root'.TypeAnchor D Q v' τ' ∧ ∀ P A, Value.StructAtD D true v τ P (.bot A) →
      ∃ A', Value.StructAtD D true v' τ' P (.bot A') := by
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  have hsp' := Value.FoldedSpineAlong.write_same_tuD hsp hw hr hH
  obtain ⟨v', hrQ', hv'⟩ := Write.read_same_tuD hw hr hH.1 hrQ
  have hwalk : ∀ lt P A, Value.StructAtD D lt v τ P (.bot A) →
      Value.StructAtD D lt v' τ P (.bot A) := by
    intro lt P A hst
    rcases hv' with ⟨rfl, rfl, rfl⟩ | rfl | ⟨Z, rfl, -, hwZ⟩
    · exact hst.of_headEq_tuD hH
    · exact hst
    · obtain ⟨m, hrm, hrest⟩ := Read.split hr
      obtain rfl := Read.det hrm hrQ
      exact hst.write_same_tuD hwZ hrest hH
  rcases hcase with ⟨k, T, m, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrK, hT, hτ⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hrB, hτe⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hrL, hcs, hres, hτe⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_same_tuD hw hr hH.1 hrK
    obtain ⟨αs₁, θ₁, τs₁, vs', ζ₁, φ₁, rfl, hτs₁⟩ : ∃ αs₁ θ₁ τs₁ vs' ζ₁ φ₁,
        n' = .adt T m false (some (αs₁, θ₁)) τs₁ vs' ηs ζ₁ φ₁ ∧
          τs₁.map BC.Ty.landShape = τs.map BC.Ty.landShape := by
      rcases hn' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · obtain ⟨αs₁, θ₁, τs₁, ζ₁, φ₁, he, hτs₁⟩ := hA.1 _ _ _ _ _ _ _ _ _ rfl
        exact ⟨αs₁, θ₁, τs₁, vs, ζ₁, φ₁, he, hτs₁⟩
      · exact ⟨αs, θ₀, τs, vs, ζ, φ, rfl, rfl⟩
      · obtain ⟨vs', he⟩ := Write.adt_fwd_tuD hwZ hZ
        exact ⟨αs, θ₀, τs, vs', ζ, φ, he, rfl⟩
    obtain ⟨τ', hτ', hsh⟩ := BC.List.getElem?_of_map_eq
      (BC.TypeDecl.fieldTypes_landShape T_d m αs αs₁ (ηs.map some) hτs₁) hτ
    obtain ⟨Γ, hE⟩ := hrefl v' hrQ'
    refine ⟨v', τ', ⟨Q₀, hsp', hrQ', .inl ⟨k, T, m, αs₁, θ₁, τs₁, vs', ηs, ζ₁, φ₁, T_d, rfl,
      hrn', hT, hτ'⟩⟩, fun P A hst => ?_⟩
    obtain ⟨u', hu', hsu⟩ := (hwalk true P A hst).endShape hE hsh
    obtain ⟨A', rfl⟩ := BC.Ty.eq_bot_of_landShape (by simpa [BC.Ty.landShape] using hsu)
    exact ⟨A', hu'⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_same_tuD hw hr hH.1 hrB
    obtain ⟨α₁, β₁, c', rfl⟩ : ∃ α₁ β₁ c', n' = .activatedResBorrow α₁ τ_p β₁ τ_f c' := by
      rcases hn' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · obtain ⟨α₁, β₁, he⟩ := hA.2.1 _ _ _ _ _ rfl
        exact ⟨α₁, β₁, c, he⟩
      · exact ⟨α, β, c, rfl⟩
      · obtain ⟨c', he⟩ := Write.arb_fwd_tuD hwZ hZ
        exact ⟨α, β, c', he⟩
    subst hτe
    exact ⟨v', .mutBorrow β₁ τ_f τ_p, ⟨Q₀, hsp', hrQ', .inr (.inl ⟨α₁, τ_p, β₁, τ_f, c', rfl, hrn',
      rfl⟩)⟩, fun P A hst => ⟨A, (hwalk true P A hst).mutBorrowTy_tuD⟩⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_same_tuD hw hr hH.1 hrL
    obtain ⟨α₁, τ_p₁, τ_c₁, β₁, c₁, rfl⟩ : ∃ α₁ τ_p₁ τ_c₁ β₁ c₁,
        n' = .activatedResLoan α₁ τ_p₁ τ_c₁ β₁ τ_f c₁ := by
      rcases hn' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · obtain ⟨α₁, τ_p₁, τ_c₁, β₁, he⟩ := hA.2.2 _ _ _ _ _ _ rfl
        exact ⟨α₁, τ_p₁, τ_c₁, β₁, c, he⟩
      · exact ⟨α, τ_p, τ_c, β, c, rfl⟩
      · obtain ⟨c', he⟩ := Write.arl_fwd_tuD hwZ hZ
        exact ⟨α, τ_p, τ_c, β, c', he⟩
    have hrc : Read root (Q₀ ++ [.loan]) c := hrL.append (Read.cons_iff.mpr ⟨c, rfl, .base rfl rfl⟩)
    obtain ⟨c₂, hrc₂, hc₂⟩ := Write.read_same_tuD hw hr hH.1 hrc
    have hrc₁ : Read root' (Q₀ ++ [.loan]) c₁ :=
      hrn'.append (Read.cons_iff.mpr ⟨c₁, rfl, .base rfl rfl⟩)
    obtain rfl := Read.det hrc₂ hrc₁
    refine ⟨v', τ, ⟨Q₀, hsp', hrQ', .inr (.inr ⟨α₁, τ_p₁, τ_c₁, β₁, τ_f, c₂, rfl, hrn', ?_, ?_,
      hτe⟩)⟩, fun P A hst => ⟨A, hwalk true P A hst⟩⟩
    · rcases hc₂ with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · exact hH.2.1 _ hcs
      · exact hcs
      · cases Z with
        | nil => exact absurd rfl hZ
        | cons e₁ Z => exact (Write.foldedSpineAlong_single hwZ .loan).mpr hcs
    · rcases hc₂ with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, hWZ, -, hwZ⟩
      · exact fun h => hres (hH.2.2.2.2.2.2.2.2.2 h)
      · exact hres
      · refine fun h => hres (Write.holdsLiveRes_back hwZ (fun hx m hm => ?_) h)
        obtain rfl := Read.det (hWZ ▸ hr) (hrc.append hm)
        exact hH.2.2.2.2.2.2.2.2.2 hx

/-- **Deep below ⊥ is kept by a header retyping.** -/
theorem Value.BelowBotD.write_shape_m14 {D : BC.DeclCtx} {root root' x n : Value}
    {W S : PathElems} (h : root.BelowBotD D S) (hw : Write root W x root') (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hA : Value.AnchorHeadShapeM14 n x)
    (hrefl : ∀ Q y, Read root' Q y → ∃ Γ, Value.EndLifetimes D Γ y y) : root'.BelowBotD D S := by
  obtain ⟨Q, v, τ, S₁, S₂, A, rfl, hanc, hst⟩ := h
  obtain ⟨v', τ', hanc', hwalk⟩ := hanc.write_shape_m14 hw hr hH hA (hrefl Q)
  obtain ⟨A', h'⟩ := hwalk _ _ hst
  exact ⟨Q, v', τ', S₁, S₂, A', rfl, hanc', h'⟩

/-- **Activated contents are kept by a header retyping.** -/
theorem Value.InArlArbContent.write_shape_m14 {root root' x n : Value} {W P : PathElems}
    (h : root.InArlArbContent P) (hw : Write root W x root') (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hA : Value.AnchorHeadShapeM14 n x) :
    root'.InArlArbContent P := by
  obtain ⟨Q₀, R, u, rfl, hru, hu⟩ := h
  obtain ⟨u', hru', hu'⟩ := Write.read_same_tuD hw hr hH.1 hru
  refine ⟨Q₀, R, u', rfl, hru', ?_⟩
  rcases hu with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
  · rcases hu' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
    · obtain ⟨α₁, β₁, he⟩ := hA.2.1 _ _ _ _ _ rfl
      exact .inl ⟨_, _, _, _, _, he⟩
    · exact .inl ⟨_, _, _, _, _, rfl⟩
    · obtain ⟨c', he⟩ := Write.arb_fwd_tuD hwZ hZ
      exact .inl ⟨_, _, _, _, _, he⟩
  · rcases hu' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
    · obtain ⟨α₁, τ_p₁, τ_c₁, β₁, he⟩ := hA.2.2 _ _ _ _ _ _ rfl
      exact .inr ⟨_, _, _, _, _, _, he⟩
    · exact .inr ⟨_, _, _, _, _, _, rfl⟩
    · obtain ⟨c', he⟩ := Write.arl_fwd_tuD hwZ hZ
      exact .inr ⟨_, _, _, _, _, _, he⟩

/-- **Landing is kept by a header retyping** (forward). -/
theorem Value.LandedAt.write_shape_m14 {D : BC.DeclCtx} {E : Env} {root root' x n : Value}
    {W P : PathElems} {α₀ : Lifetime} (hw : Write root W x root') (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hH' : Value.WalkHeadEqTuD x n)
    (hA : Value.AnchorHeadShapeM14 n x)
    (hrefl : ∀ Q y, Read root' Q y → ∃ Γ, Value.EndLifetimes D Γ y y)
    (h : root.LandedAt D E P α₀) : root'.LandedAt D E P α₀ := by
  rcases h with hns | hbb | harl | hfc
  · exact .inl fun hs' => hns
      (Value.FoldedSpineAlong.write_same_tuD hs' (Write.reverse_tuD hw hr) hw.readback hH')
  · exact .inr (.inl (hbb.write_shape_m14 hw hr hH hA hrefl))
  · exact .inr (.inr (.inl (harl.write_shape_m14 hw hr hH hA)))
  · exact .inr (.inr (.inr (hfc.write_same_tuD hw hr hH)))

/-- **A landing subject after a same-children rewrite** was one before at the same path (`hLS`:
    the rewritten node's own subjects were the old node's). -/
theorem Value.LandSubjectAt.write_back_shape_m14 {root root' x n : Value} {W P : PathElems}
    {α₀ : Lifetime} (hw : Write root W x root') (hr : Read root W n)
    (hH' : Value.WalkHeadEqTuD x n) (hLS : x.LandSubjectAt [] α₀ → n.LandSubjectAt [] α₀)
    (h : root'.LandSubjectAt P α₀) : root.LandSubjectAt P α₀ := by
  obtain ⟨m, hrm, hm⟩ := Value.LandSubjectAt.split_tuD h
  obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD (Write.reverse_tuD hw hr) hw.readback hH'.1 hrm
  rcases hm' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
  · exact Value.LandSubjectAt.of_read_tuD hrm' (hLS hm)
  · exact Value.LandSubjectAt.of_read_tuD hrm' hm
  · exact Value.LandSubjectAt.of_read_tuD hrm' (Value.LandSubjectAt.fwd_tuD hm hwZ hZ)

/-- **`loans_landed` across a header retyping at any binding** (round m14, LOWER): a subject of
    the new binding is one of the old binding at the same path, whose landing carries over
    (`Value.LandedAt.write_shape_m14`); the frame shape is kept. -/
theorem Env.LoansLanded.update_shape_m14 {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out x n : Value} {W : PathElems} (h : Env.LoansLanded D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out) (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hH' : Value.WalkHeadEqTuD x n)
    (hA : Value.AnchorHeadShapeM14 n x) (hLS : ∀ a, x.LandSubjectAt [] a → n.LandSubjectAt [] a)
    (hrefl : ∀ Q y, Read out Q y → ∃ Γ', Value.EndLifetimes D Γ' y y)
    (hH₀ : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA₀ : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLanded D Γ (Ω.update i out) := by
  have hC : Env.ChainSubTuD Ω (Ω.update i out) := fun a =>
    (Env.chain_congr_perm hH₀ hA₀ a).symm.subset
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i out
  intro j x' r P α₀ hb hl hc
  have hc₀ : α₀ ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ α₀ ∉ Γ.frozen) := by
    rcases hc with hc | ⟨hj, hf⟩
    · exact .inl ((hH₀ α₀).mp hc)
    · exact .inr ⟨hcur ▸ hj, hf⟩
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    have hl₀ := Value.LandSubjectAt.write_back_shape_m14 hw hr hH' (hLS α₀) hl
    exact ((h j x' root P α₀ hget hl₀ hc₀).write_shape_m14 hw hr hH hH' hA hrefl).of_chain_kst
      (hC α₀)
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hl hc₀).of_chain_kst (hC α₀)


/-- **The stored-clause twin of `Env.LoansLanded.update_shape_m14`** (round m98I, LL-HS/EC: the same proof for the
    bindings below the current frame). -/
theorem Env.LoansLandedOuter.update_shape_m98I {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out x n : Value} {W : PathElems} (h : Env.LoansLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out) (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hH' : Value.WalkHeadEqTuD x n)
    (hA : Value.AnchorHeadShapeM14 n x) (hLS : ∀ a, x.LandSubjectAt [] a → n.LandSubjectAt [] a)
    (hrefl : ∀ Q y, Read out Q y → ∃ Γ', Value.EndLifetimes D Γ' y y)
    (hH₀ : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA₀ : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ (Ω.update i out) := by
  have hC : Env.ChainSubTuD Ω (Ω.update i out) := fun a =>
    (Env.chain_congr_perm hH₀ hA₀ a).symm.subset
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i out
  intro j x' r P α₀ hb hl hle hc
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have hc₀ : α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen := by
    rcases hc with hc | hf
    · exact .inl ((hH₀ α₀).mp hc)
    · exact .inr hf
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    have hl₀ := Value.LandSubjectAt.write_back_shape_m14 hw hr hH' (hLS α₀) hl
    exact ((h j x' root P α₀ hget hl₀ hle₀ hc₀).write_shape_m14 hw hr hH hH' hA hrefl).of_chain_kst
      (hC α₀)
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hl hle₀ hc₀).of_chain_kst (hC α₀)

/-- The head data of a header retyping `K₁ ↦ K₁'` (LOWER). -/
theorem Value.lowerHeads_m14 {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} :
    Value.WalkHeadEqTuD (.adt T n false (some (αs, θ)) τs vs ηs ζ φ)
        (.adt T n false (some (αs', θ)) τs vs ηs ζ φ) ∧
      Value.WalkHeadEqTuD (.adt T n false (some (αs', θ)) τs vs ηs ζ φ)
        (.adt T n false (some (αs, θ)) τs vs ηs ζ φ) ∧
      Value.AnchorHeadShapeM14 (.adt T n false (some (αs, θ)) τs vs ηs ζ φ)
        (.adt T n false (some (αs', θ)) τs vs ηs ζ φ) ∧
      ∀ a, ¬ (Value.adt T n false (some (αs', θ)) τs vs ηs ζ φ).LandSubjectAt [] a := by
  have hW : ∀ (a b : List (Option Lifetime)), Value.WalkHeadEqTuD
      (.adt T n false (some (a, θ)) τs vs ηs ζ φ) (.adt T n false (some (b, θ)) τs vs ηs ζ φ) := by
    intro a b
    refine ⟨fun e => ?_, fun e he => ?_, ?_, ?_, ?_, ?_, ?_, fun _ => id, ?_, id⟩
    · cases e <;> simp [Value.childAt]
    · cases e <;> exact he
    · intro _ _ _ _ _ he
      cases he
    · intro _ he
      cases he
    · intro _ _ _ _ _ _ he
      cases he
    · intro _ he
      cases he
    · intro _ _ _ _ _ _ _ _ _ he
      cases he
      exact ⟨_, _, _, _, rfl⟩
    · intro _ _ _ _ _ _ _ _ _ _ he
      cases he
  refine ⟨hW _ _, hW _ _, ⟨?_, ?_, ?_⟩, fun a hx => ?_⟩
  · intro _ _ _ _ _ _ _ _ _ he
    cases he
    exact ⟨_, _, _, _, _, rfl, rfl⟩
  · intro _ _ _ _ _ he
    cases he
  · intro _ _ _ _ _ _ he
    cases he
  rcases Value.LandSubjectAt.nil_cases hx with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
  · cases h
  · cases h
  · cases h
  · simp [Value.SoftNode] at h


/-! ### The spine cut (P-DEMOTE) and the leaf-landing condition -/

/-- **`loans_landed` across a spine-cutting rewrite at a named binding** (round m15, P-DEMOTE):
    the new node leaves no folded spine (its subjects strictly below are landed) and holds no
    live reservation, with the old node's walk head (`Value.HeadKeptTuD`); its own subjects were
    the old node's, whose landing carries over by `Value.LandedAt.write_at_m1w3`. -/
theorem Env.LoansLanded.update_cut_m14 {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {y : String} {root out x n : Value} {W : PathElems} (h : Env.LoansLanded D Γ Ω)
    (hget : Ω.bindings[i]? = some (.named y, root)) (hw : Write root W x out)
    (hr : Read root W n) (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hK : Value.HeadKeptTuD true n x) (hxH : ¬ x.HoldsLiveRes)
    (hLS : ∀ a, x.LandSubjectAt [] a → n.LandSubjectAt [] a)
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLanded D Γ (Ω.update i out) :=
  Env.LoansLanded.update_top_m14 h hget hw hxS
    (fun a hx hc => (h i y root W a hget (Value.LandSubjectAt.of_read_tuD hr (hLS a hx)) hc
      ).write_at_m1w3 hw hr hK hxH) hH hA

/-- **`loans_landed` across a same-children rewrite at any binding**, given the forward landing
    transport (`hfw`) and that the new node's own subjects were the old one's (round m15). -/
theorem Env.LoansLanded.update_gen_m14 {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out x n : Value} {W : PathElems} (h : Env.LoansLanded D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out) (hr : Read root W n)
    (hc : ∀ e, x.childAt e = n.childAt e)
    (hfw : ∀ P a, root.LandedAt D Ω P a → out.LandedAt D Ω P a)
    (hLS : ∀ a, x.LandSubjectAt [] a → n.LandSubjectAt [] a)
    (hH₀ : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA₀ : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLanded D Γ (Ω.update i out) := by
  have hC : Env.ChainSubTuD Ω (Ω.update i out) := fun a =>
    (Env.chain_congr_perm hH₀ hA₀ a).symm.subset
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i out
  intro j x' r P α₀ hb hl hcd
  have hc₀ : α₀ ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ α₀ ∉ Γ.frozen) := by
    rcases hcd with hcd | ⟨hj, hf⟩
    · exact .inl ((hH₀ α₀).mp hcd)
    · exact .inr ⟨hcur ▸ hj, hf⟩
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    have hl₀ : root.LandSubjectAt P α₀ := by
      obtain ⟨m, hrm, hm⟩ := Value.LandSubjectAt.split_tuD hl
      obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD (Write.reverse_tuD hw hr) hw.readback
        (fun e => (hc e).symm) hrm
      rcases hm' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · exact Value.LandSubjectAt.of_read_tuD hrm' (hLS α₀ hm)
      · exact Value.LandSubjectAt.of_read_tuD hrm' hm
      · exact Value.LandSubjectAt.of_read_tuD hrm' (Value.LandSubjectAt.fwd_tuD hm hwZ hZ)
    exact (hfw P α₀ (h j x' root P α₀ hget hl₀ hc₀)).of_chain_kst (hC α₀)
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hl hc₀).of_chain_kst (hC α₀)


/-- **The stored-clause twin of `Env.LoansLanded.update_gen_m14`** (round m98I, LL-HS/EC: the same proof for the
    bindings below the current frame). -/
theorem Env.LoansLandedOuter.update_gen_m98I {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out x n : Value} {W : PathElems} (h : Env.LoansLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out) (hr : Read root W n)
    (hc : ∀ e, x.childAt e = n.childAt e)
    (hfw : ∀ P a, root.LandedAt D Ω P a → out.LandedAt D Ω P a)
    (hLS : ∀ a, x.LandSubjectAt [] a → n.LandSubjectAt [] a)
    (hH₀ : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA₀ : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ (Ω.update i out) := by
  have hC : Env.ChainSubTuD Ω (Ω.update i out) := fun a =>
    (Env.chain_congr_perm hH₀ hA₀ a).symm.subset
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i out
  intro j x' r P α₀ hb hl hle hcd
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have hc₀ : α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen := by
    rcases hcd with hcd | hf
    · exact .inl ((hH₀ α₀).mp hcd)
    · exact .inr hf
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    have hl₀ : root.LandSubjectAt P α₀ := by
      obtain ⟨m, hrm, hm⟩ := Value.LandSubjectAt.split_tuD hl
      obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD (Write.reverse_tuD hw hr) hw.readback
        (fun e => (hc e).symm) hrm
      rcases hm' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · exact Value.LandSubjectAt.of_read_tuD hrm' (hLS α₀ hm)
      · exact Value.LandSubjectAt.of_read_tuD hrm' hm
      · exact Value.LandSubjectAt.of_read_tuD hrm' (Value.LandSubjectAt.fwd_tuD hm hwZ hZ)
    exact (hfw P α₀ (h j x' root P α₀ hget hl₀ hle₀ hc₀)).of_chain_kst (hC α₀)
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hl hle₀ hc₀).of_chain_kst (hC α₀)

/-- **`loans_landed` across a leaf rewrite at a named binding** (round m15). -/
theorem Env.LoansLanded.update_leaf_m14 {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {y : String} {root out x n : Value} {W : PathElems} (h : Env.LoansLanded D Γ Ω)
    (hget : Ω.bindings[i]? = some (.named y, root)) (hw : Write root W x out)
    (hr : Read root W n) (hk : Value.LeafLandM14 n x)
    (hrefl : ∀ Q z, Read out Q z → ∃ Γ', Value.EndLifetimes D Γ' z z)
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLanded D Γ (Ω.update i out) := by
  obtain ⟨⟨hW, hW', hAS⟩ | ⟨hxS, hK, hxH⟩ | ⟨hc, hfw⟩, hLS⟩ := hk
  · exact Env.LoansLanded.update_shape_m14 h hget hw hr hW hW' hAS hLS hrefl hH hA
  · exact Env.LoansLanded.update_cut_m14 h hget hw hr hxS hK hxH hLS hH hA
  · exact Env.LoansLanded.update_gen_m14 h hget hw hr hc
      (fun P a hL => hfw D Ω root out W P a hw hr hL) hLS hH hA

/-- **The stored `loans_landed` across a spine-cutting leaf rewrite at a named binding** (round
    m98I; stored-clause twin of `Env.LoansLanded.update_cut_m14`). -/
theorem Env.LoansLandedOuter.update_cut_m98I {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {y : String} {root out x n : Value} {W : PathElems} (h : Env.LoansLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (.named y, root)) (hw : Write root W x out)
    (hr : Read root W n) (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hK : Value.HeadKeptTuD true n x) (hxH : ¬ x.HoldsLiveRes)
    (hLS : ∀ a, x.LandSubjectAt [] a → n.LandSubjectAt [] a)
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ (Ω.update i out) :=
  Env.LoansLandedOuter.update_top_m98I h hget hw hxS
    (fun a hx hle hc => (h i y root W a hget (Value.LandSubjectAt.of_read_tuD hr (hLS a hx)) hle
      hc).write_at_m1w3 hw hr hK hxH) hH hA

/-- **The stored `loans_landed` across a leaf rewrite at a named binding** (round m98I;
    stored-clause twin of `Env.LoansLanded.update_leaf_m14`). -/
theorem Env.LoansLandedOuter.update_leaf_m98I {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {y : String} {root out x n : Value} {W : PathElems} (h : Env.LoansLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (.named y, root)) (hw : Write root W x out)
    (hr : Read root W n) (hk : Value.LeafLandM14 n x)
    (hrefl : ∀ Q z, Read out Q z → ∃ Γ', Value.EndLifetimes D Γ' z z)
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ (Ω.update i out) := by
  obtain ⟨⟨hW, hW', hAS⟩ | ⟨hxS, hK, hxH⟩ | ⟨hc, hfw⟩, hLS⟩ := hk
  · exact Env.LoansLandedOuter.update_shape_m98I h hget hw hr hW hW' hAS hLS hrefl hH hA
  · exact Env.LoansLandedOuter.update_cut_m98I h hget hw hr hxS hK hxH hLS hH hA
  · exact Env.LoansLandedOuter.update_gen_m98I h hget hw hr hc
      (fun P a hL => hfw D Ω root out W P a hw hr hL) hLS hH hA

/-- The leaf-landing condition of a same-shape rewrite (`Value.AnchorHeadEqTuD` both ways). -/
theorem Value.LeafLandM14.of_same {n x : Value} (hH : Value.WalkHeadEqTuD n x)
    (hH' : Value.WalkHeadEqTuD x n) (hA : Value.AnchorHeadEqTuD n x)
    (hLS : ∀ a, x.LandSubjectAt [] a → n.LandSubjectAt [] a) : Value.LeafLandM14 n x := by
  refine ⟨.inl ⟨hH, hH', ?_, hA.2.1, hA.2.2⟩, hLS⟩
  intro T k αs θ₀ τs vs ηs ζ φ he
  obtain ⟨θ₀', ζ', φ', hx⟩ := hA.1 T k αs θ₀ τs vs ηs ζ φ he
  exact ⟨αs, θ₀', τs, ζ', φ', hx, rfl⟩

/-- **P-RELAX's leaf-landing condition** (round m15): a header retyping `adt(αs, τs) ↦
    adt(αs', τs')` keeping the type arguments' landing shapes has the header-shape heads;
    otherwise the residue `Env.FoldPassOpen.relaxLanding` (UNKNOWN), given the relax data
    (`hT`, `hd`; round m54C). -/
theorem Value.relaxLeafLand_m14 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs αs' : List (Option Lifetime)}
    {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    (hT : D.HasTypeDecl T T_d) (hd : Env.RelaxHeaderData D Δ Γ Α T T_d n αs αs' τs τs' ηs) :
    Value.LeafLandM14 (.adt T n false (some (αs, θ)) τs vs ηs none φ)
      (.adt T n false (some (αs', θ)) τs' vs ηs none φ) := by
  by_cases hτ : τs'.map BC.Ty.landShape = τs.map BC.Ty.landShape
  · have hW : ∀ (a b : List (Option Lifetime)) (σ σ' : List BC.Ty), Value.WalkHeadEqTuD
        (.adt T n false (some (a, θ)) σ vs ηs none φ)
        (.adt T n false (some (b, θ)) σ' vs ηs none φ) := by
      intro a b σ σ'
      refine ⟨fun e => ?_, fun e he => ?_, ?_, ?_, ?_, ?_, ?_, fun _ => id, ?_, id⟩
      · cases e <;> simp [Value.childAt]
      · cases e <;> exact he
      · intro _ _ _ _ _ he
        cases he
      · intro _ he
        cases he
      · intro _ _ _ _ _ _ he
        cases he
      · intro _ he
        cases he
      · intro _ _ _ _ _ _ _ _ _ he
        cases he
        exact ⟨_, _, _, _, rfl⟩
      · intro _ _ _ _ _ _ _ _ _ _ he
        cases he
    refine ⟨.inl ⟨hW _ _ _ _, hW _ _ _ _, ⟨?_, ?_, ?_⟩⟩, fun a hx => ?_⟩
    · intro _ _ _ _ _ _ _ _ _ he
      cases he
      exact ⟨_, _, _, _, _, rfl, hτ⟩
    · intro _ _ _ _ _ he
      cases he
    · intro _ _ _ _ _ _ he
      cases he
    · rcases Value.LandSubjectAt.nil_cases hx with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
      · cases h
      · cases h
      · cases h
      · simp [Value.SoftNode] at h
  · exact Env.FoldPassOpen.residue_TODO (.relaxLanding hT hd hτ)

/-- **P-DEMOTE's leaf-landing condition** (round m15): `RL(true) ↦ RL(false)` cuts the folded
    spine at the node; the new soft subject (its initial lifetime) was a hard one. -/
theorem Value.demoteLeafLand_m14 {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p : BC.Ty} {v_c : Value} {vis : Bool} {τ_f : BC.Ty} {τs_f : List BC.Ty} :
    Value.LeafLandM14 (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f)
      (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f) := by
  refine ⟨.inr (.inl ⟨fun e Y hs => ?_, ⟨fun _ _ => rfl, fun _ hn => absurd trivial hn⟩,
    fun h => h⟩), fun a hx => ?_⟩
  · cases e <;> simp [Value.FoldedSpineAlong] at hs
  · rcases Value.LandSubjectAt.nil_cases hx with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
    · cases h
    · cases h
    · cases h
    · change α₀ = a at h
      subst h
      exact .inl (.inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_f, .base rfl rfl, .inl rfl⟩)

/-- **P-RETYPE's leaf-landing condition** (round m15): a shared loan's view raise is a
    same-shape rewrite, and a shared loan is no landing subject. -/
theorem Value.shrLoanLeafLand_m14 {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime}
    {m : Value} : Value.LeafLandM14 (.shrLoan vis ℓ α m) (.shrLoan vis ℓ β m) := by
  have hW : ∀ (a b : Option Lifetime), Value.WalkHeadEqTuD (.shrLoan vis ℓ a m)
      (.shrLoan vis ℓ b m) := by
    intro a b
    refine Value.WalkHeadEqTuD.of_not_tuD (fun e => by cases e <;> rfl) (fun e he => ?_)
      (fun _ _ _ _ _ he => by cases he) (fun _ he => by cases he)
      (fun _ _ _ _ _ _ he => by cases he) (fun _ he => by cases he)
      (fun _ _ _ _ _ _ _ _ _ he => by cases he) id id id
    cases e <;> exact he
  refine Value.LeafLandM14.of_same (hW _ _) (hW _ _)
    (Value.AnchorHeadEqTuD.of_not_tuD (fun _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => by cases he)) fun a hx => ?_
  rcases Value.LandSubjectAt.nil_cases hx with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
  · cases h
  · cases h
  · cases h
  · simp [Value.SoftNode] at h

end BorrowCheck.LLBCA

end
