module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealPayload
public import BorrowCheck.LLBCA.Proofs.Sim.Switch.ExpandInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnlargePreserve
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedTransport
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

/-!
# The carried covers across the steps that rewrite every frame

`Env.RevealPayload` across a symbolic expansion, an enlargement of the cyclic sets and a lifetime
substitution, each of which may rewrite the frames below the current one. The proofs follow those
of `outer_revealed_covered`, with the tracked lifetimes given by a set. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- **The carried covers across a symbolic expansion**: it removes guard conditionals only, so
    a read of the target is the image of a read of the source; the covers are mapped by
    `BC.Forgettable.expandRec`. -/
theorem Env.RevealPayload.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} (hD : D.WellFormed) {s : SymbolicId} {c : Bool}
    (hg : Ω.GuardsAgree s c)
    (hwk : ∀ {π : Path} {v : Value}, EnvRead Ω π v → v.WeakWellFormed D Δ)
    (h : Env.RevealPayload D Δ G F Ω) : Env.RevealPayload D Δ G F (Ω.expandFn s c) := by
  intro x r' Q₀' e R' y' c' u' hmem hvis hy' hct hyc hu hfree hmb ⟨a, ha, haF⟩
  rw [Env.expand_outFrames, Env.expand_bindings] at hmem
  obtain ⟨⟨b, r⟩, hq, he⟩ := List.mem_map.mp hmem
  obtain ⟨hb, rfl⟩ := Prod.mk.inj he
  have hmem₀ : (BC.Binder.named x, r) ∈ Ω.outFrames.bindings := by
    simp only at hb
    rw [← hb]
    exact hq
  obtain ⟨Q₀, y, hy, rfl, hyng, htrQ⟩ := Read.of_expand_tr hy'
  have hvis₀ : r.VisibleAlong Q₀ := Value.VisibleAlong.of_expandFn hy (htrQ ▸ hvis)
  have hct₀ := Value.isContentContainer_of_expandFn hyng hct
  rw [Value.childAt_expand s c y e hyng] at hyc
  obtain ⟨d, hyd, rfl⟩ := Option.map_eq_some_iff.mp hyc
  obtain ⟨R, u, hu₀, rfl, hung, htrR⟩ := Read.of_expand_tr hu
  have hfree₀ : r.ForgetFreeAlong (Q₀ ++ e :: R) := by
    apply Value.ForgetFreeAlong.of_expandFn (hy.append (Read.cons_iff.mpr ⟨d, hyd, hu₀⟩))
    rw [Value.trProjs_append hy, Value.trProjs_cons_of_ne hyng hyd, htrQ, htrR]
    exact hfree
  have hmb₀ : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    intro ℓ α₀ α τ_p_0 τ_p w hu'
    subst hu'
    exact hmb ℓ α₀ α (τ_p_0.expandFn s c) (τ_p.expandFn s c) (w.expandFn s c)
      (by simp [Value.expandFn])
  rw [Value.hardInitLfts_expandFn hung] at ha
  obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ :=
    h x r Q₀ e R y d u hmem₀ hvis₀ hy hct₀ hyd hu₀ hfree₀ hmb₀ ⟨a, ha, haF⟩
  obtain ⟨i, hri⟩ := Env.OuterRevealedCovered.envRead hmem₀ hy hyd hw₁
  have hgw : w.GuardsAgree s c := hg.read hri
  have hwfw := hwk hri
  refine ⟨Value.trProjs s d R₁, Value.trProjs s w R₂, w.expandFn s c, ?_, hw₁.expandFn, Α,
    inside, ?_⟩
  · rw [← htrR, hR, Value.trProjs_append hw₁]
  · rw [Value.toBC_expand s c w hgw]
    exact BC.Forgettable.expandRec hD s c hf hwfw.toBCWF.toL hwfw.toBC_closed

/-- **The carried covers up to the sets of the cyclic values.** -/
theorem Env.RevealPayload.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω Ω' : Env} (h : Env.RevealPayload D Δ G F Ω)
    (heq : Env.CyclicSetsEq Ω Ω') : Env.RevealPayload D Δ G F Ω' := by
  intro x root' Q₀ e R y' c' u' hmem hvis hy' hct' hyc' hu' hfree hmb ⟨a, ha, haF⟩
  have hout : Env.CyclicSetsEq Ω.outFrames Ω'.outFrames := by
    unfold Env.CyclicSetsEq at heq ⊢
    rw [← Env.eraseCyclicSets_outFrames, ← Env.eraseCyclicSets_outFrames, heq]
  obtain ⟨root, hmem₀, hroot⟩ := hout.mem_bindings hmem
  obtain ⟨y, hy, hye⟩ := Read.cyclicSetsEq hy' hroot
  have hc₀ : y.eraseCyclicSets.childAt e = some c'.eraseCyclicSets := by
    rw [← hye, Value.childAt_eraseCyclicSets, hyc']; rfl
  rw [Value.childAt_eraseCyclicSets] at hc₀
  obtain ⟨c, hyc, hce⟩ := Option.map_eq_some_iff.mp hc₀
  obtain ⟨u, hu, hue⟩ := Read.cyclicSetsEq hu' hce.symm
  have hu_eq : u'.eraseCyclicSets = u.eraseCyclicSets := hue
  obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ := h x root Q₀ e R y c u hmem₀
    ((Value.visibleAlong_eraseCyclicSets root Q₀).mp
      (hroot ▸ (Value.visibleAlong_eraseCyclicSets root' Q₀).mpr hvis))
    hy ((Value.isContentContainer_eraseCyclicSets y).mp
      (hye ▸ (Value.isContentContainer_eraseCyclicSets y').mpr hct')) hyc hu
    ((Value.forgetFreeAlong_eraseCyclicSets root _).mp
      (hroot ▸ (Value.forgetFreeAlong_eraseCyclicSets root' _).mpr hfree))
    (fun ℓ α₀ α τ_p_0 τ_p w hw => by
      subst hw
      simp only [Value.eraseCyclicSets] at hu_eq
      obtain ⟨w', rfl, -⟩ := Value.eq_mutBorrow_of_eraseCyclicSets hu_eq
      exact hmb ℓ α₀ α τ_p_0 τ_p w' rfl)
    ⟨a, by
      rw [← Value.hardInitLfts_eraseCyclicSets, ← hu_eq, Value.hardInitLfts_eraseCyclicSets]
      exact ha, haF⟩
  obtain ⟨w', hw', hwe⟩ := Read.cyclicSetsEq hw hce
  refine ⟨R₁, R₂, w', hR, hw', Α, inside, ?_⟩
  rw [← Value.toBC_eraseCyclicSets w', ← hwe, Value.toBC_eraseCyclicSets]
  exact hf

/-- **The carried covers across a lifetime substitution compatible with their context**: the
    covers map along `σ` (`BC.Forgettable.substLifetimes`). A node tracked after the substitution
    comes from a node whose hard initial lifetime is in `N`. -/
theorem Env.RevealPayload.substCompat {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F N : Finset Lifetime} {Ω : Env} (σ : Lifetime → Lifetime) [hcG : LftSubstCompat σ G]
    (hN : ∀ a, σ a ∈ F → a ∈ N) (h : Env.RevealPayload D Δ G N Ω) :
    Env.RevealPayload D Δ (BC.LftCtx.substLifetimesTight σ G) F (Ω.substLifetimes σ) := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb ⟨a, ha, haF⟩
  rw [Env.outFrames_substLifetimes', Env.bindings_substLifetimes, List.mem_map] at hmem
  obtain ⟨⟨b, r⟩, hmem₀, hbr⟩ := hmem
  simp only [Prod.mk.injEq] at hbr
  obtain ⟨rfl, rfl⟩ := hbr
  obtain ⟨y, hy, rfl⟩ := Read.substLifetimes_inv σ Q₀ hy'
  obtain ⟨c, hc, rfl⟩ := Read.substLifetimes_inv σ [e] (Read.cons_iff.mpr ⟨c', hyc, .base rfl rfl⟩)
  have hyc₀ : y.childAt e = some c := by
    obtain ⟨c₀, hc₀, hr₀⟩ := Read.cons_iff.mp hc
    rw [hc₀, Read.det hr₀ (.base rfl rfl)]
  obtain ⟨u, hu₀, rfl⟩ := Read.substLifetimes_inv σ R hu
  rw [Value.hardInitLfts_substLifetimes, Finset.mem_image] at ha
  obtain ⟨a₀, ha₀, rfl⟩ := ha
  obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ := h x r Q₀ e R y c u hmem₀
    ((Value.visibleAlong_substLifetimes σ r Q₀).mp hvis) hy
    ((Value.isContentContainer_substLifetimes σ y).mp hct) hyc₀ hu₀
    (Value.forgetFreeAlong_substLifetimes σ r _ hfree)
    (fun ℓ α₀ α τ_p_0 τ_p w hw' => by
      subst hw'
      exact hmb ℓ (σ α₀) (α.map σ) (τ_p_0.substLifetimes σ) (τ_p.substLifetimes σ)
        (w.substLifetimes σ) (by simp [Value.substLifetimes]))
    ⟨a₀, ha₀, hN a₀ haF⟩
  refine ⟨R₁, R₂, w.substLifetimes σ, hR, Read.substLifetimes σ hw, Α.image (Option.map σ),
    inside, ?_⟩
  rw [Value.toBC_substLifetimes]
  exact BC.Forgettable.substLifetimes (hcompat := hcG) σ hf

/-- **The carried covers across a node insertion** (`Env.OuterRevealedCovered.insert`): inserting,
    above a node `n`, a node `k` with the only child `n`, no hard initial lifetime and the BC view
    of `n`. -/
theorem Env.RevealPayload.insert {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} {i : Nat} {root root' n k : Value} {P : PathElems} {e₀ : PathElem}
    (h : Env.RevealPayload D Δ G F Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P k root')
    (hk : ∀ e c, k.childAt e = some c → e = e₀ ∧ c = n) (hk₀ : k.childAt e₀ = some n)
    (hnc : ¬ k.IsContentContainer) (hhard : k.hardInitLfts = ∅) (hto : k.toBC = n.toBC) :
    Env.RevealPayload D Δ G F (Ω.update i root') := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb ⟨a, ha, haF⟩
  rcases Env.mem_outFrames_bindings_update Ω i root' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · exact h x r' Q₀ e R y' c' u' hmem₀ hvis hy' hct hyc hu hfree hmb ⟨a, ha, haF⟩
  have hw₀ : w₀ = root := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = root' := hr'
  subst r'
  have hcov : ∀ {R₁ R₂ : PathElems} {w : Value} {Α : BC.LftSet} {inside : Bool},
      R = R₁ ++ R₂ → Read c' R₁ w →
      BC.Forgettable D Δ.toBC G Α inside w.toBC →
      ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c' R₁ w ∧ ∃ Α inside,
        BC.Forgettable D Δ.toBC G Α inside w.toBC :=
    fun {R₁ R₂ w Α inside} hR hw₁ hf => ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩
  have hZ : Read root' (Q₀ ++ e :: R) u' := hy'.append (Read.cons_iff.mpr ⟨c', hyc, hu⟩)
  by_cases hPQ : P <+: Q₀
  · obtain ⟨S, rfl⟩ := hPQ
    rcases Write.read_back_insert hw hk hr hy' with ⟨-, hyk⟩ | ⟨T, hST, hyT⟩ | ⟨hn, -⟩
    · exact absurd (hyk ▸ hct) hnc
    · have hS : S = e₀ :: T := List.append_cancel_left hST
      subst hS
      have hvis₀ := Write.visibleAlong_insert_back hw hk hr hvis
      have hfree₀ : root.ForgetFreeAlong (P ++ T ++ e :: R) := by
        have h₁ := Write.forgetFreeAlong_insert_back (T := T ++ e :: R) hw hk₀ hr
          (by simpa only [List.append_assoc, List.cons_append] using hfree)
        simpa only [List.append_assoc] using h₁
      obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ :=
        h x root (P ++ T) e R y' c' u' hmem₀ hvis₀ hyT hct hyc hu hfree₀ hmb ⟨a, ha, haF⟩
      exact hcov hR hw₁ hf
    · exact absurd (List.prefix_append P S) hn
  · have hvis₀ : root.VisibleAlong Q₀ :=
      (Write.visibleAlong_iff hw Q₀ (fun e' S hS => hPQ ⟨e' :: S, hS.symm⟩)).mp hvis
    rcases Write.read_back_insert hw hk hr hZ with ⟨-, huk⟩ | ⟨T, hZT, huT⟩ | ⟨hPZ, u, hu₀, huu⟩
    · rw [huk, hhard] at ha
      simp at ha
    · -- the path of `u'` enters `k`: `P = Q₀ ++ e :: S₁` and `R = S₁ ++ e₀ :: T`
      obtain ⟨S₁, hPS, hRS⟩ : ∃ S₁, P = Q₀ ++ e :: S₁ ∧ R = S₁ ++ e₀ :: T := by
        rcases List.append_eq_append_iff.mp hZT with ⟨a', hQ, hX⟩ | ⟨c'', hQ, -⟩
        · cases a' with
          | nil =>
              simp only [List.append_nil] at hQ
              exact absurd (hQ ▸ List.prefix_refl Q₀) hPQ
          | cons e' S₁ =>
              simp only [List.cons_append, List.cons.injEq] at hX
              obtain ⟨rfl, rfl⟩ := hX
              exact ⟨S₁, hQ, rfl⟩
        · exact absurd ⟨c'', hQ.symm⟩ hPQ
      subst hPS hRS
      obtain ⟨y, y₁', hy, hwy, hwQ⟩ := Write.split hw
      have hyy : y₁' = y' := Read.det hwQ.readback hy'
      subst hyy
      obtain ⟨c, c₁', hc, hwc, hwe⟩ := Write.split (π₀ := [e]) hwy
      obtain ⟨c₂, hc₂, hc₂r⟩ := Read.cons_iff.mp hwe.readback
      have hcc : c₁' = c₂ := Read.det hc₂r (.base rfl rfl)
      subst hcc
      have hcc' : c₁' = c' := Option.some.inj (hc₂.symm.trans hyc)
      subst hcc'
      obtain ⟨c₀, hyc₀, hc₀⟩ := Read.cons_iff.mp hc
      have hc₀c : c = c₀ := Read.det hc₀ (.base rfl rfl)
      subst hc₀c
      obtain ⟨y₂, hy₂, hrn⟩ := hr.split
      have hy₂y : y₂ = y := Read.det hy₂ hy
      subst hy₂y
      obtain ⟨c₃, hc₃, hcn⟩ := Read.cons_iff.mp hrn
      have hc₃c : c₃ = c := Option.some.inj (hc₃.symm.trans hyc₀)
      subst hc₃c
      have hct₀ : y₂.IsContentContainer := (hwy.isContentContainer_cons).mp hct
      obtain ⟨y₄, hy₄, hrest⟩ := (show Read root (Q₀ ++ e :: (S₁ ++ T)) u' by
        simpa only [List.append_assoc, List.cons_append] using huT).split
      have hy₄y : y₄ = y₂ := Read.det hy₄ hy₂
      subst hy₄y
      obtain ⟨c₄, hc₄, hcu⟩ := Read.cons_iff.mp hrest
      have hc₄c : c₄ = c₃ := Option.some.inj (hc₄.symm.trans hyc₀)
      subst hc₄c
      have hfree₀ : root.ForgetFreeAlong (Q₀ ++ e :: (S₁ ++ T)) := by
        have h₁ := Write.forgetFreeAlong_insert_back (T := T) hw hk₀ hr
          (by simpa only [List.append_assoc, List.cons_append] using hfree)
        simpa only [List.append_assoc, List.cons_append] using h₁
      obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := h x root Q₀ e (S₁ ++ T) y₄ c₄ u' hmem₀
        hvis₀ hy₄ hct₀ hyc₀ hcu hfree₀ hmb ⟨a, ha, haF⟩
      rcases List.prefix_or_prefix_of_prefix (List.prefix_append S₁ T)
          (show R₁ <+: S₁ ++ T from ⟨R₂, hR.symm⟩) with ⟨T₁, hT₁⟩ | ⟨U, hU⟩
      · -- the cover is at or below `n`: it moves below `k`
        subst hT₁
        have hT : T = T₁ ++ R₂ := by
          rw [List.append_assoc] at hR
          exact List.append_cancel_left hR
        subst hT
        obtain ⟨m, hm, hmT⟩ := hw₁.split
        have hmn : m = n := Read.det hm hcn
        subst hmn
        refine hcov (R₁ := S₁ ++ e₀ :: T₁) (R₂ := R₂) (by simp) ?_ hf
        exact hwc.readback.append (Read.cons_iff.mpr ⟨m, hk₀, hmT⟩)
      · -- the cover is above `k`: it keeps its path and its BC view
        subst hU
        rcases Write.read_fwd_insert hwc hcn hk₀ hto hw₁ with ⟨T', hT', hrd⟩ | ⟨-, w', hw', hwe'⟩
        · have hlen := congrArg List.length hT'
          simp only [List.length_append] at hlen
          have hU : U = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hT'0 : T' = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hU hT'0
          simp only [List.append_nil] at hrd hR
          have hR₂ : T = R₂ := List.append_cancel_left hR
          subst hR₂
          exact hcov (R₁ := R₁ ++ [e₀]) (R₂ := T) (by simp) hrd hf
        · refine hcov (R₁ := R₁) (R₂ := U ++ e₀ :: T) (Α := Α) (inside := inside) (by simp) hw' ?_
          rw [hwe']
          exact hf
    · have hct₀ : ∃ y, Read root Q₀ y ∧ y.IsContentContainer := by
        rcases Write.read_back_insert hw hk hr hy' with ⟨hQP, -⟩ | ⟨T, hQT, -⟩ | ⟨-, y, hy, hyy⟩
        · exact absurd (hQP ▸ List.prefix_refl P) hPQ
        · exact absurd (hQT ▸ List.prefix_append P (e₀ :: T)) hPQ
        · refine ⟨y, hy, ?_⟩
          rcases hyy with rfl | ⟨T, hT, -, hwT⟩
          · exact hct
          · cases T with
            | nil => exact absurd rfl hT
            | cons e₁ T => exact (hwT.isContentContainer_cons).mp hct
      obtain ⟨y, hy, hct₀⟩ := hct₀
      obtain ⟨y₂, hy₂, hrest⟩ := hu₀.split
      have hy₂y : y₂ = y := Read.det hy₂ hy
      subst hy₂y
      obtain ⟨c, hyc₀, hcu⟩ := Read.cons_iff.mp hrest
      have hfacts : a ∈ u.hardInitLfts ∧
          ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
        rcases huu with rfl | ⟨T, hT, -, hwT⟩
        · exact ⟨ha, hmb⟩
        · cases T with
          | nil => exact absurd rfl hT
          | cons e₁ T =>
              refine ⟨hwT.hardInitLfts_cons ▸ ha, fun ℓ α₀ α τ_p_0 τ_p w hu => ?_⟩
              obtain ⟨w', rfl⟩ := hwT.mutBorrow_cons hu
              exact hmb _ _ _ _ _ _ rfl
      have hfree₀ := Write.forgetFreeAlong_back_above hw
        (fun e' S hS => hPZ ⟨e' :: S, hS.symm⟩) hfree
      obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := h x root Q₀ e R y₂ c u hmem₀ hvis₀ hy₂ hct₀
        hyc₀ hcu hfree₀ hfacts.2 ⟨a, hfacts.1, haF⟩
      rcases Write.read_fwd_insert hw hr hk₀ hto (hy₂.append (Read.cons_iff.mpr ⟨c, hyc₀, hw₁⟩))
        with ⟨T, hT, -⟩ | ⟨-, w', hw', hwe⟩
      · refine absurd ⟨T ++ R₂, ?_⟩ hPZ
        rw [hR, ← List.append_assoc, ← hT]
        simp
      · obtain ⟨y₃, hy₃, hrest'⟩ := hw'.split
        have hy₃y : y₃ = y' := Read.det hy₃ hy'
        subst hy₃y
        obtain ⟨c₃, hc₃, hcw⟩ := Read.cons_iff.mp hrest'
        have hc₃c : c₃ = c' := Option.some.inj (hc₃.symm.trans hyc)
        subst hc₃c
        refine hcov (Α := Α) (inside := inside) hR hcw ?_
        rw [hwe]
        exact hf

end BorrowCheck.LLBCA.Call

end
