module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDEndPhase
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossablePrep
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableExpand
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDrop
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableLive
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableRename
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.StructAtDMaps
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SlShiftDrop
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SlShiftKit
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SpineFixedD

@[expose] public section

/-! # P3D across the whole-value maps (proof layer)

Round 35 (`reports/bc3-w1-r35.md`); the P3D twins of `TrackedUncrossable{Eval,Prep,Expand,Drop,
Live,Rename}.lean` and of `Env.TrackedUncrossable.endPhase`. A whole-value map of every binding
(the metadata End, a lifetime substitution, a symbolic expansion, the dead-hidden cleanup, the
erasure of cyclic sets, a cyclic representation, the hidden wrap of a shared reborrow) keeps P3D
when, value by value, every crossable borrow of the image comes from a crossable borrow of the
source with the image head, and every loan of the image is landed or comes from a loan of the
source whose landing carries over (`Value.P3DBackTuD`); `Env.P3D.of_bindingsRel_tuD`. Round 45:
the generic transports, the dead-hidden cleanup and the End phase moved to
`TrackedUncrossableDEndPhase.lean`.

The value-level facts for these maps were the open obligations `Env.P3DTransportOpen` (one
open proof, `Env.P3DTransportOpen.residue_TODO`; all deleted or closed, the last in round m430A). Each needs the structural walk `Value.StructAtD`
transported across the map, at both flags: the old proofs (`Value.WrapCrossableAt.of_*`) only
transported the crossing paths of a fold's field; the landing walk and the activated anchors are
new. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-! ### Node-wise maps (the `StructAtD` kit, round 36) -/

/-- **A node-wise map's image pulls back to its source** (`Value.NodeMapTuD`,
    `Value.NodeHeadsTuD`). -/
theorem Value.P3DBackTuD.of_nodeMap_tuD {F : Value → Value} {f : BC.Ty → BC.Ty}
    {g : Lifetime → Lifetime} (hM : Value.NodeMapTuD D F f) (hH : Value.NodeHeadsTuD F f g)
    (v : Value) : Value.P3DBackTuD D g v (F v) := by
  refine ⟨fun S ℓ α₀ α τ_p_0 τ_p w hr hcr => ?_, fun E E' hC P α₀ hl => ?_⟩
  · obtain ⟨n, hrn, hn⟩ := hM.read_back hr
    obtain ⟨ℓ₁, α₀₁, α₁, p0, p, w₁, rfl⟩ := hM.mbB n ℓ α₀ α τ_p_0 τ_p w hn
    obtain ⟨ℓ', p0', p', he⟩ := hH.mbHead ℓ₁ α₀₁ α₁ p0 p w₁
    rw [he] at hn
    simp only [Value.mutBorrow.injEq] at hn
    obtain ⟨-, rfl, rfl, -⟩ := hn
    exact ⟨S, ℓ₁, α₀₁, α₁, p0, p, w₁, hrn, rfl, .inl rfl, hcr.map_back_tuD hM hH⟩
  · obtain ⟨m, hrm, hm⟩ := hl.split_tuD
    obtain ⟨n, hrn, rfl⟩ := hM.read_back hrm
    obtain ⟨α₀', hn, rfl⟩ := hH.loanB n α₀ hm
    exact .inr ⟨P, α₀', Value.HardLoanAt.of_read_tuD hrn hn, rfl, fun hL => hL.map_tuD hM hH hC⟩

/-- **A node-wise map's source pulls back to its image** when the type map reflects types and
    the heads are kept. -/
theorem Value.P3DBackTuD.of_nodeMap_rev_tuD {F : Value → Value} {f : BC.Ty → BC.Ty}
    (hM : Value.NodeMapTuD D F f) (hH : Value.NodeHeadsTuD F f id)
    (hr : BC.Ty.TyReflectTuD f) (v : Value) : Value.P3DBackTuD D id (F v) v := by
  refine ⟨fun S ℓ α₀ α τ_p_0 τ_p w hrd hcr => ?_, fun E E' hC P α₀ hl => ?_⟩
  · obtain ⟨ℓ', p0', p', he⟩ := hH.mbHead ℓ α₀ α τ_p_0 τ_p w
    have hrd' := hM.read hrd
    rw [he, id, Option.map_id] at hrd'
    exact ⟨S, ℓ', α₀, α, p0', p', F w, hrd', rfl, .inl (by simp), hcr.map_tuD hM hH hr⟩
  · obtain ⟨m, hrm, hm⟩ := hl.split_tuD
    exact .inr ⟨P, α₀, Value.HardLoanAt.of_read_tuD (hM.read hrm) (hH.loanF m α₀ hm), rfl,
      fun hL => hL.map_back_tuD hM hH hr fun η hη => hη.imp id (hC α₀ η)⟩

/-- **Values equal up to the sets of the cyclic values pull back to each other.** -/
theorem Value.P3DBackTuD.of_eraseCyclicSets_tuD {v v' : Value}
    (h : v.eraseCyclicSets = v'.eraseCyclicSets) : Value.P3DBackTuD D id v v' := by
  have h₁ := Value.P3DBackTuD.of_nodeMap_tuD (D := D) Value.nodeMap_eraseCyclicSets_tuD
    Value.nodeHeads_eraseCyclicSets_tuD v
  have h₂ := Value.P3DBackTuD.of_nodeMap_rev_tuD (D := D) Value.nodeMap_eraseCyclicSets_tuD
    Value.nodeHeads_eraseCyclicSets_tuD BC.Ty.tyReflect_id_tuD v'
  rw [h] at h₁
  exact h₁.trans_tuD h₂

/-- **A node-wise map's image pulls back softly** when the soft nodes of an image are images of
    soft nodes (`hS`). -/
theorem Value.P3DSoftBackTuD.of_nodeMap_tuD {F : Value → Value} {f : BC.Ty → BC.Ty}
    {g : Lifetime → Lifetime} (hM : Value.NodeMapTuD D F f) (hH : Value.NodeHeadsTuD F f g)
    (hS : ∀ n a, (F n).SoftNode a → ∃ a', n.SoftNode a' ∧ a = g a') (v : Value) :
    Value.P3DSoftBackTuD D g v (F v) := by
  intro E E' hC P α₀ hs
  obtain ⟨m, hrm, hm⟩ := Value.softLoanAt_iff.mp hs
  obtain ⟨n, hrn, rfl⟩ := hM.read_back hrm
  obtain ⟨a', hn, rfl⟩ := hS n α₀ hm
  exact .inr ⟨P, a', .inr (Value.softLoanAt_iff.mpr ⟨n, hrn, hn⟩), rfl,
    fun hL => hL.map_tuD hM hH hC⟩

/-- **A node-wise map's source pulls back softly to its image** when the type map reflects types,
    the heads are kept and soft nodes map to soft nodes (`hS`). -/
theorem Value.P3DSoftBackTuD.of_nodeMap_rev_tuD {F : Value → Value} {f : BC.Ty → BC.Ty}
    (hM : Value.NodeMapTuD D F f) (hH : Value.NodeHeadsTuD F f id) (hr : BC.Ty.TyReflectTuD f)
    (hS : ∀ n a, n.SoftNode a → (F n).SoftNode a) (v : Value) :
    Value.P3DSoftBackTuD D id (F v) v := by
  intro E E' hC P α₀ hs
  obtain ⟨m, hrm, hm⟩ := Value.softLoanAt_iff.mp hs
  exact .inr ⟨P, α₀, .inr (Value.softLoanAt_iff.mpr ⟨F m, hM.read hrm, hS m α₀ hm⟩), rfl,
    fun hL => hL.map_back_tuD hM hH hr fun η hη => hη.imp id (hC α₀ η)⟩

/-- The soft nodes are kept by the erasure of the cyclic sets, both ways. -/
theorem Value.softNode_eraseCyclicSets_iff_tuD {n : Value} {a : Lifetime} :
    n.eraseCyclicSets.SoftNode a ↔ n.SoftNode a := by
  cases n with
  | resLoan res => cases res <;> simp [Value.eraseCyclicSets, Value.SoftNode]
  | bot o => cases o <;> simp [Value.eraseCyclicSets, Value.SoftNode]
  | deadMutBorrow _ _ _ _ _ o => cases o <;> simp [Value.eraseCyclicSets, Value.SoftNode]
  | deadShrBorrow _ _ _ o => cases o <;> simp [Value.eraseCyclicSets, Value.SoftNode]
  | _ => simp [Value.eraseCyclicSets, Value.SoftNode]

/-- **Values equal up to the sets of the cyclic values pull back softly to each other.** -/
theorem Value.P3DSoftBackTuD.of_eraseCyclicSets_tuD {v v' : Value}
    (h : v.eraseCyclicSets = v'.eraseCyclicSets) : Value.P3DSoftBackTuD D id v v' := by
  have h₁ := Value.P3DBackTuD.of_nodeMap_tuD (D := D) Value.nodeMap_eraseCyclicSets_tuD
    Value.nodeHeads_eraseCyclicSets_tuD v
  have h₁s := Value.P3DSoftBackTuD.of_nodeMap_tuD (D := D) Value.nodeMap_eraseCyclicSets_tuD
    Value.nodeHeads_eraseCyclicSets_tuD
    (fun n a hn => ⟨a, Value.softNode_eraseCyclicSets_iff_tuD.mp hn, rfl⟩) v
  have h₂s := Value.P3DSoftBackTuD.of_nodeMap_rev_tuD (D := D) Value.nodeMap_eraseCyclicSets_tuD
    Value.nodeHeads_eraseCyclicSets_tuD BC.Ty.tyReflect_id_tuD
    (fun n a hn => Value.softNode_eraseCyclicSets_iff_tuD.mpr hn) v'
  rw [h] at h₁ h₁s
  exact Value.P3DSoftBackTuD.trans_tuD h₁.2 h₁s h₂s

/-! ### Shared-loan insertions and removals (the path-shifting kit, round 38) -/

/-! ### Spine-fixed rewrites (fix F-A′, round 39) -/

/-- **A spine-fixed rewrite pulls back** (fix F-A′, `reports/bc3-atk-cycrepr.md` §4): the cyclic
    representation step of the checked refinement (`DirectRefine.cyclic`). Every notion read is
    read along a folded spine, where the two values agree up to related nodes. -/
theorem Value.P3DBackTuD.of_spineFixed {v v' : Value} (h : Value.SpineFixed v v') :
    Value.P3DBackTuD D id v v' := by
  have h' := h.symm_tuD
  refine ⟨fun S ℓ α₀ α τ_p_0 τ_p w hm hcr => ?_, fun _ _ hC P α₀ hl => ?_⟩
  · obtain ⟨Q, x', τ, R, P₂, A, rfl, hanc', hnb', hwk'⟩ := hcr
    have hrQ' : Read v' Q x' := by
      obtain ⟨_, _, hr, _⟩ := hanc'
      exact hr
    have hsF : v'.FoldedSpineAlong (Q ++ (R ++ .deref :: P₂)) :=
      (Value.FoldedSpineAlong.append_iff_tuD hrQ').mpr ⟨hanc'.spine_tuD, hwk'.spine_of_cross_tuD⟩
    have hsS : v'.FoldedSpineAlong (Q ++ R) :=
      Value.FoldedSpineAlong.of_append_tuD (B := .deref :: P₂) (by simpa using hsF)
    obtain ⟨x, hanc, hxx⟩ := Value.TypeAnchor.spineFixed_tuD h' hanc'
    obtain ⟨n, hn, hmn⟩ := h'.read_tuD hsS hm
    cases hmn with
    | inert hni => exact absurd (by simp [Value.FoldedSpineAlong]) (hni .deref)
    | @mutBorrow _ _ _ _ _ _ d _ =>
        refine ⟨Q ++ R, ℓ, α₀, α, τ_p_0, τ_p, d, hn, rfl, .inl (by simp),
          ⟨Q, x, τ, R, P₂, A, rfl, hanc, fun hb => hnb' ?_,
            hwk'.spineFixed_tuD hxx hwk'.spine_of_cross_tuD⟩⟩
        exact hb.spineFixed_tuD h ((h.spine_iff Q).mpr hanc'.spine_tuD)
  · by_cases hs : v'.FoldedSpineAlong P
    · obtain ⟨n', hn', hl'⟩ := hl.split_tuD
      obtain ⟨n, hn, hnn⟩ := h'.read_tuD hs hn'
      have hloan : v.HardLoanAt P α₀ := by
        rcases hl' with hl' | ⟨ℓ, a₀, α, τ_p, v_c, vis, b₀, β, τ_f, τs, hr, ha⟩
        · have hhead : n'.LoanHeadSF α₀ := by
            rcases hl' with ⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, w, τ_f, τs, hr⟩
            · exact .inl ⟨vis, ℓ, α, τ_f, τs, Read.det (.base rfl rfl) hr⟩
            · exact .inr ⟨α, w, τ_f, τs, Read.det (.base rfl rfl) hr⟩
          rcases hnn.loanHead_tuD hhead with ⟨vis, ℓ, α, τ_f, τs, rfl⟩ | ⟨α, w, τ_f, τs, rfl⟩
          · exact .inl (.inl ⟨vis, ℓ, α, τ_f, τs, hn⟩)
          · exact .inl (.inr ⟨α, w, τ_f, τs, hn⟩)
        · obtain rfl := Read.det (.base rfl rfl) hr
          cases hnn with
          | inert hni => exact absurd trivial (hni .loan)
          | resLoan _ => exact .inr ⟨_, _, _, _, _, _, _, _, _, _, hn, ha⟩
      have hsv : v.FoldedSpineAlong P := (h.spine_iff P).mpr hs
      refine .inr ⟨P, α₀, hloan, rfl, fun hL => Value.LandedAt.of_chain_kst ?_ (hC α₀)⟩
      rcases hL with hns | hbb | harl | hfc
      · exact absurd hsv hns
      · exact .inr (.inl (hbb.spineFixed_tuD h hsv))
      · exact .inr (.inr (.inl (harl.spineFixed_tuD h hsv)))
      · exact .inr (.inr (.inr (hfc.spineFixed_tuD h hsv)))
    · exact .inl (.inl hs)



/-- The soft-subject heads of the spine-fixed relation are the soft nodes. -/
theorem Value.softHeadSF_iff_softNode_tuD {n : Value} {a : Lifetime} :
    n.SoftHeadSF a ↔ n.SoftNode a := by
  cases n with
  | resLoan res => cases res <;> simp [Value.SoftHeadSF, Value.SoftNode]
  | cyclicResLoan => simp [Value.SoftHeadSF, Value.SoftNode]
  | _ => simp [Value.SoftHeadSF, Value.SoftNode]

/-- **A spine-fixed rewrite pulls back softly** (round m9, with the soft heads of
    `Value.SpineFixed.inert`): a soft subject of `v'` on a folded spine reads back to a soft node of
    `v` at the same path, whose landing carries over as for the hard subjects. -/
theorem Value.P3DSoftBackTuD.of_spineFixed {v v' : Value} (h : Value.SpineFixed v v') :
    Value.P3DSoftBackTuD D id v v' := by
  have h' := h.symm_tuD
  intro _ _ hC P α₀ hsl
  by_cases hs : v'.FoldedSpineAlong P
  · obtain ⟨n', hn', hm⟩ := Value.softLoanAt_iff.mp hsl
    obtain ⟨n, hn, hnn⟩ := h'.read_tuD hs hn'
    have hsn : n.SoftNode α₀ := Value.softHeadSF_iff_softNode_tuD.mp
      (hnn.softHead_tuD (Value.softHeadSF_iff_softNode_tuD.mpr hm))
    have hsv : v.FoldedSpineAlong P := (h.spine_iff P).mpr hs
    refine .inr ⟨P, α₀, .inr (Value.softLoanAt_iff.mpr ⟨n, hn, hsn⟩), rfl,
      fun hL => Value.LandedAt.of_chain_kst ?_ (hC α₀)⟩
    rcases hL with hns | hbb | harl | hfc
    · exact absurd hsv hns
    · exact .inr (.inl (hbb.spineFixed_tuD h hsv))
    · exact .inr (.inr (.inl (harl.spineFixed_tuD h hsv)))
    · exact .inr (.inr (.inr (hfc.spineFixed_tuD h hsv)))
  · exact .inl (.inl hs)

/-! ### The transports -/

/-- The soft nodes of a lifetime substitution are the images of soft nodes. -/
theorem Value.softNode_substLifetimes_tuD (σ : Lifetime → Lifetime) {n : Value} {a : Lifetime}
    (h : (n.substLifetimes σ).SoftNode a) : ∃ a', n.SoftNode a' ∧ a = σ a' := by
  cases n with
  | resLoan res =>
      cases res <;> simp [Value.substLifetimes, Value.SoftNode] at h ⊢
      exact h.symm
  | cyclicResLoan =>
      simp [Value.substLifetimes, Value.SoftNode] at h ⊢
      exact h.symm
  | bot o => cases o <;> simp [Value.substLifetimes, Value.SoftNode] at h
  | deadMutBorrow _ _ _ _ _ o => cases o <;> simp [Value.SoftNode] at h
  | deadShrBorrow _ _ _ o => cases o <;> simp [Value.SoftNode] at h
  | _ => simp [Value.substLifetimes, Value.SoftNode] at h

private theorem outFrames_iter_elems_eq_tuD : ∀ (k : Nat) {Ω₁ Ω₂ : Env},
    Ω₁.elems = Ω₂.elems → (Env.outFrames^[k] Ω₁).elems = (Env.outFrames^[k] Ω₂).elems
  | 0, _, _, h => h
  | k + 1, Ω₁, Ω₂, h => by
      simp only [Function.iterate_succ_apply]
      apply outFrames_iter_elems_eq_tuD k
      cases Ω₁; cases Ω₂; simp only at h; subst h; rfl

private theorem p3D_of_elems_eq_tuD {L Φ : Nat → Finset Lifetime} {Ω₁ Ω₂ : Env}
    (he : Ω₁.elems = Ω₂.elems) (h : Env.P3D D L Φ Ω₁) : Env.P3D D L Φ Ω₂ := by
  have hch : ∀ a, Ω₁.chain a = Ω₂.chain a := by
    cases Ω₁; cases Ω₂; simp only at he; subst he; intro _; rfl
  have hcur : ∀ k, (Env.outFrames^[k] Ω₁).curFrame.bindings.length =
      (Env.outFrames^[k] Ω₂).curFrame.bindings.length := fun k => by
    have hk := outFrames_iter_elems_eq_tuD k he
    cases h1 : Env.outFrames^[k] Ω₁; cases h2 : Env.outFrames^[k] Ω₂
    rw [h1, h2] at hk; simp only at hk; subst hk; rfl
  have hbind : ∀ k, (Env.outFrames^[k] Ω₁).bindings = (Env.outFrames^[k] Ω₂).bindings := fun k => by
    have hk := outFrames_iter_elems_eq_tuD k he
    cases h1 : Env.outFrames^[k] Ω₁; cases h2 : Env.outFrames^[k] Ω₂
    rw [h1, h2] at hk; simp only at hk; subst hk; rfl
  refine ⟨fun k π x root ℓ α₀ α τ_p_0 τ_p w hout hget hr htr => ?_,
    fun k π x root α₀ hout hget hl hΦ => ?_⟩
  · have hout' : (Env.outFrames^[k] Ω₁).OutsideCurFrame π := by
      unfold Env.OutsideCurFrame at hout ⊢; rw [hcur k]; exact hout
    have hget' : (Env.outFrames^[k] Ω₁).bindings[π.pos]? = some (.named x, root) := by
      rw [hbind k]; exact hget
    exact h.1 k π x root ℓ α₀ α τ_p_0 τ_p w hout' hget' hr htr
  · have hout' : (Env.outFrames^[k] Ω₁).OutsideCurFrame π := by
      unfold Env.OutsideCurFrame at hout ⊢; rw [hcur k]; exact hout
    have hget' : (Env.outFrames^[k] Ω₁).bindings[π.pos]? = some (.named x, root) := by
      rw [hbind k]; exact hget
    rcases h.2 k π x root α₀ hout' hget' hl hΦ with h₁ | h₂ | h₃ | h₄
    · exact .inl h₁
    · exact .inr (.inl h₂)
    · exact .inr (.inr (.inl h₃))
    · refine .inr (.inr (.inr ?_))
      obtain ⟨P₁, e, P₂, T, n, hdr, τs, vs, ηs, ζ, φ, hP, hread, hmem⟩ := h₄
      exact ⟨P₁, e, P₂, T, n, hdr, τs, vs, ηs, ζ, φ, hP, hread,
        hmem.imp id (fun ⟨η, hη, hηc⟩ => ⟨η, hη, hch α₀ ▸ hηc⟩)⟩

/-- **P3D across a lifetime substitution** (twin of `Env.TrackedUncrossable.substLifetimes`): a
    lifetime tracked after it comes from a tracked one (`htr`), a non-frozen one from a non-frozen
    one (`hΦ`). -/
theorem Env.P3D.substLifetimes {L L' Φ Φ' : Nat → Finset Lifetime} {Ω : Env}
    (σ : Lifetime → Lifetime) (h : Env.P3D D L Φ Ω)
    (htr : ∀ k a, σ a ∈ L' k → σ a ∉ Φ' k → a ∈ L k ∧ a ∉ Φ k)
    (hΦ : ∀ k a, σ a ∉ Φ' k → a ∉ Φ k) : Env.P3D D L' Φ' (Ω.substLifetimes σ) := by
  have he : (Ω.mapValuesTuD (Value.substLifetimes σ)).elems = (Ω.substLifetimes σ).elems := rfl
  refine p3D_of_elems_eq_tuD he (h.mapValues_tuD (f := Value.substLifetimes σ) (g := σ)
    (fun v => Value.P3DBackTuD.of_nodeMap_tuD (Value.nodeMap_substLifetimes_tuD σ)
      (Value.nodeHeads_substLifetimes_tuD σ) v) htr hΦ (fun k a η hη => by
      have h' := Env.chain_substLifetimes_of (σ := σ) hη
      rw [← Call.Env.iterate_outFrames_substLifetimes] at h'
      have hk := outFrames_iter_elems_eq_tuD k he
      cases h1 : Env.outFrames^[k] (Ω.mapValuesTuD (Value.substLifetimes σ))
      cases h2 : Env.outFrames^[k] (Ω.substLifetimes σ)
      rw [h1, h2] at hk
      simp only at hk
      rw [h2] at h'
      cases hk
      exact h')
    (Value.P3DSoftBackTuD.of_nodeMap_tuD (Value.nodeMap_substLifetimes_tuD σ)
      (Value.nodeHeads_substLifetimes_tuD σ) fun _ _ h => Value.softNode_substLifetimes_tuD σ h))


/-- **P3D across an injective renaming fixing the tracked lifetimes and the frozen sets** (twin of
    `Env.TrackedUncrossable.substLifetimes_fix`). -/
theorem Env.P3D.substLifetimes_fix {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {σ : Lifetime → Lifetime} (hinj : Function.Injective σ) (hfix : ∀ k, ∀ a ∈ L k, σ a = a)
    (hfixΦ : ∀ k, ∀ a ∈ Φ k, σ a = a) (h : Env.P3D D L Φ Ω) :
    Env.P3D D L Φ (Ω.substLifetimes σ) := by
  refine h.substLifetimes σ (fun k a ha hn => ?_) (fun k a hn hm => hn ?_)
  · have he : σ a = a := hinj (hfix k (σ a) ha)
    rw [he] at ha hn
    exact ⟨ha, hn⟩
  · rw [hfixΦ k a hm]
    exact hm

/-- Two lists related to a common one are related. -/
theorem List.Forall₂.join_tuD {α β γ : Type} {R : α → γ → Prop} {S : β → γ → Prop}
    {T : α → β → Prop} (hT : ∀ a b c, R a c → S b c → T a b) :
    ∀ {l₁ : List α} {l₂ : List β} {l : List γ}, List.Forall₂ R l₁ l → List.Forall₂ S l₂ l →
      List.Forall₂ T l₁ l₂
  | [], _, [], .nil, h₂ => by cases h₂; exact .nil
  | _ :: _, _, _ :: _, .cons hr h₁, h₂ => by
      cases h₂ with
      | cons hs h₂' => exact .cons (hT _ _ _ hr hs) (List.Forall₂.join_tuD hT h₁ h₂')

/-- **P3D across the erasure of the cyclic sets** (`Env.CyclicSetsEq`; twin of
    `Env.TrackedUncrossable.of_cyclicSetsEq`). -/
theorem Env.P3D.of_cyclicSetsEq {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (h : Env.P3D D L Φ Ω) (hE : Env.CyclicSetsEq Ω Ω')
    (hC : Env.ChainSubTuD Ω Ω') :
    Env.P3D D L Φ Ω' := by
  have hfr : Ω.frames = Ω'.frames := by
    have h₁ := Env.mapValuesTuD_frames Value.eraseCyclicSets Ω
    have h₂ := Env.mapValuesTuD_frames Value.eraseCyclicSets Ω'
    have he : Ω.mapValuesTuD Value.eraseCyclicSets = Ω'.mapValuesTuD Value.eraseCyclicSets := hE
    rw [← h₁, ← h₂, he]
  have hrel : List.Forall₂ (fun p p' : Binder × Value =>
      p.1 = p'.1 ∧ p.2.eraseCyclicSets = p'.2.eraseCyclicSets) Ω.bindings Ω'.bindings := by
    have h₁ := Env.mapValuesTuD_forall₂ Value.eraseCyclicSets Ω
    have h₂ := Env.mapValuesTuD_forall₂ Value.eraseCyclicSets Ω'
    have he : Ω.mapValuesTuD Value.eraseCyclicSets = Ω'.mapValuesTuD Value.eraseCyclicSets := hE
    rw [he] at h₁
    exact List.Forall₂.join_tuD (fun _ _ _ h h' => ⟨h.1.trans h'.1.symm, h.2 ▸ h'.2 ▸ rfl⟩) h₁ h₂
  exact h.of_bindingsRel_tuD (f := id) hfr hrel
    (fun _ _ hR => Value.P3DBackTuD.of_eraseCyclicSets_tuD hR)
    (fun _ _ ha hn => ⟨ha, hn⟩) (fun _ _ hn => hn) hC
    (fun _ _ hR => Value.P3DSoftBackTuD.of_eraseCyclicSets_tuD hR)

/-- **P3D across an injective renaming fixing the frozen lifetimes**, for the live lifetimes,
    under P2 (`Φ k ⊆ Γ.frozen`); twin of `Env.TrackedUncrossable.substLifetimes_live`. -/
theorem Env.P3D.substLifetimes_live {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env}
    {σ : Lifetime → Lifetime} (hinj : Function.Injective σ) (hfix : ∀ a ∈ Γ.frozen, σ a = a)
    (hP2 : ∀ k, Φ k ⊆ Γ.frozen) (h : Env.P3D D (fun _ => Γ.live) Φ Ω) :
    Env.P3D D (fun _ => Γ.live.image σ) Φ (Ω.substLifetimes σ) := by
  refine h.substLifetimes σ (fun k a hl hn => ?_) (fun k a hn hm => hn ?_)
  · obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hl
    exact ⟨hinj he ▸ hb, fun hm => hn (by rw [hfix a (hP2 k hm)]; exact hm)⟩
  · rw [hfix a (hP2 k hm)]
    exact hm

/-- **P3D across a collapse of lifetimes, in the live-family form** (Reorg-CollapseLifetimes
    maps `α`, live and not frozen, to `β`, fixing every other lifetime); twin of
    `Env.TrackedUncrossable.collapse_live`. -/
theorem Env.P3D.collapse_live {Γ Γ' : BC.LftCtx} {Ω : Env} {σ : Lifetime → Lifetime}
    {α : Lifetime} (hfix : ∀ a ≠ α, σ a = a) (hα : α ∈ Γ.live) (hαf : α ∉ Γ.frozen)
    (hlive : ∀ a, a ≠ α → a ∈ Γ'.live → a ∈ Γ.live) (hfrz : ∀ a ∈ Γ.frozen, a ∈ Γ'.frozen)
    (h : Env.P3D D (fun _ => Γ.live) (fun _ => Γ.frozen) Ω) :
    Env.P3D D (fun _ => Γ'.live) (fun _ => Γ'.frozen) (Ω.substLifetimes σ) := by
  refine h.substLifetimes σ (fun k a hl hn => ?_) (fun k a hn hm => ?_)
  · by_cases ha : a = α
    · subst ha
      exact ⟨hα, hαf⟩
    · rw [hfix a ha] at hl hn
      exact ⟨hlive a ha hl, fun hf => hn (hfrz a hf)⟩
  · have ha : a ≠ α := fun he => hαf (he ▸ hm)
    rw [hfix a ha] at hn
    exact hn (hfrz a hm)

/-- **TU for a fresh lifetime added to the tracked family** (a birth: no borrow carries it); twin
    of `Env.TrackedUncrossable.insert_fresh`. Landing does not read the tracked family. -/
theorem Env.P3D.insert_fresh {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env}
    {L : Finset Lifetime} {γ : Lifetime} (hval : Env.AllValidLifetimes Γ Ω)
    (hγl : γ ∉ Γ.live) (hγh : γ ∉ Ω.hidden) (h : Env.P3D D (fun _ => L) Φ Ω) :
    Env.P3D D (fun _ => insert γ L) Φ Ω := by
  refine ⟨fun k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr => ?_, h.2⟩
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings :=
    Call.Env.mem_bindings_of_mem_iterate_outFrames k (List.mem_of_getElem? hb)
  have hv := (hval _ hmem).read hr
  have hne : ∀ a, BC.LftLive (Env.hctx Γ Ω) a → a ≠ γ := fun a ha he => by
    subst he
    rcases (Env.hctx_live_mem_iff Γ Ω a).mp ha with h' | h'
    · exact hγl h'
    · exact hγh h'
  refine h.1 k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr ?_
  rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
  · rcases Finset.mem_insert.mp hl with he | hl
    · exact absurd he (hne α₀ hv.1)
    · exact .inl ⟨hl, hn⟩
  · subst ha
    rcases Finset.mem_insert.mp hl with he | hl
    · exact absurd he (hne a (BC.LftValid_some.mp hv.2.1))
    · exact .inr ⟨a, rfl, hl, hn⟩

/-- **P3D across the update of one binding whose value pulls back** (`Value.P3DBackTuD` at the
    identity). -/
theorem Env.P3D.update_back_tuD {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat} {b : Binder}
    {root out : Value} (h : Env.P3D D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hb : Value.P3DBackTuD D id root out)
    (hC : Env.ChainSubTuD Ω (Ω.update i out))
    (hbs : Value.P3DSoftBackTuD D id root out) :
    Env.P3D D L Φ (Ω.update i out) := by
  refine h.update_tuD hget (fun k S ℓ α₀ α τ_p_0 τ_p w hm htr hcr => ?_)
    (fun k P α₀ hl hn => ?_) hC (fun k P α₀ hs hn => ?_)
  rotate_left 2
  · rcases hbs Ω Ω (fun _ _ h => h) P α₀ hs with hL | ⟨P₀, α₀', hl₀, hα₀, hlift⟩
    · exact .inl hL
    · have he : α₀ = α₀' := hα₀
      subst he
      exact .inr ⟨P₀, α₀, hl₀, hn, hlift⟩
  · obtain ⟨S₀, ℓ', α₀', α', τ₁, τ₂, w₀, hr₀, hα₀, hα, hcr₀⟩ :=
      hb.1 S ℓ α₀ α τ_p_0 τ_p w hm hcr
    have he : α₀ = α₀' := hα₀
    subst he
    refine ⟨S₀, ℓ', α₀, α', τ₁, τ₂, w₀, hr₀, ?_, hcr₀⟩
    rcases htr with h₀ | ⟨a, rfl, hla, hn⟩
    · exact .inl h₀
    · rcases hα with hα | hα
      · cases α' with
        | none => simp at hα
        | some a' =>
            simp only [Option.map_some, id, Option.some.injEq] at hα
            subst hα
            exact .inr ⟨a, rfl, hla, hn⟩
      · cases hα
  · rcases hb.2 _ _ (fun _ _ h => h) P α₀ hl with hL | ⟨P₀, α₀', hl₀, hα₀, hlift⟩
    · exact .inl hL
    · have he : α₀ = α₀' := hα₀
      subst he
      exact .inr ⟨P₀, α₀, hl₀, hn, hlift⟩

/-- A write at a binding's root is its update. -/
theorem EnvWrite.eq_update_tuD {Ω Ω' : Env} {i : Nat} {v v' : Value}
    (hl : Ω.lookup i = some v) (hw : EnvWrite Ω ⟨i, []⟩ v' Ω') : Ω' = Ω.update i v' := by
  cases hw with
  | @base root out hl' hwr hΩ =>
      rw [hl] at hl'
      cases hl'
      rw [hΩ, Write.nil_eq_tuD hwr]

/-- **P3D across the rewrite of one shared borrow's type annotations** (`DirectRefine.initial`,
    `.current`): a shared borrow is passed by no folded spine and is no loan. Round m178A: at the
    empty tracked family (`Env.P3D.update_deadEnd_tuD`). -/
theorem Env.P3D.shrBorrow_retype {Φ : Nat → Finset Lifetime} {Ω Ω' : Env} {i : Nat}
    {v v' : Value} {Pi : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ'₀ τ' : BC.Ty}
    {α : Option Lifetime} (h : Env.P3D D (fun _ => ∅) Φ Ω) (hl : Ω.lookup i = some v)
    (hwv : Write v Pi (.shrBorrow ℓ α₀ τ'₀ α τ') v')
    (hw : EnvWrite Ω ⟨i, []⟩ v' Ω')
    (hC : Env.ChainSubTuD Ω Ω') :
    Env.P3D D (fun _ => ∅) Φ Ω' := by
  obtain rfl := EnvWrite.eq_update_tuD hl hw
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = v at hroot
  subst hroot
  have hxS : ∀ e Y, ¬ (Value.shrBorrow ℓ α₀ τ'₀ α τ').FoldedSpineAlong (e :: Y) :=
    Value.noSpine_tuD fun e c hc _ => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  exact h.update_deadEnd_tuD hget hwv hxS
    (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ he => by cases he))
    hC

/-- **P3D across one checked refinement step** (`DirectRefine`; twin of
    `Env.TrackedUncrossable.directRefine`; round m178A: at the empty tracked family, as
    `Env.P3D.shrBorrow_retype`). -/
theorem Env.P3D.directRefine {Δ : TyVarCtx} {Γ : LftCtx} {Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} (h : Env.P3D D (fun _ => ∅) Φ Ω) (hs : DirectRefine D Δ Γ Ω Ω')
    (hC : Env.ChainSubTuD Ω Ω') :
    Env.P3D D (fun _ => ∅) Φ Ω' := by
  cases hs with
  | physical hl _ _ _ _ hw hi _ =>
      cases hw with
      | base _ _ hΩ =>
          subst hΩ
          exact h.of_outFrames_eq (Env.outFrames_update_of_lt Ω _ _ hi) hC
  | initial hl _ _ _ hwv _ hw => exact h.shrBorrow_retype hl hwv hw hC
  | current hl _ _ _ _ hwv _ hw => exact h.shrBorrow_retype hl hwv hw hC
  | cyclic hl _ _ _ _ _ hw hsf =>
      obtain rfl := EnvWrite.eq_update_tuD hl hw
      obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
      change root₀ = _ at hroot
      subst hroot
      exact h.update_back_tuD hget (Value.P3DBackTuD.of_spineFixed hsf) hC
        (Value.P3DSoftBackTuD.of_spineFixed hsf)

/-- Proof-only: **every checked refinement step keeps the anchor chains at every depth** (the
    premise of the refinement transports of P3D, read by the hiding-chain disjunct of
    `Value.LandedAt`). -/
def DirectRefine.ChainsKeptTuD (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Prop :=
  ∀ a b, DirectRefine D Δ Γ a b →
    Env.ChainSubTuD a b

/-- **P3D across a checked refinement** (`Refine`; round m178A: at the empty tracked family). -/
theorem Env.P3D.refine {Δ : TyVarCtx} {Γ : LftCtx} {Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (hr : Refine D Δ Γ Ω Ω') (hC : DirectRefine.ChainsKeptTuD D Δ Γ) (h : Env.P3D D (fun _ => ∅) Φ Ω) :
    Env.P3D D (fun _ => ∅) Φ Ω' := by
  induction hr with
  | refl he => exact he ▸ h
  | step h₁ _ ih => exact ih (h.directRefine h₁ (hC _ _ h₁))

/-- **P3D across the initial preparation** (round m178A: at the empty tracked family). -/
theorem Env.P3D.initialPreparation {Δ : TyVarCtx} {Γ : LftCtx} {Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} (hp : InitialPreparation D Δ Γ Ω Ω') (hC : DirectRefine.ChainsKeptTuD D Δ Γ)
    (h : Env.P3D D (fun _ => ∅) Φ Ω) : Env.P3D D (fun _ => ∅) Φ Ω' :=
  h.refine hp.refinement hC

/-- **P3D across the cyclic preparation** (round m178A: at the empty tracked family). -/
theorem Env.P3D.cyclicPreparation {Δ : TyVarCtx} {Γ : LftCtx} {Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} (hp : CyclicPreparation D Δ Γ Ω Ω') (hC : DirectRefine.ChainsKeptTuD D Δ Γ)
    (h : Env.P3D D (fun _ => ∅) Φ Ω) : Env.P3D D (fun _ => ∅) Φ Ω' :=
  h.refine hp.refinement hC

end BorrowCheck.LLBCA

end
