module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2Transfers
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2OuterPerm
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitValue

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # The invariant kit at a producer's target, from the source's `dead_forms_outer`

`reports/bc3-w2-r19.md` Part 2. The last stored field of the kit that producers used to take from
the (now deleted) bridge `kitTODO` is `outer_prot_forms` (`Env.OuterProtForms`). A producer
whose source satisfies `sim_inv` has the source's `dead_forms_outer` (derived,
`Env.SimInvariant.deadFormsOuter`); the target's `outer_prot_forms` follows from three step facts
(`Env.SimKitH.of_outerKept`):
* the outer subjects are kept (`Env.OuterSubjectsKept`);
* the forms transfer (`Env.FormsTransfer`);
* the frozen alternative is kept (`Env.FrozenKept`).
For a step keeping the outer frames' bindings, the hidden lifetimes, the anchor pairs, the hidden
extension and the current frame's length, all three are immediate
(`Env.SimKitH.of_outerBindings`). Proof-only. -/

/-- **The outer subjects are kept by a step keeping the outer frames' bindings**, the hidden
    lifetimes, the anchor pairs and the current frame's length. -/
theorem Env.OuterSubjectsKept.of_outerBindings {Ω Ω' : Env}
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.OuterSubjectsKept Ω Ω' := by
  intro π_b ℓ α₀ τ_p_0 τ_p w hr hfold ho
  have ho₀ : Ω.OutsideCurFrame π_b := by
    unfold Env.OutsideCurFrame at ho ⊢
    rwa [← hcur]
  have hb := hout π_b.pos ho₀
  have hread : ∀ {ρ : Path} {x : Value}, ρ.pos = π_b.pos → (EnvRead Ω' ρ x ↔ EnvRead Ω ρ x) :=
    fun hρ => by rw [EnvRead.iff_bindings, EnvRead.iff_bindings, hρ, hb]
  refine ⟨π_b, ℓ, τ_p_0, (hread rfl).mp hr, ?_, ho₀⟩
  rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrQ, hm⟩
  exact hfold ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, (hread hpos).mpr hrQ,
    by rwa [Env.chain_congr_perm hH hA α₀]⟩

/-- **The invariant kit at a producer's target**: the conjuncts `Env.SimKitB` of the target, and
    `outer_prot_forms` from the source's `dead_forms_outer` along a step keeping the outer
    subjects, transferring the forms and keeping the frozen alternative. -/
theorem Env.SimKitH.of_outerKept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (hdo : Env.DeadFormsOuter D Δ Γ Ω) (hk : Env.SimKitB D Δ Γ' Ω')
    (hkept : Env.OuterSubjectsKept Ω Ω') (hft : Env.FormsTransfer D Δ Γ Γ' Ω Ω')
    (hfrz : Env.FrozenKept Γ Γ' Ω Ω') : Env.SimKitH D Δ Γ' [] Ω' := by
  have hc : Env.consAnonList [] Ω' = Ω' := Env.consAnonList_nil Ω'
  refine ⟨hc ▸ hk.pmbAnchorsHidden, hc ▸ hk.phiFoldExists, ?_⟩
  rw [hc]
  exact .of_deadFormsOuter (hdo.of_outerKept hkept hft hfrz)

/-- **The invariant kit at the target of a step keeping the outer frames** (the retargetings and
    rewrites of the current frame): the source satisfies `sim_inv`, and the step keeps the outer
    frames' bindings, the hidden lifetimes, the anchor pairs, the hidden extension and the current
    frame's length. -/
theorem Env.SimKitH.of_outerBindings {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hk : Env.SimKitB D Δ Γ Ω')
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hK : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Env.SimKitH D Δ Γ [] Ω' := by
  have hdo : Env.DeadFormsOuter D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.deadFormsOuter
  refine Env.SimKitH.of_outerKept hdo hk (.of_outerBindings hcur hout hH hA)
    (fun w τ h => by rw [hK]; exact h) ?_
  refine Env.FrozenKept.of_eq rfl ?_
  exact Finset.Subset.antisymm
    (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
    (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)

/-- **`outer_prot_forms` across a step keeping the outer frames' bindings** (directly, without the
    source's `sim_inv`): the current frame's length, the bindings outside it, the hidden lifetimes and
    the anchor pairs are kept, so every subject of the target is one of the source, at the same
    position, with the same classes. -/
theorem Env.OuterProtForms.of_outerSame {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.OuterProtForms D Δ Γ Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.OuterProtForms D Δ Γ Ω' := by
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω := Env.hctx_congr hH hA hU
  have hP : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl hA
  have hF : Env.frz Γ Ω' = Env.frz Γ Ω := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
  intro π_b ℓ α₀ τ_p_0 τ_p w hr hfold ho hvis hh hp hnf
  have ho₀ : Ω.OutsideCurFrame π_b := by
    unfold Env.OutsideCurFrame at ho ⊢
    rwa [← hcur]
  have hb := hout π_b.pos ho₀
  have hread : ∀ {ρ : Path} {x : Value}, ρ.pos = π_b.pos → (EnvRead Ω' ρ x ↔ EnvRead Ω ρ x) :=
    fun hρ => by rw [EnvRead.iff_bindings, EnvRead.iff_bindings, hρ, hb]
  rw [hK]
  rw [hP] at hp
  rw [hF] at hnf
  refine h π_b ℓ α₀ τ_p_0 τ_p w ((hread rfl).mp hr) ?_ ho₀ ?_
    (List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh))) hp hnf
  · rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrQ, hm⟩
    exact hfold ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, (hread hpos).mpr hrQ,
      by rwa [Env.chain_congr_perm hH hA α₀]⟩
  · rintro ⟨x, v, hv, hvv⟩
    exact hvis ⟨x, v, by rw [hb]; exact hv, hvv⟩

/-- `Env.OuterProtForms.of_outerSame` with the outer frames themselves kept. -/
theorem Env.OuterProtForms.of_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.OuterProtForms D Δ Γ Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hoF : Ω'.outFrames.bindings = Ω.outFrames.bindings)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.OuterProtForms D Δ Γ Ω' := by
  refine h.of_outerSame hcur (fun j hj => ?_) hH hA hU
  rw [Ω'.bindings_eq_curFrame_append, Ω.bindings_eq_curFrame_append,
    List.getElem?_append_right (hcur ▸ hj), List.getElem?_append_right hj, hcur,
    ← Env.outFrames_bindings, ← Env.outFrames_bindings, hoF]

/-- Proof-only: **every dead plain mutable borrow of `v'` reads back in `v`** with a content of the
    same BC view, and a visible / folded-hiding source position stays so at the target position
    (the value-level premise of `Env.OuterProtForms.of_back`). -/
def Value.OuterBack (v v' : Value) : Prop :=
  ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
    Read v' P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') →
    ∃ (P₀ : PathElems) (w : Value), Read v P₀ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧
      w'.toBC = w.toBC ∧ (v.VisibleAlong P₀ → v'.VisibleAlong P) ∧
      ∀ ch, v.InsideFoldedHidingIn α₀ ch P₀ → v'.InsideFoldedHidingIn α₀ ch P

theorem Value.OuterBack.refl (v : Value) : v.OuterBack v :=
  fun P _ _ _ _ w' h => ⟨P, w', h, rfl, id, fun _ => id⟩

/-- **`outer_prot_forms` across a step whose outer bindings read back** (shifted by `d` positions
    in the current frame): every outer binding of the target at `j + d` is the source's binding at
    `j` up to `Value.OuterBack`, and the hidden lifetimes and anchor pairs are kept. -/
theorem Env.OuterProtForms.of_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.OuterProtForms D Δ Γ Ω) (d : Nat)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length + d)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hb : ∀ j, Ω.curFrame.bindings.length ≤ j → ∀ b v', Ω'.bindings[j + d]? = some (b, v') →
      ∃ v, Ω.bindings[j]? = some (b, v) ∧ v.OuterBack v')
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.OuterProtForms D Δ Γ Ω' := by
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω := Env.hctx_congr hH hA hU
  have hP : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl hA
  have hF : Env.frz Γ Ω' = Env.frz Γ Ω := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
  have hC : Env.chain Ω' = Env.chain Ω := funext fun a => Env.chain_congr_perm hH hA a
  rintro ⟨k, Q⟩ ℓ α₀ τ_p_0 τ_p w' hr hfold ho hvis hh hp hnf
  have hk : Ω'.curFrame.bindings.length ≤ k := ho
  obtain ⟨j, rfl⟩ : ∃ j, k = j + d := ⟨k - d, by omega⟩
  have hj : Ω.curFrame.bindings.length ≤ j := by omega
  obtain ⟨b, v', hb', hrd'⟩ := EnvRead.iff_bindings.mp hr
  obtain ⟨v, hbv, hback⟩ := hb j hj b v' hb'
  obtain ⟨P₀, w, hrd, hwt, hvb, hib⟩ := hback Q ℓ α₀ τ_p_0 τ_p w' hrd'
  rw [hK]
  rw [hP] at hp
  rw [hF] at hnf
  have hform := h ⟨j, P₀⟩ ℓ α₀ τ_p_0 τ_p w (EnvRead.iff_bindings.mpr ⟨b, v, hbv, hrd⟩)
    (fun hi => by
      obtain ⟨b₀, v₀, hb₀, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
      rw [hbv] at hb₀
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₀)
      refine hfold (Env.insideFoldedHidingChain_iff_value.mpr ⟨b, v', hb', ?_⟩)
      rw [hC]
      exact hib _ hin)
    hj
    (fun ⟨x, u, hu, hvu⟩ => by
      rw [hbv] at hu
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hu)
      exact hvis ⟨x, v', hb', hvb hvu⟩)
    (List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh))) hp hnf
  unfold HasType at hform ⊢
  rw [hwt]
  exact hform

/-- Proof-only: `Value.OuterBack` without the visibility clause, for steps read back against the
    source's `dead_forms_outer` (which has no visibility premise). -/
def Value.OuterBackD (v v' : Value) : Prop :=
  ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
    Read v' P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') →
    ∃ (P₀ : PathElems) (w : Value), Read v P₀ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧
      w'.toBC = w.toBC ∧ ∀ ch, v.InsideFoldedHidingIn α₀ ch P₀ → v'.InsideFoldedHidingIn α₀ ch P

theorem Value.OuterBackD.refl (v : Value) : v.OuterBackD v :=
  fun P _ _ _ _ w' h => ⟨P, w', h, rfl, fun _ => id⟩

/-- **`outer_prot_forms` from the source's `dead_forms_outer`** across a step whose outer bindings
    read back (`Value.OuterBackD`, shifted by `d`), keeping the hidden lifetimes and anchor pairs:
    the target's subject is a source subject (any visibility), whose frozen alternative is excluded
    by the target's class. -/
theorem Env.OuterProtForms.of_backD {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.DeadFormsOuter D Δ Γ Ω) (d : Nat)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length + d)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hb : ∀ j, Ω.curFrame.bindings.length ≤ j → ∀ b v', Ω'.bindings[j + d]? = some (b, v') →
      ∃ v, Ω.bindings[j]? = some (b, v) ∧ v.OuterBackD v')
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.OuterProtForms D Δ Γ Ω' := by
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω := Env.hctx_congr hH hA hU
  have hF : Env.frz Γ Ω' = Env.frz Γ Ω := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
  have hC : Env.chain Ω' = Env.chain Ω := funext fun a => Env.chain_congr_perm hH hA a
  rintro ⟨k, Q⟩ ℓ α₀ τ_p_0 τ_p w' hr hfold ho _ _ _ hnf
  have hk : Ω'.curFrame.bindings.length ≤ k := ho
  obtain ⟨j, rfl⟩ : ∃ j, k = j + d := ⟨k - d, by omega⟩
  have hj : Ω.curFrame.bindings.length ≤ j := by omega
  obtain ⟨b, v', hb', hrd'⟩ := EnvRead.iff_bindings.mp hr
  obtain ⟨v, hbv, hback⟩ := hb j hj b v' hb'
  obtain ⟨P₀, w, hrd, hwt, hib⟩ := hback Q ℓ α₀ τ_p_0 τ_p w' hrd'
  rw [hK]
  rw [hF] at hnf
  rcases h ⟨j, P₀⟩ ℓ α₀ τ_p_0 τ_p w (EnvRead.iff_bindings.mpr ⟨b, v, hbv, hrd⟩)
    (fun hi => by
      obtain ⟨b₀, v₀, hb₀, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
      rw [hbv] at hb₀
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₀)
      refine hfold (Env.insideFoldedHidingChain_iff_value.mpr ⟨b, v', hb', ?_⟩)
      rw [hC]
      exact hib _ hin)
    hj with hform | hfz
  · unfold HasType at hform ⊢
    rw [hwt]
    exact hform
  · exact absurd hfz hnf

end BorrowCheck.LLBCA

end
