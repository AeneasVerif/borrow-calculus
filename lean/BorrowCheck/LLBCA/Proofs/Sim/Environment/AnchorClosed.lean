module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Stage7Env
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained

/-!
# The field context of an anchored fold in `Γ^Ω`

Proof-only (G-7, `reports/bc3-assess-g7.md` §2). Forgettable-Adt types the fields of a fold with
hidden list `η⃗` and anchor `ζ` in `Γ_h = Γ ∪ {η⃗, ζ ≤ η⃗}`. Since fix (i), `Γ^Ω` holds every
anchor pair of `anchors(Ω)` whose anchor is live (`Env.hctxAnchors`), so for a fold of a binding
of `Ω` the field context of `Γ^Ω` is `Γ^Ω` itself (`Value.AnchorClosed.extend_eq`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Extending a context by the hidden list of a fold and its anchor pairs gives the context back
    when the hidden lifetimes are live and every anchor pair with a live anchor is already a
    constraint (the dead-anchor case is `BC.LftCtx.extend_anchor_eq_of_live`). -/
theorem BC.LftCtx.extend_anchor_eq_of_mem {Γ : BC.LftCtx} {ηs : List Lifetime}
    {ζ : Option Lifetime} (hlive : ∀ η ∈ ηs, η ∈ Γ.live)
    (hpairs : ∀ z η, ζ = some z → η ∈ ηs → z ∈ Γ.live →
      (⟨z, η⟩ : BC.LftConstraint) ∈ Γ.constraints) :
    Γ.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
      (⟨some ζ, some η⟩ : BC.LftOptConstraint)) = Γ := by
  have hC := BC.anchorConstraints_longer ζ ηs
  have hL : ∀ x, x ∈ Γ.live ∨ x ∈ ηs ↔ x ∈ Γ.live :=
    fun x => ⟨fun h => h.elim id (hlive x), Or.inl⟩
  rw [BC.LftCtx.extend_eq_extendPre_of_longer hC]
  apply BorrowCheck.BC.LftCtx.ext
  · ext x
    rw [BC.LftCtx.mem_extendPre_live, hL]
  · rfl
  · ext ⟨u, w⟩
    refine ⟨fun h => ?_, fun h => Finset.mem_union_left _ h⟩
    rcases BC.LftCtx.mem_extendPre_constraints h with h | ⟨⟨c, hc, hu, hw⟩, hul, -⟩
    · exact h
    · simp only [List.mem_flatMap, List.mem_map, Option.mem_toList] at hc
      obtain ⟨z, rfl, η, hη, rfl⟩ := hc
      cases hu
      cases hw
      rw [BC.LftCtx.mem_extendPre_live, hL] at hul
      exact hpairs u w rfl hη hul

/-- An anchor pair `z ≤ η` of `Ω` with `z` live in `Γ^Ω` is a constraint of `Γ^Ω`. -/
theorem Env.hctx_has_anchor {Γ : BC.LftCtx} {Ω : Env} {z η : Lifetime}
    (hp : (z, η) ∈ Ω.anchors) (hz : z ∈ (Env.hctx Γ Ω).live) :
    (⟨z, η⟩ : BC.LftConstraint) ∈ (Env.hctx Γ Ω).constraints := by
  classical
  have hη : η ∈ Ω.hidden := Env.mem_hidden_of_mem_anchors hp
  refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, ?_⟩)
  · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(z, η), List.mem_filter.mpr ⟨hp, by simpa using hη⟩, rfl⟩)
  · simpa [Env.hctx, List.mem_toFinset] using hz

/-- `v`'s folds are anchor-closed in `K`: every anchor pair `z ≤ η` of a fold of `v` whose
    anchor `z` is live in `K` is a constraint of `K`. -/
def Value.AnchorClosed (K : BC.LftCtx) (v : Value) : Prop :=
  ∀ ηs z, (ηs, some z) ∈ v.folds → z ∈ K.live → ∀ η ∈ ηs,
    (⟨z, η⟩ : BC.LftConstraint) ∈ K.constraints

/-- Anchor-closedness passes to read values. -/
theorem Value.AnchorClosed.read {K : BC.LftCtx} {v r : Value} {P : PathElems}
    (h : v.AnchorClosed K) (hr : Read v P r) : r.AnchorClosed K :=
  fun ηs z hf => h ηs z (hr.folds_subset _ hf)

/-- Every binding of `Ω` is anchor-closed in `Γ^Ω`. -/
theorem Env.anchorClosed_of_mem {Γ : BC.LftCtx} {Ω : Env} {b : Binder} {v : Value}
    (hm : (b, v) ∈ Ω.bindings) : v.AnchorClosed (Env.hctx Γ Ω) := by
  intro ηs z hf hz η hη
  refine Env.hctx_has_anchor (Env.mem_anchors.mpr ⟨ηs, ?_, hη⟩) hz
  exact List.mem_flatMap.mpr ⟨(b, v), hm, hf⟩

/-- A value read in `Ω` is anchor-closed in `Γ^Ω`. -/
theorem EnvRead.anchorClosed {Γ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value}
    (hr : EnvRead Ω π v) : v.AnchorClosed (Env.hctx Γ Ω) := by
  cases hr with
  | base hl hinner =>
      obtain ⟨⟨b, r⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hl
      simp only at hv
      subst hv
      exact (Env.anchorClosed_of_mem (List.mem_of_getElem? hget)).read hinner

/-- **The field context of an anchored fold is the context** (G-7, `reports/bc3-assess-g7.md`
    §2): for an anchor-closed fold whose hidden lifetimes are live, Forgettable-Adt's field context
    `K ∪ {η⃗, ζ ≤ η⃗}` is `K`. With `K = Γ^Ω` and a fold of a binding of `Ω`, both premises hold
    (`Env.anchorClosed_of_mem`, `hidden_wf`). -/
theorem Value.AnchorClosed.extend_eq {K : BC.LftCtx} {T : String} {n : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool}
    (h : (Value.adt T n cons αs τs vs ηs ζ φ).AnchorClosed K) (hlive : ∀ η ∈ ηs, η ∈ K.live) :
    K.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
      (⟨some ζ, some η⟩ : BC.LftOptConstraint)) = K := by
  refine BC.LftCtx.extend_anchor_eq_of_mem hlive fun z η hζ hη hz => ?_
  subst hζ
  exact h ηs z (by simp [Value.folds]) hz η hη

end BorrowCheck.LLBCA

end
