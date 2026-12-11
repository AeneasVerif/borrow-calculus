module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXCore
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableExpand
public import BorrowCheck.LLBCA.Proofs.Sim.Switch.ExpandLandingKit

/-!
# P3 at exposed borrows: the symbolic expansion (round m23, w1)

The X twin of `Env.TrackedUncrossable.expandFn` (`reports/bc3-w3-m28.md` §3). The exposure of a
borrow of the expansion pulls back along `Value.backProjs`: the folded spines by
`Value.foldedSpineAlong_back_expandFn`, the deep-⊥ and activated-content positions forward by
`Value.BelowBotD.expandFn_m19` and `Value.InArlArbContent.expandFn_m19` (round m19), whose paths
`Value.trProjs` undo `Value.backProjs` (`Value.trProjs_backProjs_m23`). The deep-⊥ transport reads
the declarations' well-formedness and the guards' agreement (`hD`, `hg`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **`Value.trProjs` undoes `Value.backProjs`** at a path read in the expansion. -/
theorem Value.trProjs_backProjs_m23 (s : SymbolicId) (c : Bool) (v : Value) (S' : PathElems)
    {y' : Value} (h : Read (v.expandFn s c) S' y') :
    Value.trProjs s v (v.backProjs s S') = S' := by
  obtain ⟨n, hn⟩ : ∃ n, sizeOf v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v S' y' with
  | _ n ih =>
  cases hg : v.isGuard s with
  | true =>
      obtain ⟨b', w, τ₀, τ, hv⟩ := Value.isGuard_iff.mp hg
      have hc : v.childAt .ifThenElse = some w := by rw [hv]; rfl
      rw [Value.backProjs_guard hg hc]
      have h' := h
      rw [hv, Value.expandFn_guard] at h'
      have ih' := ih _ (hn ▸ Value.sizeOf_childAt hc) w S' h' rfl
      subst hv
      rw [Value.trProjs_cons_guard]
      exact ih'
  | false =>
      cases S' with
      | nil =>
          rw [Value.backProjs_nil hg]
          rfl
      | cons e S'' =>
          obtain ⟨c', hc', hr⟩ := Read.cons_iff.mp h
          rw [Value.childAt_expand s c v e (Value.not_guard hg)] at hc'
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc'
          rw [Value.backProjs_cons hg hu, Value.trProjs_cons_of_ne (Value.not_guard hg) hu,
            ih _ (hn ▸ Value.sizeOf_childAt hu) u S'' hr rfl]

/-- **The exposure pulls back across the expansion**, along `Value.backProjs`. -/
theorem Value.ExposedMB.of_expandFn_m23 (hD : D.WellFormed) {s : SymbolicId} {c : Bool}
    {root : Value} {S' : PathElems} {y' : Value} (hr : Read (root.expandFn s c) S' y')
    (hg : root.GuardsAgree s c) (h : (root.expandFn s c).ExposedMB D S') :
    root.ExposedMB D (root.backProjs s S') := by
  have htr := Value.trProjs_backProjs_m23 s c root S' hr
  refine ⟨Value.foldedSpineAlong_back_expandFn s c root S' h.1, fun hb => h.2.1 ?_,
    fun ha => h.2.2 ?_⟩
  · have h₁ := hb.expandFn_m19 hD hg
    rwa [htr] at h₁
  · have h₁ := ha.expandFn_m19 (s := s) (c := c)
    rwa [htr] at h₁

/-- **P3-X across a symbolic expansion** (twin of `Env.TrackedUncrossable.expandFn`), when the
    guards on `s` agree with `c` (`hg`, as at the producer `Env.SimInvariant.expandFn`). -/
theorem Env.TrackedUncrossableX.expandFn_m23 {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (s : SymbolicId) (c : Bool) (hD : D.WellFormed) (hg : Ω.GuardsAgree s c)
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) :
    Env.TrackedUncrossableX D L Φ (Ω.expandFn s c) := by
  intro d π x root' ℓ α₀ α τ₁ τ₂ w' ho hb hr htr hx hcr
  rw [Call.Env.iterate_outFrames_expandFn] at ho hb
  have ho' : ∀ P, (Env.outFrames^[d] Ω).OutsideCurFrame ⟨π.pos, P⟩ := by
    intro P
    unfold Env.OutsideCurFrame at ho ⊢
    rw [Env.expand_curFrame, Env.expand_bindings, List.length_map] at ho
    exact ho
  rw [Env.expand_bindings, List.getElem?_map] at hb
  obtain ⟨⟨b, root⟩, hv, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hgr : root.GuardsAgree s c := by
    intro P b' w τ_i_0 τ hite
    have hv' := hv
    rw [Env.iterate_outFrames_getElem?] at hv'
    have hl : Ω.lookup (Call.Env.outOffset d Ω + π.pos) = some root := by
      simp [Env.lookup, hv']
    exact hg (π := ⟨Call.Env.outOffset d Ω + π.pos, P⟩) (.base hl hite)
  obtain ⟨⟨τ₁', τ₂', w, hr₀⟩, hcr₀⟩ := Value.WrapCrossableAt.of_expandFn hr hcr
  exact hP3 d ⟨π.pos, root.backProjs s π.projs⟩ x root ℓ α₀ α τ₁' τ₂' w (ho' _) hv hr₀ htr
    (hx.of_expandFn_m23 hD hr hgr) hcr₀

end BorrowCheck.LLBCA

end
