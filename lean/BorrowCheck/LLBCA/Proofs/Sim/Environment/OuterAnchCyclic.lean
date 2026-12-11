module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchKit
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.CyclicSetsEq
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport

@[expose] public section

/-!
# `outer_anchor` ignores the stored cyclic sets (round m151D)

Twin of `Value.AnchOK_m149A.of_eraseCyclicSets` (round m149A) for the stored form.
-/

namespace BorrowCheck.LLBCA

theorem Value.anchChildOk_eraseCyclicSets_m151D (S : Lifetime → Prop) (v : Value) :
    v.eraseCyclicSets.AnchChildOk_m148I S ↔ v.AnchChildOk_m148I S := by
  cases v with
  | bot ov τ =>
      cases ov with
      | none => exact Iff.rfl
      | some w => exact Iff.rfl
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov =>
      cases ov with
      | none => exact Iff.rfl
      | some w => exact Iff.rfl
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | adt | fnPtr | ifThenElse | variants => exact Iff.rfl

theorem Value.isVariantsNode_eraseCyclicSets_m637 (v : Value) :
    v.eraseCyclicSets.IsVariantsNode ↔ v.IsVariantsNode := by
  cases v with
  | bot o | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some => simp [Value.eraseCyclicSets, Value.IsVariantsNode]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | variants | fnPtr
    | ifThenElse =>
      simp [Value.eraseCyclicSets, Value.IsVariantsNode]

theorem Value.structAlong_eraseCyclicSets_m151D {v v₁ : Value} {P : PathElems}
    (he : v.eraseCyclicSets = v₁.eraseCyclicSets) (h : v.StructAlong P) : v₁.StructAlong P :=
  Value.StructAlong.of_sim_m637 (fun a b => a.eraseCyclicSets = b.eraseCyclicSets)
    (fun a b e c hab hc => by
      have hx : (b.visibleChildAt e).map Value.eraseCyclicSets = some c.eraseCyclicSets := by
        rw [← Value.visibleChildAt_eraseCyclicSets, ← hab, Value.visibleChildAt_eraseCyclicSets, hc]
        rfl
      obtain ⟨d, hd, hde⟩ := Option.map_eq_some_iff.mp hx
      exact ⟨d, hd, hde.symm⟩)
    (fun a b hab hb => (Value.isVariantsNode_eraseCyclicSets_m637 a).mp
      (hab ▸ (Value.isVariantsNode_eraseCyclicSets_m637 b).mpr hb))
    he h

/-- **The stored form on a root only reads what the stored cyclic sets do not affect.** -/
theorem Value.AnchStored_m151D.of_eraseCyclicSets {G : Finset Lifetime} {root root' : Value}
    (h : root.AnchStored_m151D G) (he : root'.eraseCyclicSets = root.eraseCyclicSets) :
    root'.AnchStored_m151D G := by
  have hvis : ∀ {Q}, root'.VisibleAlong Q → root.VisibleAlong Q := by
    intro Q hv
    rw [← Value.visibleAlong_eraseCyclicSets, ← he, Value.visibleAlong_eraseCyclicSets]
    exact hv
  refine ⟨?_, ?_⟩
  · intro Q a τ_p₁ τ_c₁ β τ_f c hv hrK
    obtain ⟨r₁, hr₁, hre⟩ := hrK.cyclicSetsEq he
    obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets hre.symm
    rw [← Value.anchChildOk_eraseCyclicSets_m151D, ← hu, Value.anchChildOk_eraseCyclicSets_m151D]
    exact h.child Q a τ_p₁ τ_c₁ β τ_f u (hvis hv) hr₁
  · intro Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hv hrK hR hrM
    obtain ⟨r₁, hr₁, hre⟩ := hrK.cyclicSetsEq he
    obtain ⟨c₁, rfl, hc₁⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets hre.symm
    obtain ⟨u, rfl, hu⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets hc₁
    obtain ⟨n₁, hn₁, hne⟩ := hrM.cyclicSetsEq hu.symm
    obtain ⟨w₁, rfl, -⟩ := Value.eq_mutBorrow_of_eraseCyclicSets hne.symm
    exact h.mb Q a τ_p₁ τ_c₁ β τ_f γ u R ℓ α₀ α τ_p_0 τ_p w₁ (hvis hv) hr₁
      (Value.structAlong_eraseCyclicSets_m151D hu.symm hR) hn₁

mutual
/-- The peel commutes with the erasure of the stored cyclic sets (round m160A). -/
theorem Value.peelW_eraseCyclicSets_m160A :
    ∀ v : Value, v.eraseCyclicSets.peelW_m155I = v.peelW_m155I.eraseCyclicSets
  | .lit .. | .fnPtr .. | .resBorrow .. | .cyclicResBorrow .. | .mutLoan .. | .shrBorrow ..
  | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan .. | .deadShrBorrow _ _ _ none
  | .bot none _ => by
      simp only [Value.eraseCyclicSets, Value.peelW_m155I]
  | .var _ c | .cyclicMutBorrow _ _ _ _ _ _ _ c | .pinnedMutBorrow _ _ _ _ _ _ c
  | .cyclicResLoan _ _ _ _ _ _ _ c | .mutBorrow _ _ _ _ _ c | .virtualMutLoan _ _ c _ _
  | .fakeMutLoan _ c | .shrLoan _ _ _ c | .ifThenElse _ _ c _ _ | .resLoan _ _ _ _ _ c _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ c | .activatedResBorrow _ _ _ _ c | .box c | .bot (some c) _
  | .deadMutBorrow _ _ _ _ _ (some c) | .deadShrBorrow _ _ _ (some c) => by
      simp only [Value.eraseCyclicSets, Value.peelW_m155I, Value.peelW_eraseCyclicSets_m160A c]
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => by
      simp only [Value.eraseCyclicSets, Value.peelW_m155I, Values.peelW_eraseCyclicSets_m160A vs]

theorem Values.peelW_eraseCyclicSets_m160A :
    ∀ vs : List Value,
      Values.peelW_m155I (Values.eraseCyclicSets vs) =
        Values.eraseCyclicSets (Values.peelW_m155I vs)
  | [] => rfl
  | v :: vs => by
      simp only [Values.eraseCyclicSets, Values.peelW_m155I, Value.peelW_eraseCyclicSets_m160A v,
        Values.peelW_eraseCyclicSets_m160A vs]
end

/-- **The peeled per-root form only reads what the stored cyclic sets do not affect.** -/
theorem Value.AnchStoredP_m155I.of_eraseCyclicSets {G : Finset Lifetime} {root root' : Value}
    (h : root.AnchStoredP_m155I G) (he : root'.eraseCyclicSets = root.eraseCyclicSets) :
    root'.AnchStoredP_m155I G :=
  Value.AnchStored_m151D.of_eraseCyclicSets h (by
    rw [← Value.peelW_eraseCyclicSets_m160A, ← Value.peelW_eraseCyclicSets_m160A, he])

end BorrowCheck.LLBCA

end
