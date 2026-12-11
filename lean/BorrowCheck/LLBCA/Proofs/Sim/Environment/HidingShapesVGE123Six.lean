module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGE123
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesPromise
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesOrder97
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesMeasure

/-! # VGE: the six counts (round m123D; split out of `HidingShapesVGE123.lean` in round m531A)

Moved verbatim (names kept) from `HidingShapesVGE123.lean` in round m531A (`reports/bc3-wA-m531.md`):
the counts of `Env.lt6_m97D` are defined above the walk's ARB dispatch in the import order, while the
VGE itself is now imported by it (the walk-side ACT-LIFT leaf, `Cleanup/WalkArbActLift531.lean`). -/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m123D): **the six components of `Env.lt6_m97D` at a node** — the first four
    equal, the last two (folded nodes, visible shared loans) not raised. -/
structure Value.SixLe_m123D (v' v : Value) : Prop where
  openMb : v'.openMbCount = v.openMbCount
  rlTrue : v'.rlTrueCount = v.rlTrueCount
  openP : v'.openNodesP_m79C = v.openNodesP_m79C
  open72 : v'.openNodes_m72D = v.openNodes_m72D
  folded : v'.foldedCnt_m81D ≤ v.foldedCnt_m81D
  visShr : v'.visShr_m81D ≤ v.visShr_m81D

theorem Values.sixLe_m123D {vs vs' : List Value} (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length) (hi' : i < vs'.length), Value.SixLe_m123D vs'[i] vs[i]) :
    Values.openMbCount vs' = Values.openMbCount vs ∧
      Values.rlTrueCount vs' = Values.rlTrueCount vs ∧
      Values.openNodesP_m79C vs' = Values.openNodesP_m79C vs ∧
      Values.openNodes_m72D vs' = Values.openNodes_m72D vs ∧
      Values.foldedCnt_m81D vs' ≤ Values.foldedCnt_m81D vs ∧
      Values.visShr_m81D vs' ≤ Values.visShr_m81D vs :=
  ⟨Values.fold_eq_m123D Values.openMbCount Value.openMbCount (· + ·)
      (fun _ _ => by simp [Values.openMbCount]) vs vs' hlen fun i hi hi' => (h i hi hi').openMb,
    Values.fold_eq_m123D Values.rlTrueCount Value.rlTrueCount (· + ·)
      (fun _ _ => by simp [Values.rlTrueCount]) vs vs' hlen fun i hi hi' => (h i hi hi').rlTrue,
    Values.fold_eq_m123D Values.openNodesP_m79C Value.openNodesP_m79C (· + ·)
      (fun _ _ => by simp [Values.openNodesP_m79C]) vs vs' hlen fun i hi hi' => (h i hi hi').openP,
    Values.fold_eq_m123D Values.openNodes_m72D Value.openNodes_m72D (· + ·)
      (fun _ _ => by simp [Values.openNodes_m72D]) vs vs' hlen fun i hi hi' => (h i hi hi').open72,
    Values.sum_le_m123D Values.foldedCnt_m81D Value.foldedCnt_m81D
      (fun _ _ => by simp [Values.foldedCnt_m81D]) vs vs' hlen fun i hi hi' => (h i hi hi').folded,
    Values.sum_le_m123D Values.visShr_m81D Value.visShr_m81D
      (fun _ _ => by simp [Values.visShr_m81D]) vs vs' hlen fun i hi hi' => (h i hi hi').visShr⟩

theorem Value.SixLe_m123D.rfl_m123D {v : Value} : Value.SixLe_m123D v v :=
  ⟨rfl, rfl, rfl, rfl, le_refl _, le_refl _⟩

/-- A node whose six counts are those of its only child, plus a constant. -/
theorem Value.SixLe_m123D.unary_m123D {w w' v v' : Value} (h : Value.SixLe_m123D w' w)
    (h1 : v'.openMbCount + w.openMbCount = v.openMbCount + w'.openMbCount)
    (h2 : v'.rlTrueCount + w.rlTrueCount = v.rlTrueCount + w'.rlTrueCount)
    (h3 : v'.openNodesP_m79C + w.openNodesP_m79C = v.openNodesP_m79C + w'.openNodesP_m79C)
    (h4 : v'.openNodes_m72D + w.openNodes_m72D = v.openNodes_m72D + w'.openNodes_m72D)
    (h5 : v'.foldedCnt_m81D + w.foldedCnt_m81D = v.foldedCnt_m81D + w'.foldedCnt_m81D)
    (h6 : v'.visShr_m81D + w.visShr_m81D ≤ v.visShr_m81D + w'.visShr_m81D) :
    Value.SixLe_m123D v' v := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩


namespace Value.VGE_m123D

variable {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-- **Count control** (round m123D): a VGE keeps `openMbCount`, `rlTrueCount` and the two open-node
    counts, and does not raise the number of folded nodes (an unfold lowers it) nor the number of
    visible shared loans (a hide lowers it): no component of `Env.lt6_m97D` rises. -/
theorem sixLe {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v') :
    Value.SixLe_m123D v' v := by
  induction h with
  | refl => exact .rfl_m123D
  | hide _ _ ih =>
      exact ih.unary_m123D (by simp only [Value.openMbCount]; omega)
        (by simp only [Value.rlTrueCount]; omega)
        (by simp only [Value.openNodesP_m79C]; omega) (by simp only [Value.openNodes_m72D]; omega)
        (by simp only [Value.foldedCnt_m81D]; omega)
        (by simp only [Value.visShr_m81D, ↓reduceIte, Bool.false_eq_true]; omega)
  | shrLoan _ _ ih =>
      exact ih.unary_m123D (by simp only [Value.openMbCount]; omega)
        (by simp only [Value.rlTrueCount]; omega)
        (by simp only [Value.openNodesP_m79C]; omega) (by simp only [Value.openNodes_m72D]; omega)
        (by simp only [Value.foldedCnt_m81D]; omega) (by simp only [Value.visShr_m81D]; omega)
  | box _ ih =>
      exact ih.unary_m123D (by simp only [Value.openMbCount]; omega)
        (by simp only [Value.rlTrueCount]; omega)
        (by simp only [Value.openNodesP_m79C]; omega) (by simp only [Value.openNodes_m72D]; omega)
        (by simp only [Value.foldedCnt_m81D]; omega) (by simp only [Value.visShr_m81D]; omega)
  | fakeMutLoan _ ih =>
      exact ih.unary_m123D (by simp only [Value.openMbCount]; omega)
        (by simp only [Value.rlTrueCount]; omega)
        (by simp only [Value.openNodesP_m79C]; omega) (by simp only [Value.openNodes_m72D]; omega)
        (by simp only [Value.foldedCnt_m81D]; omega) (by simp only [Value.visShr_m81D]; omega)
  | mutBorrow _ ih =>
      exact ih.unary_m123D (by simp only [Value.openMbCount]; omega)
        (by simp only [Value.rlTrueCount]; omega)
        (by simp only [Value.openNodesP_m79C]; omega) (by simp only [Value.openNodes_m72D]; omega)
        (by simp only [Value.foldedCnt_m81D]; omega) (by simp only [Value.visShr_m81D]; omega)
  | ifThenElse _ _ _ ih =>
      exact ih.unary_m123D (by simp only [Value.openMbCount]; omega)
        (by simp only [Value.rlTrueCount]; omega)
        (by simp only [Value.openNodesP_m79C]; omega) (by simp only [Value.openNodes_m72D]; omega)
        (by simp only [Value.foldedCnt_m81D]; omega) (by simp only [Value.visShr_m81D]; omega)
  | @resLoan A res ℓ α₀ β₀ α β τ_p τ_f w w' vis τs τs' _ _ _ _ _ _ _ ih =>
      cases res with
      | true =>
          exact ih.unary_m123D (by simp only [Value.openMbCount]; omega)
            (by simp only [Value.rlTrueCount]; omega)
            (by simp only [Value.openNodesP_m79C]; omega) (by simp only [Value.openNodes_m72D]; omega)
            (by simp only [Value.foldedCnt_m81D]; omega) (by simp only [Value.visShr_m81D]; omega)
      | false =>
          exact ih.unary_m123D (by simp only [Value.openMbCount]; omega)
            (by simp only [Value.rlTrueCount]; omega)
            (by simp only [Value.openNodesP_m79C]; omega) (by simp only [Value.openNodes_m72D]; omega)
            (by simp only [Value.foldedCnt_m81D]; omega) (by simp only [Value.visShr_m81D]; omega)
  | tuple hlen _ ih =>
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := Values.sixLe_m123D hlen fun i hi _ => ih i hi
      exact ⟨by simp [Value.openMbCount, e1], by simp [Value.rlTrueCount, e2],
        by simp [Value.openNodesP_m79C, e3], by simp [Value.openNodes_m72D, e4],
        by simp [Value.foldedCnt_m81D]; omega, by simp [Value.visShr_m81D]; omega⟩
  | variants hlen _ _ _ _ ih =>
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := Values.sixLe_m123D hlen fun i hi _ => ih i hi
      exact ⟨by simp [Value.openMbCount, e1], by simp [Value.rlTrueCount, e2],
        by simp [Value.openNodesP_m79C, e3], by simp [Value.openNodes_m72D, e4],
        by simp [Value.foldedCnt_m81D]; omega, by simp [Value.visShr_m81D]; omega⟩
  | cons hlen _ ih =>
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := Values.sixLe_m123D hlen fun i hi _ => ih i hi
      exact ⟨by simp [Value.openMbCount, e1], by simp [Value.rlTrueCount, e2],
        by simp [Value.openNodesP_m79C, e3], by simp [Value.openNodes_m72D, e4],
        by simp [Value.foldedCnt_m81D]; omega, by simp [Value.visShr_m81D]; omega⟩
  | unfold hlen _ _ _ ih =>
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := Values.sixLe_m123D hlen fun i hi _ => ih i hi
      exact ⟨by simp [Value.openMbCount, e1], by simp [Value.rlTrueCount, e2],
        by simp [Value.openNodesP_m79C, e3], by simp [Value.openNodes_m72D, e4],
        by simp [Value.foldedCnt_m81D]; omega, by simp [Value.visShr_m81D]; omega⟩
  | @deadMutBorrow A α τ_p_0 τ_p τ_c_0 τ_c τ_c' v? _ _ =>
      cases v? with
      | none =>
          exact ⟨by simp [Value.openMbCount], by simp [Value.rlTrueCount],
            by simp [Value.openNodesP_m79C], by simp [Value.openNodes_m72D],
            by simp [Value.foldedCnt_m81D], by simp [Value.visShr_m81D]⟩
      | some w =>
          exact ⟨by simp [Value.openMbCount], by simp [Value.rlTrueCount],
            by simp [Value.openNodesP_m79C], by simp [Value.openNodes_m72D],
            by simp [Value.foldedCnt_m81D], by simp [Value.visShr_m81D]⟩
  | mutLoan | cyclicMutLoan | virtualMutLoan | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | cyclicResLoan | activatedResLoan =>
      exact ⟨by simp [Value.openMbCount], by simp [Value.rlTrueCount],
        by simp [Value.openNodesP_m79C], by simp [Value.openNodes_m72D],
        by simp [Value.foldedCnt_m81D], by simp [Value.visShr_m81D]⟩


end Value.VGE_m123D

end BorrowCheck.LLBCA

end
