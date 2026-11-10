module

public import BorrowCheck.BC.Proofs.EndDeadSubtype
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Reorganization.BodyReorgTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyPathWellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # Reorg-Forget-MutableBorrow: the folds of the kill-step with the dead lifetimes ended

BC's Fold has no validity premise on the folded header, so the folds of a
Reorg-Forget-MutableBorrow kill-step may pick lifetimes dead in `Γ` (Lft-Dead-Le). Replacing
every lifetime dead in `Γ` by `∅` along the whole sequence (`BC.Value.endDeadLifetimes Γ`)
gives another kill-step sequence of the same rule, in `Γ_k` (where the lifetimes dead in `Γ` are
dead), whose folded headers are valid in `Γ` and whose last type is a subtype of BC's
(`BC.SubtypeM.endDeadLifetimes`). The paths, reads and writes commute with the map, and the folds
are rebuilt by `BC.Fold.endDead`. -/

/-- **The kill-step sequence with the dead lifetimes ended.** From a well-formed start, every
    type of BC's sequence is well formed, the folded headers are closed, and the sequence of the
    `endDead` images is a kill-step sequence too. -/
theorem forget_steps_endDead {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γk : BC.LftCtx}
    (hD : D.WellFormed) (hdead : ∀ a, BC.LftDead Γ a → BC.LftDead Γk a) {n : Nat}
    {Pis : List BC.PathElems} {γss : List (List Lifetime)} {τs υs υs' : List BC.Value}
    (hlenPi : Pis.length = γss.length) (hlenγ : γss.length = n) (hlenτ : τs.length = n + 1)
    (hlenυ : υs.length = n) (hlenυ' : υs'.length = n)
    (hsteps : ∀ k (hk : k < n),
      BC.FoldPath τs[k] Pis[k] ∧
      BC.Read τs[k] Pis[k] υs[k] ∧
      BC.Fold D Δ Γk γss[k] υs[k] υs'[k] ∧
      BC.Write τs[k] Pis[k] υs'[k] τs[k + 1])
    (hw₀ : (τs[0]'(by omega)).WellFormedV D Δ) :
    (∀ k (hk : k < n + 1), (τs[k]'(by omega)).WellFormedV D Δ) ∧
    (∀ k (hk : k < n), (υs'[k]'(by omega)).Closed) ∧
    (∀ k (hk : k < n),
      BC.FoldPath ((τs.map (BC.Value.endDeadLifetimes Γ))[k]'(by simp; omega)) Pis[k] ∧
      BC.Read ((τs.map (BC.Value.endDeadLifetimes Γ))[k]'(by simp; omega)) Pis[k]
        ((υs.map (BC.Value.endDeadLifetimes Γ))[k]'(by simp; omega)) ∧
      BC.Fold D Δ Γk γss[k] ((υs.map (BC.Value.endDeadLifetimes Γ))[k]'(by simp; omega))
        ((υs'.map (BC.Value.endDeadLifetimes Γ))[k]'(by simp; omega)) ∧
      BC.Write ((τs.map (BC.Value.endDeadLifetimes Γ))[k]'(by simp; omega)) Pis[k]
        ((υs'.map (BC.Value.endDeadLifetimes Γ))[k]'(by simp; omega))
        ((τs.map (BC.Value.endDeadLifetimes Γ))[k + 1]'(by simp; omega))) := by
  have hW : ∀ k (hk : k < n + 1), (τs[k]'(by omega)).WellFormedV D Δ := by
    intro k
    induction k with
    | zero => exact fun _ => hw₀
    | succ k ih =>
        intro hk
        obtain ⟨-, hrd, hfold, hwr⟩ := hsteps k (by omega)
        have hτ := ih (by omega)
        have hυ := Call.read_wellFormed hrd hτ
        exact Call.write_wellFormed hD hwr hrd hτ (Call.fold_compat hD hfold hυ.2 hυ.1)
  have hυW : ∀ k (hk : k < n), (υs[k]'(by omega)).WellFormedV D Δ := fun k hk =>
    Call.read_wellFormed (hsteps k hk).2.1 (hW k (by omega))
  refine ⟨hW, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨-, -, hfold, -⟩ := hsteps k hk
    exact (BC.Compat.closed_iff hD (Call.fold_compat hD hfold (hυW k hk).2 (hυW k hk).1)).mpr
      (hυW k hk).1
  · obtain ⟨hfp, hrd, hfold, hwr⟩ := hsteps k hk
    simp only [List.getElem_map]
    exact ⟨hfp.endDead, hrd.endDead, BC.Fold.endDead hD hdead hfold (hυW k hk).2 (hυW k hk).1,
      hwr.endDead⟩

end BorrowCheck.LLBCA

end
