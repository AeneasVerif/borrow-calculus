module

public import BorrowCheck.PL.Logic.Frame

@[expose] public section

namespace BorrowCheck.PL.Logic

open Iris Iris.BI Iris.Algebra Std

theorem AllocFrame.exists (S : State) (vars : List (String × Value)) :
    ∃ S', AllocFrame S vars S' := by
  induction vars with
  | nil => exact ⟨⟨S.heap, .frame :: S.env⟩, .empty rfl rfl rfl⟩
  | cons p vars ih =>
    obtain ⟨⟨H', Ω'⟩, h⟩ := ih
    obtain ⟨b, hb⟩ := exists_fresh_block ⟨H', Ω'⟩
    exact ⟨⟨H'.update b (.value p.2), .binding p.1 b :: Ω'⟩, .cons rfl rfl h hb rfl rfl rfl⟩

theorem heap_init_empty {GF : BundledGFunctors}
    [GhostMapG GF (List Nat) (CellKind × Cell) CellMapF]
    [GhostVarG GF Env] [GhostMapG GF Nat BC.Ty BlockMapF] {D : BC.DeclCtx} :
    ⊢@{IProp GF} |==> ∃ (_ : PLHeapGS GF), stateInterp D ⟨∅, []⟩ ∗ curEnv [] := by
  imod ghost_map_alloc_empty (K := List Nat) (V := CellKind × Cell)
    (H := CellMapF) with ⟨%γc, Hauth⟩
  imod ghost_var_alloc ([] : Env) with ⟨%γe, Henv⟩
  imod ghost_map_alloc_empty (K := Nat) (V := BC.Ty) (H := BlockMapF) with ⟨%γl, Hlay⟩
  have hsplit := ghost_var_split (GF := GF) γe ([] : Env) (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hsplit
  icases hsplit $$ Henv with ⟨Henv1, Henv2⟩
  imodintro
  let inst : PLHeapGS GF := PLHeapGS.mk γc γe γl
  iexists inst
  rw [stateInterp_eq]
  unfold heapInterp curEnv layoutInterp
  iframe Henv1 Henv2
  iexists (∅ : CellMap)
  iframe Hauth
  isplitr [Hlay]
  · ipureintro
    refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro π π' k v c' h; simp at h
    · intro π k c h; simp at h
    · intro π k c h; simp at h
    · intro x b h; simp at h
    · intro x b h; simp at h
    · simp [boundIds]
    · intro id c h; simp at h
  · iexists ∅
    iframe Hlay
    isplitl
    · iapply BigSepM.bigSepM_empty.2
      iempintro
    · ipureintro
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i τ h; simp at h
      · intro id τ v h; simp at h
      · intro id h; simp [Heap.dom] at h
      · intro id τ h; simp at h
      · intro id v h; simp [Heap.lookup] at h

end BorrowCheck.PL.Logic

end
