module

public import BorrowCheck.BL.Logic.ModelLdOwnLvl

@[expose] public noncomputable section

/-! The empty lodger state satisfies `LInvV`; an empty `RegLR` at epoch `0` with the judgement's token `RdI 0`, from
    fresh ghost maps. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] [Liens W C]

/-- The empty lodger state over the world `w`. -/
def LSt.empty (w : W) : LSt W C := ⟨⟨w, ∅, [], [], 1, []⟩, 0, ∅, ∅, []⟩

theorem lInvV_empty [Laws W C] (w : W) : LInvV (LSt.empty (C := C) w) := by
  have hg : ∀ s, (LSt.empty (C := C) w).nv.st.get s = none := fun _ => rfl
  refine ⟨⟨inv_empty w, fun s i c f hi => (by rw [hg] at hi; cases hi), ⟨fun _ _ _ _ _ h => h.elim,
    fun _ _ _ h => h.elim⟩, fun _ _ _ h => h.elim, fun c hk => ?_, fun _ h => h.elim, fun _ h => h.elim,
    fun _ h => h.elim, fun _ h => h.elim, ⟨List.nodup_nil, fun s => ⟨fun h => (by cases h),
      fun ⟨i, hi, _⟩ => (by rw [hg] at hi; cases hi)⟩⟩⟩, fun _ _ h => (by cases h)⟩
  rcases hk with ⟨s, i, hi, -⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩
  · rw [hg] at hi; cases hi
  · exact h.elim
  · exact h.elim

variable {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C] [RegLG GF C] [Laws W C]

omit [Laws W C] in
theorem issI_empty : IssI (∅ : NMap (Ct C)) = ∅ := by
  ext x; simp only [IssI, Set.mem_ofPred_eq, get?_empty, reduceCtorEq, exists_false, Set.mem_empty_iff_false]

omit [Laws W C] in
theorem issF_empty : IssF (∅ : NMap (Slot × C × Finset (End C))) = ∅ := by
  ext x; simp only [IssF, Set.mem_ofPred_eq, get?_empty, reduceCtorEq, exists_false, Set.mem_empty_iff_false]

/-- An empty registry and the judgement's token at epoch `0`. -/
theorem regLR_init (interp : C → W → LPropI GF C) (w : W) :
    ghost_map_auth (RegG.γH GF) (DFrac.own 1) (∅ : NMap (Pin W C)) ∗
      ghost_map_auth (RegG.γV GF) (DFrac.own 1) (∅ : NMap C) ∗
      ghost_map_auth (RegLG.γI GF) (DFrac.own 1) (∅ : NMap (Ct C)) ∗
      ghost_map_auth (RegG.γF GF) (DFrac.own 1) (∅ : NMap (Slot × C × Finset (End C))) ∗
      ghost_map_auth (RegLG.γE GF (C := C)) (DFrac.own 1) (∅ : NMap (Nat × List Slot)) ∗
      RegX.XPInit (GF := GF) (C := C) w ⊢
      |==> (RegLR interp w ∅ ∗ RdI (GF := GF) (C := C) 0) := by
  unfold RegLR RdI WrN
  iintro ⟨HH, HV, HZ, HJ, HE, HX⟩
  imod (RegX.xp_init (GF := GF) (C := C) w) $$ HX with HX
  imod ghost_map_insert (m := (∅ : NMap (Nat × List Slot))) 0 ((0 : Nat), ([] : List Slot))
    (get?_empty _) $$ HE with ⟨HE, HW⟩
  imod ghost_map_insert (m := insert (∅ : NMap (Nat × List Slot)) 0 ((0 : Nat), ([] : List Slot)))
    1 ((0 : Nat), ([] : List Slot))
    (by rw [LawfulPartialMap.get?_insert, ite_eq_right (by decide), get?_empty]) $$ HE with ⟨HE, HR⟩
  have hr : ghost_map_elem (RegLG.γE GF (C := C)) (DFrac.own 1) 1 ((0 : Nat), ([] : List Slot)) ⊢
      RtE (GF := GF) (C := C) (LSt.empty (C := C) w).ep [] := .rfl
  have hx : RegX.XP (GF := GF) ∅ (⟨w, ∅, [], [], 1, []⟩ : St W C) ⊢ RegX.XP ∅ (LSt.empty (C := C) w).st := .rfl
  icases hr $$ HR with HR
  icases hx $$ HX with HX
  imodintro
  iframe HW
  iexists LSt.empty w, ∅, ∅, ∅, ∅, ∅, _
  iframe HH HV HZ HJ HE
  isplitl []
  · ipureintro
    refine ⟨rfl, rfl, Finset.disjoint_empty_left _, lInvV_empty w, ⟨fun s r q h => (by rw [get?_empty] at h; cases h),
      fun k q h => (by rw [get?_empty] at h; cases h)⟩, issI_empty.symm, issF_empty.symm, ?_, ?_⟩
    · rw [LawfulPartialMap.get?_insert, ite_eq_right (by decide), LawfulPartialMap.get?_insert, ite_eq_left rfl]; rfl
    · rw [LawfulPartialMap.get?_insert, ite_eq_left rfl]; rfl
  isplitl [HR]
  · unfold GateLR; ileft; isplitl []
    · ipureintro; rfl
    · iexact HR
  isplitl []
  · unfold contents; exact .rfl
  · iexact HX

end Lodger

end BorrowCheck.BL.Islands2
