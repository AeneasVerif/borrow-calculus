module

public import BorrowCheck.BL.Logic.RegIFz
public import BorrowCheck.BL.Logic.RegISeat
public import BorrowCheck.BL.Logic.IslandsLog

@[expose] public section

/-! The final certificates in the registry: a certificate is a persistent fragment of the map `γF`, kept true of the
    table by `FinA` (`Seat.InvFin`); issued at a show key, at a lock certificate of a dead island, at a show key in a
    locked content and at an ended claim; `done` and `pull` with a certificate give the content at the certified
    footprint (`done_lawF`, `pull_lawF`). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le)

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  {interp : C → W → LPropI GF C}

omit [IWorld W] [Codes W C] [DecidableEq C] [RegG GF W C] in
theorem fresh_key {V : Type} (Z : NMap V) : ∃ k, get? Z k = none := by
  refine ⟨((LawfulFiniteMap.toList Z).map (·.1)).sum + 1, ?_⟩
  refine LawfulFiniteMap.toList_get?_none.mp fun v hv => ?_
  have hsum : ∀ (l : List Nat) x, x ∈ l → x ≤ l.sum := fun l x hx => by
    induction l with
    | nil => simp at hx
    | cons y l ih =>
      rcases List.mem_cons.1 hx with rfl | h
      · simp
      · have := ih h; simp; omega
  have h1 := hsum _ _ (List.mem_map_of_mem (f := (·.1)) hv)
  simp only at h1
  omega

omit [IWorld W] [Codes W C] [DecidableEq C] [RegG GF W C] in
theorem issF_insert {J : NMap (Slot × C × Finset (End C))} {k : Nat} (x : Slot × C × Finset (End C))
    (hk : get? J k = none) : IssF (insert J k x) = insert x (IssF J) := by
  ext y
  simp only [IssF, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨k', hk'⟩
    rw [LawfulPartialMap.get?_insert] at hk'
    split_ifs at hk' with h
    · exact .inl (Option.some.inj hk').symm
    · exact .inr ⟨k', hk'⟩
  · rintro (rfl | ⟨k', hk'⟩)
    · exact ⟨k, by rw [LawfulPartialMap.get?_insert, ite_eq_left rfl]⟩
    · refine ⟨k', ?_⟩
      rw [LawfulPartialMap.get?_insert, ite_eq_right (fun e => by subst e; rw [hk] at hk'; cases hk')]
      exact hk'

omit [IWorld W] [Codes W C] [DecidableEq C] in
theorem fin_lookup {J : NMap (Slot × C × Finset (End C))} {x : Slot × C × Finset (End C)} :
    ⊢ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J -∗ FinM (GF := GF) (W := W) x.1 x.2.1 x.2.2 -∗
      ⌜x ∈ IssF J⌝ ∗ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J := by
  unfold FinM
  iintro HJ ⟨%k, Hk⟩
  icombine HJ Hk gives %hk
  iframe HJ
  ipureintro; exact ⟨k, hk⟩

/-- Issue a final certificate: a fresh fragment of the log. -/
theorem fin_issue' {J : NMap (Slot × C × Finset (End C))} (x : Slot × C × Finset (End C)) :
    ⊢ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J ==∗ ∃ J' : NMap (Slot × C × Finset (End C)),
      ⌜IssF J' = insert x (IssF J)⌝ ∗ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J' ∗
        FinM (GF := GF) (W := W) x.1 x.2.1 x.2.2 := by
  obtain ⟨k, hk⟩ := fresh_key J
  unfold FinM
  iintro HJ
  imod ghost_map_insert_persist k x hk $$ HJ with ⟨HJ, Hk⟩
  imodintro
  iexists insert J k x
  iframe HJ
  isplitl []
  · ipureintro; exact issF_insert x hk
  · iexists k; iexact Hk

/-- A certificate already in the log, issued again: the log does not move as a set. -/
theorem fin_reissue {J : NMap (Slot × C × Finset (End C))} {x : Slot × C × Finset (End C)} (hx : x ∈ IssF J) :
    ⊢ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J ==∗ ∃ J' : NMap (Slot × C × Finset (End C)),
      ⌜IssF J' = IssF J⌝ ∗ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J' ∗ FinM (GF := GF) (W := W) x.1 x.2.1 x.2.2 := by
  iintro HJ
  imod (fin_issue' (GF := GF) (W := W) x) $$ HJ with ⟨%J', %h, HJ, Hx⟩
  imodintro
  iexists J'
  iframe HJ Hx
  ipureintro; rw [h, Set.insert_eq_of_mem hx]

theorem fin_reissue_list {J : NMap (Slot × C × Finset (End C))} :
    ∀ (Zs : List (Slot × C × Finset (End C))), (∀ z ∈ Zs, z ∈ IssF J) →
      ⊢ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J ==∗ ∃ J' : NMap (Slot × C × Finset (End C)),
        ⌜IssF J' = IssF J⌝ ∗ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J' ∗
          [∗list] z ∈ Zs, FinM (GF := GF) (W := W) z.1 z.2.1 z.2.2
  | [], _ => by
    iintro HJ
    imodintro
    iexists J
    iframe HJ
    isplitl []
    · ipureintro; rfl
    · iapply BigSepL.bigSepL_nil.2; iempintro
  | z :: Zs, h => by
    iintro HJ
    imod (fin_reissue (GF := GF) (W := W) (h z (List.mem_cons_self))) $$ HJ with ⟨%J₁, %h₁, HJ, Hz⟩
    have h' : ∀ y ∈ Zs, y ∈ IssF J₁ := fun y hy => h₁ ▸ h y (List.mem_cons_of_mem _ hy)
    imod (fin_reissue_list Zs h') $$ HJ with ⟨%J₂, %h₂, HJ, HZs⟩
    imodintro
    iexists J₂
    iframe HJ
    isplitl []
    · ipureintro; rw [h₂, h₁]
    · iapply BigSepL.bigSepL_cons.2
      isplitl [Hz]
      · iexact Hz
      · iexact HZs

/-- The whole log, issued again: one fragment for each certificate in it. -/
theorem fin_all {J : NMap (Slot × C × Finset (End C))} :
    ⊢ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J ==∗ ∃ (J' : NMap (Slot × C × Finset (End C)))
      (Zs : List (Slot × C × Finset (End C))), ⌜IssF J' = IssF J ∧ ∀ z, z ∈ Zs ↔ z ∈ IssF J⌝ ∗
        ghost_map_auth (RegG.γF GF) (DFrac.own 1) J' ∗ [∗list] z ∈ Zs, FinM (GF := GF) (W := W) z.1 z.2.1 z.2.2 := by
  have hZ : ∀ z, z ∈ (LawfulFiniteMap.toList J).map (·.2) ↔ z ∈ IssF J := fun z => by
    simp only [List.mem_map, IssF, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨k, v⟩, hk, rfl⟩; exact ⟨k, LawfulFiniteMap.toList_get.1 hk⟩
    · rintro ⟨k, hk⟩; exact ⟨(k, z), LawfulFiniteMap.toList_get.2 hk, rfl⟩
  iintro HJ
  imod (fin_reissue_list (GF := GF) (W := W) _ fun z hz => (hZ z).1 hz) $$ HJ with ⟨%J', %h, HJ, HZs⟩
  imodintro
  iexists J', (LawfulFiniteMap.toList J).map (·.2)
  iframe HJ HZs
  ipureintro; exact ⟨h, hZ⟩

variable [Laws W C]

end BorrowCheck.BL.Islands2
