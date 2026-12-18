module

public import BorrowCheck.BL.Logic.ModelLdBaseSeatReg
public import BorrowCheck.BL.Logic.RegIFin
public import BorrowCheck.BL.Logic.IslandsEx
public import Iris.Instances.Lib.GhostVar

@[expose] public noncomputable section

/-! L3: existential-lifetime ghost state and `RegXExtra` realization (`RegExG`, `ExState`, `regXExtraEx`).
    Stacks beside the seat invariant inside `regXSeat` / `ClLR` using the 3 existing ghost functors
    (`γ_ex`, `γ_H`, `γ_st`) with a 5-way mod-4 key partition of `γ_st`:
    - `1` → `.top d H O_cur U w_e`
    - `4 * k` → persistent `.stored s a` (`StoredEx`)
    - `4 * (k + 1) + 1` → exclusive `.frame ...` (`ParkedEx`)
    - `4 * s.nat + 2` → exclusive `.slotBind B` (`SlotBind`)
    - `4 * s.nat + 3` → exclusive `.claimBind B` (`ClaimBind`). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std
open Islands (IWorld Newly)
open Islands.IWorld (dead)

/-! ## Ghost state and token realization (3 ghost functors, 5-way mod-4 key partition in `γ_st`) -/

/-- Entries stored in the unified existential-state ghost map `γ_st`. -/
inductive ExEntry (C : Type) where
  | stored (s : Slot) (a : Atom)
  | top (d : Nat) (H O_cur U : Finset Atom) (w_e : World)
  | frame (d₀ : Nat) (H₀ O₀ U₀ : Finset Atom) (w₀ : World)
      (d : Nat) (H U : Finset Atom) (w_e : World)
      (O : Finset (End C)) (H_halves : Finset Atom)
  | slotBind (B : Finset Atom)
  | claimBind (B : Finset Atom)

/-- Metadata of a parked caller frame on the call stack. -/
structure FrameRec (C : Type) where
  k : Nat
  d₀ : Nat
  H₀ : Finset Atom
  O₀ : Finset Atom
  U₀ : Finset Atom
  w₀ : World
  d : Nat
  H : Finset Atom
  U : Finset Atom
  w_e : World
  O : Finset (End C)
  H_halves : Finset Atom

/-- Ghost names for existential lifetimes: exclusive atom map `γ_ex`, hidden-set ghost var `γ_H`,
    and unified state map `γ_st`. -/
class RegExG (GF : BundledGFunctors) (C : outParam Type) where
  [exG : GhostMapG GF Atom Bool NMap]
  γ_ex : GName
  [hidG : GhostVarG GF (Finset Atom)]
  γ_H : GName
  [stG : GhostMapG GF Nat (ExEntry C) NMap]
  γ_st : GName

attribute [reducible, instance] RegExG.exG RegExG.hidG RegExG.stG

/-- Realization of `IslandsExTok` from `RegExG` (`false` = live owned/half atom, `true` = persistent dead atom). -/
@[instance_reducible] def instIslandsExTokEx {GF : BundledGFunctors} {C : Type} [RegExG GF C] :
    IslandsI.IslandsExTok GF where
  ExAtom a := ghost_map_elem (RegExG.γ_ex GF (C := C)) (DFrac.own 1) a false
  ExHalf a := ghost_map_elem (RegExG.γ_ex GF (C := C)) (DFrac.own (1 : Qp).half) a false
  exAtom_split a := by
    have h := (ghost_map_elem_fractional (GF := GF) (K := Atom) (V := Bool) (H := NMap)
      (RegExG.γ_ex GF (C := C)) a false).fractional (1 : Qp).half (1 : Qp).half
    rwa [Qp.half_add_half] at h
  exAtom_excl a := by
    iintro ⟨H1, H2⟩
    icases (ghost_map_elem_ne (GF := GF) (V := Bool) (H := NMap) (RegExG.γ_ex GF (C := C)) a a (DFrac.own 1) false false) $$
      H1 H2 with %hne
    exact absurd rfl hne
  exAtom_exHalf_excl a := by
    iintro ⟨H1, H2⟩
    icases (ghost_map_elem_ne (GF := GF) (V := Bool) (H := NMap) (RegExG.γ_ex GF (C := C)) a a
      (DFrac.own (1 : Qp).half) false false) $$ H1 H2 with %hne
    exact absurd rfl hne
  exAtom_affine _ := inferInstance
  exHalf_affine _ := inferInstance
  DeadEx a := ghost_map_elem (RegExG.γ_ex GF (C := C)) DFrac.discard a true
  deadEx_persistent _ := inferInstance
  deadEx_exAtom_excl a := by
    iintro ⟨Hd, Ha⟩
    icases (ghost_map_elem_agree (GF := GF) (V := Bool) (H := NMap) (RegExG.γ_ex GF (C := C)) a DFrac.discard (DFrac.own 1) true false) $$
      [Hd Ha] with %heq
    · iframe
    cases heq
  deadEx_exHalf_excl a := by
    iintro ⟨Hd, Hh⟩
    icases (ghost_map_elem_agree (GF := GF) (V := Bool) (H := NMap) (RegExG.γ_ex GF (C := C)) a DFrac.discard (DFrac.own (1 : Qp).half) true false) $$
      [Hd Hh] with %heq
    · iframe
    cases heq
  HiddenTok q H := ghost_var (RegExG.γ_H GF (C := C)) (DFrac.own q) H
  hiddenTok_agree q₁ q₂ H₁ H₂ := by
    iintro ⟨H1, H2⟩
    iapply (ghost_var_agree (GF := GF) (RegExG.γ_H GF (C := C)) H₁ (DFrac.own q₁) H₂ (DFrac.own q₂)) $$ H1 H2
  hiddenTok_split q₁ q₂ H := by
    constructor
    · iintro Hh
      iapply (ghost_var_split (GF := GF) (RegExG.γ_H GF (C := C)) H q₁ q₂) $$ Hh
    · iintro ⟨H1, H2⟩
      icombine H1 H2 as Hc
      iexact Hc
  StoredEx s a := iprop(∃ k : Nat, ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) DFrac.discard (4 * k)
    (ExEntry.stored (C := C) s a))
  storedEx_persistent _ _ := inferInstance
  SlotBind s B := ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1)
    (4 * s.nat + 2) (ExEntry.slotBind (C := C) B)
  slotBind_affine _ _ := inferInstance
  slotBind_excl s B₁ B₂ := by
    iintro ⟨H1, H2⟩
    icases (ghost_map_elem_ne (GF := GF) (V := ExEntry C) (H := NMap) (RegExG.γ_st GF (C := C))
      (4 * s.nat + 2) (4 * s.nat + 2) (DFrac.own 1) (ExEntry.slotBind B₁) (ExEntry.slotBind B₂)) $$
      H1 H2 with %hne
    exact absurd rfl hne
  ClaimBind s B := ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1)
    (4 * s.nat + 3) (ExEntry.claimBind (C := C) B)
  claimBind_affine _ _ := inferInstance
  claimBind_excl s B₁ B₂ := by
    iintro ⟨H1, H2⟩
    icases (ghost_map_elem_ne (GF := GF) (V := ExEntry C) (H := NMap) (RegExG.γ_st GF (C := C))
      (4 * s.nat + 3) (4 * s.nat + 3) (DFrac.own 1) (ExEntry.claimBind B₁) (ExEntry.claimBind B₂)) $$
      H1 H2 with %hne
    exact absurd rfl hne

/-- Exclusive token tracking the current top call-frame boundary `(d, H, O_cur, U, w_e)` at key `1` of `γ_st`. -/
def StackTopEx {GF : BundledGFunctors} {C : Type} [RegExG GF C] (d : Nat)
    (H O_cur U : Finset Atom) (w_e : World) : IProp GF :=
  ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) 1
    (ExEntry.top (C := C) d H O_cur U w_e)

/-- Initial ghost state for `ExState` at starting world `w` (paired with `InitLR`), pre-marking dead atom `0`. -/
def InitEx (GF : BundledGFunctors) (C : Type) [RegExG GF C] (w : World) : IProp GF :=
  iprop(ghost_map_auth (RegExG.γ_ex GF (C := C)) (DFrac.own 1) (insert (∅ : NMap Bool) (0 : Atom) true) ∗
    ghost_var (RegExG.γ_H GF (C := C)) (DFrac.own (1 : Qp).half) (∅ : Finset Atom) ∗
    ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1)
      (insert (∅ : NMap (ExEntry C)) 1 (.top 0 ∅ ∅ ∅ w)) ∗
    ghost_map_elem (RegExG.γ_ex GF (C := C)) DFrac.discard (0 : Atom) true)

/-- Allocate the 3 existential ghost functors (`γ_ex`, `γ_H`, `γ_st`) at starting world `w`, yielding
    `InitEx`, external `HiddenHalf ∅`, `StackTopEx 0 ∅ ∅ ∅ w`, and persistent `DeadEx 0`. -/
theorem regEx_alloc {GF : BundledGFunctors} {C : Type} [GhostMapG GF Atom Bool NMap]
    [GhostVarG GF (Finset Atom)] [GhostMapG GF Nat (ExEntry C) NMap] (w : World) :
    ⊢@{IProp GF} |==> ∃ (_ : RegExG GF C),
      InitEx GF C w ∗ ghost_var (RegExG.γ_H GF (C := C)) (DFrac.own (1 : Qp).half) (∅ : Finset Atom) ∗
      StackTopEx (GF := GF) (C := C) 0 ∅ ∅ ∅ w ∗
      ghost_map_elem (RegExG.γ_ex GF (C := C)) DFrac.discard (0 : Atom) true := by
  imod ghost_map_alloc_empty (K := Atom) (V := Bool) (H := NMap) with ⟨%γ_ex, Hex⟩
  imod (ghost_map_insert_persist (GF := GF) (K := Atom) (V := Bool) (H := NMap) (0 : Atom) true
    (get?_empty 0)) $$ Hex with ⟨Hex, #Hd0⟩
  imod ghost_var_alloc (GF := GF) (∅ : Finset Atom) with ⟨%γ_H, HH⟩
  have hsplit : ghost_var (GF := GF) γ_H (DFrac.own 1) (∅ : Finset Atom) ⊢
      ghost_var γ_H (DFrac.own (1 : Qp).half) (∅ : Finset Atom) ∗
      ghost_var γ_H (DFrac.own (1 : Qp).half) (∅ : Finset Atom) := by
    have h := ghost_var_split (GF := GF) γ_H (∅ : Finset Atom) (1 : Qp).half (1 : Qp).half
    rw [Qp.half_add_half] at h
    iintro H
    iapply h $$ H
  icases hsplit $$ HH with ⟨HH1, HH2⟩
  imod ghost_map_alloc_empty (K := Nat) (V := ExEntry C) (H := NMap) with ⟨%γ_st, Hst⟩
  imod (ghost_map_insert (GF := GF) (K := Nat) (V := ExEntry C) (H := NMap) 1 (.top 0 ∅ ∅ ∅ w)
    (get?_empty 1)) $$ Hst with ⟨Hst, Htop⟩
  imodintro
  iexists { γ_ex := γ_ex, γ_H := γ_H, γ_st := γ_st }
  unfold InitEx StackTopEx
  iframe Hex HH1 Hst HH2 Htop Hd0

/-! ## Pure helpers for `NMap`, frames, `StackOk`, `KeyIn`, and `AccEnd` -/

section Pure

variable {C : Type} [DecidableEq C]

/-- Sum of keys in a finite `NMap` bounds every present key. -/
theorem list_le_sum : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.sum
  | [], _, h => by cases h
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h'
    · simp
    · have := list_le_sum l x h'; simp; omega

/-- A fresh `4 * k` key absent from `M` (for `StoredEx`). -/
theorem fresh_mod4_0 {V : Type} (M : NMap V) : ∃ k : Nat, get? M (4 * k) = none := by
  refine ⟨((LawfulFiniteMap.toList M).map (·.1)).sum + 1, ?_⟩
  refine LawfulFiniteMap.toList_get?_none.mp fun v hv => ?_
  have h1 := list_le_sum _ _ (List.mem_map_of_mem (f := (·.1)) hv)
  simp only at h1
  omega

/-- A fresh `4 * (k + 1) + 1` key absent from `M` (for `ParkedEx`). -/
theorem fresh_mod4_1 {V : Type} (M : NMap V) : ∃ k : Nat, get? M (4 * (k + 1) + 1) = none := by
  refine ⟨((LawfulFiniteMap.toList M).map (·.1)).sum + 1, ?_⟩
  refine LawfulFiniteMap.toList_get?_none.mp fun v hv => ?_
  have h1 := list_le_sum _ _ (List.mem_map_of_mem (f := (·.1)) hv)
  simp only at h1
  omega

/-- Union of all parked ends across a stack of caller frames. -/
def framesO (Fs : List (FrameRec C)) : Finset (End C) :=
  Fs.foldr (fun fr acc => fr.O ∪ acc) ∅

theorem mem_framesO {e : End C} : ∀ {Fs : List (FrameRec C)},
    e ∈ framesO Fs ↔ ∃ fr ∈ Fs, e ∈ fr.O
  | [] => by simp [framesO]
  | fr :: Fs => by
    simp only [framesO, List.foldr_cons, Finset.mem_union, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact ⟨fr, .inl rfl, h⟩
      · obtain ⟨fr', hmem, he⟩ := (mem_framesO (Fs := Fs)).1 h
        exact ⟨fr', .inr hmem, he⟩
    · rintro ⟨fr', rfl | hmem, he⟩
      · exact .inl he
      · exact .inr ((mem_framesO (Fs := Fs)).2 ⟨fr', hmem, he⟩)

/-- Union of all caller-owned `O₀` atoms parked across a stack of caller frames. -/
def framesOwned (Fs : List (FrameRec C)) : Finset Atom :=
  Fs.foldr (fun fr acc => fr.O₀ ∪ acc) ∅

theorem mem_framesOwned {a : Atom} : ∀ {Fs : List (FrameRec C)},
    a ∈ framesOwned Fs ↔ ∃ fr ∈ Fs, a ∈ fr.O₀
  | [] => by simp [framesOwned]
  | fr :: Fs => by
    simp only [framesOwned, List.foldr_cons, Finset.mem_union, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact ⟨fr, .inl rfl, h⟩
      · obtain ⟨fr', hmem, ha⟩ := (mem_framesOwned (Fs := Fs)).1 h
        exact ⟨fr', .inr hmem, ha⟩
    · rintro ⟨fr', rfl | hmem, ha⟩
      · exact .inl ha
      · exact .inr ((mem_framesOwned (Fs := Fs)).2 ⟨fr', hmem, ha⟩)

/-- Whether an island requires a settlement proof if its atom newly dies. -/
def needReadyB (i : Isl C) : Bool :=
  (match i.stage with | .gone | .opened => false | _ => true) &&
  i.keyed &&
  (match i.kind with | .key .edit | .key .own => true | _ => false)

theorem needReadyB_iff {i : Isl C} :
    needReadyB i = true ↔
      i.stage ≠ .gone ∧ i.stage ≠ .opened ∧ i.keyed = true ∧
      (i.kind = .key .edit ∨ i.kind = .key .own) := by
  unfold needReadyB
  cases hd : i.kind with
  | key m => cases m <;> cases hs : i.stage <;> cases hk : i.keyed <;> simp
  | «show» => cases hs : i.stage <;> cases hk : i.keyed <;> simp

/-- LIFO nesting invariant of the parked caller-frame stack `Fs` with Call-Stack Death Factorization. -/
def StackOk : Nat → Finset Atom → Finset Atom → World → List (FrameRec C) → Prop
  | d_top, H_top, U_top, _, [] => d_top = 0 ∧ H_top = ∅ ∧ U_top = ∅
  | d_top, H_top, U_top, w_top, fr :: Fs =>
      fr.d = d_top ∧ fr.H = H_top ∧ fr.U = U_top ∧ fr.w_e = w_top ∧
      fr.d₀ < fr.d ∧
      fr.w₀ ≤ fr.w_e ∧
      (∀ x, ProtF fr.d₀ fr.U₀ x → ProtF fr.d fr.U x) ∧
      (∀ z < fr.d₀, z ∈ fr.U₀ → ∀ a ∈ fr.H, z ∉ fr.w_e.dead → fr.w_e.le z a →
        ∃ x, (ProtF fr.d₀ fr.U₀ x ∨ x ∈ fr.H₀) ∧ fr.w₀.le z x ∧ fr.w_e.le x a) ∧
      (∀ a ∈ fr.H, a ∉ fr.w_e.hid → ∃ x, ProtF fr.d fr.U x ∧ x ∉ fr.w_e.dead ∧ fr.w_e.le x a) ∧
      (∀ a ∈ fr.H, a < fr.d) ∧
      Disjoint fr.O (framesO Fs) ∧
      StackOk fr.d₀ fr.H₀ fr.U₀ fr.w₀ Fs

/-- Every frame in `Fs` lies at or below `(d_top, w_top)` with `ProtF` monotonicity upward. -/
theorem StackOk.le_top : ∀ {d_top : Nat} {H_top U_top : Finset Atom} {w_top : World} {Fs : List (FrameRec C)},
    StackOk d_top H_top U_top w_top Fs →
    ∀ fr ∈ Fs, fr.d ≤ d_top ∧ fr.w_e ≤ w_top ∧ (∀ x, ProtF fr.d fr.U x → ProtF d_top U_top x)
  | _, _, _, _, [], _, _, h => by cases h
  | d_top, H_top, U_top, w_top, fr₀ :: Fs, hS, fr, hmem => by
    obtain ⟨hd, _, hU, hw, hlt, hw₀, hprot, _, _, _, _, hrest⟩ := hS
    rcases List.mem_cons.1 hmem with rfl | hmem'
    · exact ⟨le_of_eq hd, hw ▸ le_rfl, fun _ h => hd ▸ hU ▸ h⟩
    · obtain ⟨hle, hwe, hpr⟩ := hrest.le_top fr hmem'
      exact ⟨le_trans hle (le_of_lt (hd ▸ hlt)), le_trans hwe (hw ▸ hw₀),
        fun x hx => hd ▸ hU ▸ hprot x (hpr x hx)⟩

/-- Strict bound for frames in the tail of a `StackOk` stack. -/
theorem StackOk.tail_lt {d_top : Nat} {H_top U_top : Finset Atom} {w_top : World}
    {fr₀ : FrameRec C} {Fs : List (FrameRec C)} (hS : StackOk d_top H_top U_top w_top (fr₀ :: Fs)) :
    ∀ fr ∈ Fs, fr.d < d_top := by
  intro fr hmem
  obtain ⟨hd, _, _, _, hlt, _, _, _, _, _, _, hrest⟩ := hS
  obtain ⟨hle, -, -⟩ := hrest.le_top fr hmem
  exact lt_of_le_of_lt hle (hd ▸ hlt)

/-- Call-Stack Death Factorization (Gap B nested-call collapses): any newly dying atom `z < fr.d`
    factorizes through a newly dying `a ∈ fr.H` with `fr.w_e.le z a`. -/
theorem StackOk.factor_newly : ∀ {d_top : Nat} {H_top U_top : Finset Atom} {w_top w v : World}
    {Fs : List (FrameRec C)},
    StackOk d_top H_top U_top w_top Fs →
    w_top ≤ w → w ≤ v →
    (∀ x, ProtF d_top U_top x → ¬ Newly w v x) →
    ∀ {z : Atom}, Newly w v z →
    (z < d_top → ∃ a ∈ H_top, Newly w v a ∧ w_top.le z a) →
    ∀ fr ∈ Fs, z < fr.d → ∃ a ∈ fr.H, Newly w v a ∧ fr.w_e.le z a
  | _, _, _, _, _, _, [], _, _, _, _, _, _, _, _, h, _ => by cases h
  | d_top, H_top, U_top, w_top, w, v, fr₀ :: Fs, hS, hle_top, hwv, hnoProt, z, hzN, htop, fr, hmem, hzfr => by
    obtain ⟨hd, hH, hU, hw, hlt, hw₀, hprot, hfac, _, _, _, hrest⟩ := hS
    rcases List.mem_cons.1 hmem with rfl | hmem'
    · rw [hH, hw]; exact htop (hd ▸ hzfr)
    · have hz_d0 : z < fr₀.d₀ := lt_of_lt_of_le hzfr (hrest.le_top fr hmem').1
      have hz_dtop : z < d_top := lt_trans hz_d0 (hd ▸ hlt)
      obtain ⟨a, haH, haN, hza⟩ := htop hz_dtop
      have hzU0 : z ∈ fr₀.U₀ := by
        by_contra hnu
        exact hnoProt z (hd ▸ hU ▸ hprot z ⟨hz_d0, hnu⟩) hzN
      have hz_nd_e : z ∉ fr₀.w_e.dead := fun hd' => hzN.2 ((hw ▸ hle_top).2 hd')
      obtain ⟨x, hx_or, hzx₀, hxa⟩ := hfac z hz_d0 hzU0 a (hH ▸ haH) hz_nd_e (hw ▸ hza)
      have hzx_w : w.le z x := (le_trans hw₀ (hw ▸ hle_top)).1 _ _ hzx₀
      have hxa_w : w.le x a := (hw ▸ hle_top).1 _ _ hxa
      have hx_nd : x ∉ w.dead := fun hxd => hzN.2 (w.dead_down hzx_w hxd)
      have hx_dv : x ∈ v.dead := v.dead_down (hwv.1 _ _ hxa_w) haN.1
      have hxN : Newly w v x := ⟨hx_dv, hx_nd⟩
      have hxH0 : x ∈ fr₀.H₀ := hx_or.resolve_left fun hp => hnoProt x (hd ▸ hU ▸ hprot x hp) hxN
      exact hrest.factor_newly (le_trans hw₀ (hw ▸ hle_top)) hwv
        (fun y hy => hnoProt y (hd ▸ hU ▸ hprot y hy)) hzN
        (fun _ => ⟨x, hxH0, hxN, hzx₀⟩) fr hmem' hzfr

/-- Call-Stack Alive Factorization: any alive atom `z < fr.d` below an atom `a` with no live `ProtF`
    below it factorizes through a sealed `a₀ ∈ fr.H ∩ fr.w_e.hid` with `fr.w_e.le z a₀ ∧ w.le a₀ a`. -/
theorem StackOk.factor_alive : ∀ {d_top : Nat} {H_top U_top : Finset Atom} {w_top w : World}
    {Fs : List (FrameRec C)},
    StackOk d_top H_top U_top w_top Fs →
    w_top ≤ w →
    (∀ fr ∈ Fs, ∀ x, ProtF fr.d fr.U x → x ∉ fr.w_e.dead → x ∉ w.dead) →
    ∀ {a z : Atom},
    (∀ x, ProtF d_top U_top x → x ∉ w.dead → ¬ w.le x a) →
    z ∉ w.dead → w.le z a →
    (z < d_top → z ∈ U_top → ∃ a₀ ∈ H_top, w_top.le z a₀ ∧ w.le a₀ a) →
    ∀ fr ∈ Fs, z < fr.d → ∃ a₀ ∈ fr.H, a₀ ∈ fr.w_e.hid ∧ fr.w_e.le z a₀ ∧ w.le a₀ a
  | _, _, _, _, _, [], _, _, _, _, _, _, _, _, _, _, h, _ => by cases h
  | d_top, H_top, U_top, w_top, w, fr₀ :: Fs, hS, hle_top, hpa, a, z, hnoProt, hz_nd, hza, htop, fr, hmem, hzfr => by
    obtain ⟨hd, hH, hU, hw, hlt, hw₀, hprot, hfac, hunhid, _, _, hrest⟩ := hS
    have hnoProt0 : ∀ x, ProtF fr₀.d₀ fr₀.U₀ x → x ∉ w.dead → ¬ w.le x a :=
      fun x hx => hnoProt x (hd ▸ hU ▸ hprot x hx)
    have hhead : z < fr₀.d → ∃ a₀ ∈ fr₀.H, a₀ ∈ fr₀.w_e.hid ∧ fr₀.w_e.le z a₀ ∧ w.le a₀ a := fun hz => by
      have hzU : z ∈ U_top := by
        by_contra hnu
        exact hnoProt z ⟨hd ▸ hz, hnu⟩ hz_nd hza
      obtain ⟨a₀, ha₀H, hza₀, ha₀a⟩ := htop (hd ▸ hz) hzU
      have ha₀_hid : a₀ ∈ fr₀.w_e.hid := by
        by_contra hnh
        obtain ⟨y, hyP, hy_nd, hya₀⟩ := hunhid a₀ (hH ▸ ha₀H) hnh
        have hy_nd_w : y ∉ w.dead := hpa fr₀ List.mem_cons_self y hyP hy_nd
        have hya : w.le y a := w.le_trans ((hw ▸ hle_top).1 _ _ hya₀) ha₀a
        exact hnoProt y (hd ▸ hU ▸ hyP) hy_nd_w hya
      exact ⟨a₀, hH ▸ ha₀H, ha₀_hid, hw ▸ hza₀, ha₀a⟩
    rcases List.mem_cons.1 hmem with rfl | hmem'
    · exact hhead hzfr
    · have hz_d0 : z < fr₀.d₀ := lt_of_lt_of_le hzfr (hrest.le_top fr hmem').1
      obtain ⟨a₁, ha₁H, -, hza₁, ha₁a⟩ := hhead (lt_trans hz_d0 hlt)
      have hzU0 : z ∈ fr₀.U₀ := by
        by_contra hnu
        exact hnoProt0 z ⟨hz_d0, hnu⟩ hz_nd hza
      have hz_nd_e : z ∉ fr₀.w_e.dead := fun hd' => hz_nd ((hw ▸ hle_top).2 hd')
      obtain ⟨x, hx_or, hzx₀, hxa₁⟩ := hfac z hz_d0 hzU0 a₁ ha₁H hz_nd_e hza₁
      have hzx_w : w.le z x := (le_trans hw₀ (hw ▸ hle_top)).1 _ _ hzx₀
      have hxa : w.le x a := w.le_trans ((hw ▸ hle_top).1 _ _ hxa₁) ha₁a
      have hx_nd : x ∉ w.dead := fun hxd => hz_nd (w.dead_down hzx_w hxd)
      have hxH0 : x ∈ fr₀.H₀ := hx_or.resolve_left fun hp => hnoProt0 x hp hx_nd hxa
      exact hrest.factor_alive (le_trans hw₀ (hw ▸ hle_top))
        (fun fr' hfr' => hpa fr' (List.mem_cons_of_mem _ hfr')) hnoProt0 hz_nd hza
        (fun _ _ => ⟨x, hxH0, hzx₀, hxa⟩) fr hmem' hzfr

variable [Codes World C] [ExCodes World C]

/-- Transitive-reflexive closure of `st.KeyIn` (inner island nested in outer island). -/
def KeyInStar (st : St World C) : Slot → Slot → Prop :=
  Relation.ReflTransGen (fun a b => st.KeyIn a b)

/-- Slot `s` is nested inside an island whose key end belongs to `O_k`. -/
def KeyInEndsIn (st : St World C) (s : Slot) (O_k : Finset (End C)) : Prop :=
  ∃ r ir, KeyInStar st s r ∧ st.get r = some ir ∧ ir.keyEnd r ∈ O_k

/-- Preservation of `KeyInEndsIn` backward across a single-slot update at `s` when `s` cannot be part of
    any chain ending in `O_k`. -/
theorem keyInEndsIn_upd_top {st st' : St World C} {s : Slot} {i' : Isl C} {O_k : Finset (End C)}
    (hget : ∀ t, st'.get t = if t = s then some i' else st.get t)
    (hnoOut : ∀ y, ¬ st'.KeyIn s y)
    (hnoEnd : i'.keyEnd s ∉ O_k) :
    ∀ {t}, KeyInEndsIn st' t O_k → t ≠ s ∧ KeyInEndsIn st t O_k := by
  intro t ⟨r, ir, hstar, hr, hmem⟩
  have hrs : r ≠ s := by
    intro e; subst e
    rw [hget, ite_eq_left rfl] at hr
    cases hr
    exact hnoEnd hmem
  have go : ∀ {x}, KeyInStar st' x r → x ≠ s ∧ KeyInStar st x r := by
    intro x h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨hrs, .refl⟩
    | @head x y hxy _ ih =>
      obtain ⟨hys, hstar_yr⟩ := ih
      have hxs : x ≠ s := fun e => hnoOut y (e ▸ hxy)
      obtain ⟨ix, hix, iy, hiy, hfp⟩ := hxy
      rw [hget, ite_eq_right hxs] at hix
      rw [hget, ite_eq_right hys] at hiy
      exact ⟨hxs, .head ⟨ix, hix, iy, hiy, hfp⟩ hstar_yr⟩
  obtain ⟨hts, hstar0⟩ := go hstar
  rw [hget, ite_eq_right hrs] at hr
  exact ⟨hts, r, ir, hstar0, hr, hmem⟩

/-- Preservation of `KeyInEndsIn` under a sub-relation of `KeyIn` and matching root entries. -/
theorem keyInEndsIn_sub {st st' : St World C} {O_k : Finset (End C)}
    (hkin : ∀ x y, st'.KeyIn x y → st.KeyIn x y)
    (hroot : ∀ r ir, st'.get r = some ir → ir.keyEnd r ∈ O_k → ∃ ir₀, st.get r = some ir₀ ∧ ir₀.keyEnd r ∈ O_k) :
    ∀ {t}, KeyInEndsIn st' t O_k → KeyInEndsIn st t O_k := by
  intro t ⟨r, ir, hstar, hr, hmem⟩
  obtain ⟨ir₀, hir₀, hmem₀⟩ := hroot r ir hr hmem
  have hstar0 : KeyInStar st t r := by
    induction hstar using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head _ _ hxy _ ih => exact .head (hkin _ _ hxy) ih
  exact ⟨r, ir₀, hstar0, hir₀, hmem₀⟩

/-- Upward functionality of `st.KeyIn` (by `Part.disjF` / `Part.keyEnd_eq`). -/
theorem keyIn_functional {st : St World C} (hP : Part st) {x y₁ y₂ : Slot}
    (h₁ : st.KeyIn x y₁) (h₂ : st.KeyIn x y₂) : y₁ = y₂ := by
  obtain ⟨ix₁, hix₁, iy₁, hiy₁, hfp₁⟩ := h₁
  obtain ⟨ix₂, hix₂, iy₂, hiy₂, hfp₂⟩ := h₂
  rw [hix₁] at hix₂; cases hix₂
  exact hP.disjF (ix₁.keyEnd x) y₁ y₂ ⟨iy₁, hiy₁, hfp₁⟩ ⟨iy₂, hiy₂, hfp₂⟩

/-- Lift `KeyInStar` and `KeyInEndsIn` forward across a single-slot update at `u` when no node along
    any chain ending in `O_k` equals `u`. -/
theorem keyInStar_lift_ne {st st' : St World C} {u : Slot} {i' : Isl C} {O_k : Finset (End C)}
    (hget : ∀ t, st'.get t = if t = u then some i' else st.get t)
    (hnoChain : ∀ x, KeyInEndsIn st x O_k → x ≠ u) :
    ∀ {s t}, KeyInStar st s t → KeyInEndsIn st t O_k →
      t ≠ u ∧ KeyInStar st' s t ∧ KeyInEndsIn st' t O_k := by
  have hlift_ends : ∀ {t}, KeyInEndsIn st t O_k → KeyInEndsIn st' t O_k := by
    intro t ⟨r, ir, hstar, hr, hmem⟩
    have hrs : r ≠ u := hnoChain r ⟨r, ir, .refl, hr, hmem⟩
    have hstar' : KeyInStar st' t r := by
      induction hstar using Relation.ReflTransGen.head_induction_on with
      | refl => exact .refl
      | @head a b hab hbr ih =>
        have ha : a ≠ u := hnoChain a ⟨r, ir, .head hab hbr, hr, hmem⟩
        have hb : b ≠ u := hnoChain b ⟨r, ir, hbr, hr, hmem⟩
        obtain ⟨ia, hia, ib, hib, hfp⟩ := hab
        exact .head ⟨ia, by rw [hget, ite_eq_right ha]; exact hia, ib, by rw [hget, ite_eq_right hb]; exact hib, hfp⟩ ih
    exact ⟨r, ir, hstar', by rw [hget, ite_eq_right hrs]; exact hr, hmem⟩
  intro s t hst ht
  have htu : t ≠ u := hnoChain t ht
  have hst' : KeyInStar st' s t := by
    induction hst using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head a b hab hbt ih =>
      obtain ⟨r, ir, htr, hr, hmem⟩ := ht
      have ha : a ≠ u := hnoChain a ⟨r, ir, .head hab (hbt.trans htr), hr, hmem⟩
      have hb : b ≠ u := hnoChain b ⟨r, ir, hbt.trans htr, hr, hmem⟩
      obtain ⟨ia, hia, ib, hib, hfp⟩ := hab
      exact .head ⟨ia, by rw [hget, ite_eq_right ha]; exact hia, ib, by rw [hget, ite_eq_right hb]; exact hib, hfp⟩ ih
  exact ⟨htu, hst', hlift_ends ht⟩

/-- Along an upward-functional `st.KeyIn` chain `s →* r` ending at a root `r` with no outgoing edges,
    if every step of `s →* r` also holds in `st'`, then any `t` with `KeyInStar st s t` satisfies
    `KeyInStar st' s t ∧ KeyInStar st' t r`. -/
theorem keyInStar_along_unique {st st' : St World C} (hP : Part st) {s t r : Slot}
    (hnoOut_r : ∀ y, ¬ st.KeyIn r y) (hsr' : KeyInStar st' s r)
    (hsub : ∀ x y, st'.KeyIn x y → st.KeyIn x y) (hst : KeyInStar st s t) :
    KeyInStar st' s t ∧ KeyInStar st' t r := by
  have go : ∀ {x}, KeyInStar st x t → KeyInStar st' x r → KeyInStar st' x t ∧ KeyInStar st' t r := by
    intro x h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => intro hxr'; exact ⟨.refl, hxr'⟩
    | @head a b hab hbt ih =>
      intro har'
      cases har' using Relation.ReflTransGen.head_induction_on with
      | refl => exact absurd hab (hnoOut_r b)
      | @head _ c hac hcr' =>
        have hbc : b = c := keyIn_functional hP hab (hsub _ _ hac)
        subst hbc
        obtain ⟨h1, h2⟩ := ih hcr'
        exact ⟨.head hac h1, h2⟩
  exact go hst hsr'

/-- End `e` is sealed against trigger set `K` if its `SlotBind`/`ClaimBind` contains an atom dead at `killT K st.w`. -/
def SealedEnd (st : St World C) (M_st : NMap (ExEntry C)) (K : Finset Atom) : End C → Prop
  | .key u _ _ _ | .show u _ =>
      ∃ B b, get? M_st (4 * u.nat + 2) = some (.slotBind B) ∧ b ∈ B ∧ dead (IslandsI.killT K st.w) b
  | .claim u _ =>
      ∃ B_c b, get? M_st (4 * u.nat + 3) = some (.claimBind B_c) ∧ b ∈ B_c ∧ dead (IslandsI.killT K st.w) b
  | .busy _ => False

theorem sealedEnd_mono_world {st : St World C} {v : World} {M_st : NMap (ExEntry C)} {K : Finset Atom} {e : End C}
    (hwv : IWorld.le st.w v) (h : SealedEnd st M_st K e) : SealedEnd { st with w := v } M_st K e := by
  cases e with
  | key u m c p =>
    obtain ⟨B, b, hB, hb, hd⟩ := h
    exact ⟨B, b, hB, hb, IWorld.dead_mono (IslandsI.killT_mono hwv) hd⟩
  | «show» u c =>
    obtain ⟨B, b, hB, hb, hd⟩ := h
    exact ⟨B, b, hB, hb, IWorld.dead_mono (IslandsI.killT_mono hwv) hd⟩
  | claim u p =>
    obtain ⟨B, b, hB, hb, hd⟩ := h
    exact ⟨B, b, hB, hb, IWorld.dead_mono (IslandsI.killT_mono hwv) hd⟩
  | busy _ => exact h

theorem sealedEnd_le_set {st st' : St World C} {M_st : NMap (ExEntry C)} {K₀ K : Finset Atom} {e : End C}
    (hle : IslandsI.killT K₀ st.w ≤ IslandsI.killT K st'.w) (h : SealedEnd st M_st K₀ e) :
    SealedEnd st' M_st K e := by
  cases e with
  | key u m c p =>
    obtain ⟨B, b, hB, hb, hd⟩ := h
    exact ⟨B, b, hB, hb, IWorld.dead_mono hle hd⟩
  | «show» u c =>
    obtain ⟨B, b, hB, hb, hd⟩ := h
    exact ⟨B, b, hB, hb, IWorld.dead_mono hle hd⟩
  | claim u p =>
    obtain ⟨B, b, hB, hb, hd⟩ := h
    exact ⟨B, b, hB, hb, IWorld.dead_mono hle hd⟩
  | busy _ => exact h

theorem sealedEnd_congr {st st' : St World C} {M_st M_st' : NMap (ExEntry C)} {K : Finset Atom} {e : End C}
    (hd : ∀ x, dead (IslandsI.killT K st'.w) x ↔ dead (IslandsI.killT K st.w) x)
    (hm : get? M_st' (4 * e.slot.nat + 2) = get? M_st (4 * e.slot.nat + 2) ∧
          get? M_st' (4 * e.slot.nat + 3) = get? M_st (4 * e.slot.nat + 3)) :
    SealedEnd st' M_st' K e ↔ SealedEnd st M_st K e := by
  cases e with
  | key u _ _ _ =>
    simp only [SealedEnd, End.slot] at hm ⊢
    rw [hm.1]; simp only [hd]
  | «show» u _ =>
    simp only [SealedEnd, End.slot] at hm ⊢
    rw [hm.1]; simp only [hd]
  | claim u _ =>
    simp only [SealedEnd, End.slot] at hm ⊢
    rw [hm.2]; simp only [hd]
  | busy _ => exact Iff.rfl

/-- Linear reachability from root set `O_root` through unsealed ends (`top`, `via_key`, and `via_claim`
    on dead non-`.show` islands). -/
inductive AccEndFrom (O_root : Finset (End C)) (st : St World C) (M_st : NMap (ExEntry C)) (K : Finset Atom) :
    End C → Prop
  | top {e} : e ∈ O_root → ¬ SealedEnd st M_st K e → AccEndFrom O_root st M_st K e
  | via_key {u iu e} : st.get u = some iu → e ∈ iu.fp →
      AccEndFrom O_root st M_st K (iu.keyEnd u) → ¬ SealedEnd st M_st K e → AccEndFrom O_root st M_st K e
  | via_claim {u iu e} : st.get u = some iu → iu.kind ≠ .show → dead st.w u.atom → e ∈ iu.fp →
      AccEndFrom O_root st M_st K (.claim u iu.prom) → ¬ SealedEnd st M_st K e → AccEndFrom O_root st M_st K e

/-- Reachability from all external ends `st.O`. -/
abbrev AccEnd (st : St World C) (M_st : NMap (ExEntry C)) (K : Finset Atom) : End C → Prop :=
  AccEndFrom st.O st M_st K

theorem accEndFrom_not_sealed {O_root : Finset (End C)} {st : St World C} {M_st : NMap (ExEntry C)}
    {K : Finset Atom} {e : End C} (h : AccEndFrom O_root st M_st K e) : ¬ SealedEnd st M_st K e := by
  cases h with
  | top _ hns => exact hns
  | via_key _ _ _ hns => exact hns
  | via_claim _ _ _ _ _ hns => exact hns

theorem accEndFrom_mono_root {O₁ O₂ : Finset (End C)} {st : St World C} {M_st : NMap (ExEntry C)}
    {K : Finset Atom} {e : End C} (hsub : O₁ ⊆ O₂) (h : AccEndFrom O₁ st M_st K e) :
    AccEndFrom O₂ st M_st K e := by
  induction h with
  | top hm hns => exact .top (hsub hm) hns
  | via_key hu he _ hns ih => exact .via_key hu he ih hns
  | via_claim hu hk hd he _ hns ih => exact .via_claim hu hk hd he ih hns

theorem accEndFrom_union_elim {O₁ O₂ : Finset (End C)} {st : St World C} {M_st : NMap (ExEntry C)}
    {K : Finset Atom} {e : End C} (h : AccEndFrom (O₁ ∪ O₂) st M_st K e) :
    AccEndFrom O₁ st M_st K e ∨ AccEndFrom O₂ st M_st K e := by
  induction h with
  | top hm hns =>
    rcases Finset.mem_union.1 hm with h1 | h2
    · exact .inl (.top h1 hns)
    · exact .inr (.top h2 hns)
  | via_key hu he _ hns ih =>
    exact ih.imp (fun h => .via_key hu he h hns) (fun h => .via_key hu he h hns)
  | via_claim hu hk hd he _ hns ih =>
    exact ih.imp (fun h => .via_claim hu hk hd he h hns) (fun h => .via_claim hu hk hd he h hns)

theorem accEndFrom_framesO_elim {Fs : List (FrameRec C)} {st : St World C} {M_st : NMap (ExEntry C)}
    {K : Finset Atom} {e : End C} (h : AccEndFrom (framesO Fs) st M_st K e) :
    ∃ fr ∈ Fs, AccEndFrom fr.O st M_st K e := by
  induction h with
  | top hm hns =>
    obtain ⟨fr, hfr, hmem⟩ := mem_framesO.1 hm
    exact ⟨fr, hfr, .top hmem hns⟩
  | via_key hu he _ hns ih =>
    obtain ⟨fr, hfr, h'⟩ := ih
    exact ⟨fr, hfr, .via_key hu he h' hns⟩
  | via_claim hu hk hd he _ hns ih =>
    obtain ⟨fr, hfr, h'⟩ := ih
    exact ⟨fr, hfr, .via_claim hu hk hd he h' hns⟩

/-- Reachability from parked frame `O_k` entering `via_claim` ONLY for islands already dead at `w_k`
    (so every entered island is immutable while `O_k` is parked). -/
inductive KAccFrom (O_k : Finset (End C)) (w_k : World) (st : St World C) (M_st : NMap (ExEntry C)) (K : Finset Atom) :
    End C → Prop
  | top {e} : e ∈ O_k → ¬ SealedEnd st M_st K e → KAccFrom O_k w_k st M_st K e
  | via_key {u iu e} : st.get u = some iu → e ∈ iu.fp →
      KAccFrom O_k w_k st M_st K (iu.keyEnd u) → ¬ SealedEnd st M_st K e → KAccFrom O_k w_k st M_st K e
  | via_claim_old {u iu e} : st.get u = some iu → iu.kind ≠ .show → dead w_k u.atom → e ∈ iu.fp →
      KAccFrom O_k w_k st M_st K (.claim u iu.prom) → ¬ SealedEnd st M_st K e → KAccFrom O_k w_k st M_st K e

theorem kAccFrom_to_accEndFrom {O_k : Finset (End C)} {w_k : World} {st : St World C} {M_st : NMap (ExEntry C)}
    {K : Finset Atom} {e : End C} (hwk : w_k ≤ st.w) (h : KAccFrom O_k w_k st M_st K e) :
    AccEndFrom O_k st M_st K e := by
  induction h with
  | top hm hns => exact .top hm hns
  | via_key hu he _ hns ih => exact .via_key hu he ih hns
  | via_claim_old hu hk hd he _ hns ih => exact .via_claim hu hk (IWorld.dead_mono hwk hd) he ih hns

theorem accEndFrom_to_kAccFrom_eq {O_k : Finset (End C)} {st : St World C} {M_st : NMap (ExEntry C)}
    {K : Finset Atom} {e : End C} (h : AccEndFrom O_k st M_st K e) :
    KAccFrom O_k st.w st M_st K e := by
  induction h with
  | top hm hns => exact .top hm hns
  | via_key hu he _ hns ih => exact .via_key hu he ih hns
  | via_claim hu hk hd he _ hns ih => exact .via_claim_old hu hk hd he ih hns

theorem kAccFrom_not_sealed {O_k : Finset (End C)} {w_k : World} {st : St World C} {M_st : NMap (ExEntry C)}
    {K : Finset Atom} {e : End C} (h : KAccFrom O_k w_k st M_st K e) : ¬ SealedEnd st M_st K e := by
  cases h with
  | top _ hns => exact hns
  | via_key _ _ _ hns => exact hns
  | via_claim_old _ _ _ _ _ hns => exact hns

theorem kAccFrom_le_set {O_k : Finset (End C)} {w_k : World} {st : St World C} {M_st : NMap (ExEntry C)}
    {K₀ K : Finset Atom} {e : End C} (hle : IslandsI.killT K₀ st.w ≤ IslandsI.killT K st.w)
    (h : KAccFrom O_k w_k st M_st K e) : KAccFrom O_k w_k st M_st K₀ e := by
  induction h with
  | top hm hns => exact .top hm fun hs => hns (sealedEnd_le_set hle hs)
  | via_key hu he _ hns ih => exact .via_key hu he ih fun hs => hns (sealedEnd_le_set hle hs)
  | via_claim_old hu hk hd he _ hns ih => exact .via_claim_old hu hk hd he ih fun hs => hns (sealedEnd_le_set hle hs)

theorem kAccFrom_world {O_k : Finset (End C)} {w_k : World} {st : St World C} {v : World}
    {M_st : NMap (ExEntry C)} {K : Finset Atom} {e : End C} (hwv : IWorld.le st.w v)
    (h : KAccFrom O_k w_k { st with w := v } M_st K e) : KAccFrom O_k w_k st M_st K e := by
  induction h with
  | top hm hns => exact .top hm fun hs => hns (sealedEnd_mono_world hwv hs)
  | via_key hu he _ hns ih => exact .via_key hu he ih fun hs => hns (sealedEnd_mono_world hwv hs)
  | via_claim_old hu hk hd he _ hns ih => exact .via_claim_old hu hk hd he ih fun hs => hns (sealedEnd_mono_world hwv hs)

/-- Either `e` is reached purely by `KAccFrom O_k w_k`, or `AccEndFrom O_k` crosses a newly-dead
    (`¬ dead w_k u.atom ∧ dead st.w u.atom`) claim `u` reached by `KAccFrom O_k w_k`. -/
theorem accEndFrom_split_kAccFrom {O_k : Finset (End C)} {w_k : World} {st : St World C} {M_st : NMap (ExEntry C)}
    {K : Finset Atom} {e : End C} (h : AccEndFrom O_k st M_st K e) :
    KAccFrom O_k w_k st M_st K e ∨
    ∃ u iu, st.get u = some iu ∧ iu.kind ≠ .show ∧ ¬ dead w_k u.atom ∧ dead st.w u.atom ∧
      KAccFrom O_k w_k st M_st K (.claim u iu.prom) ∧
      AccEndFrom iu.fp st M_st K e := by
  induction h with
  | top hm hns => exact .inl (.top hm hns)
  | via_key hu he _ hns ih =>
    rcases ih with hk | ⟨u₀, iu₀, hu₀, hk₀, hnd, hd, hk, hrest⟩
    · exact .inl (.via_key hu he hk hns)
    · exact .inr ⟨u₀, iu₀, hu₀, hk₀, hnd, hd, hk, .via_key hu he hrest hns⟩
  | @via_claim u iu e' hu hk_ne hd he _ hns ih =>
    rcases ih with hk | ⟨u₀, iu₀, hu₀, hk₀, hnd, hd₀, hk, hrest⟩
    · by_cases hdw : dead w_k u.atom
      · exact .inl (.via_claim_old hu hk_ne hdw he hk hns)
      · exact .inr ⟨u, iu, hu, hk_ne, hdw, hd, hk, .top he hns⟩
    · exact .inr ⟨u₀, iu₀, hu₀, hk₀, hnd, hd₀, hk, .via_claim hu hk_ne hd he hrest hns⟩

/-- Soundness of `SlotBind` / `ClaimBind` for all ends stored inside `.stored` / `.reading` islands. -/
def BindNested (st : St World C) (M_st : NMap (ExEntry C)) : Prop :=
  ∀ t it c f, st.get t = some it → Seat.HS it c f → ∀ e ∈ f,
    match e with
    | .key r _ _ _ | .show r _ =>
        ∃ B : Finset Atom, get? M_st (4 * r.nat + 2) = some (.slotBind B) ∧
          (∀ b ∈ B, ExCodes.exIn (W := World) c b) ∧
          (∀ D : Atom → Prop, (∀ b ∈ B, ¬ D b) → ExCodes.exSafe (W := World) D c e)
    | .claim r _ =>
        ∃ B : Finset Atom, get? M_st (4 * r.nat + 3) = some (.claimBind B) ∧
          (∀ b ∈ B, ExCodes.exIn (W := World) c b) ∧
          (∀ D : Atom → Prop, (∀ b ∈ B, ¬ D b) → ExCodes.exSafe (W := World) D c e)
    | .busy _ => True

/-- Extract `exSafe (dead (killT K st.w)) c e` for any unsealed `e ∈ f` of a stored/reading island `t`. -/
theorem bindNested_exSafe {st : St World C} {M_st : NMap (ExEntry C)} (hB : BindNested st M_st)
    {t : Slot} {it : Isl C} {c : C} {f : Finset (End C)} (ht : st.get t = some it) (hHS : Seat.HS it c f)
    {e : End C} (he : e ∈ f) {K : Finset Atom} (hns : ¬ SealedEnd st M_st K e) (hnb : ∀ s, e ≠ .busy s) :
    ExCodes.exSafe (W := World) (dead (IslandsI.killT K st.w)) c e := by
  have h := hB t it c f ht hHS e he
  cases e with
  | key r m c' p' =>
    obtain ⟨B, hgetB, -, hsafe⟩ := h
    exact hsafe _ fun b hb hd => hns ⟨B, b, hgetB, hb, hd⟩
  | «show» r c' =>
    obtain ⟨B, hgetB, -, hsafe⟩ := h
    exact hsafe _ fun b hb hd => hns ⟨B, b, hgetB, hb, hd⟩
  | claim r p' =>
    obtain ⟨B, hgetB, -, hsafe⟩ := h
    exact hsafe _ fun b hb hd => hns ⟨B, b, hgetB, hb, hd⟩
  | busy s => exact absurd rfl (hnb s)

/-- Extract `ExCodes.exIn c b` from `BindNested` for a nested `KeyIn r t` edge. -/
theorem bindNested_keyIn_exIn {st : St World C} {M_st : NMap (ExEntry C)} (hB : BindNested st M_st)
    {r t : Slot} {it : Isl C} {c : C} {f : Finset (End C)} {B : Finset Atom}
    (hgetB : get? M_st (4 * r.nat + 2) = some (.slotBind B))
    (hrt : st.KeyIn r t) (ht : st.get t = some it) (hHS : Seat.HS it c f) :
    ∀ b ∈ B, ExCodes.exIn (W := World) c b := by
  obtain ⟨ir, _, it', ht', hmem⟩ := hrt
  rw [ht] at ht'; cases ht'
  have hf_mem : ir.keyEnd r ∈ f := by
    rcases hHS with hst | hread
    · simpa [Isl.fp, Stage.fp, hst] using hmem
    · simpa [Isl.fp, Stage.fp, hread] using hmem
  have h := hB t it c f ht hHS (ir.keyEnd r) hf_mem
  unfold Isl.keyEnd at h
  cases hk : ir.kind with
  | key m =>
    rw [hk] at h
    obtain ⟨B', hgetB', hex, -⟩ := h
    rw [hgetB] at hgetB'; cases hgetB'
    exact hex
  | «show» =>
    rw [hk] at h
    obtain ⟨B', hgetB', hex, -⟩ := h
    rw [hgetB] at hgetB'; cases hgetB'
    exact hex

/-- Invariant witnessed by persistent `StoredEx s a`. -/
def StoredInv (st : St World C) (s : Slot) (a : Atom) : Prop :=
  ∃ i, st.get s = some i ∧ i.kind = .key .inert ∧ i.keyed = false ∧
    (dead st.w s.atom ∨ ∃ c f, i.stage = .stored c f ∧ ExCodes.exIn (W := World) c a)

/-- Per-frame invariant for a parked caller frame `(d_k, H_k, U_k, w_k, H_halves, O_k)`:
    tracks no-busy, `ClaimBind` containment in `H_halves`, 4-disjunct `KeyInEndsIn` readiness at `w_k`,
    and the `KAccFrom` snapshot of immutable slots/claims reachable from `O_k`. -/
def FrameOk (st : St World C) (R : Finset (Slot × Atom)) (M_st : NMap (ExEntry C))
    (d_k : Nat) (H_k U_k : Finset Atom) (w_k : World) (H_halves : Finset Atom)
    (O_k : Finset (End C)) : Prop :=
  (∀ e ∈ O_k, ∀ t, e ≠ End.busy t) ∧
  (∀ u p, End.claim u p ∈ O_k →
    ∃ B, get? M_st (4 * u.nat + 3) = some (.claimBind B) ∧ B ⊆ H_halves) ∧
  (∀ s i, st.get s = some i → needReadyB i = true → KeyInEndsIn st s O_k →
    s.atom < d_k ∧
    (¬ dead st.w s.atom → ∀ a ∈ H_k, w_k.le s.atom a →
      (s, a) ∈ R ∨
      (∃ b ∈ H_halves, st.w.le b a) ∨
      (∃ t it c f b, KeyInStar st s t ∧ KeyInEndsIn st t O_k ∧
        st.get t = some it ∧ Seat.HS it c f ∧
        dead (IslandsI.killT {a} st.w) b ∧ ExCodes.exIn (W := World) c b) ∨
      (∃ x, ProtF d_k U_k x ∧ ¬ dead w_k x ∧ w_k.le x a))) ∧
  (∀ s i, st.get s = some i → needReadyB i = true → ¬ dead st.w s.atom →
    ∀ a ∈ H_k, a ∈ w_k.hid → w_k.le s.atom a → KAccFrom O_k w_k st M_st {a} (i.keyEnd s) →
      (s, a) ∈ R) ∧
  (∀ u iu, st.get u = some iu → ¬ dead w_k u.atom → u.atom ∈ w_k.hid →
    ¬ SealedEnd st M_st {u.atom} (.claim u iu.prom) →
    ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ H_k, a ∈ w_k.hid ∧ K = {a}) →
      KAccFrom O_k w_k st M_st K (.claim u iu.prom) →
      ExCodes.settlesLive (IslandsI.killT K w_k) iu.prom) ∧
  (∀ e, (∃ K, KAccFrom O_k w_k st M_st K e) → ∀ x, e.supp (W := World) x → x < d_k)

/-- Agreement of the ghost map `M_st` with the stack top, `StoredInv`, `Fs`, and slot bindings. -/
structure MStOk (st : St World C) (M_st : NMap (ExEntry C)) (d_top : Nat)
    (H_top O_cur U_top : Finset Atom) (w_top : World) (Fs : List (FrameRec C)) : Prop where
  top : get? M_st 1 = some (.top d_top H_top O_cur U_top w_top)
  stored : ∀ k s a, get? M_st (4 * k) = some (.stored s a) → StoredInv st s a
  frames_in : ∀ fr ∈ Fs, get? M_st (4 * (fr.k + 1) + 1) =
    some (.frame fr.d₀ fr.H₀ fr.O₀ fr.U₀ fr.w₀ fr.d fr.H fr.U fr.w_e fr.O fr.H_halves)
  frames_out : ∀ k d₀ H₀ O₀ U₀ w₀ d H U w_e O H_halves,
    get? M_st (4 * (k + 1) + 1) = some (.frame d₀ H₀ O₀ U₀ w₀ d H U w_e O H_halves) →
    ⟨k, d₀, H₀, O₀, U₀, w₀, d, H, U, w_e, O, H_halves⟩ ∈ Fs
  slot_dom : ∀ s, st.get s ≠ none → ∃ B, get? M_st (4 * s.nat + 2) = some (.slotBind B)
  slot_none : ∀ s, st.get s = none →
    get? M_st (4 * s.nat + 2) = none ∧ get? M_st (4 * s.nat + 3) = none

/-- Pure part of `ExState P_O st`. -/
structure ExPure (P_O : Finset (End C)) (st : St World C) (M_ex : NMap Bool)
    (H : Finset Atom) (R : Finset (Slot × Atom)) (M_st : NMap (ExEntry C))
    (d_top : Nat) (H_top O_cur U_top : Finset Atom) (w_top : World)
    (D_pers : Finset Atom) (Fs : List (FrameRec C)) : Prop where
  po_eq : P_O = framesO Fs
  r_dom : ∀ p ∈ R, st.get p.1 ≠ none
  noOpen : ∀ s i, st.get s = some i → i.stage = .opened → i.kind = .key .edit → ∀ a, (s, a) ∉ R
  open_unsealed : ∀ s i, st.get s = some i → i.stage = .opened → i.kind = .key .edit →
    ¬ dead st.w s.atom → s.atom ∉ st.w.hid
  halves_sub : ∀ fr ∈ Fs, fr.H_halves ⊆ H
  dom_ex : ∀ a, get? M_ex a ≠ none → a ∈ H ∨ a ∈ O_cur ∨ a ∈ framesOwned Fs ∨ a ∈ D_pers
  h_alive : ∀ a ∈ H, ¬ dead st.w a
  hid_sub : ∀ x, x ∈ st.w.hid → ∃ a ∈ H, st.w.le x a
  hid_spec : ∀ a ∈ H, (∀ k s_b, get? M_st (4 * k) = some (.stored s_b a) → dead st.w s_b.atom) → a ∈ st.w.hid
  w_top_le : w_top ≤ st.w
  prot_alive : ∀ fr ∈ Fs, ∀ x, ProtF fr.d fr.U x → x ∉ fr.w_e.dead → x ∉ st.w.dead
  dead_factor : ∀ fr ∈ Fs, ∀ z < fr.d, z ∉ fr.w_e.dead → z ∈ st.w.dead →
    ∃ a₁ ∈ fr.H, a₁ ∈ fr.w_e.hid ∧ a₁ ∈ st.w.dead ∧ fr.w_e.le z a₁
  bind_nested : BindNested st M_st
  slotInv : ∀ s i, st.get s = some i → needReadyB i = true →
    ∀ a ∈ H, ¬ dead st.w s.atom → st.w.le s.atom a → AccEnd st M_st {a} (i.keyEnd s) →
      (s, a) ∈ R ∨ a ∉ st.w.hid
  sealedAtomClaimInv : ∀ u iu, st.get u = some iu → ¬ dead st.w u.atom → u.atom ∈ st.w.hid →
    ¬ SealedEnd st M_st {u.atom} (.claim u iu.prom) →
    ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ H, a ∈ st.w.hid ∧ K = {a}) →
      AccEnd st M_st K (.claim u iu.prom) →
      ExCodes.settlesLive (IslandsI.killT K st.w) iu.prom
  mst : MStOk st M_st d_top H_top O_cur U_top w_top Fs
  stack : StackOk d_top H_top U_top w_top Fs
  frames : ∀ fr ∈ Fs, FrameOk st R M_st fr.d fr.H fr.U fr.w_e fr.H_halves fr.O

/-- Downward `ReadyLiveX` propagation along `AccEndFrom O_root`: if every end in `O_root` satisfies
    `ReadyLiveX` at `(killT {a} st.w, Newly st.w (killT {a} st.w))`, then every end reached via
    `AccEndFrom O_root st M_st a` also satisfies `ReadyLiveX`. -/
theorem readyLiveX_of_accEndFrom [Laws World C] [ExLaws World C]
    {st : St World C} {L : Slot → C → Prop} {M_st : NMap (ExEntry C)} {K : Finset Atom} {O_root : Finset (End C)}
    (hI : InvLog st L) (hE : st.ExactAll) (hB : BindNested st M_st)
    (hlog : ∀ u iu c f c', st.get u = some iu → Seat.HS iu c f → L u c' → c' = c)
    (hO : ∀ e ∈ O_root, ¬ SealedEnd st M_st K e → ReadyLiveX L (dead st.w) (IslandsI.killT K st.w)
      (Newly st.w (IslandsI.killT K st.w)) e) :
    ∀ {e}, AccEndFrom O_root st M_st K e →
      ReadyLiveX L (dead st.w) (IslandsI.killT K st.w) (Newly st.w (IslandsI.killT K st.w)) e := by
  set v := IslandsI.killT K st.w
  set N := Newly st.w v
  have hwv : IWorld.le st.w v := IWorld.le_kill _ _
  have hN_dead : ∀ x, N x → dead v x := fun _ h => h.1
  intro e hacc
  induction hacc with
  | top hm hns => exact hO _ hm hns
  | @via_key u iu e' hu hmem_fp _ hns ih =>
    obtain ⟨c₀, f, hst_u, hf_mem⟩ := Isl.fp_mem hmem_fp
    have hb := hI.bound u iu c₀ f hu hst_u
    have hc_eq := hE u iu c₀ f hu hst_u
    rw [hc_eq] at hb hst_u
    have hsafe : ExCodes.exSafe (W := World) (dead v) iu.code e' :=
      bindNested_exSafe hB hu hst_u hf_mem hns (fun s heq => Laws.fits_nobusy s hb.2 (heq ▸ hf_mem))
    have finish : (∃ R, Codes.unf (W := World) L (dead st.w) iu.code R ∧ ExCodes.settlesLive v R) →
        ReadyLiveX L (dead st.w) v N e' := fun ⟨R, hR, hs⟩ =>
      ExLaws.fits_readyLiveX hN_dead hb.2 hR hs _ hf_mem hsafe
    by_cases hm : iu.kind = .key .inert
    · obtain ⟨R, hR, hs, -⟩ := hI.part.inert u iu hu hm _ hwv
      exact finish ⟨R, hR, ExLaws.settlesLive_of_settles hs⟩
    · refine finish ?_
      unfold Isl.keyEnd at ih
      rcases hm' : iu.kind with (_ | _ | _) | _
      · rw [hm'] at ih; obtain ⟨R, hR, hs, -⟩ := ih; exact ⟨R, hR, hs⟩
      · exact absurd hm' hm
      · rw [hm'] at ih; obtain ⟨R, hR, hs, -⟩ := ih; exact ⟨R, hR, hs⟩
      · rw [hm'] at ih; exact ih
  | @via_claim u iu e' hu hne_sh hd hmem_fp _ hns ih =>
    obtain ⟨c₀, f, hst_u, hf_mem⟩ := Isl.fp_mem hmem_fp
    have hb := hI.bound u iu c₀ f hu hst_u
    have hc_eq := hE u iu c₀ f hu hst_u
    rw [hc_eq] at hb hst_u
    have hsafe : ExCodes.exSafe (W := World) (dead v) iu.code e' :=
      bindNested_exSafe hB hu hst_u hf_mem hns (fun s heq => Laws.fits_nobusy s hb.2 (heq ▸ hf_mem))
    have hRes : ∃ R, Codes.unf (W := World) L (dead st.w) iu.code R ∧ ExCodes.settlesLive v R := by
      rcases ih with hp | ⟨_, c', R, hl, hR, hs⟩
      · obtain ⟨R, hR, hle⟩ := deadSat hI hE hu hst_u hd hne_sh
        exact ⟨R, hR, ExLaws.settlesLive_antitone hle hwv hp⟩
      · have hceq := hlog u iu iu.code f c' hu hst_u hl
        exact ⟨R, hceq ▸ hR, hs⟩
    obtain ⟨R, hR, hs⟩ := hRes
    exact ExLaws.fits_readyLiveX hN_dead hb.2 hR hs _ hf_mem hsafe

/-- Core kill-readiness split: every located key end is either newly ready through `L` (from `st.O \ framesO Fs`
    or an inert/unkeyed enclosing island) OR nested inside a parked caller frame `fr ∈ Fs`. -/
theorem key_in_P_O_or_ready [Laws World C] {st : St World C} {A : Finset Atom} {L : Slot → C → Prop}
    {Fs : List (FrameRec C)} (hI : InvLog st L) (hE : st.ExactAll)
    (hO : ∀ e ∈ st.O \ framesO Fs, ReadyNewX L (dead st.w) (IWorld.kill st.w A.toList)
      (Newly st.w (IWorld.kill st.w A.toList)) e) :
    ∀ s i, st.get s = some i → st.Loc (i.keyEnd s) →
      ReadyNewX L (dead st.w) (IWorld.kill st.w A.toList) (Newly st.w (IWorld.kill st.w A.toList))
        (i.keyEnd s) ∨ ∃ fr ∈ Fs, KeyInEndsIn st s fr.O := by
  set v := IWorld.kill st.w A.toList
  set N := Newly st.w v
  have hwv : IWorld.le st.w v := IWorld.le_kill _ _
  intro s
  induction s using hI.wf.induction with
  | _ s ih =>
  intro i hi hloc
  rcases hloc with hmemO | ⟨t, it, ht, hmem⟩
  · by_cases hP : i.keyEnd s ∈ framesO Fs
    · obtain ⟨fr, hfr, hefr⟩ := mem_framesO.1 hP
      exact .inr ⟨fr, hfr, s, i, .refl, hi, hefr⟩
    · exact .inl (hO _ (Finset.mem_sdiff.2 ⟨hmemO, hP⟩))
  have hkt : st.KeyIn s t := ⟨i, hi, it, ht, hmem⟩
  have hpl := Isl.inPlace_of_fp hmem
  obtain ⟨c₀, f, hst, hf⟩ := Isl.fp_mem hmem
  have finish : (∃ R, Codes.unf (W := World) L (dead st.w) it.code R ∧ Codes.settlesOn v N R) →
      ReadyNewX L (dead st.w) v N (i.keyEnd s) := fun ⟨R, hR, hs⟩ => by
    have hb := hI.bound t it c₀ f ht hst
    rw [hE t it c₀ f ht hst] at hb
    exact Laws.fits_readyOnX newly_dead hb.2 hR hs _ hf
  by_cases hm : it.kind = .key .inert
  · obtain ⟨R, hR, hs, -⟩ := hI.part.inert t it ht hm _ hwv
    exact .inl (finish ⟨R, hR, Laws.settlesOn_of_settles newly_dead hs⟩)
  cases hk : it.keyed
  · rcases hI.part.unkeyed t it ht hk with ⟨hm', _⟩ | hg | ⟨-, -, hf'⟩
    · exact absurd hm' hm
    · exact absurd hg hpl.2
    · obtain ⟨R, hR, hs⟩ := hf' _ hwv
      exact .inl (finish ⟨R, hR, Laws.settlesOn_mono newly_dead hs⟩)
  rcases ih t hkt it ht (hI.part.key_here t it ht hk hpl.1) with hr | ⟨fr, hfr, r, ir, hstar, hr, hmemr⟩
  · refine .inl (finish ?_)
    unfold Isl.keyEnd at hr
    rcases hm' : it.kind with (_ | _ | _) | _
    · rw [hm'] at hr; obtain ⟨R, hR, hs, -⟩ := hr; exact ⟨R, hR, hs⟩
    · exact absurd hm' hm
    · rw [hm'] at hr; obtain ⟨R, hR, hs, -⟩ := hr; exact ⟨R, hR, hs⟩
    · rw [hm'] at hr; exact hr
  · exact .inr ⟨fr, hfr, r, ir, .head hkt hstar, hr, hmemr⟩

/-- Live-existential kill-readiness split: every located key end is either `ReadyOnLiveX` through `L`
    (from `st.O \ framesO Fs` or an inert/unkeyed enclosing island, given no dead owned `.ex` atoms
    in stored/reading islands) OR nested inside a parked caller frame `fr ∈ Fs`. -/
theorem key_in_P_O_or_ready_live [Laws World C] [ExLaws World C] {st : St World C} {A : Finset Atom}
    {L : Slot → C → Prop} {Fs : List (FrameRec C)} (hI : InvLog st L) (hE : st.ExactAll)
    (hNoDeadEx : ∀ t it c f b, st.get t = some it → Seat.HS it c f →
      dead (IWorld.kill st.w A.toList) b → ¬ ExCodes.exIn (W := World) c b)
    (hO : ∀ e ∈ st.O \ framesO Fs, ReadyOnLiveX L (dead st.w) (IWorld.kill st.w A.toList)
      (Newly st.w (IWorld.kill st.w A.toList)) e) :
    ∀ s i, st.get s = some i → st.Loc (i.keyEnd s) →
      ReadyOnLiveX L (dead st.w) (IWorld.kill st.w A.toList) (Newly st.w (IWorld.kill st.w A.toList))
        (i.keyEnd s) ∨ ∃ fr ∈ Fs, KeyInEndsIn st s fr.O := by
  set v := IWorld.kill st.w A.toList
  set N := Newly st.w v
  have hwv : IWorld.le st.w v := IWorld.le_kill _ _
  intro s
  induction s using hI.wf.induction with
  | _ s ih =>
  intro i hi hloc
  rcases hloc with hmemO | ⟨t, it, ht, hmem⟩
  · by_cases hP : i.keyEnd s ∈ framesO Fs
    · obtain ⟨fr, hfr, hefr⟩ := mem_framesO.1 hP
      exact .inr ⟨fr, hfr, s, i, .refl, hi, hefr⟩
    · exact .inl (hO _ (Finset.mem_sdiff.2 ⟨hmemO, hP⟩))
  have hkt : st.KeyIn s t := ⟨i, hi, it, ht, hmem⟩
  have hpl := Isl.inPlace_of_fp hmem
  obtain ⟨c₀, f, hst, hf⟩ := Isl.fp_mem hmem
  have finish : (∃ R, Codes.unf (W := World) L (dead st.w) it.code R ∧ ExCodes.settlesOnLive v N R) →
      ReadyOnLiveX L (dead st.w) v N (i.keyEnd s) := fun ⟨R, hR, hs⟩ => by
    have hb := hI.bound t it c₀ f ht hst
    have hce := hE t it c₀ f ht hst
    rw [hce] at hb hst
    exact ExLaws.fits_readyOnLiveX newly_dead (fun b hdb => hNoDeadEx t it it.code f b ht hst hdb) hb.2 hR hs _ hf
  by_cases hm : it.kind = .key .inert
  · obtain ⟨R, hR, hs, -⟩ := hI.part.inert t it ht hm _ hwv
    exact .inl (finish ⟨R, hR, ExLaws.settlesOnLive_of_settles newly_dead hs⟩)
  cases hk : it.keyed
  · rcases hI.part.unkeyed t it ht hk with ⟨hm', _⟩ | hg | ⟨-, -, hf'⟩
    · exact absurd hm' hm
    · exact absurd hg hpl.2
    · obtain ⟨R, hR, hs⟩ := hf' _ hwv
      exact .inl (finish ⟨R, hR, ExLaws.settlesOnLive_of_funded newly_dead hs⟩)
  rcases ih t hkt it ht (hI.part.key_here t it ht hk hpl.1) with hr | ⟨fr, hfr, r, ir, hstar, hr, hmemr⟩
  · refine .inl (finish ?_)
    unfold Isl.keyEnd at hr
    rcases hm' : it.kind with (_ | _ | _) | _
    · rw [hm'] at hr; obtain ⟨R, hR, hs, -⟩ := hr; exact ⟨R, hR, hs⟩
    · exact absurd hm' hm
    · rw [hm'] at hr; obtain ⟨R, hR, hs, -⟩ := hr; exact ⟨R, hR, hs⟩
    · rw [hm'] at hr; exact hr
  · exact .inr ⟨fr, hfr, r, ir, .head hkt hstar, hr, hmemr⟩

end Pure

/-! ## Persistent per-`(slot, trigger)` readiness (`HSlotOk`, `ReadySetInv`) and `ExState` -/

section ExInv

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [ExCodes World C]
  [RegG GF World C] [Laws World C] [ExLaws World C] [RegExG GF C]

/-- Persistent witness that `(s, i)` settles under killing trigger atom `{a}` at some past world `w₀ ≤ st.w`,
    certified through finite log entries `Zs` (pair-keyed for Gap B twins & bracket atoms). -/
def HSlotOk (st : St World C) (a : Atom) (i : Isl C) : IProp GF :=
  iprop(∃ (w₀ : World) (Zs : List (Slot × C × Finset (End C))) (R : C),
    ⌜IWorld.le w₀ st.w ∧
      Codes.unf (W := World) (IslandsI.finOf Zs) (dead w₀) i.code R ∧
      (i.kind = .key .edit → Codes.le (IslandsI.killT {a} w₀) R i.prom) ∧
      (i.kind = .key .own → Codes.le (IslandsI.killT {a} w₀) R i.prom ∧
        ∀ v', IWorld.le (IslandsI.killT {a} w₀) v' → Codes.settles v' R)⌝ ∗
    ([∗list] z ∈ Zs, FinM (GF := GF) (W := World) z.1 z.2.1 z.2.2))

theorem fin_lookup_list_ex {J : NMap (Slot × C × Finset (End C))} :
    ∀ {Zs : List (Slot × C × Finset (End C))},
    ⊢ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J -∗
      ([∗list] z ∈ Zs, FinM (GF := GF) (W := World) z.1 z.2.1 z.2.2) -∗
      ⌜∀ t c, IslandsI.finOf Zs t c → ∃ f, (t, c, f) ∈ IssF J⌝ ∗
        ghost_map_auth (RegG.γF GF) (DFrac.own 1) J
  | [] => by
    iintro HJ -
    iframe HJ
    ipureintro
    rintro t c ⟨f, hf⟩
    cases hf
  | z :: Zs => by
    iintro HJ HZ
    icases (BigSepL.bigSepL_cons (Φ := fun _ (z : Slot × C × Finset (End C)) =>
      FinM (GF := GF) (W := World) z.1 z.2.1 z.2.2)).1 $$ HZ with ⟨Hz, HZs⟩
    icases (fin_lookup (GF := GF) (W := World) (J := J) (x := z)) $$ HJ Hz with ⟨%h1, HJ⟩
    icases (fin_lookup_list_ex (J := J) (Zs := Zs)) $$ HJ HZs with ⟨%h2, HJ⟩
    iframe HJ
    ipureintro
    rintro t c ⟨f, hf⟩
    rcases List.mem_cons.1 hf with heq | hmem
    · cases heq; exact ⟨f, h1⟩
    · exact h2 t c ⟨f, hmem⟩

instance hSlotOk_persistent {st : St World C} {a : Atom} {i : Isl C} :
    Persistent (HSlotOk (GF := GF) st a i) := by
  unfold HSlotOk; infer_instance

/-- Per-`(slot, trigger)` readiness entry in `ReadySetInv`: `HSlotOk` whenever `s` currently needs readiness. -/
def ReadyEntry (st : St World C) (p : Slot × Atom) : IProp GF :=
  match st.get p.1 with
  | some i => if needReadyB i then HSlotOk (GF := GF) st p.2 i else emp
  | none => emp

instance readyEntry_persistent {st : St World C} {p : Slot × Atom} :
    Persistent (ReadyEntry (GF := GF) st p) := by
  unfold ReadyEntry
  cases h : st.get p.1 with
  | none => infer_instance
  | some i =>
    cases hb : needReadyB i with
    | false => simp only [hb, Bool.false_eq_true, ↓reduceIte]; infer_instance
    | true => simp only [hb, ↓reduceIte]; infer_instance

/-- Persistent readiness witnesses for all `(slot, trigger)` pairs in `R`. -/
def ReadySetInv (st : St World C) (R : Finset (Slot × Atom)) : IProp GF :=
  iprop([∗list] p ∈ R.toList, ReadyEntry (GF := GF) st p)

instance readySetInv_persistent {st : St World C} {R : Finset (Slot × Atom)} :
    Persistent (ReadySetInv (GF := GF) st R) := by
  unfold ReadySetInv; infer_instance

theorem hSlotOk_world {st : St World C} {v : World} {a : Atom} {i : Isl C}
    (hwv : IWorld.le st.w v) :
    HSlotOk (GF := GF) st a i ⊢ HSlotOk (GF := GF) { st with w := v } a i := by
  unfold HSlotOk
  iintro ⟨%w₀, %Zs, %R, %⟨hle, hunf, hed, hown⟩, #HZ⟩
  iexists w₀, Zs, R
  iframe HZ
  ipureintro
  exact ⟨IWorld.le_trans hle hwv, hunf, hed, hown⟩

theorem bigSepL_mono_mem {α : Type} {Φ Ψ : α → IProp GF} : ∀ {l : List α},
    (∀ x ∈ l, Φ x ⊢ Ψ x) → ([∗list] x ∈ l, Φ x) ⊢ [∗list] x ∈ l, Ψ x
  | [], _ => .rfl
  | x :: _, h =>
    (BigSepL.bigSepL_cons (Φ := fun _ y => Φ y)).1.trans <|
      (sep_mono (h x List.mem_cons_self) (bigSepL_mono_mem fun y hy => h y (List.mem_cons_of_mem _ hy))).trans
        (BigSepL.bigSepL_cons (Φ := fun _ y => Ψ y)).2

theorem bigSepL_persistent_of_mem {α : Type} {Φ : α → IProp GF} [∀ x, Persistent (Φ x)] :
    ∀ {l : List α} {x : α}, x ∈ l → ([∗list] y ∈ l, Φ y) ⊢ Φ x
  | [], _, h => by cases h
  | y :: _, x, h => by
    rcases List.mem_cons.1 h with rfl | h'
    · exact (BigSepL.bigSepL_cons (Φ := fun _ z => Φ z)).1.trans sep_elim_left
    · exact (BigSepL.bigSepL_cons (Φ := fun _ z => Φ z)).1.trans (sep_elim_right.trans (bigSepL_persistent_of_mem h'))

theorem bigSepL_persistent_subset {α : Type} {Φ : α → IProp GF} [∀ x, Persistent (Φ x)] :
    ∀ {l₁ l₂ : List α}, (∀ x ∈ l₂, x ∈ l₁) → ([∗list] x ∈ l₁, Φ x) ⊢ [∗list] x ∈ l₂, Φ x
  | _, [], _ => Affine.affine
  | _, x :: _, hsub => by
    iintro #H1
    iapply (BigSepL.bigSepL_cons (Φ := fun _ z => Φ z)).2
    isplitr
    · iapply (bigSepL_persistent_of_mem (hsub x List.mem_cons_self)); iexact H1
    · iapply (bigSepL_persistent_subset fun y hy => hsub y (List.mem_cons_of_mem _ hy)); iexact H1

theorem bigSepL_extract_ex {α : Type} {Φ : α → IProp GF} {x : α} :
    ∀ {l : List α}, x ∈ l → ([∗list] y ∈ l, Φ y) ⊢ Φ x ∗ True
  | [], h => by cases h
  | y :: l, h => by
    rcases List.mem_cons.1 h with rfl | h'
    · exact (BigSepL.bigSepL_cons (Φ := fun _ z => Φ z)).1.trans (sep_mono_right true_intro)
    · exact (BigSepL.bigSepL_cons (Φ := fun _ z => Φ z)).1.trans <|
        (sep_mono true_intro (bigSepL_extract_ex h')).trans <|
          sep_comm.1.trans (sep_assoc.1.trans (sep_mono_right true_intro))

theorem readySetInv_mono {st st' : St World C} {R R' : Finset (Slot × Atom)} (hsub : R' ⊆ R)
    (h : ∀ p ∈ R', ReadyEntry (GF := GF) st p ⊢ ReadyEntry (GF := GF) st' p) :
    ReadySetInv (GF := GF) st R ⊢ ReadySetInv (GF := GF) st' R' := by
  unfold ReadySetInv
  refine (bigSepL_persistent_subset (l₁ := R.toList) (l₂ := R'.toList) fun p hp =>
    Finset.mem_toList.2 (hsub (Finset.mem_toList.1 hp))).trans ?_
  exact bigSepL_mono_mem fun p hp => h p (Finset.mem_toList.1 hp)

theorem readySetInv_lookup_list {st : St World C} {J : NMap (Slot × C × Finset (End C))} :
    ∀ (l : List (Slot × Atom)),
    ghost_map_auth (RegG.γF GF) (DFrac.own 1) J ∗ ([∗list] p ∈ l, ReadyEntry (GF := GF) st p) ⊢
      ⌜∀ p ∈ l, ∀ i, st.get p.1 = some i → needReadyB i = true →
        ∃ w₀ R₀, IWorld.le w₀ st.w ∧
          Codes.unf (W := World) (fun t c => ∃ f, (t, c, f) ∈ IssF J) (dead w₀) i.code R₀ ∧
          (i.kind = .key .edit → Codes.le (IslandsI.killT {p.2} w₀) R₀ i.prom) ∧
          (i.kind = .key .own → Codes.le (IslandsI.killT {p.2} w₀) R₀ i.prom ∧
            ∀ v', IWorld.le (IslandsI.killT {p.2} w₀) v' → Codes.settles v' R₀)⌝ ∗
      ghost_map_auth (RegG.γF GF) (DFrac.own 1) J
  | [] => by
    iintro ⟨HJ, -⟩
    iframe HJ
    ipureintro; intro _ h; cases h
  | p :: l => by
    iintro ⟨HJ, HR⟩
    icases (BigSepL.bigSepL_cons (Φ := fun _ t => ReadyEntry (GF := GF) st t)).1 $$ HR with ⟨Hp, Hl⟩
    icases (readySetInv_lookup_list l) $$ [HJ Hl] with ⟨%hrest, HJ⟩
    · iframe
    cases hget : st.get p.1 with
    | none =>
      iframe HJ
      ipureintro
      intro q hq i hi hnr
      rcases List.mem_cons.1 hq with rfl | hq'
      · rw [hget] at hi; cases hi
      · exact hrest q hq' i hi hnr
    | some j =>
      cases hnb : needReadyB j with
      | false =>
        iframe HJ
        ipureintro
        intro q hq i hi hnr
        rcases List.mem_cons.1 hq with rfl | hq'
        · rw [hget] at hi; cases hi; rw [hnb] at hnr; cases hnr
        · exact hrest q hq' i hi hnr
      | true =>
        have hEq : ReadyEntry (GF := GF) st p = HSlotOk (GF := GF) st p.2 j := by
          simp [ReadyEntry, hget, hnb]
        have hHs : ReadyEntry (GF := GF) st p ⊢ HSlotOk (GF := GF) st p.2 j := by rw [hEq]
        unfold HSlotOk at hHs
        icases hHs $$ Hp with ⟨%w₀, %Zs, %R₀, %⟨hw₀, hunf, hed, hown⟩, #HZs⟩
        icases (fin_lookup_list_ex (J := J) (Zs := Zs)) $$ HJ HZs with ⟨%hZs, HJ⟩
        iframe HJ
        ipureintro
        intro q hq i hi hnr
        rcases List.mem_cons.1 hq with rfl | hq'
        · rw [hget] at hi; cases hi
          exact ⟨w₀, R₀, hw₀, Laws.unf_mono (fun _ _ h => hZs _ _ h) (fun _ h => h) hunf, hed, hown⟩
        · exact hrest q hq' i hi hnr

theorem readySetInv_lookup {st : St World C} {R : Finset (Slot × Atom)} {J : NMap (Slot × C × Finset (End C))} :
    ghost_map_auth (RegG.γF GF) (DFrac.own 1) J ∗ ReadySetInv (GF := GF) st R ⊢
      ⌜∀ s a, (s, a) ∈ R → ∀ i, st.get s = some i → needReadyB i = true →
        ∃ w₀ R₀, IWorld.le w₀ st.w ∧
          Codes.unf (W := World) (fun t c => ∃ f, (t, c, f) ∈ IssF J) (dead w₀) i.code R₀ ∧
          (i.kind = .key .edit → Codes.le (IslandsI.killT {a} w₀) R₀ i.prom) ∧
          (i.kind = .key .own → Codes.le (IslandsI.killT {a} w₀) R₀ i.prom ∧
            ∀ v', IWorld.le (IslandsI.killT {a} w₀) v' → Codes.settles v' R₀)⌝ ∗
      ghost_map_auth (RegG.γF GF) (DFrac.own 1) J := by
  unfold ReadySetInv
  refine (readySetInv_lookup_list R.toList).trans (sep_mono_left (pure_mono fun h s a hsa =>
    h (s, a) (Finset.mem_toList.2 hsa)))

/-- Parked `ExHalf` tokens held by the registry for all active call frames in `Fs`. -/
def ExHalves (Fs : List (FrameRec C)) : IProp GF :=
  iprop([∗list] fr ∈ Fs, [∗list] a ∈ fr.H_halves.toList,
    ghost_map_elem (H := NMap) (RegExG.γ_ex GF (C := C)) (DFrac.own (1 : Qp).half) a false)

/-- Parked caller-owned `ExAtom` tokens held by the registry for all active call frames in `Fs`. -/
def ExOwned (Fs : List (FrameRec C)) : IProp GF :=
  iprop([∗list] fr ∈ Fs, [∗list] a ∈ fr.O₀.toList,
    ghost_map_elem (H := NMap) (RegExG.γ_ex GF (C := C)) (DFrac.own 1) a false)

/-- Persistent `DeadEx` witnesses for all retired/dead atoms in `D_pers`. -/
def DeadExs (D_pers : Finset Atom) : IProp GF :=
  iprop([∗list] a ∈ D_pers.toList,
    ghost_map_elem (H := NMap) (RegExG.γ_ex GF (C := C)) DFrac.discard a true)

instance deadExs_persistent {D_pers : Finset Atom} : Persistent (DeadExs (GF := GF) (C := C) D_pers) := by
  unfold DeadExs; infer_instance

/-- The full existential-lifetime registry invariant stacked inside `RegXExtra.EP`. -/
def ExState (P_O : Finset (End C)) (st : St World C) : IProp GF :=
  iprop(∃ (M_ex : NMap Bool) (H : Finset Atom) (R : Finset (Slot × Atom)) (M_st : NMap (ExEntry C))
      (d_top : Nat) (H_top O_cur U_top : Finset Atom) (w_top : World)
      (D_pers : Finset Atom) (Fs : List (FrameRec C)),
    ⌜ExPure P_O st M_ex H R M_st d_top H_top O_cur U_top w_top D_pers Fs⌝ ∗
    ghost_map_auth (RegExG.γ_ex GF (C := C)) (DFrac.own 1) M_ex ∗
    ghost_var (RegExG.γ_H GF (C := C)) (DFrac.own (1 : Qp).half) H ∗
    ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st ∗
    ExHalves (GF := GF) Fs ∗
    ExOwned (GF := GF) Fs ∗
    DeadExs (GF := GF) (C := C) D_pers ∗
    ReadySetInv (GF := GF) st R)

/-- Exact `StoreFact` for `regXExtraEx`, matching `ExBindInterp` definitionally. -/
def StoreFactEx (c : C) (f : Finset (End C)) : IProp GF :=
  iprop([∗list] e ∈ f.toList,
    match e with
    | .key s _ _ _ | .show s _ =>
        ∃ B : Finset Atom,
          ⌜(∀ b ∈ B, ExCodes.exIn (W := World) c b) ∧
           (∀ D : Atom → Prop, (∀ b ∈ B, ¬ D b) → ExCodes.exSafe (W := World) D c e)⌝ ∗
          ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1)
            (4 * s.nat + 2) (ExEntry.slotBind (C := C) B)
    | .claim s _ =>
        ∃ B : Finset Atom,
          ⌜(∀ b ∈ B, ExCodes.exIn (W := World) c b) ∧
           (∀ D : Atom → Prop, (∀ b ∈ B, ¬ D b) → ExCodes.exSafe (W := World) D c e)⌝ ∗
          ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1)
            (4 * s.nat + 3) (ExEntry.claimBind (C := C) B)
    | .busy _ => emp)

open Classical in
/-- Purely extract `BindNested` for `(c, f)` from `Hst` and `P_in` without consuming either! -/
theorem extract_storeBind {M_st : NMap (ExEntry C)} {c : C} {f : Finset (End C)} {P_in : IProp GF}
    (hbind : P_in ⊢ StoreFactEx (GF := GF) c f ∗ True) :
    ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st ∗ P_in ⊢
      ⌜∀ e ∈ f, match e with
        | .key r _ _ _ | .show r _ =>
            ∃ B : Finset Atom, get? M_st (4 * r.nat + 2) = some (.slotBind B) ∧
              (∀ b ∈ B, ExCodes.exIn (W := World) c b) ∧
              (∀ D : Atom → Prop, (∀ b ∈ B, ¬ D b) → ExCodes.exSafe (W := World) D c e)
        | .claim r _ =>
            ∃ B : Finset Atom, get? M_st (4 * r.nat + 3) = some (.claimBind B) ∧
              (∀ b ∈ B, ExCodes.exIn (W := World) c b) ∧
              (∀ D : Atom → Prop, (∀ b ∈ B, ¬ D b) → ExCodes.exSafe (W := World) D c e)
        | .busy _ => True⌝ ∗
      (ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st ∗ P_in) := by
  let Φ : Prop := ∀ e ∈ f, match e with
    | .key r _ _ _ | .show r _ =>
        ∃ B : Finset Atom, get? M_st (4 * r.nat + 2) = some (.slotBind B) ∧
          (∀ b ∈ B, ExCodes.exIn (W := World) c b) ∧
          (∀ D : Atom → Prop, (∀ b ∈ B, ¬ D b) → ExCodes.exSafe (W := World) D c e)
    | .claim r _ =>
        ∃ B : Finset Atom, get? M_st (4 * r.nat + 3) = some (.claimBind B) ∧
          (∀ b ∈ B, ExCodes.exIn (W := World) c b) ∧
          (∀ D : Atom → Prop, (∀ b ∈ B, ¬ D b) → ExCodes.exSafe (W := World) D c e)
    | .busy _ => True
  by_cases h : Φ
  · iintro ⟨Hst, HPin⟩
    iframe Hst HPin
    ipureintro; exact h
  · dsimp only [Φ] at h
    push Not at h
    obtain ⟨e, he, hbad⟩ := h
    have hF : ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st ∗ P_in ⊢ iprop(⌜False⌝) := by
      refine (sep_mono_right hbind).trans ?_
      unfold StoreFactEx
      iintro ⟨Hst, Hsf, -⟩
      icases (bigSepL_extract_ex (Finset.mem_toList.2 he)) $$ Hsf with ⟨He, -⟩
      cases e with
      | key r m c' p' =>
        icases He with ⟨%B, %h12, HB⟩
        obtain ⟨h1, h2⟩ := h12
        icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst HB with %hget
        exact False.elim (hbad ⟨B, hget, h1, h2⟩)
      | «show» r c' =>
        icases He with ⟨%B, %h12, HB⟩
        obtain ⟨h1, h2⟩ := h12
        icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst HB with %hget
        exact False.elim (hbad ⟨B, hget, h1, h2⟩)
      | claim r p' =>
        icases He with ⟨%B, %h12, HB⟩
        obtain ⟨h1, h2⟩ := h12
        icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst HB with %hget
        exact False.elim (hbad ⟨B, hget, h1, h2⟩)
      | busy _ => exact False.elim (hbad trivial)
    exact hF.trans (pure_elim' False.elim)

open Classical in
/-- Purely extract non-busy and `ReadyLiveX` for all unsealed ends from `Hst` and `readyOrSealedAt`
    without consuming either. -/
theorem extract_readyOrSealed {st : St World C} {M_st : NMap (ExEntry C)}
    {step : World → World} {Zs : List (Slot × C × Finset (End C))} {S : Finset Atom}
    {P : IslandsI.tProp GF C} {w : World} {f : Finset (End C)} (hw : st.w = step w) :
    letI : IslandsI.IslandsExTok GF := instIslandsExTokEx (C := C)
    ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st ∗
      IslandsI.readyOrSealedAt step Zs S P w f ⊢
      ⌜∀ e ∈ f, (∀ t, e ≠ .busy t) ∧
        ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) → ¬ SealedEnd st M_st K e →
          ReadyLiveX (IslandsI.finOf Zs) (dead st.w) (IslandsI.killT K st.w)
            (Newly st.w (IslandsI.killT K st.w)) e⌝ ∗
      (ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st ∗ P w f) := by
  let _ : IslandsI.IslandsExTok GF := instIslandsExTokEx (C := C)
  let Φ : Prop := ∀ e ∈ f, (∀ t, e ≠ .busy t) ∧
    ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) → ¬ SealedEnd st M_st K e →
      ReadyLiveX (IslandsI.finOf Zs) (dead st.w) (IslandsI.killT K st.w)
        (Newly st.w (IslandsI.killT K st.w)) e
  by_cases h : Φ
  · refine (sep_mono_right and_elim_l).trans ?_
    iintro ⟨Hst, HP⟩
    iframe Hst HP
    ipureintro; exact h
  · dsimp only [Φ] at h
    push Not at h
    obtain ⟨e, he, hbad⟩ := h
    have hF : ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st ∗
        IslandsI.readyOrSealedAt step Zs S P w f ⊢ iprop(False) := by
      refine (sep_mono_right and_elim_r).trans ?_
      iintro ⟨Hst, Hlist, -⟩
      icases (bigSepL_extract_ex (Finset.mem_toList.2 he)) $$ Hlist with ⟨He, -⟩
      by_cases hnb_e : ∀ t, e ≠ .busy t
      · obtain ⟨K, hKS, hns, hnr⟩ := hbad hnb_e
        have hE : IslandsI.endReadyOrSealedAll (GF := GF) Zs S (step w) e ⊢
            IslandsI.EndReadyOrSealed (GF := GF) Zs (step w) K e := by
          rcases hKS with rfl | ⟨a, haS, rfl⟩
          · exact and_elim_r.trans and_elim_l
          · exact and_elim_r.trans (and_elim_r.trans
              ((and_intro (forall_elim a) (pure_intro haS)).trans (imp_elim .rfl)))
        have hE' : ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st ∗
            IslandsI.EndReadyOrSealed (GF := GF) Zs (step w) K e ⊢
            iprop(False) := by
          unfold IslandsI.EndReadyOrSealed
          rw [← hw]
          cases e with
          | key r m c' p' =>
            dsimp only
            iintro ⟨Hst, Hdisj⟩
            icases Hdisj with (%hR | Hright)
            · exact False.elim (hnr hR)
            · icases Hright with ⟨%B, %hB_ex, HB⟩
              obtain ⟨b, hbB, hdb⟩ := hB_ex
              icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst HB with %hget
              exact False.elim (hns ⟨B, b, hget, hbB, hdb⟩)
          | «show» r c' =>
            dsimp only
            iintro ⟨Hst, Hdisj⟩
            icases Hdisj with (%hR | Hright)
            · exact False.elim (hnr hR)
            · icases Hright with ⟨%B, %hB_ex, HB⟩
              obtain ⟨b, hbB, hdb⟩ := hB_ex
              icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst HB with %hget
              exact False.elim (hns ⟨B, b, hget, hbB, hdb⟩)
          | claim r p' =>
            dsimp only
            iintro ⟨Hst, Hdisj⟩
            icases Hdisj with (%hR | Hright)
            · exact False.elim (hnr hR)
            · icases Hright with ⟨%B, %hB_ex, HB⟩
              obtain ⟨b, hbB, hdb⟩ := hB_ex
              icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst HB with %hget
              exact False.elim (hns ⟨B, b, hget, hbB, hdb⟩)
          | busy _ =>
            dsimp only
            iintro ⟨-, %hf⟩
            exact False.elim hf
        have hstep : ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st ∗
            IslandsI.endReadyOrSealedAll (GF := GF) Zs S (step w) e ⊢
            iprop(False) := (sep_mono_right hE).trans hE'
        iapply hstep
        iframe Hst He
      · push Not at hnb_e
        obtain ⟨t, hbt⟩ := hnb_e
        have hnb_ent : IslandsI.endReadyOrSealedAll (GF := GF) Zs S (step w) e ⊢
            iprop(⌜∀ t, e ≠ .busy t⌝) := and_elim_l
        icases hnb_ent $$ He with %hnb
        exact False.elim (hnb t hbt)
    exact hF.trans false_elim

/-! ## Preservation lemmas for `RegXExtra` (`regXExtraEx`) -/

private theorem keyEnd_slot (s : Slot) (i : Isl C) : (i.keyEnd s).slot = s := by
  unfold Isl.keyEnd; cases i.kind <;> rfl

private theorem key_agree_of_keyEnd {st : St World C} {s : Slot} {i : Isl C} (hP : Part st)
    (hi : st.get s = some i) (hloc : st.Loc (i.keyEnd s)) : i.keyed = true ∧ i.stage ≠ .opened := by
  unfold Isl.keyEnd at hloc
  cases hk : i.kind with
  | key m =>
    rw [hk] at hloc
    obtain ⟨j, hj, hkd, -, hop⟩ := hP.key_agree s m i.code i.prom hloc
    rw [hi] at hj; cases hj; exact ⟨hkd, hop⟩
  | «show» =>
    rw [hk] at hloc
    obtain ⟨j, hj, hkd, -, hop⟩ := hP.show_agree s i.code hloc
    rw [hi] at hj; cases hj; exact ⟨hkd, hop⟩

private theorem not_keyIn_of_open {st st' : St World C} {s : Slot} {i i' : Isl C}
    (hP : Part st) (hi : st.get s = some i) (hop : i.stage = .opened)
    (hkind : i'.kind = i.kind)
    (hget : ∀ t, st'.get t = if t = s then some i' else st.get t)
    (hfp_sub : ∀ e ∈ i'.fp, e ∈ st.O) :
    (∀ y, ¬ st'.KeyIn s y) ∧ i'.keyEnd s ∉ st.O := by
  have hnotLoc : ¬ st.Loc (i'.keyEnd s) := by
    intro hloc
    unfold Isl.keyEnd at hloc
    rw [hkind] at hloc
    cases hk : i.kind with
    | key m =>
      rw [hk] at hloc
      obtain ⟨j, hj, -, -, hop'⟩ := hP.key_agree s m i'.code i'.prom hloc
      rw [hi] at hj; cases hj; exact hop' hop
    | «show» =>
      rw [hk] at hloc
      obtain ⟨j, hj, -, -, hop'⟩ := hP.show_agree s i'.code hloc
      rw [hi] at hj; cases hj; exact hop' hop
  refine ⟨fun y ⟨is, his, iy, hiy, hmem⟩ => ?_, fun hO => hnotLoc (.inl hO)⟩
  rw [hget, ite_eq_left rfl] at his; cases his
  by_cases hy : y = s
  · subst hy
    rw [hget, ite_eq_left rfl] at hiy; cases hiy
    exact hnotLoc (.inl (hfp_sub _ hmem))
  · rw [hget, ite_eq_right hy] at hiy
    exact hnotLoc (.inr ⟨y, iy, hiy, hmem⟩)

private theorem not_keyIn_of_out {st st' : St World C} {s : Slot} {i i' : Isl C}
    (hP : Part st) (hi : st.get s = some i) (hkO : i.keyEnd s ∈ st.O)
    (hget : ∀ t, st'.get t = if t = s then some i' else st.get t)
    (hfp_sub : ∀ e ∈ i'.fp, e ∈ i.fp)
    (hke_fresh : i'.keyEnd s = i.keyEnd s ∨ ¬ st.Loc (i'.keyEnd s)) :
    ∀ y, ¬ st'.KeyIn s y := by
  intro y ⟨is, his, iy, hiy, hmem⟩
  rw [hget, ite_eq_left rfl] at his; cases his
  have hloc : st.InFp (i'.keyEnd s) y := by
    by_cases hy : y = s
    · subst hy
      rw [hget, ite_eq_left rfl] at hiy; cases hiy
      exact ⟨i, hi, hfp_sub _ hmem⟩
    · rw [hget, ite_eq_right hy] at hiy
      exact ⟨iy, hiy, hmem⟩
  rcases hke_fresh with heq | hnl
  · rw [heq] at hloc
    exact hP.disjO _ y hloc hkO
  · exact hnl (.inr ⟨y, hloc⟩)

private theorem not_keyIn_of_fresh {st st' : St World C} {s : Slot} {i' : Isl C}
    (hP : Part st) (hnone : st.get s = none)
    (hget : ∀ t, st'.get t = if t = s then some i' else st.get t)
    (hfp_sub : ∀ e ∈ i'.fp, e ∈ st.O) :
    (∀ y, ¬ st'.KeyIn s y) ∧ i'.keyEnd s ∉ st.O := by
  have hnotLoc : ¬ st.Loc (i'.keyEnd s) := by
    intro hloc
    unfold Isl.keyEnd at hloc
    cases hk : i'.kind with
    | key m =>
      rw [hk] at hloc
      obtain ⟨j, hj, -⟩ := hP.key_agree s m i'.code i'.prom hloc
      rw [hnone] at hj; cases hj
    | «show» =>
      rw [hk] at hloc
      obtain ⟨j, hj, -⟩ := hP.show_agree s i'.code hloc
      rw [hnone] at hj; cases hj
  refine ⟨fun y ⟨is, his, iy, hiy, hmem⟩ => ?_, fun hO => hnotLoc (.inl hO)⟩
  rw [hget, ite_eq_left rfl] at his; cases his
  by_cases hy : y = s
  · subst hy
    rw [hget, ite_eq_left rfl] at hiy; cases hiy
    exact hnotLoc (.inl (hfp_sub _ hmem))
  · rw [hget, ite_eq_right hy] at hiy
    exact hnotLoc (.inr ⟨y, iy, hiy, hmem⟩)

private theorem storedInv_upd_other {st st' : St World C} {s t : Slot} {i' : Isl C} {a : Atom}
    (hget : ∀ u, st'.get u = if u = t then some i' else st.get u) (hw : st'.w = st.w)
    (hne : s ≠ t) (hS : StoredInv st s a) : StoredInv st' s a := by
  obtain ⟨j, hj, hkj, hkd, hdisj⟩ := hS
  exact ⟨j, by rw [hget, ite_eq_right hne]; exact hj, hkj, hkd, hw ▸ hdisj⟩

private theorem storedInv_ne_of_keyed {st : St World C} {s t : Slot} {it : Isl C} {a : Atom}
    (hS : StoredInv st s a) (ht : st.get t = some it) (hkd : it.keyed = true) : s ≠ t := by
  intro e; subst e
  obtain ⟨j, hj, -, hkj, -⟩ := hS
  rw [ht] at hj; cases hj
  rw [hkd] at hkj; cases hkj

private theorem storedInv_ne_of_kind {st : St World C} {s t : Slot} {it : Isl C} {a : Atom}
    (hS : StoredInv st s a) (ht : st.get t = some it) (hk : it.kind ≠ .key .inert) : s ≠ t := by
  intro e; subst e
  obtain ⟨j, hj, hkj, -⟩ := hS
  rw [ht] at hj; cases hj
  exact hk hkj

private theorem storedInv_ne_of_none {st : St World C} {s t : Slot} {a : Atom}
    (hS : StoredInv st s a) (ht : st.get t = none) : s ≠ t := by
  intro e; subst e
  obtain ⟨j, hj, -⟩ := hS
  rw [ht] at hj; cases hj

private theorem readyEntry_congr {st st' : St World C} {p : Slot × Atom}
    (hw : st'.w = st.w) (hg : st'.get p.1 = st.get p.1) :
    ReadyEntry (GF := GF) st p ⊢ ReadyEntry (GF := GF) st' p := by
  unfold ReadyEntry
  rw [hg]
  cases h : st.get p.1 with
  | none => exact (by rfl)
  | some i =>
    cases hb : needReadyB i with
    | false => simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact (by rfl)
    | true =>
      simp only [hb, ↓reduceIte]
      unfold HSlotOk
      rw [hw]

theorem readySetInv_world {st : St World C} {v : World} {R : Finset (Slot × Atom)} (hwv : IWorld.le st.w v) :
    ReadySetInv (GF := GF) st R ⊢ ReadySetInv (GF := GF) { st with w := v } R :=
  readySetInv_mono (Finset.Subset.refl R) fun p _ => by
    unfold ReadyEntry
    show (match st.get p.1 with | some i => if needReadyB i = true then HSlotOk st p.2 i else emp | none => emp) ⊢
      (match st.get p.1 with | some i => if needReadyB i = true then HSlotOk { st with w := v } p.2 i else emp | none => emp)
    cases h : st.get p.1 with
    | none => exact (by rfl)
    | some i =>
      cases hb : needReadyB i with
      | false => simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact (by rfl)
      | true => simp only [hb, ↓reduceIte]; exact hSlotOk_world hwv

private theorem readySetInv_upd_ne {st st' : St World C} {s : Slot} {i' : Isl C} {R R' : Finset (Slot × Atom)}
    (hsub : R' ⊆ R) (hget : ∀ t, st'.get t = if t = s then some i' else st.get t) (hw : st'.w = st.w)
    (hne : ∀ p ∈ R', p.1 ≠ s) :
    ReadySetInv (GF := GF) st R ⊢ ReadySetInv (GF := GF) st' R' :=
  readySetInv_mono hsub fun p hp => readyEntry_congr hw (by rw [hget, ite_eq_right (hne p hp)])

private theorem readySetInv_upd_false {st st' : St World C} {s : Slot} {i' : Isl C} {R : Finset (Slot × Atom)}
    (hget : ∀ t, st'.get t = if t = s then some i' else st.get t) (hw : st'.w = st.w)
    (hfalse : needReadyB i' = false) :
    ReadySetInv (GF := GF) st R ⊢ ReadySetInv (GF := GF) st' R :=
  readySetInv_mono (Finset.Subset.refl R) fun p _ => by
    by_cases hts : p.1 = s
    · unfold ReadyEntry
      rw [hget, ite_eq_left hts]
      dsimp only
      rw [hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Affine.affine
    · exact readyEntry_congr hw (by rw [hget, ite_eq_right hts])

private theorem noChain_of_fresh {st : St World C} {u : Slot} {O_k : Finset (End C)}
    (hnone : st.get u = none) : ∀ x, KeyInEndsIn st x O_k → x ≠ u := by
  intro x ⟨r, ir, hstar, hr, _⟩ heq
  subst heq
  cases hstar using Relation.ReflTransGen.head_induction_on with
  | refl => rw [hnone] at hr; cases hr
  | @head _ _ hxy _ => obtain ⟨iu, hiu, -⟩ := hxy; rw [hnone] at hiu; cases hiu

private theorem noChain_of_open {st : St World C} {u : Slot} {i : Isl C} {O_k : Finset (End C)}
    (hP : Part st) (hu : st.get u = some i) (hop : i.stage = .opened) (hO : O_k ⊆ st.O) :
    ∀ x, KeyInEndsIn st x O_k → x ≠ u := by
  intro x ⟨r, ir, hstar, hr, hmem⟩ heq
  subst heq
  cases hstar using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rw [hu] at hr; cases hr
    exact (key_agree_of_keyEnd hP hu (.inl (hO hmem))).2 hop
  | @head _ y hxy _ =>
    obtain ⟨iu, hiu, hfp⟩ := hxy
    rw [hu] at hiu; cases hiu
    exact (key_agree_of_keyEnd hP hu (.inr ⟨y, hfp⟩)).2 hop

private theorem noChain_of_out {st : St World C} {u : Slot} {i : Isl C} {O_k : Finset (End C)}
    (hP : Part st) (hu : st.get u = some i) (hkO : i.keyEnd u ∈ st.O) (hne : i.keyEnd u ∉ O_k) :
    ∀ x, KeyInEndsIn st x O_k → x ≠ u := by
  intro x ⟨r, ir, hstar, hr, hmem⟩ heq
  subst heq
  cases hstar using Relation.ReflTransGen.head_induction_on with
  | refl => rw [hu] at hr; cases hr; exact hne hmem
  | @head _ y hxy _ =>
    obtain ⟨iu, hiu, hfp⟩ := hxy
    rw [hu] at hiu; cases hiu
    exact hP.disjO _ y hfp hkO

/-- Backward `AccEnd` preservation across a single-slot update `u ↦ i'` with same world and `M_st`
    agreeing on all slots `≠ u` (covering `lend`, `lendShow`, `take`, `put`, `gout`, `gin`, `retag`, `drop`). -/
private theorem accEnd_upd_back {st st' : St World C} {M_st M_st' : NMap (ExEntry C)}
    {u : Slot} {i' : Isl C} {K : Finset Atom}
    (hget : ∀ t, st'.get t = if t = u then some i' else st.get t)
    (hw : st'.w = st.w)
    (hM_ne : ∀ t, t ≠ u →
      get? M_st' (4 * t.nat + 2) = get? M_st (4 * t.nat + 2) ∧
      get? M_st' (4 * t.nat + 3) = get? M_st (4 * t.nat + 3))
    (hTop : ∀ e, e ∈ st'.O → e.slot ≠ u → e ∈ st.O ∨
      ∃ iu, st.get u = some iu ∧ e ∈ iu.fp ∧
        (AccEnd st M_st K (iu.keyEnd u) ∨ (iu.kind ≠ .show ∧ dead st.w u.atom ∧ AccEnd st M_st K (.claim u iu.prom))))
    (hFp_u : ∀ e, e ∈ i'.fp → e.slot ≠ u ∧ (e ∈ st.O ∨
      ∃ iu, st.get u = some iu ∧ e ∈ iu.fp ∧
        (AccEnd st M_st K (iu.keyEnd u) ∨ (iu.kind ≠ .show ∧ dead st.w u.atom ∧ AccEnd st M_st K (.claim u iu.prom)))))
    {e : End C} (he_ne : e.slot ≠ u) (hacc : AccEnd st' M_st' K e) :
    AccEnd st M_st K e := by
  have hns_back : ∀ {x : End C}, x.slot ≠ u → ¬ SealedEnd st' M_st' K x → ¬ SealedEnd st M_st K x :=
    fun hx hns hs => hns ((sealedEnd_congr (hw ▸ fun _ => Iff.rfl) (hM_ne _ hx)).2 hs)
  have hgo : ∀ {x}, AccEnd st' M_st' K x → x.slot ≠ u → AccEnd st M_st K x := by
    intro x h
    induction h with
    | @top x hxO hns =>
      intro hx_ne
      have hns0 := hns_back hx_ne hns
      rcases hTop x hxO hx_ne with hx0 | ⟨iu, hiu, hfp, hvia⟩
      · exact .top hx0 hns0
      · rcases hvia with hk | ⟨hks, hd, hc⟩
        · exact .via_key hiu hfp hk hns0
        · exact .via_claim hiu hks hd hfp hc hns0
    | @via_key v iv x hv hfp hparent hns ih =>
      intro hx_ne
      have hns0 := hns_back hx_ne hns
      by_cases hvu : v = u
      · subst hvu
        rw [hget, ite_eq_left rfl] at hv; cases hv
        rcases (hFp_u x hfp).2 with hx0 | ⟨iu, hiu, hfp0, hvia⟩
        · exact .top hx0 hns0
        · rcases hvia with hk | ⟨hks, hd, hc⟩
          · exact .via_key hiu hfp0 hk hns0
          · exact .via_claim hiu hks hd hfp0 hc hns0
      · rw [hget, ite_eq_right hvu] at hv
        have hke_ne : (iv.keyEnd v).slot ≠ u := by
          unfold Isl.keyEnd; cases iv.kind <;> exact hvu
        exact .via_key hv hfp (ih hke_ne) hns0
    | @via_claim v iv x hv hks hd hfp hparent hns ih =>
      intro hx_ne
      have hns0 := hns_back hx_ne hns
      by_cases hvu : v = u
      · subst hvu
        rw [hget, ite_eq_left rfl] at hv; cases hv
        rcases (hFp_u x hfp).2 with hx0 | ⟨iu, hiu, hfp0, hvia⟩
        · exact .top hx0 hns0
        · rcases hvia with hk | ⟨hks0, hd0, hc⟩
          · exact .via_key hiu hfp0 hk hns0
          · exact .via_claim hiu hks0 hd0 hfp0 hc hns0
      · rw [hget, ite_eq_right hvu] at hv
        exact .via_claim hv hks (hw ▸ hd) hfp (ih hvu) hns0
  exact hgo hacc he_ne

/-- Backward `KAccFrom O_k w_k` preservation across a single-slot update at `u` when `u` is never entered
    by `KAccFrom O_k w_k st' M_st' a` (either `i'.fp = ∅` or `u` is unreachable from `O_k`). -/
private theorem kAccFrom_upd_back {O_k : Finset (End C)} {w_k : World}
    {st st' : St World C} {M_st M_st' : NMap (ExEntry C)} {u : Slot} {i' : Isl C} {K : Finset Atom}
    (hget : ∀ t, st'.get t = if t = u then some i' else st.get t)
    (hw : st'.w = st.w)
    (hM_ok : ∀ e, KAccFrom O_k w_k st' M_st' K e →
      get? M_st' (4 * e.slot.nat + 2) = get? M_st (4 * e.slot.nat + 2) ∧
      get? M_st' (4 * e.slot.nat + 3) = get? M_st (4 * e.slot.nat + 3))
    (hno_enter : ∀ e, e ∈ i'.fp →
      (KAccFrom O_k w_k st' M_st' K (i'.keyEnd u) →
        ∃ iu, st.get u = some iu ∧ e ∈ iu.fp ∧ iu.keyEnd u = i'.keyEnd u) ∧
      (i'.kind ≠ .show → dead w_k u.atom → KAccFrom O_k w_k st' M_st' K (.claim u i'.prom) →
        ∃ iu, st.get u = some iu ∧ iu.kind ≠ .show ∧ e ∈ iu.fp ∧ iu.prom = i'.prom))
    {e : End C} (hacc : KAccFrom O_k w_k st' M_st' K e) :
    KAccFrom O_k w_k st M_st K e := by
  induction hacc with
  | @top x hxO hns =>
    have hm := hM_ok x (.top hxO hns)
    exact .top hxO fun hs => hns ((sealedEnd_congr (hw ▸ fun _ => Iff.rfl) hm).2 hs)
  | @via_key v iv x hv hfp hparent hns ih =>
    have hm := hM_ok x (.via_key hv hfp hparent hns)
    have hns0 : ¬ SealedEnd st M_st K x := fun hs => hns ((sealedEnd_congr (hw ▸ fun _ => Iff.rfl) hm).2 hs)
    by_cases hvu : v = u
    · subst hvu
      rw [hget, ite_eq_left rfl] at hv; cases hv
      obtain ⟨iu, hiu, hfp0, hke⟩ := (hno_enter x hfp).1 hparent
      exact .via_key hiu hfp0 (hke ▸ ih) hns0
    · rw [hget, ite_eq_right hvu] at hv
      exact .via_key hv hfp ih hns0
  | @via_claim_old v iv x hv hks hd hfp hparent hns ih =>
    have hm := hM_ok x (.via_claim_old hv hks hd hfp hparent hns)
    have hns0 : ¬ SealedEnd st M_st K x := fun hs => hns ((sealedEnd_congr (hw ▸ fun _ => Iff.rfl) hm).2 hs)
    by_cases hvu : v = u
    · subst hvu
      rw [hget, ite_eq_left rfl] at hv; cases hv
      obtain ⟨iu, hiu, hks0, hfp0, hpr⟩ := (hno_enter x hfp).2 hks hd hparent
      exact .via_claim_old hiu hks0 hd hfp0 (hpr ▸ ih) hns0
    · rw [hget, ite_eq_right hvu] at hv
      exact .via_claim_old hv hks hd hfp ih hns0

/-- Helper: if `e ∈ O_k` is impossible and `e` is not in any `fp` of `st'`, then `KAccFrom O_k w_k st' M_st' K e` is false. -/
private theorem not_kAccFrom_of_not_loc {O_k : Finset (End C)} {w_k : World}
    {st' : St World C} {M_st' : NMap (ExEntry C)} {K : Finset Atom} {e : End C}
    (hO : e ∉ O_k) (hfp : ∀ v iv, st'.get v = some iv → e ∉ iv.fp) :
    ¬ KAccFrom O_k w_k st' M_st' K e := fun h => by
  cases h with
  | top hm _ => exact hO hm
  | via_key hv hmem _ _ => exact hfp _ _ hv hmem
  | via_claim_old hv _ _ hmem _ _ => exact hfp _ _ hv hmem

theorem frameOk_world {st : St World C} {v : World} {R : Finset (Slot × Atom)} {M_st : NMap (ExEntry C)}
    {d_k : Nat} {H_k U_k : Finset Atom} {w_k : World} {H_halves : Finset Atom} {O_k : Finset (End C)}
    (hwv : IWorld.le st.w v)
    (hF : FrameOk st R M_st d_k H_k U_k w_k H_halves O_k) :
    FrameOk { st with w := v } R M_st d_k H_k U_k w_k H_halves O_k := by
  obtain ⟨hnb, hcl, hkin, hkR, hkCl, hsupp⟩ := hF
  refine ⟨hnb, hcl, fun s i hi hnr hki => ?_,
    fun s i hi hnr hnd a haH hah hle hkacc =>
      hkR s i hi hnr (fun hd => hnd (IWorld.dead_mono hwv hd)) a haH hah hle (kAccFrom_world hwv hkacc),
    fun u iu hu hnd huh hns K hK hkacc =>
      hkCl u iu hu hnd huh (fun hs => hns (sealedEnd_mono_world hwv hs)) K hK (kAccFrom_world hwv hkacc),
    fun e ⟨K, hkacc⟩ => hsupp e ⟨K, kAccFrom_world hwv hkacc⟩⟩
  obtain ⟨hlt, hrest⟩ := hkin s i hi hnr hki
  refine ⟨hlt, fun hnd a haH hle => ?_⟩
  rcases hrest (fun hd => hnd (IWorld.dead_mono hwv hd)) a haH hle with
    hR | ⟨b, hb, hba⟩ | ⟨t, it, c, f, b, hst, htO, ht, hHS, hdb, hex⟩ | hprot
  · exact .inl hR
  · exact .inr (.inl ⟨b, hb, hwv.1 _ _ hba⟩)
  · exact .inr (.inr (.inl ⟨t, it, c, f, b, hst, htO, ht, hHS,
      IWorld.dead_mono (IslandsI.killT_mono hwv) hdb, hex⟩))
  · exact .inr (.inr (.inr hprot))

private theorem frameOk_upd_top {st st' : St World C} {u : Slot} {i' : Isl C}
    {R R' : Finset (Slot × Atom)} {M_st M_st' : NMap (ExEntry C)}
    {d_k : Nat} {H_k U_k : Finset Atom} {w_k : World} {H_halves : Finset Atom} {O_k : Finset (End C)}
    (hget : ∀ t, st'.get t = if t = u then some i' else st.get t)
    (hw : st'.w = st.w)
    (hnoOut' : ∀ y, ¬ st'.KeyIn u y)
    (hnoEnd' : i'.keyEnd u ∉ O_k)
    (hnoChain : ∀ x, KeyInEndsIn st x O_k → x ≠ u)
    (hR_sub : ∀ s a, (s, a) ∈ R → s ≠ u → (s, a) ∈ R')
    (hM_cl : ∀ s p, End.claim s p ∈ O_k → get? M_st' (4 * s.nat + 3) = get? M_st (4 * s.nat + 3))
    (hKAcc_back : ∀ K e, KAccFrom O_k w_k st' M_st' K e → KAccFrom O_k w_k st M_st K e)
    (hnoKeyAcc : ∀ K, ¬ KAccFrom O_k w_k st' M_st' K (i'.keyEnd u))
    (hClaimU : ∀ K, KAccFrom O_k w_k st' M_st' K (.claim u i'.prom) →
      ∃ iu₀, st.get u = some iu₀ ∧ i'.prom = iu₀.prom)
    (hM_cl_acc : ∀ K s p, KAccFrom O_k w_k st' M_st' K (.claim s p) →
      get? M_st' (4 * s.nat + 3) = get? M_st (4 * s.nat + 3))
    (hF : FrameOk st R M_st d_k H_k U_k w_k H_halves O_k) :
    FrameOk st' R' M_st' d_k H_k U_k w_k H_halves O_k := by
  obtain ⟨hnb, hcl, hkin, hkR, hkCl, hsupp⟩ := hF
  refine ⟨hnb,
    fun s p hsp => by
      obtain ⟨B, hB, hsub⟩ := hcl s p hsp
      exact ⟨B, by rw [hM_cl s p hsp]; exact hB, hsub⟩,
    fun s i hi hnr hki => ?_,
    fun s i hi hnr hnd a haH hah hle hkacc => ?_,
    fun s i hs hnd hsh hns K hK hkacc => ?_,
    fun e ⟨K, hkacc⟩ => hsupp e ⟨K, hKAcc_back K e hkacc⟩⟩
  · obtain ⟨hs_ne, hkin0⟩ := keyInEndsIn_upd_top hget hnoOut' hnoEnd' hki
    rw [hget, ite_eq_right hs_ne] at hi
    obtain ⟨hlt, hrest⟩ := hkin s i hi hnr hkin0
    refine ⟨hlt, fun hnd a haH hle => ?_⟩
    rcases hrest (hw ▸ hnd) a haH hle with
      hR | ⟨b, hb, hba⟩ | ⟨t, it, c, f, b, hst, htO, ht, hHS, hdb, hex⟩ | hprot
    · exact .inl (hR_sub s a hR hs_ne)
    · exact .inr (.inl ⟨b, hb, hw ▸ hba⟩)
    · obtain ⟨ht_ne, hst', htO'⟩ := keyInStar_lift_ne hget hnoChain hst htO
      exact .inr (.inr (.inl ⟨t, it, c, f, b, hst', htO',
        by rw [hget, ite_eq_right ht_ne]; exact ht, hHS, hw ▸ hdb, hex⟩))
    · exact .inr (.inr (.inr hprot))
  · by_cases hsu : s = u
    · subst hsu; rw [hget, ite_eq_left rfl] at hi; cases hi
      exact absurd hkacc (hnoKeyAcc {a})
    · rw [hget, ite_eq_right hsu] at hi
      exact hR_sub s a (hkR s i hi hnr (hw ▸ hnd) a haH hah hle (hKAcc_back {a} _ hkacc)) hsu
  · have hm3 := hM_cl_acc K s i.prom hkacc
    have hns0 : ¬ SealedEnd st M_st {s.atom} (.claim s i.prom) := fun hS => by
      obtain ⟨B, b, hB, hb, hd⟩ := hS
      exact hns ⟨B, b, by rw [hm3]; exact hB, hb, hw ▸ hd⟩
    by_cases hsu : s = u
    · subst hsu; rw [hget, ite_eq_left rfl] at hs; cases hs
      obtain ⟨iu₀, hiu₀, hpr⟩ := hClaimU K hkacc
      rw [hpr] at hns0 hkacc ⊢
      exact hkCl s iu₀ hiu₀ hnd hsh hns0 K hK (hKAcc_back K _ hkacc)
    · rw [hget, ite_eq_right hsu] at hs
      exact hkCl s i hs hnd hsh hns0 K hK (hKAcc_back K _ hkacc)

private theorem portBind_lookup {M_st : NMap (ExEntry C)} {s : Slot} {P : Port C} (hP : P ≠ .key) :
    ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st ∗
      (match P with
        | .key => ghost_map_elem (GF := GF) (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) (4 * s.nat + 2) (ExEntry.slotBind (C := C) ∅)
        | .view _ => (emp : IProp GF)
        | .claim => ghost_map_elem (GF := GF) (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) (4 * s.nat + 3) (ExEntry.claimBind (C := C) ∅)
        | .shown => ghost_map_elem (GF := GF) (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) (4 * s.nat + 2) (ExEntry.slotBind (C := C) ∅)
        | .both => iprop(ghost_map_elem (GF := GF) (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) (4 * s.nat + 2) (ExEntry.slotBind (C := C) ∅) ∗
            ghost_map_elem (GF := GF) (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) (4 * s.nat + 3) (ExEntry.claimBind (C := C) ∅))) ⊢
      ⌜(P = .claim → get? M_st (4 * s.nat + 3) = some (.claimBind ∅)) ∧
       (P = .shown → get? M_st (4 * s.nat + 2) = some (.slotBind ∅)) ∧
       (P = .both → get? M_st (4 * s.nat + 2) = some (.slotBind ∅) ∧
         get? M_st (4 * s.nat + 3) = some (.claimBind ∅))⌝ ∗
      ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st := by
  cases P with
  | key => exact absurd rfl hP
  | view q =>
    iintro ⟨Hst, -⟩; iframe Hst; ipureintro; exact ⟨by nofun, by nofun, by nofun⟩
  | claim =>
    iintro ⟨Hst, HCe⟩
    icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst HCe with %hm
    iframe Hst; ipureintro; exact ⟨fun _ => hm, by nofun, by nofun⟩
  | shown =>
    iintro ⟨Hst, HKe⟩
    icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst HKe with %hm
    iframe Hst; ipureintro; exact ⟨by nofun, fun _ => hm, by nofun⟩
  | both =>
    iintro ⟨Hst, HKe, HCe⟩
    icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst HKe with %hm2
    icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst HCe with %hm3
    iframe Hst; ipureintro; exact ⟨by nofun, by nofun, fun _ => ⟨hm2, hm3⟩⟩

/-- Existential-lifetime `RegXExtra` instance over `World` and any `[ExCodes World C]` / `[ExLaws World C]` code type `C`. -/
@[instance_reducible] def regXExtraEx : RegXExtra GF World C where
  EP := ExState (GF := GF)
  EInit w := iprop(⌜∀ a, ¬ IWorld.sealed w a⌝ ∗ InitEx GF C w)
  KeyExtra s := ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1)
    (4 * s.nat + 2) (ExEntry.slotBind (C := C) ∅)
  ClaimExtra s := ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1)
    (4 * s.nat + 3) (ExEntry.claimBind (C := C) ∅)
  keyExtra_affine _ := inferInstance
  claimExtra_affine _ := inferInstance
  StoreFact := StoreFactEx (GF := GF)
  OpenCap := Unit
  OpenR _ := emp
  OpenOk _ _ := True
  KillCap := Unit
  KillR _ := emp
  KillOk _ w A := ∀ a, Newly w (IWorld.kill w A.toList) a → False
  ep_views P_O st v := by
    have hAcc : ∀ M_st a e, AccEnd { st with views := v } M_st a e ↔ AccEnd st M_st a e := fun M_st a e => by
      constructor <;> (intro h; induction h with
        | top hm hns => exact .top hm hns
        | via_key hu he _ hns ih => exact .via_key hu he ih hns
        | via_claim hu hk hd he _ hns ih => exact .via_claim hu hk hd he ih hns)
    have hKAcc : ∀ O_k w_k M_st a e, KAccFrom O_k w_k { st with views := v } M_st a e ↔ KAccFrom O_k w_k st M_st a e :=
      fun O_k w_k M_st a e => by
        constructor <;> (intro h; induction h with
          | top hm hns => exact .top hm hns
          | via_key hu he _ hns ih => exact .via_key hu he ih hns
          | via_claim_old hu hk hd he _ hns ih => exact .via_claim_old hu hk hd he ih hns)
    have hPure : ∀ M_ex H R M_st d_top H_top O_cur U_top w_top D_pers Fs,
        ExPure P_O { st with views := v } M_ex H R M_st d_top H_top O_cur U_top w_top D_pers Fs =
        ExPure P_O st M_ex H R M_st d_top H_top O_cur U_top w_top D_pers Fs := by
      intro M_ex H R M_st d_top H_top O_cur U_top w_top D_pers Fs
      refine propext ⟨fun hp =>
          ⟨hp.po_eq, hp.r_dom, hp.noOpen, hp.open_unsealed, hp.halves_sub, hp.dom_ex,
            hp.h_alive, hp.hid_sub, hp.hid_spec, hp.w_top_le, hp.prot_alive, hp.dead_factor, hp.bind_nested,
            fun s i hi hnr a haH hnd hle hacc => hp.slotInv s i hi hnr a haH hnd hle ((hAcc M_st {a} _).2 hacc),
            fun u iu hu hnd huh hns K hK hacc =>
              hp.sealedAtomClaimInv u iu hu hnd huh hns K hK ((hAcc M_st K _).2 hacc),
            ⟨hp.mst.top, hp.mst.stored, hp.mst.frames_in, hp.mst.frames_out, hp.mst.slot_dom, hp.mst.slot_none⟩,
            hp.stack, fun fr hfr => by
              obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hp.frames fr hfr
              exact ⟨f1, f2, f3,
                fun s i hi hnr hnd a haH hah hle hk => f4 s i hi hnr hnd a haH hah hle ((hKAcc fr.O fr.w_e M_st {a} _).2 hk),
                fun u iu hu hnd huh hns K hK hk => f5 u iu hu hnd huh hns K hK ((hKAcc fr.O fr.w_e M_st K _).2 hk),
                fun e ⟨K, hk⟩ => f6 e ⟨K, (hKAcc fr.O fr.w_e M_st K e).2 hk⟩⟩⟩,
        fun hp =>
          ⟨hp.po_eq, hp.r_dom, hp.noOpen, hp.open_unsealed, hp.halves_sub, hp.dom_ex,
            hp.h_alive, hp.hid_sub, hp.hid_spec, hp.w_top_le, hp.prot_alive, hp.dead_factor, hp.bind_nested,
            fun s i hi hnr a haH hnd hle hacc => hp.slotInv s i hi hnr a haH hnd hle ((hAcc M_st {a} _).1 hacc),
            fun u iu hu hnd huh hns K hK hacc =>
              hp.sealedAtomClaimInv u iu hu hnd huh hns K hK ((hAcc M_st K _).1 hacc),
            ⟨hp.mst.top, hp.mst.stored, hp.mst.frames_in, hp.mst.frames_out, hp.mst.slot_dom, hp.mst.slot_none⟩,
            hp.stack, fun fr hfr => by
              obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hp.frames fr hfr
              exact ⟨f1, f2, f3,
                fun s i hi hnr hnd a haH hah hle hk => f4 s i hi hnr hnd a haH hah hle ((hKAcc fr.O fr.w_e M_st {a} _).1 hk),
                fun u iu hu hnd huh hns K hK hk => f5 u iu hu hnd huh hns K hK ((hKAcc fr.O fr.w_e M_st K _).1 hk),
                fun e ⟨K, hk⟩ => f6 e ⟨K, (hKAcc fr.O fr.w_e M_st K e).1 hk⟩⟩⟩⟩
    have hRS : ∀ R, ReadySetInv (GF := GF) { st with views := v } R = ReadySetInv (GF := GF) st R := by
      intro R; unfold ReadySetInv ReadyEntry HSlotOk; rfl
    unfold ExState
    simp only [hPure, hRS]
  ep_init w := by
    unfold InitEx ExState
    iintro ⟨%hseal, Hex, HH, Hst, #Hd0⟩
    imodintro
    iexists insert (∅ : NMap Bool) (0 : Atom) true, ∅, ∅,
      insert (∅ : NMap (ExEntry C)) 1 (.top 0 ∅ ∅ ∅ w), 0, ∅, ∅, ∅, w, {0}, []
    iframe Hex HH Hst
    isplitl []
    · ipureintro
      refine ⟨rfl, (fun _ h => by cases h), (fun _ _ hi => by simp [St.get] at hi),
        (fun _ _ hi => by simp [St.get] at hi), (fun _ h => by cases h), ?_,
        (fun _ h => by cases h), (fun x hx => absurd hx (hseal x)), (fun _ h => by cases h),
        le_rfl, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ _ _ ht => by simp [St.get] at ht),
        (fun _ _ hi => by simp [St.get] at hi), (fun _ _ hu => by simp [St.get] at hu),
        ?_, ⟨rfl, rfl, rfl⟩, (fun _ h => by cases h)⟩
      · intro a ha
        rw [LawfulPartialMap.get?_insert] at ha
        by_cases h0 : (0 : Atom) = a
        · subst h0; exact .inr (.inr (.inr (Finset.mem_singleton_self 0)))
        · rw [ite_eq_right h0, get?_empty] at ha; exact absurd rfl ha
      · refine ⟨(by rw [LawfulPartialMap.get?_insert, ite_eq_left rfl]),
          (fun k _ _ h => by
            rw [LawfulPartialMap.get?_insert] at h
            rw [ite_eq_right (by omega), get?_empty] at h; cases h),
          (fun _ h => by cases h),
          (fun k _ _ _ _ _ _ _ _ _ _ _ h => by
            rw [LawfulPartialMap.get?_insert] at h
            rw [ite_eq_right (by omega), get?_empty] at h; cases h),
          (fun _ h => by simp [St.get] at h),
          (fun s _ => ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega), get?_empty],
            by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega), get?_empty]⟩)⟩
    · isplitr
      · unfold ExHalves; iempintro
      · isplitr
        · unfold ExOwned; iempintro
        · isplitr
          · unfold DeadExs
            rw [Finset.toList_singleton]
            iapply (BigSepL.bigSepL_singleton (Φ := fun _ a =>
              ghost_map_elem (H := NMap) (RegExG.γ_ex GF (C := C)) DFrac.discard a true)).2
            iexact Hd0
          · unfold ReadySetInv; rw [Finset.toList_empty]; iempintro
  ep_nobusy P_O st := by
    unfold ExState
    iintro ⟨%_, %_, %_, %_, %_, %_, %_, %_, %_, %_, %Fs, %hp, -⟩
    ipureintro
    intro e he t
    rw [hp.po_eq] at he
    obtain ⟨fr, hfr, hefr⟩ := mem_framesO.1 he
    exact (hp.frames fr hfr).1 e hefr t
  ep_constrain {P_O st a_c b_c} hb hbh := by
    unfold ExState
    iintro ⟨%M_ex, %H, %R, %M_st, %d_top, %H_top, %O_cur, %U_top, %w_top, %D_pers, %Fs, %hp,
      Hex, HH, Hst, HHv, HOw, #HDp, #HR⟩
    set w' : World := IWorld.constrain st.w a_c b_c
    have hwv : IWorld.le st.w w' := IWorld.le_constrain hb
    have hdead_eq : w'.dead = st.w.dead := World.constrain_dead _ hb
    have hhid_eq : w'.hid = st.w.hid := World.constrain_hid _ hbh
    have hkill_dead_eq : ∀ K : Finset Atom, (∀ a ∈ K, a ∈ st.w.hid) →
        ∀ x, dead (IslandsI.killT K w') x ↔ dead (IslandsI.killT K st.w) x := by
      intro K hKh x
      show (∃ c, (c ∈ w'.dead ∨ c ∈ K.toList) ∧ w'.le x c) ↔
           (∃ c, (c ∈ st.w.dead ∨ c ∈ K.toList) ∧ st.w.le x c)
      constructor
      · rintro ⟨c, hc | hc, hxc⟩
        · rw [hdead_eq] at hc
          rcases hxc with hxc | ⟨hxa, hbc⟩
          · exact ⟨c, .inl hc, hxc⟩
          · exact absurd (st.w.dead_down hbc hc) hb
        · have hcK : c ∈ K := Finset.mem_toList.1 hc
          exact ⟨c, .inr hc, (World.constrain_le_of_hid _ hbh (hKh c hcK)).1 hxc⟩
      · rintro ⟨c, hc, hxc⟩
        exact ⟨c, hc.imp_left (by rw [hdead_eq]; exact id), hwv.1 _ _ hxc⟩
    have hacc_back : ∀ K : Finset Atom, ∀ e, AccEnd { st with w := w' } M_st K e → AccEnd st M_st K e := by
      intro K e hacc
      induction hacc with
      | top hm hns => exact .top hm fun hs => hns (sealedEnd_mono_world hwv hs)
      | via_key hu he _ hns ih => exact .via_key hu he ih fun hs => hns (sealedEnd_mono_world hwv hs)
      | via_claim hu hks hd he _ hns ih =>
        exact .via_claim hu hks (by change _ ∈ w'.dead at hd; rwa [hdead_eq] at hd) he ih
          fun hs => hns (sealedEnd_mono_world hwv hs)
    imodintro
    iexists M_ex, H, R, M_st, d_top, H_top, O_cur, U_top, w_top, D_pers, Fs
    iframe Hex HH Hst HHv HOw HDp
    isplitl []
    · ipureintro
      refine ⟨hp.po_eq, hp.r_dom, hp.noOpen,
        fun s i hi hop hk hnd => by
          change s.atom ∉ w'.hid
          rw [hhid_eq]
          exact hp.open_unsealed s i hi hop hk (by change s.atom ∉ w'.dead at hnd; rwa [hdead_eq] at hnd),
        hp.halves_sub, hp.dom_ex,
        fun a ha => by change a ∉ w'.dead; rw [hdead_eq]; exact hp.h_alive a ha,
        fun x hx => by
          change x ∈ w'.hid at hx; rw [hhid_eq] at hx
          obtain ⟨a, haH, hxa⟩ := hp.hid_sub x hx
          exact ⟨a, haH, hwv.1 _ _ hxa⟩,
        fun a haH hst_d => by
          change a ∈ w'.hid; rw [hhid_eq]
          exact hp.hid_spec a haH fun k s_b hm => by
            have := hst_d k s_b hm; change s_b.atom ∈ w'.dead at this; rwa [hdead_eq] at this,
        le_trans hp.w_top_le hwv,
        fun fr hfr x hpx hnd => by
          change x ∉ w'.dead; rw [hdead_eq]; exact hp.prot_alive fr hfr x hpx hnd,
        fun fr hfr z hz hnd hd => by
          obtain ⟨a₁, ha₁H, ha₁h, ha₁d, hle⟩ := hp.dead_factor fr hfr z hz hnd
            (by change z ∈ w'.dead at hd; rwa [hdead_eq] at hd)
          exact ⟨a₁, ha₁H, ha₁h, by change a₁ ∈ w'.dead; rwa [hdead_eq], hle⟩,
        hp.bind_nested,
        fun s i hi hnr a haH hnd hle hacc => by
          by_cases hah : a ∈ st.w.hid
          · have hle0 : st.w.le s.atom a := (World.constrain_le_of_hid _ hbh hah).1 hle
            have hnd0 : ¬ dead st.w s.atom := by change s.atom ∉ w'.dead at hnd; rwa [hdead_eq] at hnd
            rcases hp.slotInv s i hi hnr a haH hnd0 hle0 (hacc_back {a} _ hacc) with hR | hnh
            · exact .inl hR
            · exact absurd hah hnh
          · exact .inr (by change a ∉ w'.hid; rwa [hhid_eq]),
        fun u iu hu hnd huh hns K hK hacc => by
          have huh0 : u.atom ∈ st.w.hid := by change u.atom ∈ w'.hid at huh; rwa [hhid_eq] at huh
          have hnd0 : ¬ dead st.w u.atom := by change u.atom ∉ w'.dead at hnd; rwa [hdead_eq] at hnd
          have hns0 : ¬ SealedEnd st M_st {u.atom} (.claim u iu.prom) := fun hs => hns (sealedEnd_mono_world hwv hs)
          have hK0 : K = ∅ ∨ ∃ a ∈ H, a ∈ st.w.hid ∧ K = {a} :=
            hK.imp id fun ⟨a, haH, hah, heq⟩ => ⟨a, haH, by change a ∈ w'.hid at hah; rwa [hhid_eq] at hah, heq⟩
          have hKh : ∀ a ∈ K, a ∈ st.w.hid := fun a ha => by
            rcases hK0 with rfl | ⟨a₀, -, ha₀h, rfl⟩
            · cases ha
            · rw [Finset.mem_singleton.1 ha]; exact ha₀h
          have hset0 := hp.sealedAtomClaimInv u iu hu hnd0 huh0 hns0 K hK0 (hacc_back K _ hacc)
          exact ExLaws.settlesLive_mono_dead (IslandsI.killT_mono hwv) (fun x hx => (hkill_dead_eq K hKh x).1 hx) hset0,
        ⟨hp.mst.top, fun k s a hm => by
          obtain ⟨i, hi, hk, hkd, hdisj⟩ := hp.mst.stored k s a hm
          exact ⟨i, hi, hk, hkd, hdisj.imp_left (IWorld.dead_mono hwv)⟩,
          hp.mst.frames_in, hp.mst.frames_out, hp.mst.slot_dom, hp.mst.slot_none⟩,
        hp.stack, fun fr hfr => frameOk_world hwv (hp.frames fr hfr)⟩
    · iapply readySetInv_world hwv $$ HR
  ep_kill {P_O st J A _} hκ _ _ _ := by
    unfold ExState
    iintro ⟨HJ, ⟨%M_ex, %H, %R, %M_st, %d_top, %H_top, %O_cur, %U_top, %w_top, %D_pers, %Fs, %hp,
      Hex, HH, Hst, HHv, HOw, #HDp, #HR⟩, HK⟩
    set w' : World := IWorld.kill st.w A.toList
    have hwv : IWorld.le st.w w' := IWorld.le_kill _ _
    have hdead_eq : w'.dead = st.w.dead := by
      ext x
      constructor
      · intro hx
        by_contra hnx
        exact hκ x ⟨hx, hnx⟩
      · exact fun hx => hwv.2 hx
    have hle_eq : w'.le = st.w.le := rfl
    have hhid_eq : w'.hid = st.w.hid := rfl
    have hkill_eq : ∀ K : Finset Atom, ∀ x, dead (IslandsI.killT K w') x ↔ dead (IslandsI.killT K st.w) x := by
      intro K x
      show (∃ c, (c ∈ w'.dead ∨ c ∈ K.toList) ∧ w'.le x c) ↔
           (∃ c, (c ∈ st.w.dead ∨ c ∈ K.toList) ∧ st.w.le x c)
      rw [hdead_eq, hle_eq]
    have hacc_back : ∀ K : Finset Atom, ∀ e, AccEnd { st with w := w' } M_st K e → AccEnd st M_st K e := by
      intro K e hacc
      induction hacc with
      | top hm hns => exact .top hm fun hs => hns (sealedEnd_mono_world hwv hs)
      | via_key hu he _ hns ih => exact .via_key hu he ih fun hs => hns (sealedEnd_mono_world hwv hs)
      | via_claim hu hks hd he _ hns ih =>
        exact .via_claim hu hks (by change _ ∈ w'.dead at hd; rwa [hdead_eq] at hd) he ih
          fun hs => hns (sealedEnd_mono_world hwv hs)
    imodintro
    isplitr
    · ipureintro
      intro s _ _ _ _ _ hN _
      exact False.elim (hκ s.atom hN)
    · iframe HJ HK
      iexists M_ex, H, R, M_st, d_top, H_top, O_cur, U_top, w_top, D_pers, Fs
      iframe Hex HH Hst HHv HOw HDp
      isplitl []
      · ipureintro
        have hstK : ({ st with w := w' } : St World C) = st.kill A := rfl
        rw [← hstK]
        refine ⟨hp.po_eq, hp.r_dom, hp.noOpen,
          fun s i hi hop hk hnd => hp.open_unsealed s i hi hop hk (by change s.atom ∉ w'.dead at hnd; rwa [hdead_eq] at hnd),
          hp.halves_sub, hp.dom_ex,
          fun a ha => by change a ∉ w'.dead; rw [hdead_eq]; exact hp.h_alive a ha,
          hp.hid_sub,
          fun a haH hst_d => hp.hid_spec a haH fun k s_b hm => by
            have := hst_d k s_b hm; change s_b.atom ∈ w'.dead at this; rwa [hdead_eq] at this,
          le_trans hp.w_top_le hwv,
          fun fr hfr x hpx hnd => by change x ∉ w'.dead; rw [hdead_eq]; exact hp.prot_alive fr hfr x hpx hnd,
          fun fr hfr z hz hnd hd => by
            obtain ⟨a₁, ha₁H, ha₁h, ha₁d, hle⟩ := hp.dead_factor fr hfr z hz hnd
              (by change z ∈ w'.dead at hd; rwa [hdead_eq] at hd)
            exact ⟨a₁, ha₁H, ha₁h, by change a₁ ∈ w'.dead; rwa [hdead_eq], hle⟩,
          hp.bind_nested,
          fun s i hi hnr a haH hnd hle hacc =>
            hp.slotInv s i hi hnr a haH (by change s.atom ∉ w'.dead at hnd; rwa [hdead_eq] at hnd) hle
              (hacc_back {a} _ hacc),
          fun u iu hu hnd huh hns K hK hacc =>
            ExLaws.settlesLive_mono_dead (IslandsI.killT_mono hwv) (fun x hx => (hkill_eq K x).1 hx)
              (hp.sealedAtomClaimInv u iu hu (by change u.atom ∉ w'.dead at hnd; rwa [hdead_eq] at hnd)
                huh (fun hs => hns (sealedEnd_mono_world hwv hs)) K hK (hacc_back K _ hacc)),
          ⟨hp.mst.top, fun k s a hm => by
            obtain ⟨i, hi, hk, hkd, hdisj⟩ := hp.mst.stored k s a hm
            exact ⟨i, hi, hk, hkd, hdisj.imp_left (IWorld.dead_mono hwv)⟩,
            hp.mst.frames_in, hp.mst.frames_out, hp.mst.slot_dom, hp.mst.slot_none⟩,
          hp.stack, fun fr hfr => frameOk_world hwv (hp.frames fr hfr)⟩
      · have hstK : ({ st with w := w' } : St World C) = st.kill A := rfl
        rw [← hstK]
        iapply readySetInv_world hwv $$ HR
  ep_lend {P_O st a c p f _ P_in} _ hsh hX hpre hdfP hPO hbind := by
    unfold ExState
    iintro ⟨⟨%M_ex, %H, %R, %M_st, %d_top, %H_top, %O_cur, %U_top, %w_top, %D_pers, %Fs, %hp,
      Hex, HH, Hst, HHv, HOw, #HDp, #HR⟩, HO, HPin⟩
    icases (extract_storeBind hbind) $$ [Hst HPin] with ⟨%hBind_cf, Hst, HPin⟩
    · iframe
    set s_new : Slot := ⟨a, st.next⟩
    set i_new : Isl C := ⟨.key .edit, c, p, .stored c f, true⟩
    have hnone : st.get s_new = none := by
      by_contra h; exact absurd (hX.inv.part.ids_lt s_new h) (lt_irrefl _)
    obtain ⟨hnone2, hnone3⟩ := hp.mst.slot_none s_new hnone
    have hnone3' : get? (insert M_st (4 * s_new.nat + 2) (.slotBind ∅)) (4 * s_new.nat + 3) = none := by
      rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hnone3
    imod (ghost_map_insert (GF := GF) (K := Nat) (V := ExEntry C) (H := NMap)
      (4 * s_new.nat + 2) (.slotBind ∅) hnone2) $$ Hst with ⟨Hst, HKe⟩
    imod (ghost_map_insert (GF := GF) (K := Nat) (V := ExEntry C) (H := NMap)
      (4 * s_new.nat + 3) (.claimBind ∅) hnone3') $$ Hst with ⟨Hst, HCe⟩
    set M_st' : NMap (ExEntry C) :=
      insert (insert M_st (4 * s_new.nat + 2) (.slotBind ∅)) (4 * s_new.nat + 3) (.claimBind ∅)
    have hM_ne : ∀ t : Slot, t ≠ s_new →
        get? M_st' (4 * t.nat + 2) = get? M_st (4 * t.nat + 2) ∧
        get? M_st' (4 * t.nat + 3) = get? M_st (4 * t.nat + 3) := fun t hne => by
      have hnat : t.nat ≠ s_new.nat := fun e => hne (Slot.nat_inj.1 e)
      exact ⟨by simp only [M_st']; rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega),
          LawfulPartialMap.get?_insert, ite_eq_right (by omega)],
        by simp only [M_st']; rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega),
          LawfulPartialMap.get?_insert, ite_eq_right (by omega)]⟩
    have hget : ∀ t, (st.lend a c c p f).get t = if t = s_new then some i_new else st.get t :=
      St.get_lend st a c c p f
    have hfp : ∀ e ∈ i_new.fp, e ∈ st.O := fun e he => hpre.2.1 (by simpa [i_new, Isl.fp, Stage.fp] using he)
    obtain ⟨hnoOut, hnotO⟩ := not_keyIn_of_fresh hX.inv.part hnone hget hfp
    have hslot_ne_of_O : ∀ e ∈ st.O, e.slot ≠ s_new := fun e he heq => by
      cases e with
      | key s m c' p' =>
        simp only [End.slot] at heq; subst heq
        obtain ⟨j, hj, -⟩ := hX.inv.part.key_agree s_new m c' p' (.inl he); rw [hnone] at hj; cases hj
      | «show» s c' =>
        simp only [End.slot] at heq; subst heq
        obtain ⟨j, hj, -⟩ := hX.inv.part.show_agree s_new c' (.inl he); rw [hnone] at hj; cases hj
      | claim s p' =>
        simp only [End.slot] at heq; subst heq
        obtain ⟨j, hj, -⟩ := hX.inv.part.claim_agree s_new p' (.inl he); rw [hnone] at hj; cases hj
      | busy s =>
        simp only [End.slot] at heq; subst heq
        obtain ⟨j, hj, -⟩ := (hX.inv.part.busy_out s_new).1.1 he; rw [hnone] at hj; cases hj
    have hacc_back : ∀ a' e, e.slot ≠ s_new → AccEnd (st.lend a c c p f) M_st' a' e → AccEnd st M_st a' e :=
      fun a' e hne hacc => accEnd_upd_back hget rfl hM_ne
        (fun x hxO hxne => .inl (by
          show x ∈ st.O
          have : x ∈ st.O \ f ∪ {End.key s_new .edit c p, End.claim s_new p} := hxO
          rcases Finset.mem_union.1 this with h1 | h2
          · exact (Finset.mem_sdiff.1 h1).1
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with rfl | rfl <;> exact absurd rfl hxne))
        (fun x hxfp => ⟨hslot_ne_of_O x (hfp x hxfp), .inl (hfp x hxfp)⟩) hne hacc
    imodintro
    iframe HO HKe HCe HPin
    iexists M_ex, H, R, M_st', d_top, H_top, O_cur, U_top, w_top, D_pers, Fs
    iframe Hex HH Hst HHv HOw HDp
    isplitl []
    · ipureintro
      refine ⟨hp.po_eq,
        fun q hq => by
          have hne : q.1 ≠ s_new := fun e => hp.r_dom q hq (e ▸ hnone)
          rw [hget, ite_eq_right hne]; exact hp.r_dom q hq,
        fun t j hj hop hked => by
          rw [hget] at hj; split at hj
          · cases hj; simp [i_new] at hop
          · exact hp.noOpen t j hj hop hked,
        fun t j hj hop hked hnd => by
          rw [hget] at hj; split at hj
          · cases hj; simp [i_new] at hop
          · exact hp.open_unsealed t j hj hop hked hnd,
        hp.halves_sub, hp.dom_ex, hp.h_alive, hp.hid_sub,
        fun a' ha' hst_d => hp.hid_spec a' ha' fun k s_b hm => by
          apply hst_d k s_b
          simp only [M_st']
          rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega),
            LawfulPartialMap.get?_insert, ite_eq_right (by omega)]
          exact hm,
        hp.w_top_le, hp.prot_alive, hp.dead_factor, ?_, ?_, ?_, ?_, hp.stack, ?_⟩
      · intro t it ct ft ht hHS e he
        rw [hget] at ht; split at ht
        · rename_i hts; subst hts; cases ht
          have ⟨hct, hft⟩ : ct = c ∧ ft = f := by
            rcases hHS with h | h <;> simp [i_new] at h; exact ⟨h.1.symm, h.2.symm⟩
          subst ct ft
          have hne : e.slot ≠ s_new := hslot_ne_of_O e (hpre.2.1 he)
          have hb := hBind_cf e he
          cases e with
          | key r _ _ _ =>
            obtain ⟨B, hB, h1, h2⟩ := hb
            exact ⟨B, by rw [(hM_ne r hne).1]; exact hB, h1, h2⟩
          | «show» r _ =>
            obtain ⟨B, hB, h1, h2⟩ := hb
            exact ⟨B, by rw [(hM_ne r hne).1]; exact hB, h1, h2⟩
          | claim r _ =>
            obtain ⟨B, hB, h1, h2⟩ := hb
            exact ⟨B, by rw [(hM_ne r hne).2]; exact hB, h1, h2⟩
          | busy _ => trivial
        · rename_i hne_t
          have hb := hp.bind_nested t it ct ft ht hHS e he
          have he_in_fp : e ∈ it.fp := by
            rcases hHS with h | h <;> simpa [Isl.fp, Stage.fp, h] using he
          have hne_e : e.slot ≠ s_new := by
            cases e with
            | key r m c' p' =>
              intro eq; simp only [End.slot] at eq; subst eq
              obtain ⟨j, hj, -⟩ := hX.inv.part.key_agree s_new m c' p' (.inr ⟨t, it, ht, he_in_fp⟩)
              rw [hnone] at hj; cases hj
            | «show» r c' =>
              intro eq; simp only [End.slot] at eq; subst eq
              obtain ⟨j, hj, -⟩ := hX.inv.part.show_agree s_new c' (.inr ⟨t, it, ht, he_in_fp⟩)
              rw [hnone] at hj; cases hj
            | claim r p' =>
              intro eq; simp only [End.slot] at eq; subst eq
              obtain ⟨j, hj, -⟩ := hX.inv.part.claim_agree s_new p' (.inr ⟨t, it, ht, he_in_fp⟩)
              rw [hnone] at hj; cases hj
            | busy s =>
              exact absurd he (Laws.fits_nobusy s (hX.inv.bound t it ct ft ht hHS).2)
          cases e with
          | key r _ _ _ =>
            obtain ⟨B, hB, h1, h2⟩ := hb
            exact ⟨B, by rw [(hM_ne r hne_e).1]; exact hB, h1, h2⟩
          | «show» r _ =>
            obtain ⟨B, hB, h1, h2⟩ := hb
            exact ⟨B, by rw [(hM_ne r hne_e).1]; exact hB, h1, h2⟩
          | claim r _ =>
            obtain ⟨B, hB, h1, h2⟩ := hb
            exact ⟨B, by rw [(hM_ne r hne_e).2]; exact hB, h1, h2⟩
          | busy _ => trivial
      · intro t j hj hnr a' haH hnd hle hacc
        rw [hget] at hj; split at hj
        · rename_i ht; subst ht; cases hj
          exact .inr fun hah => hsh (st.w.hid_down hle hah)
        · rename_i hne
          have hke_ne : (j.keyEnd t).slot ≠ s_new := by unfold Isl.keyEnd; cases j.kind <;> exact hne
          exact hp.slotInv t j hj hnr a' haH hnd hle (hacc_back {a'} _ hke_ne hacc)
      · intro u iu hu hnd huh hns K hK hacc
        rw [hget] at hu; split at hu
        · rename_i h_eq; subst h_eq; cases hu
          exact absurd huh hsh
        · rename_i hne
          have hns0 : ¬ SealedEnd st M_st {u.atom} (.claim u iu.prom) :=
            fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_ne u hne)).2 hs)
          exact hp.sealedAtomClaimInv u iu hu hnd huh hns0 K hK (hacc_back K _ hne hacc)
      · refine ⟨by simp only [M_st']; rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega),
            LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hp.mst.top,
          fun k t a' hm => by
            simp only [M_st'] at hm
            rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega),
              LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm
            exact storedInv_upd_other hget rfl (storedInv_ne_of_none (hp.mst.stored k t a' hm) hnone)
              (hp.mst.stored k t a' hm),
          fun fr hfr => by
            simp only [M_st']
            rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega),
              LawfulPartialMap.get?_insert, ite_eq_right (by omega)]
            exact hp.mst.frames_in fr hfr,
          fun k d₀' H₀' O₀' U₀' w₀' d' H' U' w_e' O' H_hv' hm => by
            simp only [M_st'] at hm
            rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega),
              LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm
            exact hp.mst.frames_out k d₀' H₀' O₀' U₀' w₀' d' H' U' w_e' O' H_hv' hm,
          fun t ht => by
            by_cases hts : t = s_new
            · subst hts
              refine ⟨∅, ?_⟩
              simp only [M_st']
              rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega), LawfulPartialMap.get?_insert, ite_eq_left rfl]
            · rw [hget, ite_eq_right hts] at ht
              obtain ⟨B, hB⟩ := hp.mst.slot_dom t ht
              exact ⟨B, by rw [(hM_ne t hts).1]; exact hB⟩,
          fun t ht => by
            rw [hget] at ht; split at ht
            · cases ht
            · rename_i hne
              rw [(hM_ne t hne).1, (hM_ne t hne).2]
              exact hp.mst.slot_none t ht⟩
      · intro fr hfr
        have hfrO : fr.O ⊆ st.O := fun e he => hPO (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, he⟩)
        have hKAcc_ne : ∀ a' e, KAccFrom fr.O fr.w_e (st.lend a c c p f) M_st' a' e → e.slot ≠ s_new := by
          intro a' e h
          cases h with
          | top hm _ => exact hslot_ne_of_O _ (hfrO hm)
          | @via_key v iv _ hv hfp' _ _ =>
            by_cases hvu : v = s_new
            · subst hvu; rw [hget, ite_eq_left rfl] at hv; cases hv
              exact hslot_ne_of_O _ (hfp _ hfp')
            · rw [hget, ite_eq_right hvu] at hv
              have hne_b : ∀ s', e ≠ .busy s' := fun s' heq => by
                obtain ⟨c₀, f₀, hst₀, hf₀⟩ := Isl.fp_mem hfp'
                exact Laws.fits_nobusy s' (hX.inv.bound v iv c₀ f₀ hv hst₀).2 (heq ▸ hf₀)
              cases e with
              | key r m c' p' =>
                intro eq; simp only [End.slot] at eq; subst eq
                obtain ⟨j, hj, -⟩ := hX.inv.part.key_agree s_new m c' p' (.inr ⟨v, iv, hv, hfp'⟩)
                rw [hnone] at hj; cases hj
              | «show» r c' =>
                intro eq; simp only [End.slot] at eq; subst eq
                obtain ⟨j, hj, -⟩ := hX.inv.part.show_agree s_new c' (.inr ⟨v, iv, hv, hfp'⟩)
                rw [hnone] at hj; cases hj
              | claim r p' =>
                intro eq; simp only [End.slot] at eq; subst eq
                obtain ⟨j, hj, -⟩ := hX.inv.part.claim_agree s_new p' (.inr ⟨v, iv, hv, hfp'⟩)
                rw [hnone] at hj; cases hj
              | busy s' => exact absurd rfl (hne_b s')
          | @via_claim_old v iv _ hv _ _ hfp' _ _ =>
            by_cases hvu : v = s_new
            · subst hvu; rw [hget, ite_eq_left rfl] at hv; cases hv
              exact hslot_ne_of_O _ (hfp _ hfp')
            · rw [hget, ite_eq_right hvu] at hv
              have hne_b : ∀ s', e ≠ .busy s' := fun s' heq => by
                obtain ⟨c₀, f₀, hst₀, hf₀⟩ := Isl.fp_mem hfp'
                exact Laws.fits_nobusy s' (hX.inv.bound v iv c₀ f₀ hv hst₀).2 (heq ▸ hf₀)
              cases e with
              | key r m c' p' =>
                intro eq; simp only [End.slot] at eq; subst eq
                obtain ⟨j, hj, -⟩ := hX.inv.part.key_agree s_new m c' p' (.inr ⟨v, iv, hv, hfp'⟩)
                rw [hnone] at hj; cases hj
              | «show» r c' =>
                intro eq; simp only [End.slot] at eq; subst eq
                obtain ⟨j, hj, -⟩ := hX.inv.part.show_agree s_new c' (.inr ⟨v, iv, hv, hfp'⟩)
                rw [hnone] at hj; cases hj
              | claim r p' =>
                intro eq; simp only [End.slot] at eq; subst eq
                obtain ⟨j, hj, -⟩ := hX.inv.part.claim_agree s_new p' (.inr ⟨v, iv, hv, hfp'⟩)
                rw [hnone] at hj; cases hj
              | busy s' => exact absurd rfl (hne_b s')
        have hKAcc_back : ∀ a' e, KAccFrom fr.O fr.w_e (st.lend a c c p f) M_st' a' e →
            KAccFrom fr.O fr.w_e st M_st a' e := fun a' e h =>
          kAccFrom_upd_back hget rfl (fun x hx => hM_ne _ (hKAcc_ne a' x hx))
            (fun x _ => ⟨fun hp => absurd rfl (hKAcc_ne a' _ hp), fun _ _ hp => absurd rfl (hKAcc_ne a' _ hp)⟩) h
        exact frameOk_upd_top hget rfl hnoOut (fun h => hnotO (hfrO h))
          (noChain_of_fresh hnone) (fun _ _ h _ => h)
          (fun s p hsp => (hM_ne s (hslot_ne_of_O _ (hfrO hsp))).2)
          hKAcc_back (fun a' hp => absurd rfl (hKAcc_ne a' _ hp))
          (fun a' hp => absurd rfl (hKAcc_ne a' _ hp))
          (fun a' s _ hs => (hM_ne s (hKAcc_ne a' _ hs)).2) (hp.frames fr hfr)
    · iapply (readySetInv_upd_ne (Finset.Subset.refl R) hget rfl fun q hq e => hp.r_dom q hq (e ▸ hnone)) $$ HR
  ep_lendShow {P_O st a c f P_in} hX hpre hdfP hPO hbind := by
    unfold ExState
    iintro ⟨⟨%M_ex, %H, %R, %M_st, %d_top, %H_top, %O_cur, %U_top, %w_top, %D_pers, %Fs, %hp,
      Hex, HH, Hst, HHv, HOw, #HDp, #HR⟩, HPin⟩
    icases (extract_storeBind hbind) $$ [Hst HPin] with ⟨%hBind_cf, Hst, HPin⟩
    · iframe
    set s_new : Slot := ⟨a, st.next⟩
    set i_new : Isl C := ⟨.show, c, c, .stored c f, true⟩
    set st' := (st.lend a c c c f).share s_new ⟨.key .edit, c, c, .stored c f, true⟩
    have hnone : st.get s_new = none := by
      by_contra h; exact absurd (hX.inv.part.ids_lt s_new h) (lt_irrefl _)
    obtain ⟨hnone2, hnone3⟩ := hp.mst.slot_none s_new hnone
    imod (ghost_map_insert (GF := GF) (K := Nat) (V := ExEntry C) (H := NMap)
      (4 * s_new.nat + 2) (.slotBind ∅) hnone2) $$ Hst with ⟨Hst, HKe⟩
    set M_st' : NMap (ExEntry C) := insert M_st (4 * s_new.nat + 2) (.slotBind ∅)
    have hM_ne : ∀ t : Slot, t ≠ s_new →
        get? M_st' (4 * t.nat + 2) = get? M_st (4 * t.nat + 2) ∧
        get? M_st' (4 * t.nat + 3) = get? M_st (4 * t.nat + 3) := fun t hne => by
      have hnat : t.nat ≠ s_new.nat := fun e => hne (Slot.nat_inj.1 e)
      exact ⟨by simp only [M_st']; rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)],
        by simp only [M_st']; rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]⟩
    have hget1 : (st.lend a c c c f).get s_new = some ⟨.key .edit, c, c, .stored c f, true⟩ := by
      rw [St.get_lend, ite_eq_left rfl]
    have hget : ∀ t, st'.get t = if t = s_new then some i_new else st.get t := fun t => by
      have h := St.get_upd (st := st.lend a c c c f) (st' := st') hget1 rfl t
      rw [h, St.get_lend]
      by_cases ht : t = s_new <;> simp [ht, i_new, s_new]
    have hfp : ∀ e ∈ i_new.fp, e ∈ st.O := fun e he => hpre.2.1 (by simpa [i_new, Isl.fp, Stage.fp] using he)
    obtain ⟨hnoOut, hnotO⟩ := not_keyIn_of_fresh hX.inv.part hnone hget hfp
    have hslot_ne_of_O : ∀ e ∈ st.O, e.slot ≠ s_new := fun e he heq => by
      cases e with
      | key s m c' p' =>
        simp only [End.slot] at heq; subst heq
        obtain ⟨j, hj, -⟩ := hX.inv.part.key_agree s_new m c' p' (.inl he); rw [hnone] at hj; cases hj
      | «show» s c' =>
        simp only [End.slot] at heq; subst heq
        obtain ⟨j, hj, -⟩ := hX.inv.part.show_agree s_new c' (.inl he); rw [hnone] at hj; cases hj
      | claim s p' =>
        simp only [End.slot] at heq; subst heq
        obtain ⟨j, hj, -⟩ := hX.inv.part.claim_agree s_new p' (.inl he); rw [hnone] at hj; cases hj
      | busy s =>
        simp only [End.slot] at heq; subst heq
        obtain ⟨j, hj, -⟩ := (hX.inv.part.busy_out s_new).1.1 he; rw [hnone] at hj; cases hj
    have hacc_back : ∀ a' e, e.slot ≠ s_new → AccEnd st' M_st' a' e → AccEnd st M_st a' e :=
      fun a' e hne hacc => accEnd_upd_back hget rfl hM_ne
        (fun x hxO hxne => .inl (by
          show x ∈ st.O
          have : x ∈ ((st.O \ f ∪ {End.key s_new .edit c c, End.claim s_new c}).erase
            (.key s_new .edit c c)).erase (.claim s_new c) ∪ {End.show s_new c} := hxO
          rcases Finset.mem_union.1 this with h1 | h2
          · have h1' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1)
            rcases Finset.mem_union.1 h1' with h3 | h4
            · exact (Finset.mem_sdiff.1 h3).1
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h4
              rcases h4 with rfl | rfl <;> exact absurd rfl hxne
          · rw [Finset.mem_singleton] at h2; subst h2; exact absurd rfl hxne))
        (fun x hxfp => ⟨hslot_ne_of_O x (hfp x hxfp), .inl (hfp x hxfp)⟩) hne hacc
    imodintro
    iframe HKe HPin
    iexists M_ex, H, R, M_st', d_top, H_top, O_cur, U_top, w_top, D_pers, Fs
    iframe Hex HH Hst HHv HOw HDp
    isplitl []
    · ipureintro
      refine ⟨hp.po_eq,
        fun q hq => by
          have hne : q.1 ≠ s_new := fun e => hp.r_dom q hq (e ▸ hnone)
          rw [hget, ite_eq_right hne]; exact hp.r_dom q hq,
        fun t j hj hop hked => by
          rw [hget] at hj; split at hj
          · cases hj; simp [i_new] at hop
          · exact hp.noOpen t j hj hop hked,
        fun t j hj hop hked hnd => by
          rw [hget] at hj; split at hj
          · cases hj; simp [i_new] at hop
          · exact hp.open_unsealed t j hj hop hked hnd,
        hp.halves_sub, hp.dom_ex, hp.h_alive, hp.hid_sub,
        fun a' ha' hst_d => hp.hid_spec a' ha' fun k s_b hm => by
          apply hst_d k s_b
          simp only [M_st']; rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hm,
        hp.w_top_le, hp.prot_alive, hp.dead_factor, ?_, ?_, ?_, ?_, hp.stack, ?_⟩
      · intro t it ct ft ht hHS e he
        rw [hget] at ht; split at ht
        · rename_i hts; subst hts; cases ht
          have ⟨hct, hft⟩ : ct = c ∧ ft = f := by
            rcases hHS with h | h <;> simp [i_new] at h; exact ⟨h.1.symm, h.2.symm⟩
          subst ct ft
          have hne : e.slot ≠ s_new := hslot_ne_of_O e (hpre.2.1 he)
          have hb := hBind_cf e he
          cases e with
          | key r _ _ _ =>
            obtain ⟨B, hB, h1, h2⟩ := hb
            exact ⟨B, by rw [(hM_ne r hne).1]; exact hB, h1, h2⟩
          | «show» r _ =>
            obtain ⟨B, hB, h1, h2⟩ := hb
            exact ⟨B, by rw [(hM_ne r hne).1]; exact hB, h1, h2⟩
          | claim r _ =>
            obtain ⟨B, hB, h1, h2⟩ := hb
            exact ⟨B, by rw [(hM_ne r hne).2]; exact hB, h1, h2⟩
          | busy _ => trivial
        · rename_i hne_t
          have hb := hp.bind_nested t it ct ft ht hHS e he
          have he_in_fp : e ∈ it.fp := by
            rcases hHS with h | h <;> simpa [Isl.fp, Stage.fp, h] using he
          have hne_e : e.slot ≠ s_new := by
            cases e with
            | key r m c' p' =>
              intro eq; simp only [End.slot] at eq; subst eq
              obtain ⟨j, hj, -⟩ := hX.inv.part.key_agree s_new m c' p' (.inr ⟨t, it, ht, he_in_fp⟩)
              rw [hnone] at hj; cases hj
            | «show» r c' =>
              intro eq; simp only [End.slot] at eq; subst eq
              obtain ⟨j, hj, -⟩ := hX.inv.part.show_agree s_new c' (.inr ⟨t, it, ht, he_in_fp⟩)
              rw [hnone] at hj; cases hj
            | claim r p' =>
              intro eq; simp only [End.slot] at eq; subst eq
              obtain ⟨j, hj, -⟩ := hX.inv.part.claim_agree s_new p' (.inr ⟨t, it, ht, he_in_fp⟩)
              rw [hnone] at hj; cases hj
            | busy s =>
              exact absurd he (Laws.fits_nobusy s (hX.inv.bound t it ct ft ht hHS).2)
          cases e with
          | key r _ _ _ =>
            obtain ⟨B, hB, h1, h2⟩ := hb
            exact ⟨B, by rw [(hM_ne r hne_e).1]; exact hB, h1, h2⟩
          | «show» r _ =>
            obtain ⟨B, hB, h1, h2⟩ := hb
            exact ⟨B, by rw [(hM_ne r hne_e).1]; exact hB, h1, h2⟩
          | claim r _ =>
            obtain ⟨B, hB, h1, h2⟩ := hb
            exact ⟨B, by rw [(hM_ne r hne_e).2]; exact hB, h1, h2⟩
          | busy _ => trivial
      · intro t j hj hnr a' haH hnd hle hacc
        rw [hget] at hj; split at hj
        · cases hj; simp [i_new, needReadyB] at hnr
        · rename_i hne
          have hke_ne : (j.keyEnd t).slot ≠ s_new := by unfold Isl.keyEnd; cases j.kind <;> exact hne
          exact hp.slotInv t j hj hnr a' haH hnd hle (hacc_back {a'} _ hke_ne hacc)
      · intro u iu hu hnd huh hns K hK hacc
        rw [hget] at hu; split at hu
        · rename_i h_eq; subst h_eq; cases hu
          have hns_c : ¬ AccEnd st' M_st' K (.claim s_new i_new.prom) := fun h' => by
            cases h' with
            | top hm _ =>
              have : End.claim s_new i_new.prom ∈ ((st.O \ f ∪ {End.key s_new .edit c c, End.claim s_new c}).erase
                (.key s_new .edit c c)).erase (.claim s_new c) ∪ {End.show s_new c} := hm
              rcases Finset.mem_union.1 this with h1 | h2
              · have hne1 := (Finset.mem_erase.1 h1).1
                exact hne1 rfl
              · simp at h2
            | @via_key v iv _ hv hfp' _ _ =>
              by_cases hvu : v = s_new
              · subst hvu; rw [hget, ite_eq_left rfl] at hv; cases hv
                exact hslot_ne_of_O _ (hfp _ hfp') rfl
              · rw [hget, ite_eq_right hvu] at hv
                obtain ⟨j, hj, -⟩ := hX.inv.part.claim_agree s_new i_new.prom (.inr ⟨v, iv, hv, hfp'⟩)
                rw [hnone] at hj; cases hj
            | @via_claim v iv _ hv _ _ hfp' _ _ =>
              by_cases hvu : v = s_new
              · subst hvu; rw [hget, ite_eq_left rfl] at hv; cases hv
                exact hslot_ne_of_O _ (hfp _ hfp') rfl
              · rw [hget, ite_eq_right hvu] at hv
                obtain ⟨j, hj, -⟩ := hX.inv.part.claim_agree s_new i_new.prom (.inr ⟨v, iv, hv, hfp'⟩)
                rw [hnone] at hj; cases hj
          exact absurd hacc hns_c
        · rename_i hne
          have hns0 : ¬ SealedEnd st M_st {u.atom} (.claim u iu.prom) :=
            fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_ne u hne)).2 hs)
          exact hp.sealedAtomClaimInv u iu hu hnd huh hns0 K hK (hacc_back K _ hne hacc)
      · refine ⟨by simp only [M_st']; rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hp.mst.top,
          fun k t a' hm => by
            simp only [M_st'] at hm; rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm
            exact storedInv_upd_other hget rfl (storedInv_ne_of_none (hp.mst.stored k t a' hm) hnone)
              (hp.mst.stored k t a' hm),
          fun fr hfr => by
            simp only [M_st']; rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hp.mst.frames_in fr hfr,
          fun k d₀' H₀' O₀' U₀' w₀' d' H' U' w_e' O' H_hv' hm => by
            simp only [M_st'] at hm; rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm
            exact hp.mst.frames_out k d₀' H₀' O₀' U₀' w₀' d' H' U' w_e' O' H_hv' hm,
          fun t ht => by
            by_cases hts : t = s_new
            · subst hts; refine ⟨∅, ?_⟩; simp only [M_st']; rw [LawfulPartialMap.get?_insert, ite_eq_left rfl]
            · rw [hget, ite_eq_right hts] at ht
              obtain ⟨B, hB⟩ := hp.mst.slot_dom t ht
              exact ⟨B, by rw [(hM_ne t hts).1]; exact hB⟩,
          fun t ht => by
            rw [hget] at ht; split at ht
            · cases ht
            · rename_i hne
              rw [(hM_ne t hne).1, (hM_ne t hne).2]
              exact hp.mst.slot_none t ht⟩
      · intro fr hfr
        have hfrO : fr.O ⊆ st.O := fun e he => hPO (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, he⟩)
        have hKAcc_ne : ∀ a' e, KAccFrom fr.O fr.w_e st' M_st' a' e → e.slot ≠ s_new := by
          intro a' e h
          cases h with
          | top hm _ => exact hslot_ne_of_O _ (hfrO hm)
          | @via_key v iv _ hv hfp' _ _ =>
            by_cases hvu : v = s_new
            · subst hvu; rw [hget, ite_eq_left rfl] at hv; cases hv
              exact hslot_ne_of_O _ (hfp _ hfp')
            · rw [hget, ite_eq_right hvu] at hv
              have hne_b : ∀ s', e ≠ .busy s' := fun s' heq => by
                obtain ⟨c₀, f₀, hst₀, hf₀⟩ := Isl.fp_mem hfp'
                exact Laws.fits_nobusy s' (hX.inv.bound v iv c₀ f₀ hv hst₀).2 (heq ▸ hf₀)
              cases e with
              | key r m c' p' =>
                intro eq; simp only [End.slot] at eq; subst eq
                obtain ⟨j, hj, -⟩ := hX.inv.part.key_agree s_new m c' p' (.inr ⟨v, iv, hv, hfp'⟩)
                rw [hnone] at hj; cases hj
              | «show» r c' =>
                intro eq; simp only [End.slot] at eq; subst eq
                obtain ⟨j, hj, -⟩ := hX.inv.part.show_agree s_new c' (.inr ⟨v, iv, hv, hfp'⟩)
                rw [hnone] at hj; cases hj
              | claim r p' =>
                intro eq; simp only [End.slot] at eq; subst eq
                obtain ⟨j, hj, -⟩ := hX.inv.part.claim_agree s_new p' (.inr ⟨v, iv, hv, hfp'⟩)
                rw [hnone] at hj; cases hj
              | busy s' => exact absurd rfl (hne_b s')
          | @via_claim_old v iv _ hv _ _ hfp' _ _ =>
            by_cases hvu : v = s_new
            · subst hvu; rw [hget, ite_eq_left rfl] at hv; cases hv
              exact hslot_ne_of_O _ (hfp _ hfp')
            · rw [hget, ite_eq_right hvu] at hv
              have hne_b : ∀ s', e ≠ .busy s' := fun s' heq => by
                obtain ⟨c₀, f₀, hst₀, hf₀⟩ := Isl.fp_mem hfp'
                exact Laws.fits_nobusy s' (hX.inv.bound v iv c₀ f₀ hv hst₀).2 (heq ▸ hf₀)
              cases e with
              | key r m c' p' =>
                intro eq; simp only [End.slot] at eq; subst eq
                obtain ⟨j, hj, -⟩ := hX.inv.part.key_agree s_new m c' p' (.inr ⟨v, iv, hv, hfp'⟩)
                rw [hnone] at hj; cases hj
              | «show» r c' =>
                intro eq; simp only [End.slot] at eq; subst eq
                obtain ⟨j, hj, -⟩ := hX.inv.part.show_agree s_new c' (.inr ⟨v, iv, hv, hfp'⟩)
                rw [hnone] at hj; cases hj
              | claim r p' =>
                intro eq; simp only [End.slot] at eq; subst eq
                obtain ⟨j, hj, -⟩ := hX.inv.part.claim_agree s_new p' (.inr ⟨v, iv, hv, hfp'⟩)
                rw [hnone] at hj; cases hj
              | busy s' => exact absurd rfl (hne_b s')
        have hKAcc_back : ∀ a' e, KAccFrom fr.O fr.w_e st' M_st' a' e →
            KAccFrom fr.O fr.w_e st M_st a' e := fun a' e h =>
          kAccFrom_upd_back hget rfl (fun x hx => hM_ne _ (hKAcc_ne a' x hx))
            (fun x _ => ⟨fun hp => absurd rfl (hKAcc_ne a' _ hp), fun _ _ hp => absurd rfl (hKAcc_ne a' _ hp)⟩) h
        exact frameOk_upd_top hget rfl hnoOut (fun h => hnotO (hfrO h))
          (noChain_of_fresh hnone) (fun _ _ h _ => h)
          (fun s p hsp => (hM_ne s (hslot_ne_of_O _ (hfrO hsp))).2)
          hKAcc_back (fun a' hp => absurd rfl (hKAcc_ne a' _ hp))
          (fun a' hp => absurd rfl (hKAcc_ne a' _ hp))
          (fun a' s _ hs => (hM_ne s (hKAcc_ne a' _ hs)).2) (hp.frames fr hfr)
    · iapply (readySetInv_upd_ne (Finset.Subset.refl R) hget rfl fun q hq e => hp.r_dom q hq (e ▸ hnone)) $$ HR
  ep_take_key {P_O st s i c f _} _ hsh hX hpre hnePO hPO := by
    unfold ExState
    iintro ⟨⟨%M_ex, %H, %R, %M_st, %d_top, %H_top, %O_cur, %U_top, %w_top, %D_pers, %Fs, %hp,
      Hex, HH, Hst, HHv, HOw, #HDp, #HR⟩, HO, HKe⟩
    icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst HKe with %hKe_eq
    set i' : Isl C := { i with stage := Port.after c f (Port.key (C := C)), keyed := Port.keyedAfter i.keyed (Port.key (C := C)) }
    have hget : ∀ t, (st.take s i .key c f).get t = if t = s then some i' else st.get t :=
      St.get_upd hpre.2.1 rfl
    have hkO : i.keyEnd s ∈ st.O := hpre.2.2.2.2 (by simp [Port.toks])
    have hkd : i.keyed = true := (key_agree_of_keyEnd hX.inv.part hpre.2.1 (.inl hkO)).1
    have hnoOut := not_keyIn_of_out hX.inv.part hpre.2.1 hkO hget (by intro e he; simp [i', Port.after, Isl.fp, Stage.fp] at he) (.inl rfl)
    have hns_key : ∀ a', ¬ SealedEnd st M_st a' (i.keyEnd s) := fun a' hs => by
      unfold Isl.keyEnd at hs
      cases hk : i.kind with
      | key m =>
        rw [hk] at hs
        obtain ⟨B, b, hB, hb, -⟩ := hs
        rw [hKe_eq] at hB; cases hB; exact Finset.notMem_empty b hb
      | «show» =>
        rw [hk] at hs
        obtain ⟨B, b, hB, hb, -⟩ := hs
        rw [hKe_eq] at hB; cases hB; exact Finset.notMem_empty b hb
    have hacc_back : ∀ a' e, e.slot ≠ s → AccEnd (st.take s i .key c f) M_st a' e → AccEnd st M_st a' e :=
      fun a' e hne hacc => accEnd_upd_back hget rfl (fun _ _ => ⟨rfl, rfl⟩)
        (fun x hxO hxne => by
          have hx' : x ∈ (st.O \ Port.toks s i .key ∪ Port.release f .key) ∪ {End.busy s} := hxO
          rcases Finset.mem_union.1 hx' with h1 | h2
          · rcases Finset.mem_union.1 h1 with h3 | h4
            · exact .inl (Finset.mem_sdiff.1 h3).1
            · exact .inr ⟨i, hpre.2.1, by simpa [Isl.fp, Stage.fp, hpre.2.2.1, Port.release] using h4,
                .inl (.top hkO (hns_key a'))⟩
          · rw [Finset.mem_singleton] at h2; subst h2; exact absurd rfl hxne)
        (fun _ h => by simp [i', Port.after, Isl.fp, Stage.fp] at h) hne hacc
    set R' : Finset (Slot × Atom) := R.filter fun q => q.1 ≠ s
    imodintro
    iframe HO HKe
    iexists M_ex, H, R', M_st, d_top, H_top, O_cur, U_top, w_top, D_pers, Fs
    iframe Hex HH Hst HHv HOw HDp
    isplitl []
    · ipureintro
      refine ⟨hp.po_eq,
        fun q hq => by
          have ⟨hqR, hne⟩ := Finset.mem_filter.1 hq
          rw [hget, ite_eq_right hne]; exact hp.r_dom q hqR,
        fun t j hj hop hked a' => by
          rw [hget] at hj; split at hj
          · rename_i ht; subst ht; cases hj; intro hm; exact (Finset.mem_filter.1 hm).2 rfl
          · rename_i hne
            exact fun h => hp.noOpen t j hj hop hked a' (Finset.mem_filter.1 h).1,
        fun t j hj hop hked hnd => by
          rw [hget] at hj; split at hj
          · rename_i ht; subst ht; cases hj; exact hsh
          · exact hp.open_unsealed t j hj hop hked hnd,
        hp.halves_sub, hp.dom_ex, hp.h_alive, hp.hid_sub, hp.hid_spec, hp.w_top_le, hp.prot_alive, hp.dead_factor,
        fun t it ct ft ht hHS e he => by
          rw [hget] at ht; split at ht
          · cases ht; rcases hHS with h | h <;> simp [i', Port.after] at h
          · exact hp.bind_nested t it ct ft ht hHS e he,
        fun t j hj hnr a' haH hnd hle hacc => by
          rw [hget] at hj; split at hj
          · cases hj; simp [i', Port.after, needReadyB] at hnr
          · rename_i hne
            have hke_ne : (j.keyEnd t).slot ≠ s := by unfold Isl.keyEnd; cases j.kind <;> exact hne
            exact (hp.slotInv t j hj hnr a' haH hnd hle (hacc_back {a'} _ hke_ne hacc)).imp_left
              (fun hR => Finset.mem_filter.2 ⟨hR, hne⟩),
        fun u iu hu hnd huh hns K hK hacc => by
          rw [hget] at hu; split at hu
          · rename_i h_eq; subst h_eq; cases hu; exact absurd huh hsh
          · rename_i hne
            exact hp.sealedAtomClaimInv u iu hu hnd huh hns K hK (hacc_back K _ hne hacc),
        ⟨hp.mst.top, fun k t a' hm =>
          storedInv_upd_other hget rfl (storedInv_ne_of_keyed (hp.mst.stored k t a' hm) hpre.2.1 hkd)
            (hp.mst.stored k t a' hm),
          hp.mst.frames_in, hp.mst.frames_out,
          fun t ht => by
            by_cases hts : t = s
            · subst hts; exact ⟨∅, hKe_eq⟩
            · rw [hget, ite_eq_right hts] at ht; exact hp.mst.slot_dom t ht,
          fun t ht => by
            rw [hget] at ht; split at ht
            · cases ht
            · exact hp.mst.slot_none t ht⟩,
        hp.stack,
        fun fr hfr => by
          have hKAcc_back : ∀ a' e, KAccFrom fr.O fr.w_e (st.take s i .key c f) M_st a' e →
              KAccFrom fr.O fr.w_e st M_st a' e := fun a' e h =>
            kAccFrom_upd_back hget rfl (fun _ _ => ⟨rfl, rfl⟩)
              (fun _ hfp => by simp [i', Port.after, Isl.fp, Stage.fp] at hfp) h
          have hnoKeyAcc : ∀ a', ¬ KAccFrom fr.O fr.w_e (st.take s i .key c f) M_st a' (i'.keyEnd s) := fun a' =>
            not_kAccFrom_of_not_loc (fun h => hnePO (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, h⟩))
              (fun v iv hv hfp => hnoOut v ⟨i', by rw [hget, ite_eq_left rfl], iv, hv, hfp⟩)
          exact frameOk_upd_top hget rfl hnoOut
            (fun h => hnePO (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, h⟩))
            (noChain_of_out hX.inv.part hpre.2.1 hkO (fun h => hnePO (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, h⟩)))
            (fun t a' hR hne => Finset.mem_filter.2 ⟨hR, hne⟩)
            (fun _ _ _ => rfl) hKAcc_back hnoKeyAcc
            (fun _ _ => ⟨i, hpre.2.1, rfl⟩) (fun _ _ _ _ => rfl) (hp.frames fr hfr)⟩
    · iapply (readySetInv_upd_ne (Finset.filter_subset _ R) hget rfl fun q hq => (Finset.mem_filter.1 hq).2) $$ HR
  ep_take_other {P_O st s i P c f} hP hX hpre hdisPO hPO := by
    unfold ExState
    iintro ⟨⟨%M_ex, %H, %R, %M_st, %d_top, %H_top, %O_cur, %U_top, %w_top, %D_pers, %Fs, %hp,
      Hex, HH, Hst, HHv, HOw, #HDp, #HR⟩, HEx⟩
    set st' := st.take s i P c f
    set i' : Isl C := { i with stage := Port.after c f P, keyed := Port.keyedAfter i.keyed P }
    have hget : ∀ t, st'.get t = if t = s then some i' else st.get t :=
      St.get_upd hpre.2.1 rfl
    have hnotOpen : i'.stage ≠ .opened := by cases P with | key => exact absurd rfl hP | _ => simp [i', Port.after]
    have hfp_sub : ∀ e ∈ i'.fp, e ∈ i.fp := by
      cases P with
      | key => exact absurd rfl hP
      | view q => intro e he; simpa [i', Port.after, hpre.2.2.1, Isl.fp, Stage.fp] using he
      | claim => intro e he; simp [i', Port.after, Isl.fp, Stage.fp] at he
      | shown => intro e he; simp [i', Port.after, Isl.fp, Stage.fp] at he
      | both => intro e he; simp [i', Port.after, Isl.fp, Stage.fp] at he
    have hkin_sub : ∀ x y, st'.KeyIn x y → st.KeyIn x y := by
      intro x y ⟨ix, hix, iy, hiy, hmem⟩
      have hix' : ∃ ix0, st.get x = some ix0 ∧ ix0.keyEnd x = ix.keyEnd x := by
        rw [hget] at hix; split at hix
        · rename_i h; subst h; cases hix; exact ⟨i, hpre.2.1, rfl⟩
        · exact ⟨ix, hix, rfl⟩
      have hiy' : ∃ iy0, st.get y = some iy0 ∧ ∀ e ∈ iy.fp, e ∈ iy0.fp := by
        rw [hget] at hiy; split at hiy
        · rename_i h; subst h; cases hiy; exact ⟨i, hpre.2.1, hfp_sub⟩
        · exact ⟨iy, hiy, fun _ h => h⟩
      obtain ⟨ix0, hix0, hke⟩ := hix'
      obtain ⟨iy0, hiy0, hfp⟩ := hiy'
      exact ⟨ix0, hix0, iy0, hiy0, hfp _ (hke ▸ hmem)⟩
    have hnr_imp : needReadyB i' = true → needReadyB i = true := by
      cases P with
      | key => exact absurd rfl hP
      | view q =>
        intro h; rw [needReadyB_iff] at h ⊢
        exact ⟨by rw [hpre.2.2.1]; nofun, by rw [hpre.2.2.1]; nofun, h.2.2.1, h.2.2.2⟩
      | claim => intro h; simp [i', Port.after, needReadyB] at h
      | shown => intro h; simp [i', Port.after, needReadyB] at h
      | both => intro h; simp [i', Port.after, needReadyB] at h
    have hinv' := take_inv hX.inv hpre
    icases (portBind_lookup (s := s) hP) $$ [Hst HEx] with ⟨%hPM, Hst⟩
    · isplitl [Hst]
      · iexact Hst
      · cases P <;> iexact HEx
    obtain ⟨hM_cl, hM_sh, hM_bo⟩ := hPM
    have hacc_back : ∀ a' e, (∀ s', e ≠ .busy s') → AccEnd st' M_st a' e → AccEnd st M_st a' e := by
      intro a' e hnb_e hacc
      have hgo : ∀ {x}, AccEnd st' M_st a' x → (∀ s', x ≠ .busy s') → AccEnd st M_st a' x := by
        intro x h
        induction h with
        | @top x hxO hns =>
          intro hnb_x
          have hx' : x ∈ (st.O \ Port.toks s i P ∪ Port.release f P) ∪
              (if Port.keeps P then {End.busy s} else ∅) := hxO
          rcases Finset.mem_union.1 hx' with h1 | h2
          · rcases Finset.mem_union.1 h1 with h3 | h4
            · exact .top (Finset.mem_sdiff.1 h3).1 hns
            · cases P with
              | key => exact absurd rfl hP
              | view q => simp [Port.release] at h4
              | claim =>
                have hcO : End.claim s i.prom ∈ st.O := hpre.2.2.2.2 (by simp [Port.toks])
                have hns_c : ¬ SealedEnd st M_st a' (.claim s i.prom) := fun ⟨B, b, hB, hb, _⟩ => by
                  rw [hM_cl rfl] at hB; cases hB; exact Finset.notMem_empty b hb
                exact .via_claim hpre.2.1 hpre.2.2.2.1 hpre.1
                  (by simpa [Isl.fp, Stage.fp, hpre.2.2.1, Port.release] using h4) (.top hcO hns_c) hns
              | shown =>
                have hkO : i.keyEnd s ∈ st.O := hpre.2.2.2.2 (by simp [Port.toks])
                have hns_k : ¬ SealedEnd st M_st a' (i.keyEnd s) := fun hs => by
                  unfold Isl.keyEnd at hs; rw [hpre.2.2.2.1] at hs
                  obtain ⟨B, b, hB, hb, -⟩ := hs
                  rw [hM_sh rfl] at hB; cases hB; exact Finset.notMem_empty b hb
                exact .via_key hpre.2.1 (by simpa [Isl.fp, Stage.fp, hpre.2.2.1, Port.release] using h4)
                  (.top hkO hns_k) hns
              | both =>
                have hkO : i.keyEnd s ∈ st.O := hpre.2.2.2.2 (by simp [Port.toks])
                have hns_k : ¬ SealedEnd st M_st a' (i.keyEnd s) := fun hs => by
                  unfold Isl.keyEnd at hs
                  cases hk : i.kind <;> rw [hk] at hs <;>
                    (obtain ⟨B, b, hB, hb, -⟩ := hs; rw [(hM_bo rfl).1] at hB; cases hB; exact Finset.notMem_empty b hb)
                exact .via_key hpre.2.1 (by simpa [Isl.fp, Stage.fp, hpre.2.2.1, Port.release] using h4)
                  (.top hkO hns_k) hns
          · split_ifs at h2 with hk
            · rw [Finset.mem_singleton] at h2; exact absurd h2 (hnb_x s)
            · simp at h2
        | @via_key v iv x hv hfp _ hns ih =>
          intro _
          have hnb_v : ∀ s', iv.keyEnd v ≠ .busy s' := fun s' => by unfold Isl.keyEnd; cases iv.kind <;> nofun
          by_cases hvs : v = s
          · subst hvs; rw [hget, ite_eq_left rfl] at hv; cases hv
            exact .via_key hpre.2.1 (hfp_sub _ hfp) (ih hnb_v) hns
          · rw [hget, ite_eq_right hvs] at hv
            exact .via_key hv hfp (ih hnb_v) hns
        | @via_claim v iv x hv hks hd hfp _ hns ih =>
          intro _
          have hnb_v : ∀ s', End.claim v iv.prom ≠ .busy s' := fun _ => by nofun
          by_cases hvs : v = s
          · subst hvs; rw [hget, ite_eq_left rfl] at hv; cases hv
            exact .via_claim hpre.2.1 hks hd (hfp_sub _ hfp) (ih hnb_v) hns
          · rw [hget, ite_eq_right hvs] at hv
            exact .via_claim hv hks hd hfp (ih hnb_v) hns
      exact hgo hacc hnb_e
    have hKAcc_back : ∀ (O_k : Finset (End C)) (w_k : World) a' e,
        KAccFrom O_k w_k st' M_st a' e → KAccFrom O_k w_k st M_st a' e := fun O_k w_k a' e h =>
      kAccFrom_upd_back hget rfl (fun _ _ => ⟨rfl, rfl⟩)
        (fun x hxfp => ⟨fun _ => ⟨i, hpre.2.1, hfp_sub x hxfp, rfl⟩,
          fun hks _ _ => ⟨i, hpre.2.1, hks, hfp_sub x hxfp, rfl⟩⟩) h
    imodintro
    iexists M_ex, H, R, M_st, d_top, H_top, O_cur, U_top, w_top, D_pers, Fs
    iframe Hex HH Hst HHv HOw HDp
    isplitl []
    · ipureintro
      refine ⟨hp.po_eq,
        fun q hq => by
          rw [hget]; split
          · nofun
          · exact hp.r_dom q hq,
        fun t j hj hop hked => by
          rw [hget] at hj; split at hj
          · cases hj; exact absurd hop hnotOpen
          · exact hp.noOpen t j hj hop hked,
        fun t j hj hop hked hnd => by
          rw [hget] at hj; split at hj
          · cases hj; exact absurd hop hnotOpen
          · exact hp.open_unsealed t j hj hop hked hnd,
        hp.halves_sub, hp.dom_ex, hp.h_alive, hp.hid_sub, hp.hid_spec, hp.w_top_le, hp.prot_alive, hp.dead_factor,
        fun t it ct ft ht hHS e he => by
          rw [hget] at ht; split at ht
          · rename_i hts; subst hts; cases ht
            cases P with
            | key => exact absurd rfl hP
            | view q =>
              have ⟨h1, h2⟩ : ct = c ∧ ft = f := by
                rcases hHS with h | h <;> simp [i', Port.after] at h; exact ⟨h.1.symm, h.2.symm⟩
              subst ct ft
              exact hp.bind_nested t i c f hpre.2.1 (.inl hpre.2.2.1) e he
            | claim => rcases hHS with h | h <;> simp [i', Port.after] at h
            | shown => rcases hHS with h | h <;> simp [i', Port.after] at h
            | both => rcases hHS with h | h <;> simp [i', Port.after] at h
          · exact hp.bind_nested t it ct ft ht hHS e he,
        fun t j hj hnr a' haH hnd hle hacc => by
          have hnb_k : ∀ s', j.keyEnd t ≠ .busy s' := fun _ => by unfold Isl.keyEnd; cases j.kind <;> nofun
          rw [hget] at hj; split at hj
          · rename_i ht; subst ht; cases hj
            exact hp.slotInv t i hpre.2.1 (hnr_imp hnr) a' haH hnd hle (hacc_back {a'} _ hnb_k hacc)
          · exact hp.slotInv t j hj hnr a' haH hnd hle (hacc_back {a'} _ hnb_k hacc),
        fun u iu hu hnd huh hns K hK hacc => by
          have hnb_c : ∀ s', End.claim u iu.prom ≠ .busy s' := fun _ => by nofun
          rw [hget] at hu; split at hu
          · rename_i hus; subst hus; cases hu
            exact hp.sealedAtomClaimInv u i hpre.2.1 hnd huh hns K hK (hacc_back K _ hnb_c hacc)
          · exact hp.sealedAtomClaimInv u iu hu hnd huh hns K hK (hacc_back K _ hnb_c hacc),
        ⟨hp.mst.top, fun k t a' hm => by
          have hS := hp.mst.stored k t a' hm
          by_cases hts : t = s
          · subst hts
            obtain ⟨j, hj, hkj, hkd, _⟩ := hS
            rw [hpre.2.1] at hj; cases hj
            have hkd' : i'.keyed = false := by cases P <;> simp [i', Port.keyedAfter, hkd]
            have hdead : dead st.w t.atom := by
              cases P with
              | key => exact absurd rfl hP
              | claim => exact hpre.1
              | both => exact absurd hpre.2.2.2.1 (by rw [hkj]; nofun)
              | shown => exact absurd hpre.2.2.2.1 (by rw [hkj]; nofun)
              | view q =>
                have hi' : st'.get t = some i' := by rw [hget, ite_eq_left rfl]
                rcases reading_entry hinv' hi' rfl with ⟨hsh, -⟩ | ⟨⟨x, hx⟩, -⟩ | ⟨-, hd⟩
                · simp [i', hkj] at hsh
                · obtain ⟨hkt, -⟩ := key_agree_of_keyEnd hinv'.part hi' (.inr ⟨x, hx⟩)
                  rw [hkd'] at hkt; cases hkt
                · exact hd
            exact ⟨i', by rw [hget, ite_eq_left rfl], hkj, hkd', .inl hdead⟩
          · exact storedInv_upd_other hget rfl hts hS,
          hp.mst.frames_in, hp.mst.frames_out,
          fun t ht => by
            by_cases hts : t = s
            · subst hts; exact hp.mst.slot_dom t (by rw [hpre.2.1]; nofun)
            · rw [hget, ite_eq_right hts] at ht; exact hp.mst.slot_dom t ht,
          fun t ht => by
            rw [hget] at ht; split at ht
            · cases ht
            · exact hp.mst.slot_none t ht⟩,
        hp.stack,
        fun fr hfr => by
          obtain ⟨hnb, hcl, hkin, hkR, hkCl, hsupp⟩ := hp.frames fr hfr
          refine ⟨hnb, hcl, fun t j hj hnr hki => ?_,
            fun t j hj hnr hnd a' haH hah hle hkacc => by
              rw [hget] at hj; split at hj
              · rename_i ht; subst ht; cases hj
                exact hkR t i hpre.2.1 (hnr_imp hnr) hnd a' haH hah hle (hKAcc_back fr.O fr.w_e {a'} _ hkacc)
              · exact hkR t j hj hnr hnd a' haH hah hle (hKAcc_back fr.O fr.w_e {a'} _ hkacc),
            fun u iu hu hnd huh hns K hK hkacc => by
              rw [hget] at hu; split at hu
              · rename_i hus; subst hus; cases hu
                exact hkCl u i hpre.2.1 hnd huh hns K hK (hKAcc_back fr.O fr.w_e K _ hkacc)
              · exact hkCl u iu hu hnd huh hns K hK (hKAcc_back fr.O fr.w_e K _ hkacc),
            fun e ⟨K, hkacc⟩ => hsupp e ⟨K, hKAcc_back fr.O fr.w_e K e hkacc⟩⟩
          obtain ⟨r, ir, hstar', hr', hmemr⟩ := hki
          have hkin0 := keyInEndsIn_sub hkin_sub (fun r₀ ir₀ hr₀ hm => by
            rw [hget] at hr₀; split at hr₀
            · rename_i h; subst h; cases hr₀; exact ⟨i, hpre.2.1, hm⟩
            · exact ⟨ir₀, hr₀, hm⟩) ⟨r, ir, hstar', hr', hmemr⟩
          have hr_noOut : ∀ y, ¬ st.KeyIn r y := fun y ⟨ir₀, hir₀, hfp⟩ => by
            have hke_eq : ir₀.keyEnd r = ir.keyEnd r := by
              rw [hget] at hr'; split at hr'
              · rename_i h; subst h; cases hr'; rw [hpre.2.1] at hir₀; cases hir₀; rfl
              · rw [hr'] at hir₀; cases hir₀; rfl
            exact hX.inv.part.disjO _ y (hke_eq ▸ hfp) (hPO (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, hmemr⟩))
          have hget_t0 : ∃ j₀, st.get t = some j₀ ∧ needReadyB j₀ = true := by
            rw [hget] at hj; split at hj
            · rename_i ht; subst ht; cases hj; exact ⟨i, hpre.2.1, hnr_imp hnr⟩
            · exact ⟨j, hj, hnr⟩
          obtain ⟨j₀, hj₀, hnr₀⟩ := hget_t0
          obtain ⟨hlt, hrest⟩ := hkin t j₀ hj₀ hnr₀ hkin0
          refine ⟨hlt, fun hnd a' haH hle => ?_⟩
          rcases hrest hnd a' haH hle with
            hR | hHv | ⟨u, iu, cu, fu, b, htu, _, hu, hHS, hdb, hex⟩ | hprot
          · exact .inl hR
          · exact .inr (.inl hHv)
          · obtain ⟨htu', hur'⟩ := keyInStar_along_unique hX.inv.part hr_noOut hstar' hkin_sub htu
            have hu_hs : ∃ iu', st'.get u = some iu' ∧ Seat.HS iu' cu fu := by
              by_cases hus : u = s
              · subst hus
                rw [hpre.2.1] at hu; cases hu
                cases P with
                | key => exact absurd rfl hP
                | view q =>
                  obtain ⟨h1, h2⟩ := Seat.HS.unique hHS (.inl hpre.2.2.1)
                  exact ⟨i', by rw [hget, ite_eq_left rfl], .inr (by simp [i', Port.after, h1, h2])⟩
                | claim =>
                  have h_in : ∃ z, st'.KeyIn z u := by
                    cases htu' with
                    | refl =>
                      rw [hget, ite_eq_left rfl] at hj
                      have hjeq := Option.some.inj hj
                      rw [← hjeq] at hnr
                      simp [i', Port.after, needReadyB] at hnr
                    | tail _ hzu => exact ⟨_, hzu⟩
                  obtain ⟨z, _, _, iu', hiu', hfp_u⟩ := h_in
                  rw [hget, ite_eq_left rfl] at hiu'; cases hiu'
                  simp [i', Port.after, Isl.fp, Stage.fp] at hfp_u
                | shown =>
                  have h_in : ∃ z, st'.KeyIn z u := by
                    cases htu' with
                    | refl =>
                      rw [hget, ite_eq_left rfl] at hj
                      have hjeq := Option.some.inj hj
                      rw [← hjeq] at hnr
                      simp [i', Port.after, needReadyB] at hnr
                    | tail _ hzu => exact ⟨_, hzu⟩
                  obtain ⟨z, _, _, iu', hiu', hfp_u⟩ := h_in
                  rw [hget, ite_eq_left rfl] at hiu'; cases hiu'
                  simp [i', Port.after, Isl.fp, Stage.fp] at hfp_u
                | both =>
                  have h_in : ∃ z, st'.KeyIn z u := by
                    cases htu' with
                    | refl =>
                      rw [hget, ite_eq_left rfl] at hj
                      have hjeq := Option.some.inj hj
                      rw [← hjeq] at hnr
                      simp [i', Port.after, needReadyB] at hnr
                    | tail _ hzu => exact ⟨_, hzu⟩
                  obtain ⟨z, _, _, iu', hiu', hfp_u⟩ := h_in
                  rw [hget, ite_eq_left rfl] at hiu'; cases hiu'
                  simp [i', Port.after, Isl.fp, Stage.fp] at hfp_u
              · exact ⟨iu, by rw [hget, ite_eq_right hus]; exact hu, hHS⟩
            obtain ⟨iu', hiu', hHS'⟩ := hu_hs
            exact .inr (.inr (.inl ⟨u, iu', cu, fu, b, htu', ⟨r, ir, hur', hr', hmemr⟩, hiu', hHS', hdb, hex⟩))
          · exact .inr (.inr (.inr hprot))⟩
    · have hRM : ReadySetInv (GF := GF) st R ⊢ ReadySetInv (GF := GF) st' R :=
        readySetInv_mono (Finset.Subset.refl R) fun q _ => by
          by_cases hts : q.1 = s
          · unfold ReadyEntry
            rw [hget, ite_eq_left hts, hts, hpre.2.1]
            dsimp only
            cases hnb : needReadyB i' with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Affine.affine
            | true =>
              rw [hnr_imp hnb]; simp only [↓reduceIte]; exact (by rfl)
          · exact readyEntry_congr rfl (by rw [hget, ite_eq_right hts])
      iapply hRM $$ HR
  ep_put_key {P_O L st s i c₀ c' f f' P_in} hX hked hpre hdf'P hPO hbind := by
    unfold ExState
    iintro ⟨⟨%M_ex, %H, %R, %M_st, %d_top, %H_top, %O_cur, %U_top, %w_top, %D_pers, %Fs, %hp,
      Hex, HH, Hst, HHv, HOw, #HDp, #HR⟩, HPin⟩
    icases (extract_storeBind hbind) $$ [Hst HPin] with ⟨%hBind_cf, Hst, HPin⟩
    · iframe
    have hop : i.stage = .opened := by
      rcases hpre.2.1 with ⟨h, -⟩ | ⟨-, ⟨q, hq⟩, -⟩
      · exact h
      · cases hq
    have hal_s : ¬ dead st.w s.atom := hX.inv.part.out_alive s i hpre.1 hop
    have hsh_s : s.atom ∉ st.w.hid := hp.open_unsealed s i hpre.1 hop hked hal_s
    have hsR : ∀ a', (s, a') ∉ R := hp.noOpen s i hpre.1 hop hked
    set i' : Isl C := { i with code := Port.newCode c' i.code (Port.key (C := C)), stage := .stored c' f' }
    have hget : ∀ t, (st.put s i .key c' c' f').get t = if t = s then some i' else st.get t :=
      St.get_upd hpre.1 rfl
    have hfp : ∀ e ∈ i'.fp, e ∈ st.O := fun e he =>
      Finset.mem_of_mem_erase (hpre.2.2.1 (by simpa [i', Port.release, Isl.fp, Stage.fp] using he))
    obtain ⟨hnoOut, hnotO⟩ := not_keyIn_of_open (i' := i') hX.inv.part hpre.1 hop rfl hget hfp
    have hacc_back : ∀ a' e, e ≠ i'.keyEnd s → AccEnd (st.put s i .key c' c' f') M_st a' e → AccEnd st M_st a' e := by
      intro a' e hne hacc
      have hgo : ∀ {x}, AccEnd (st.put s i .key c' c' f') M_st a' x → x ≠ i'.keyEnd s → AccEnd st M_st a' x := by
        intro x h
        induction h with
        | @top x hxO hns =>
          intro hne_x
          have hx' : x ∈ (st.O.erase (.busy s)) \ Port.release f' .key ∪ Port.back (i'.keyEnd s) .key := hxO
          rcases Finset.mem_union.1 hx' with h1 | h2
          · exact .top (Finset.mem_of_mem_erase (Finset.mem_sdiff.1 h1).1) hns
          · simp only [Port.back, Finset.mem_singleton] at h2; exact absurd h2 hne_x
        | @via_key v iv x hv hfp' _ hns ih =>
          intro _
          by_cases hvs : v = s
          · subst hvs; rw [hget, ite_eq_left rfl] at hv; cases hv
            exact .top (hfp x hfp') hns
          · rw [hget, ite_eq_right hvs] at hv
            have hne_v : iv.keyEnd v ≠ i'.keyEnd s := fun eq => hvs (by
              simpa [keyEnd_slot] using congrArg End.slot eq)
            exact .via_key hv hfp' (ih hne_v) hns
        | @via_claim v iv x hv hks hd hfp' _ hns ih =>
          intro _
          by_cases hvs : v = s
          · subst hvs; exact absurd hd hal_s
          · rw [hget, ite_eq_right hvs] at hv
            have hne_v : End.claim v iv.prom ≠ i'.keyEnd s := by unfold Isl.keyEnd; simp [i', hked]
            exact .via_claim hv hks hd hfp' (ih hne_v) hns
      exact hgo hacc hne
    imodintro
    iframe HPin
    iexists M_ex, H, R, M_st, d_top, H_top, O_cur, U_top, w_top, D_pers, Fs
    iframe Hex HH Hst HHv HOw HDp
    isplitl []
    · ipureintro
      refine ⟨hp.po_eq,
        fun q hq => by
          rw [hget]; split
          · nofun
          · exact hp.r_dom q hq,
        fun t j hj hop' hked' => by
          rw [hget] at hj; split at hj
          · cases hj; simp [i'] at hop'
          · exact hp.noOpen t j hj hop' hked',
        fun t j hj hop' hked' hnd => by
          rw [hget] at hj; split at hj
          · cases hj; simp [i'] at hop'
          · exact hp.open_unsealed t j hj hop' hked' hnd,
        hp.halves_sub, hp.dom_ex, hp.h_alive, hp.hid_sub, hp.hid_spec, hp.w_top_le, hp.prot_alive, hp.dead_factor,
        fun t it ct ft ht hHS e he => by
          rw [hget] at ht; split at ht
          · rename_i hts; subst hts; cases ht
            have ⟨h1, h2⟩ : ct = c' ∧ ft = f' := by rcases hHS with h | h <;> simp [i'] at h; exact ⟨h.1.symm, h.2.symm⟩
            subst h1 h2; exact hBind_cf e he
          · exact hp.bind_nested t it ct ft ht hHS e he,
        fun t j hj hnr a' haH hnd hle hacc => by
          rw [hget] at hj; split at hj
          · rename_i hts; subst hts; cases hj
            exact .inr fun hah => hsh_s (st.w.hid_down hle hah)
          · rename_i hne
            have hne_k : j.keyEnd t ≠ i'.keyEnd s := fun eq => hne (by
              simpa [keyEnd_slot] using congrArg End.slot eq)
            exact hp.slotInv t j hj hnr a' haH hnd hle (hacc_back {a'} _ hne_k hacc),
        fun u iu hu hnd huh hns K hK hacc => by
          have hne_c : End.claim u iu.prom ≠ i'.keyEnd s := by unfold Isl.keyEnd; simp [i', hked]
          rw [hget] at hu; split at hu
          · rename_i hus; subst hus; cases hu; exact absurd huh hsh_s
          · exact hp.sealedAtomClaimInv u iu hu hnd huh hns K hK (hacc_back K _ hne_c hacc),
        ⟨hp.mst.top, fun k t a' hm =>
          storedInv_upd_other hget rfl (storedInv_ne_of_kind (hp.mst.stored k t a' hm) hpre.1 (by rw [hked]; nofun))
            (hp.mst.stored k t a' hm),
          hp.mst.frames_in, hp.mst.frames_out,
          fun t ht => by
            by_cases hts : t = s
            · subst hts; exact hp.mst.slot_dom t (by rw [hpre.1]; nofun)
            · rw [hget, ite_eq_right hts] at ht; exact hp.mst.slot_dom t ht,
          fun t ht => by
            rw [hget] at ht; split at ht
            · cases ht
            · exact hp.mst.slot_none t ht⟩,
        hp.stack,
        fun fr hfr => by
          have hfrO : fr.O ⊆ st.O := fun e he => hPO (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, he⟩)
          have hnoKeyAcc : ∀ a', ¬ KAccFrom fr.O fr.w_e (st.put s i .key c' c' f') M_st a' (i'.keyEnd s) := fun a' =>
            not_kAccFrom_of_not_loc (fun h => hnotO (hfrO h))
              (fun v iv hv hfp' => hnoOut v ⟨i', by rw [hget, ite_eq_left rfl], iv, hv, hfp'⟩)
          have hnd_wk : ¬ dead fr.w_e s.atom := fun hd =>
            hal_s (IWorld.dead_mono (le_trans (hp.stack.le_top fr hfr).2.1 hp.w_top_le) hd)
          have hKAcc_back : ∀ a' e, KAccFrom fr.O fr.w_e (st.put s i .key c' c' f') M_st a' e →
              KAccFrom fr.O fr.w_e st M_st a' e := fun a' e h =>
            kAccFrom_upd_back hget rfl (fun _ _ => ⟨rfl, rfl⟩)
              (fun _ _ => ⟨fun hp' => absurd hp' (hnoKeyAcc a'), fun _ hd _ => absurd hd hnd_wk⟩) h
          exact frameOk_upd_top hget rfl hnoOut (fun h => hnotO (hfrO h))
            (noChain_of_open hX.inv.part hpre.1 hop (fun _ he => hfrO he))
            (fun _ _ h _ => h) (fun _ _ _ => rfl) hKAcc_back hnoKeyAcc
            (fun _ _ => ⟨i, hpre.1, rfl⟩) (fun _ _ _ _ => rfl) (hp.frames fr hfr)⟩
    · iapply (readySetInv_upd_ne (Finset.Subset.refl R) hget rfl fun q hq e => hsR q.2 (e ▸ hq)) $$ HR
  ep_unread {P_O L st s i q c f} hX hpre hPO := by
    unfold ExState
    iintro ⟨%M_ex, %H, %R, %M_st, %d_top, %H_top, %O_cur, %U_top, %w_top, %D_pers, %Fs, %hp,
      Hex, HH, Hst, HHv, HOw, #HDp, #HR⟩
    have hread : i.stage = .reading c f := by
      rcases hpre.2.1 with ⟨-, h⟩ | ⟨h, -⟩
      · cases h
      · exact h
    set st' := st.put s i (.view q) c c f
    set i' : Isl C := { i with code := Port.newCode c i.code (Port.view q), stage := .stored c f }
    have hget : ∀ t, st'.get t = if t = s then some i' else st.get t :=
      St.get_upd hpre.1 rfl
    have hnr_eq : needReadyB i' = needReadyB i := by
      simp [i', needReadyB, hread]
    have hfp_eq : i'.fp = i.fp := by simp [i', Isl.fp, Stage.fp, hread]
    have hkin_sub : ∀ x y, st'.KeyIn x y → st.KeyIn x y := by
      intro x y ⟨ix, hix, iy, hiy, hmem⟩
      have hix' : ∃ ix0, st.get x = some ix0 ∧ ix0.keyEnd x = ix.keyEnd x := by
        rw [hget] at hix; split at hix
        · rename_i h; subst h; cases hix; exact ⟨i, hpre.1, rfl⟩
        · exact ⟨ix, hix, rfl⟩
      have hiy' : ∃ iy0, st.get y = some iy0 ∧ iy.fp = iy0.fp := by
        rw [hget] at hiy; split at hiy
        · rename_i h; subst h; cases hiy; exact ⟨i, hpre.1, hfp_eq⟩
        · exact ⟨iy, hiy, rfl⟩
      obtain ⟨ix0, hix0, hke'⟩ := hix'
      obtain ⟨iy0, hiy0, hfp'⟩ := hiy'
      exact ⟨ix0, hix0, iy0, hiy0, hfp' ▸ hke' ▸ hmem⟩
    have hacc_back : ∀ a' e, AccEnd st' M_st a' e → AccEnd st M_st a' e := by
      intro a' e hacc
      induction hacc with
      | top hm hns =>
        have hm' : _ ∈ (st.O.erase (.busy s)) \ ∅ ∪ ∅ := hm
        exact .top (Finset.mem_of_mem_erase (by simpa using hm')) hns
      | @via_key v iv x hv hfp' _ hns ih =>
        by_cases hvs : v = s
        · subst hvs; rw [hget, ite_eq_left rfl] at hv; cases hv
          exact .via_key hpre.1 (hfp_eq ▸ hfp') ih hns
        · rw [hget, ite_eq_right hvs] at hv
          exact .via_key hv hfp' ih hns
      | @via_claim v iv x hv hks hd hfp' _ hns ih =>
        by_cases hvs : v = s
        · subst hvs; rw [hget, ite_eq_left rfl] at hv; cases hv
          exact .via_claim hpre.1 hks hd (hfp_eq ▸ hfp') ih hns
        · rw [hget, ite_eq_right hvs] at hv
          exact .via_claim hv hks hd hfp' ih hns
    have hKAcc_back : ∀ (O_k : Finset (End C)) (w_k : World) a' e,
        KAccFrom O_k w_k st' M_st a' e → KAccFrom O_k w_k st M_st a' e := fun O_k w_k a' e h =>
      kAccFrom_upd_back hget rfl (fun _ _ => ⟨rfl, rfl⟩)
        (fun x hxfp => ⟨fun _ => ⟨i, hpre.1, hfp_eq ▸ hxfp, rfl⟩,
          fun hks _ _ => ⟨i, hpre.1, hks, hfp_eq ▸ hxfp, rfl⟩⟩) h
    imodintro
    iexists M_ex, H, R, M_st, d_top, H_top, O_cur, U_top, w_top, D_pers, Fs
    iframe Hex HH Hst HHv HOw HDp
    isplitl []
    · ipureintro
      refine ⟨hp.po_eq,
        fun q' hq' => by
          rw [hget]; split
          · nofun
          · exact hp.r_dom q' hq',
        fun t j hj hop hked => by
          rw [hget] at hj; split at hj
          · cases hj; simp [i'] at hop
          · exact hp.noOpen t j hj hop hked,
        fun t j hj hop hked hnd => by
          rw [hget] at hj; split at hj
          · cases hj; simp [i'] at hop
          · exact hp.open_unsealed t j hj hop hked hnd,
        hp.halves_sub, hp.dom_ex, hp.h_alive, hp.hid_sub, hp.hid_spec, hp.w_top_le, hp.prot_alive, hp.dead_factor,
        fun t it ct ft ht hHS e he => by
          rw [hget] at ht; split at ht
          · rename_i hts; subst hts; cases ht
            have ⟨h1, h2⟩ : ct = c ∧ ft = f := by rcases hHS with h | h <;> simp [i'] at h; exact ⟨h.1.symm, h.2.symm⟩
            subst ct ft; exact hp.bind_nested t i c f hpre.1 (.inr hread) e he
          · exact hp.bind_nested t it ct ft ht hHS e he,
        fun t j hj hnr a' haH hnd hle hacc => by
          rw [hget] at hj; split at hj
          · rename_i ht; subst ht; cases hj
            exact hp.slotInv t i hpre.1 (hnr_eq ▸ hnr) a' haH hnd hle (hacc_back {a'} _ hacc)
          · exact hp.slotInv t j hj hnr a' haH hnd hle (hacc_back {a'} _ hacc),
        fun u iu hu hnd huh hns K hK hacc => by
          rw [hget] at hu; split at hu
          · rename_i hus; subst hus; cases hu
            exact hp.sealedAtomClaimInv u i hpre.1 hnd huh hns K hK (hacc_back K _ hacc)
          · exact hp.sealedAtomClaimInv u iu hu hnd huh hns K hK (hacc_back K _ hacc),
        ⟨hp.mst.top, fun k t a' hm => by
          have hS := hp.mst.stored k t a' hm
          by_cases hts : t = s
          · subst hts
            obtain ⟨j, hj, hkj, hkd, _⟩ := hS
            rw [hpre.1] at hj; cases hj
            have hdead : dead st.w t.atom := by
              rcases reading_entry hX.inv hpre.1 hread with ⟨hsh, -⟩ | ⟨⟨x, hx⟩, -⟩ | ⟨-, hd⟩
              · rw [hkj] at hsh; cases hsh
              · obtain ⟨hkt, -⟩ := key_agree_of_keyEnd hX.inv.part hpre.1 (.inr ⟨x, hx⟩)
                rw [hkd] at hkt; cases hkt
              · exact hd
            exact ⟨i', by rw [hget, ite_eq_left rfl], hkj, hkd, .inl hdead⟩
          · exact storedInv_upd_other hget rfl hts hS,
          hp.mst.frames_in, hp.mst.frames_out,
          fun t ht => by
            by_cases hts : t = s
            · subst hts; exact hp.mst.slot_dom t (by rw [hpre.1]; nofun)
            · rw [hget, ite_eq_right hts] at ht; exact hp.mst.slot_dom t ht,
          fun t ht => by
            rw [hget] at ht; split at ht
            · cases ht
            · exact hp.mst.slot_none t ht⟩,
        hp.stack,
        fun fr hfr => by
          obtain ⟨hnb, hcl, hkin, hkR, hkCl, hsupp⟩ := hp.frames fr hfr
          refine ⟨hnb, hcl, fun t j hj hnr hki => ?_,
            fun t j hj hnr hnd a' haH hah hle hkacc => by
              rw [hget] at hj; split at hj
              · rename_i ht; subst ht; cases hj
                exact hkR t i hpre.1 (hnr_eq ▸ hnr) hnd a' haH hah hle (hKAcc_back fr.O fr.w_e {a'} _ hkacc)
              · exact hkR t j hj hnr hnd a' haH hah hle (hKAcc_back fr.O fr.w_e {a'} _ hkacc),
            fun u iu hu hnd huh hns K hK hkacc => by
              rw [hget] at hu; split at hu
              · rename_i hus; subst hus; cases hu
                exact hkCl u i hpre.1 hnd huh hns K hK (hKAcc_back fr.O fr.w_e K _ hkacc)
              · exact hkCl u iu hu hnd huh hns K hK (hKAcc_back fr.O fr.w_e K _ hkacc),
            fun e ⟨K, hkacc⟩ => hsupp e ⟨K, hKAcc_back fr.O fr.w_e K e hkacc⟩⟩
          obtain ⟨r, ir, hstar', hr', hmemr⟩ := hki
          have hkin0 := keyInEndsIn_sub hkin_sub (fun r₀ ir₀ hr₀ hm => by
            rw [hget] at hr₀; split at hr₀
            · rename_i h; subst h; cases hr₀; exact ⟨i, hpre.1, hm⟩
            · exact ⟨ir₀, hr₀, hm⟩) ⟨r, ir, hstar', hr', hmemr⟩
          have hr_noOut : ∀ y, ¬ st.KeyIn r y := fun y ⟨ir₀, hir₀, hfp⟩ => by
            have hke_eq : ir₀.keyEnd r = ir.keyEnd r := by
              rw [hget] at hr'; split at hr'
              · rename_i h; subst h; cases hr'; rw [hpre.1] at hir₀; cases hir₀; rfl
              · rw [hr'] at hir₀; cases hir₀; rfl
            exact hX.inv.part.disjO _ y (hke_eq ▸ hfp) (hPO (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, hmemr⟩))
          have hget_t0 : ∃ j₀, st.get t = some j₀ ∧ needReadyB j₀ = true := by
            rw [hget] at hj; split at hj
            · rename_i ht; subst ht; cases hj; exact ⟨i, hpre.1, hnr_eq ▸ hnr⟩
            · exact ⟨j, hj, hnr⟩
          obtain ⟨j₀, hj₀, hnr₀⟩ := hget_t0
          obtain ⟨hlt, hrest⟩ := hkin t j₀ hj₀ hnr₀ hkin0
          refine ⟨hlt, fun hnd a' haH hle => ?_⟩
          rcases hrest hnd a' haH hle with
            hR | hHv | ⟨u, iu, cu, fu, b, htu, _, hu, hHS, hdb, hex⟩ | hprot
          · exact .inl hR
          · exact .inr (.inl hHv)
          · obtain ⟨htu', hur'⟩ := keyInStar_along_unique hX.inv.part hr_noOut hstar' hkin_sub htu
            have hu_hs : ∃ iu', st'.get u = some iu' ∧ Seat.HS iu' cu fu := by
              by_cases hus : u = s
              · subst hus
                rw [hpre.1] at hu; cases hu
                obtain ⟨h1, h2⟩ := Seat.HS.unique hHS (.inr hread)
                exact ⟨i', by rw [hget, ite_eq_left rfl], .inl (by simp [i', h1, h2])⟩
              · exact ⟨iu, by rw [hget, ite_eq_right hus]; exact hu, hHS⟩
            obtain ⟨iu', hiu', hHS'⟩ := hu_hs
            exact .inr (.inr (.inl ⟨u, iu', cu, fu, b, htu', ⟨r, ir, hur', hr', hmemr⟩, hiu', hHS', hdb, hex⟩))
          · exact .inr (.inr (.inr hprot))⟩
    · have hRM : ReadySetInv (GF := GF) st R ⊢ ReadySetInv (GF := GF) st' R :=
        readySetInv_mono (Finset.Subset.refl R) fun q' _ => by
          by_cases hts : q'.1 = s
          · unfold ReadyEntry
            rw [hget, ite_eq_left hts, hts, hpre.1]
            dsimp only
            rw [hnr_eq]
            cases needReadyB i with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact (by rfl)
            | true => simp only [↓reduceIte]; exact (by rfl)
          · exact readyEntry_congr rfl (by rw [hget, ite_eq_right hts])
      iapply hRM $$ HR
  ep_gout {P_O st s i c f} hX hi hsh hst hkO hnePO hPO := by
    unfold ExState
    iintro ⟨⟨%M_ex, %H, %R, %M_st, %d_top, %H_top, %O_cur, %U_top, %w_top, %D_pers, %Fs, %hp,
      Hex, HH, Hst, HHv, HOw, #HDp, #HR⟩, HKe⟩
    icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst HKe with %hKe_eq
    set i' : Isl C := { i with stage := Port.after c f (Port.key (C := C)), keyed := Port.keyedAfter i.keyed (Port.key (C := C)) }
    have hget : ∀ t, (st.take s i .key c f).get t = if t = s then some i' else st.get t :=
      St.get_upd hi rfl
    have hnoOut := not_keyIn_of_out hX.inv.part hi hkO hget (by intro e he; simp [i', Port.after, Isl.fp, Stage.fp] at he) (.inl rfl)
    have hns_key : ∀ a', ¬ SealedEnd st M_st a' (i.keyEnd s) := fun a' hs => by
      unfold Isl.keyEnd at hs; rw [hsh] at hs
      obtain ⟨B, b, hB, hb, -⟩ := hs
      rw [hKe_eq] at hB; cases hB; exact Finset.notMem_empty b hb
    have hacc_back : ∀ a' e, e.slot ≠ s → AccEnd (st.take s i .key c f) M_st a' e → AccEnd st M_st a' e :=
      fun a' e hne hacc => accEnd_upd_back hget rfl (fun _ _ => ⟨rfl, rfl⟩)
        (fun x hxO hxne => by
          have hx' : x ∈ (st.O \ Port.toks s i .key ∪ Port.release f .key) ∪ {End.busy s} := hxO
          rcases Finset.mem_union.1 hx' with h1 | h2
          · rcases Finset.mem_union.1 h1 with h3 | h4
            · exact .inl (Finset.mem_sdiff.1 h3).1
            · exact .inr ⟨i, hi, by simpa [Isl.fp, Stage.fp, hst, Port.release] using h4,
                .inl (.top hkO (hns_key a'))⟩
          · rw [Finset.mem_singleton] at h2; subst h2; exact absurd rfl hxne)
        (fun _ h => by simp [i', Port.after, Isl.fp, Stage.fp] at h) hne hacc
    imodintro
    iframe HKe
    iexists M_ex, H, R, M_st, d_top, H_top, O_cur, U_top, w_top, D_pers, Fs
    iframe Hex HH Hst HHv HOw HDp
    isplitl []
    · ipureintro
      refine ⟨hp.po_eq,
        fun q hq => by
          rw [hget]; split
          · nofun
          · exact hp.r_dom q hq,
        fun t j hj hop hked => by
          rw [hget] at hj; split at hj
          · cases hj; simp [i', hsh] at hked
          · exact hp.noOpen t j hj hop hked,
        fun t j hj hop hked hnd => by
          rw [hget] at hj; split at hj
          · cases hj; simp [i', hsh] at hked
          · exact hp.open_unsealed t j hj hop hked hnd,
        hp.halves_sub, hp.dom_ex, hp.h_alive, hp.hid_sub, hp.hid_spec, hp.w_top_le, hp.prot_alive, hp.dead_factor,
        fun t it ct ft ht hHS e he => by
          rw [hget] at ht; split at ht
          · cases ht; rcases hHS with h | h <;> simp [i', Port.after] at h
          · exact hp.bind_nested t it ct ft ht hHS e he,
        fun t j hj hnr a' haH hnd hle hacc => by
          rw [hget] at hj; split at hj
          · cases hj; simp [i', hsh, needReadyB] at hnr
          · rename_i hne
            have hke_ne : (j.keyEnd t).slot ≠ s := by unfold Isl.keyEnd; cases j.kind <;> exact hne
            exact hp.slotInv t j hj hnr a' haH hnd hle (hacc_back {a'} _ hke_ne hacc),
        fun u iu hu hnd huh hns K hK hacc => by
          rw [hget] at hu; split at hu
          · rename_i hus; subst hus; cases hu
            have hno_cl : ¬ AccEnd (st.take u i .key c f) M_st K (.claim u i'.prom) := by
              intro h'
              have hloc_c : (st.take u i .key c f).Loc (.claim u i'.prom) := by
                cases h' with
                | top hm _ => exact .inl hm
                | via_key hv hfp' _ _ => exact .inr ⟨_, _, hv, hfp'⟩
                | via_claim hv _ _ hfp' _ _ => exact .inr ⟨_, _, hv, hfp'⟩
              -- `.show` island never has a located claim (even after gout: `take_inv`? Simpler: check `st.Loc`!)
              have hloc0 : st.Loc (.claim u i.prom) := by
                rcases hloc_c with hO' | ⟨v, iv, hv, hfp'⟩
                · have hO'' : End.claim u i.prom ∈ (st.O \ Port.toks u i .key ∪ Port.release f .key) ∪ {End.busy u} := hO'
                  rcases Finset.mem_union.1 hO'' with h1 | h2
                  · rcases Finset.mem_union.1 h1 with h3 | h4
                    · exact .inl (Finset.mem_sdiff.1 h3).1
                    · exact .inr ⟨u, i, hi, by simpa [Isl.fp, Stage.fp, hst, Port.release] using h4⟩
                  · simp at h2
                · by_cases hvu : v = u
                  · subst hvu; rw [hget, ite_eq_left rfl] at hv; cases hv; simp [i', Port.after, Isl.fp, Stage.fp] at hfp'
                  · rw [hget, ite_eq_right hvu] at hv; exact .inr ⟨v, iv, hv, hfp'⟩
              obtain ⟨j, hj, -, -, hne_sh⟩ := hX.inv.part.claim_agree u i.prom hloc0
              rw [hi] at hj; cases hj; exact hne_sh hsh
            exact absurd hacc hno_cl
          · rename_i hne
            exact hp.sealedAtomClaimInv u iu hu hnd huh hns K hK (hacc_back K _ hne hacc),
        ⟨hp.mst.top, fun k t a' hm =>
          storedInv_upd_other hget rfl (storedInv_ne_of_kind (hp.mst.stored k t a' hm) hi (by rw [hsh]; nofun))
            (hp.mst.stored k t a' hm),
          hp.mst.frames_in, hp.mst.frames_out,
          fun t ht => by
            by_cases hts : t = s
            · subst hts; exact ⟨∅, hKe_eq⟩
            · rw [hget, ite_eq_right hts] at ht; exact hp.mst.slot_dom t ht,
          fun t ht => by
            rw [hget] at ht; split at ht
            · cases ht
            · exact hp.mst.slot_none t ht⟩,
        hp.stack,
        fun fr hfr => by
          have hKAcc_back : ∀ a' e, KAccFrom fr.O fr.w_e (st.take s i .key c f) M_st a' e →
              KAccFrom fr.O fr.w_e st M_st a' e := fun a' e h =>
            kAccFrom_upd_back hget rfl (fun _ _ => ⟨rfl, rfl⟩)
              (fun _ hfp => by simp [i', Port.after, Isl.fp, Stage.fp] at hfp) h
          have hnoKeyAcc : ∀ a', ¬ KAccFrom fr.O fr.w_e (st.take s i .key c f) M_st a' (i'.keyEnd s) := fun a' =>
            not_kAccFrom_of_not_loc (fun h => hnePO (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, h⟩))
              (fun v iv hv hfp => hnoOut v ⟨i', by rw [hget, ite_eq_left rfl], iv, hv, hfp⟩)
          exact frameOk_upd_top hget rfl hnoOut
            (fun h => hnePO (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, h⟩))
            (noChain_of_out hX.inv.part hi hkO (fun h => hnePO (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, h⟩)))
            (fun _ _ h _ => h) (fun _ _ _ => rfl) hKAcc_back hnoKeyAcc
            (fun _ _ => ⟨i, hi, rfl⟩) (fun _ _ _ _ => rfl) (hp.frames fr hfr)⟩
    · iapply (readySetInv_upd_false hget rfl (by simp [i', hsh, needReadyB])) $$ HR
  ep_gin {P_O st s i c' f' P_in} hX hi hsh hop hf' hfits hdf'P hPO hbind := by
    unfold ExState
    iintro ⟨⟨%M_ex, %H, %R, %M_st, %d_top, %H_top, %O_cur, %U_top, %w_top, %D_pers, %Fs, %hp,
      Hex, HH, Hst, HHv, HOw, #HDp, #HR⟩, HPin⟩
    icases (extract_storeBind hbind) $$ [Hst HPin] with ⟨%hBind_cf, Hst, HPin⟩
    · iframe
    set i' : Isl C := { i with code := Port.newCode c' i.code (Port.key (C := C)), stage := .stored c' f' }
    have hget : ∀ t, (st.put s i .key c' c' f').get t = if t = s then some i' else st.get t :=
      St.get_upd hi rfl
    have hfp : ∀ e ∈ i'.fp, e ∈ st.O := fun e he =>
      Finset.mem_of_mem_erase (hf' (by simpa [i', Isl.fp, Stage.fp] using he))
    obtain ⟨hnoOut, hnotO⟩ := not_keyIn_of_open (i' := i') hX.inv.part hi hop rfl hget hfp
    have hacc_back : ∀ a' e, e ≠ i'.keyEnd s → AccEnd (st.put s i .key c' c' f') M_st a' e → AccEnd st M_st a' e := by
      intro a' e hne hacc
      have hgo : ∀ {x}, AccEnd (st.put s i .key c' c' f') M_st a' x → x ≠ i'.keyEnd s → AccEnd st M_st a' x := by
        intro x h
        induction h with
        | @top x hxO hns =>
          intro hne_x
          have hx' : x ∈ (st.O.erase (.busy s)) \ Port.release f' .key ∪ Port.back (i'.keyEnd s) .key := hxO
          rcases Finset.mem_union.1 hx' with h1 | h2
          · exact .top (Finset.mem_of_mem_erase (Finset.mem_sdiff.1 h1).1) hns
          · simp only [Port.back, Finset.mem_singleton] at h2; exact absurd h2 hne_x
        | @via_key v iv x hv hfp' _ hns ih =>
          intro _
          by_cases hvs : v = s
          · subst hvs; rw [hget, ite_eq_left rfl] at hv; cases hv
            exact .top (hfp x hfp') hns
          · rw [hget, ite_eq_right hvs] at hv
            have hne_v : iv.keyEnd v ≠ i'.keyEnd s := fun eq => hvs (by
              simpa [keyEnd_slot] using congrArg End.slot eq)
            exact .via_key hv hfp' (ih hne_v) hns
        | @via_claim v iv x hv hks hd hfp' _ hns ih =>
          intro _
          by_cases hvs : v = s
          · subst hvs; rw [hget, ite_eq_left rfl] at hv; cases hv; exact absurd hsh hks
          · rw [hget, ite_eq_right hvs] at hv
            have hne_v : End.claim v iv.prom ≠ i'.keyEnd s := by unfold Isl.keyEnd; simp [i', hsh]
            exact .via_claim hv hks hd hfp' (ih hne_v) hns
      exact hgo hacc hne
    imodintro
    iframe HPin
    iexists M_ex, H, R, M_st, d_top, H_top, O_cur, U_top, w_top, D_pers, Fs
    iframe Hex HH Hst HHv HOw HDp
    isplitl []
    · ipureintro
      refine ⟨hp.po_eq,
        fun q hq => by
          rw [hget]; split
          · nofun
          · exact hp.r_dom q hq,
        fun t j hj hop' hked => by
          rw [hget] at hj; split at hj
          · cases hj; simp [i'] at hop'
          · exact hp.noOpen t j hj hop' hked,
        fun t j hj hop' hked hnd => by
          rw [hget] at hj; split at hj
          · cases hj; simp [i'] at hop'
          · exact hp.open_unsealed t j hj hop' hked hnd,
        hp.halves_sub, hp.dom_ex, hp.h_alive, hp.hid_sub, hp.hid_spec, hp.w_top_le, hp.prot_alive, hp.dead_factor,
        fun t it ct ft ht hHS e he => by
          rw [hget] at ht; split at ht
          · rename_i hts; subst hts; cases ht
            have ⟨h1, h2⟩ : ct = c' ∧ ft = f' := by rcases hHS with h | h <;> simp [i'] at h; exact ⟨h.1.symm, h.2.symm⟩
            subst h1 h2; exact hBind_cf e he
          · exact hp.bind_nested t it ct ft ht hHS e he,
        fun t j hj hnr a' haH hnd hle hacc => by
          rw [hget] at hj; split at hj
          · cases hj; simp [i', hsh, needReadyB] at hnr
          · rename_i hne
            have hne_k : j.keyEnd t ≠ i'.keyEnd s := fun eq => hne (by
              simpa [keyEnd_slot] using congrArg End.slot eq)
            exact hp.slotInv t j hj hnr a' haH hnd hle (hacc_back {a'} _ hne_k hacc),
        fun u iu hu hnd huh hns K hK hacc => by
          have hne_c : End.claim u iu.prom ≠ i'.keyEnd s := by unfold Isl.keyEnd; simp [i', hsh]
          rw [hget] at hu; split at hu
          · rename_i hus; subst hus; cases hu
            exact hp.sealedAtomClaimInv u i hi hnd huh hns K hK (hacc_back K _ hne_c hacc)
          · exact hp.sealedAtomClaimInv u iu hu hnd huh hns K hK (hacc_back K _ hne_c hacc),
        ⟨hp.mst.top, fun k t a' hm =>
          storedInv_upd_other hget rfl (storedInv_ne_of_kind (hp.mst.stored k t a' hm) hi (by rw [hsh]; nofun))
            (hp.mst.stored k t a' hm),
          hp.mst.frames_in, hp.mst.frames_out,
          fun t ht => by
            by_cases hts : t = s
            · subst hts; exact hp.mst.slot_dom t (by rw [hi]; nofun)
            · rw [hget, ite_eq_right hts] at ht; exact hp.mst.slot_dom t ht,
          fun t ht => by
            rw [hget] at ht; split at ht
            · cases ht
            · exact hp.mst.slot_none t ht⟩,
        hp.stack,
        fun fr hfr => by
          have hfrO : fr.O ⊆ st.O := fun e he => hPO (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, he⟩)
          have hnoKeyAcc : ∀ a', ¬ KAccFrom fr.O fr.w_e (st.put s i .key c' c' f') M_st a' (i'.keyEnd s) := fun a' =>
            not_kAccFrom_of_not_loc (fun h => hnotO (hfrO h))
              (fun v iv hv hfp' => hnoOut v ⟨i', by rw [hget, ite_eq_left rfl], iv, hv, hfp'⟩)
          have hKAcc_back : ∀ a' e, KAccFrom fr.O fr.w_e (st.put s i .key c' c' f') M_st a' e →
              KAccFrom fr.O fr.w_e st M_st a' e := fun a' e h =>
            kAccFrom_upd_back hget rfl (fun _ _ => ⟨rfl, rfl⟩)
              (fun _ _ => ⟨fun hp' => absurd hp' (hnoKeyAcc a'), fun hks _ _ => absurd hsh hks⟩) h
          exact frameOk_upd_top hget rfl hnoOut (fun h => hnotO (hfrO h))
            (noChain_of_open hX.inv.part hi hop (fun _ he => hfrO he))
            (fun _ _ h _ => h) (fun _ _ _ => rfl) hKAcc_back hnoKeyAcc
            (fun _ _ => ⟨i, hi, rfl⟩) (fun _ _ _ _ => rfl) (hp.frames fr hfr)⟩
    · iapply (readySetInv_upd_false hget rfl (by simp [i', hsh, needReadyB])) $$ HR
  ep_own_mark {P_O L st s i _} _ hsh hX hked hpre hnePO hPO := by
    unfold ExState
    iintro ⟨⟨%M_ex, %H, %R, %M_st, %d_top, %H_top, %O_cur, %U_top, %w_top, %D_pers, %Fs, %hp,
      Hex, HH, Hst, HHv, HOw, #HDp, #HR⟩, HO, HKe⟩
    icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst HKe with %hKe_eq
    set i' : Isl C := { i with kind := .key .own }
    have hget : ∀ t, (st.retag s i .own).get t = if t = s then some i' else st.get t :=
      St.get_upd hpre.1 rfl
    have hnotLoc : ¬ st.Loc (i'.keyEnd s) := by
      intro hloc
      unfold Isl.keyEnd at hloc; simp only [i'] at hloc
      obtain ⟨j, hj, -, hke, -⟩ := hX.inv.part.key_agree s .own i.code i.prom hloc
      rw [hpre.1] at hj; cases hj
      unfold Isl.keyEnd at hke; rw [hked] at hke; cases hke
    have hnoOut := not_keyIn_of_out hX.inv.part hpre.1 hpre.2.1 hget (fun _ h => h) (.inr hnotLoc)
    have hkd : i.keyed = true := (key_agree_of_keyEnd hX.inv.part hpre.1 (.inl hpre.2.1)).1
    have hns_key : ∀ a', ¬ SealedEnd st M_st a' (i.keyEnd s) := fun a' hs => by
      unfold Isl.keyEnd at hs; rw [hked] at hs
      obtain ⟨B, b, hB, hb, -⟩ := hs
      rw [hKe_eq] at hB; cases hB; exact Finset.notMem_empty b hb
    have hacc_back : ∀ a' e, e ≠ i'.keyEnd s → AccEnd (st.retag s i .own) M_st a' e → AccEnd st M_st a' e := by
      intro a' e hne hacc
      have hgo : ∀ {x}, AccEnd (st.retag s i .own) M_st a' x → x ≠ i'.keyEnd s → AccEnd st M_st a' x := by
        intro x h
        induction h with
        | @top x hxO hns =>
          intro hne_x
          have hx' : x ∈ st.O.erase (i.keyEnd s) ∪ {i'.keyEnd s} := hxO
          rcases Finset.mem_union.1 hx' with h1 | h2
          · exact .top (Finset.mem_of_mem_erase h1) hns
          · rw [Finset.mem_singleton] at h2; exact absurd h2 hne_x
        | @via_key v iv x hv hfp' _ hns ih =>
          intro _
          by_cases hvs : v = s
          · subst hvs; rw [hget, ite_eq_left rfl] at hv; cases hv
            exact .via_key hpre.1 hfp' (.top hpre.2.1 (hns_key a')) hns
          · rw [hget, ite_eq_right hvs] at hv
            have hne_v : iv.keyEnd v ≠ i'.keyEnd s := fun eq => hvs (by
              simpa [keyEnd_slot] using congrArg End.slot eq)
            exact .via_key hv hfp' (ih hne_v) hns
        | @via_claim v iv x hv hks hd hfp' _ hns ih =>
          intro _
          have hne_v : End.claim v iv.prom ≠ i'.keyEnd s := by unfold Isl.keyEnd; simp [i']
          by_cases hvs : v = s
          · subst hvs; rw [hget, ite_eq_left rfl] at hv; cases hv
            exact .via_claim hpre.1 (by rw [hked]; nofun) hd hfp' (ih hne_v) hns
          · rw [hget, ite_eq_right hvs] at hv
            exact .via_claim hv hks hd hfp' (ih hne_v) hns
      exact hgo hacc hne
    set R' : Finset (Slot × Atom) := R.filter fun q => q.1 ≠ s
    imodintro
    iframe HO HKe
    iexists M_ex, H, R', M_st, d_top, H_top, O_cur, U_top, w_top, D_pers, Fs
    iframe Hex HH Hst HHv HOw HDp
    isplitl []
    · ipureintro
      refine ⟨hp.po_eq,
        fun q hq => by
          have ⟨hqR, hne⟩ := Finset.mem_filter.1 hq
          rw [hget, ite_eq_right hne]; exact hp.r_dom q hqR,
        fun t j hj hop hked' a' => by
          rw [hget] at hj; split at hj
          · cases hj; simp [i'] at hked'
          · rename_i hne
            exact fun h => hp.noOpen t j hj hop hked' a' (Finset.mem_filter.1 h).1,
        fun t j hj hop hked' hnd => by
          rw [hget] at hj; split at hj
          · cases hj; simp [i'] at hked'
          · exact hp.open_unsealed t j hj hop hked' hnd,
        hp.halves_sub, hp.dom_ex, hp.h_alive, hp.hid_sub, hp.hid_spec, hp.w_top_le, hp.prot_alive, hp.dead_factor,
        fun t it ct ft ht hHS e he => by
          rw [hget] at ht; split at ht
          · rename_i hts; subst hts; cases ht
            exact hp.bind_nested t i ct ft hpre.1 hHS e he
          · exact hp.bind_nested t it ct ft ht hHS e he,
        fun t j hj hnr a' haH hnd hle hacc => by
          rw [hget] at hj; split at hj
          · rename_i hts; subst hts; cases hj
            exact .inr fun hah => hsh (st.w.hid_down hle hah)
          · rename_i hne
            have hne_k : j.keyEnd t ≠ i'.keyEnd s := fun eq => hne (by
              simpa [keyEnd_slot] using congrArg End.slot eq)
            exact (hp.slotInv t j hj hnr a' haH hnd hle (hacc_back {a'} _ hne_k hacc)).imp_left
              (fun hR => Finset.mem_filter.2 ⟨hR, hne⟩),
        fun u iu hu hnd huh hns K hK hacc => by
          have hne_c : End.claim u iu.prom ≠ i'.keyEnd s := by unfold Isl.keyEnd; simp [i']
          rw [hget] at hu; split at hu
          · rename_i hus; subst hus; cases hu; exact absurd huh hsh
          · exact hp.sealedAtomClaimInv u iu hu hnd huh hns K hK (hacc_back K _ hne_c hacc),
        ⟨hp.mst.top, fun k t a' hm =>
          storedInv_upd_other hget rfl (storedInv_ne_of_keyed (hp.mst.stored k t a' hm) hpre.1 hkd)
            (hp.mst.stored k t a' hm),
          hp.mst.frames_in, hp.mst.frames_out,
          fun t ht => by
            by_cases hts : t = s
            · subst hts; exact ⟨∅, hKe_eq⟩
            · rw [hget, ite_eq_right hts] at ht; exact hp.mst.slot_dom t ht,
          fun t ht => by
            rw [hget] at ht; split at ht
            · cases ht
            · exact hp.mst.slot_none t ht⟩,
        hp.stack,
        fun fr hfr => by
          have hfrO : fr.O ⊆ st.O := fun e he => hPO (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, he⟩)
          have hnoKeyAcc : ∀ a', ¬ KAccFrom fr.O fr.w_e (st.retag s i .own) M_st a' (i'.keyEnd s) := fun a' =>
            not_kAccFrom_of_not_loc (fun h => hnotLoc (.inl (hfrO h)))
              (fun v iv hv hfp' => hnoOut v ⟨i', by rw [hget, ite_eq_left rfl], iv, hv, hfp'⟩)
          have hKAcc_back : ∀ a' e, KAccFrom fr.O fr.w_e (st.retag s i .own) M_st a' e →
              KAccFrom fr.O fr.w_e st M_st a' e := fun a' e h =>
            kAccFrom_upd_back hget rfl (fun _ _ => ⟨rfl, rfl⟩)
              (fun x hxfp => ⟨fun hp' => absurd hp' (hnoKeyAcc a'),
                fun _ _ _ => ⟨i, hpre.1, by rw [hked]; nofun, hxfp, rfl⟩⟩) h
          exact frameOk_upd_top hget rfl hnoOut (fun h => hnotLoc (.inl (hfrO h)))
            (noChain_of_out hX.inv.part hpre.1 hpre.2.1 (fun h => hnePO (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, h⟩)))
            (fun t a' hR hne => Finset.mem_filter.2 ⟨hR, hne⟩)
            (fun _ _ _ => rfl) hKAcc_back hnoKeyAcc
            (fun _ _ => ⟨i, hpre.1, rfl⟩) (fun _ _ _ _ => rfl) (hp.frames fr hfr)⟩
    · iapply (readySetInv_upd_ne (Finset.filter_subset _ R) hget rfl fun q hq => (Finset.mem_filter.1 hq).2) $$ HR
  ep_retag_other {P_O L st s i m} hm hX hpre hnePO hPO := by
    unfold ExState
    iintro ⟨%M_ex, %H, %R, %M_st, %d_top, %H_top, %O_cur, %U_top, %w_top, %D_pers, %Fs, %hp,
      Hex, HH, Hst, HHv, HOw, #HDp, #HR⟩
    set i' : Isl C := { i with kind := .key m }
    have hget : ∀ t, (st.retag s i m).get t = if t = s then some i' else st.get t :=
      St.get_upd hpre.1 rfl
    have ⟨hkd, hop⟩ := key_agree_of_keyEnd hX.inv.part hpre.1 (.inl hpre.2.1)
    have hnotLoc : i'.keyEnd s = i.keyEnd s ∨ ¬ st.Loc (i'.keyEnd s) := by
      by_cases hsame : i'.keyEnd s = i.keyEnd s
      · exact .inl hsame
      · refine .inr fun hloc => ?_
        unfold Isl.keyEnd at hloc; simp only [i'] at hloc
        obtain ⟨j, hj, -, hke, -⟩ := hX.inv.part.key_agree s m i.code i.prom hloc
        rw [hpre.1] at hj; cases hj
        exact hsame hke.symm
    have hnoOut := not_keyIn_of_out hX.inv.part hpre.1 hpre.2.1 hget (fun _ h => h) hnotLoc
    have hnoEnd : ∀ fr ∈ Fs, i'.keyEnd s ∉ fr.O := fun fr hfr h => by
      rcases hnotLoc with heq | hnl
      · exact hnePO (heq ▸ hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, h⟩)
      · exact hnl (.inl (hPO (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, h⟩)))
    have hnr_imp : needReadyB i' = true → needReadyB i = true := by
      rcases hm with rfl | ⟨hkown, rfl⟩
      · intro h; simp [i', needReadyB] at h
      · intro h; rw [needReadyB_iff] at h ⊢
        exact ⟨h.1, h.2.1, h.2.2.1, .inr hkown⟩
    have hns_ke_eq : ∀ a', SealedEnd (st.retag s i m) M_st a' (i'.keyEnd s) ↔ SealedEnd st M_st a' (i.keyEnd s) := fun a' => by
      unfold SealedEnd Isl.keyEnd; simp only [i']; cases i.kind <;> exact Iff.rfl
    have hacc_back : ∀ a' e, AccEnd (st.retag s i m) M_st a' e →
        AccEnd st M_st a' (if e = i'.keyEnd s then i.keyEnd s else e) := by
      intro a' e hacc
      induction hacc with
      | @top x hxO hns =>
        split_ifs with hxe
        · subst hxe; exact .top hpre.2.1 fun hs => hns ((hns_ke_eq a').2 hs)
        · have hx' : x ∈ st.O.erase (i.keyEnd s) ∪ {i'.keyEnd s} := hxO
          rcases Finset.mem_union.1 hx' with h1 | h2
          · exact .top (Finset.mem_of_mem_erase h1) hns
          · rw [Finset.mem_singleton] at h2; exact absurd h2 hxe
      | @via_key v iv x hv hfp' _ hns ih =>
        have hxe : x ≠ i'.keyEnd s := fun eq => hnoOut v ⟨i', by rw [hget, ite_eq_left rfl], iv, hv, eq ▸ hfp'⟩
        rw [ite_eq_right hxe]
        by_cases hvs : v = s
        · subst hvs; rw [hget, ite_eq_left rfl] at hv; cases hv
          rw [ite_eq_left rfl] at ih
          exact .via_key hpre.1 hfp' ih hns
        · rw [hget, ite_eq_right hvs] at hv
          have hne_v : iv.keyEnd v ≠ i'.keyEnd s := fun eq => hvs (by
            simpa [keyEnd_slot] using congrArg End.slot eq)
          rw [ite_eq_right hne_v] at ih
          exact .via_key hv hfp' ih hns
      | @via_claim v iv x hv hks hd hfp' _ hns ih =>
        have hxe : x ≠ i'.keyEnd s := fun eq => hnoOut v ⟨i', by rw [hget, ite_eq_left rfl], iv, hv, eq ▸ hfp'⟩
        rw [ite_eq_right hxe]
        have hne_v : End.claim v iv.prom ≠ i'.keyEnd s := by unfold Isl.keyEnd; simp [i']
        rw [ite_eq_right hne_v] at ih
        by_cases hvs : v = s
        · subst hvs; rw [hget, ite_eq_left rfl] at hv; cases hv
          have hne_sh : i.kind ≠ .show := by
            intro hsh; rcases hm with rfl | ⟨hkown, rfl⟩
            · have := hpre.2.2; rw [hsh] at this; exact False.elim this
            · rw [hsh] at hkown; cases hkown
          exact .via_claim hpre.1 hne_sh hd hfp' ih hns
        · rw [hget, ite_eq_right hvs] at hv
          exact .via_claim hv hks hd hfp' ih hns
    imodintro
    iexists M_ex, H, R, M_st, d_top, H_top, O_cur, U_top, w_top, D_pers, Fs
    iframe Hex HH Hst HHv HOw HDp
    isplitl []
    · ipureintro
      refine ⟨hp.po_eq,
        fun q hq => by
          rw [hget]; split
          · nofun
          · exact hp.r_dom q hq,
        fun t j hj hop' hked' => by
          rw [hget] at hj; split at hj
          · cases hj; exact absurd hop' hop
          · exact hp.noOpen t j hj hop' hked',
        fun t j hj hop' hked' hnd => by
          rw [hget] at hj; split at hj
          · cases hj; exact absurd hop' hop
          · exact hp.open_unsealed t j hj hop' hked' hnd,
        hp.halves_sub, hp.dom_ex, hp.h_alive, hp.hid_sub, hp.hid_spec, hp.w_top_le, hp.prot_alive, hp.dead_factor,
        fun t it ct ft ht hHS e he => by
          rw [hget] at ht; split at ht
          · rename_i hts; subst hts; cases ht
            exact hp.bind_nested t i ct ft hpre.1 hHS e he
          · exact hp.bind_nested t it ct ft ht hHS e he,
        fun t j hj hnr a' haH hnd hle hacc => by
          have h0 := hacc_back {a'} _ hacc
          rw [hget] at hj; split at hj
          · rename_i hts; subst hts; cases hj
            rw [ite_eq_left rfl] at h0
            exact hp.slotInv t i hpre.1 (hnr_imp hnr) a' haH hnd hle h0
          · rename_i hne
            have hne_k : j.keyEnd t ≠ i'.keyEnd s := fun eq => hne (by
              simpa [keyEnd_slot] using congrArg End.slot eq)
            rw [ite_eq_right hne_k] at h0
            exact hp.slotInv t j hj hnr a' haH hnd hle h0,
        fun u iu hu hnd huh hns K hK hacc => by
          have h0 := hacc_back K _ hacc
          have hne_c : End.claim u iu.prom ≠ i'.keyEnd s := by unfold Isl.keyEnd; simp [i']
          rw [ite_eq_right hne_c] at h0
          rw [hget] at hu; split at hu
          · rename_i hus; subst hus; cases hu
            exact hp.sealedAtomClaimInv u i hpre.1 hnd huh hns K hK h0
          · exact hp.sealedAtomClaimInv u iu hu hnd huh hns K hK h0,
        ⟨hp.mst.top, fun k t a' hm' =>
          storedInv_upd_other hget rfl (storedInv_ne_of_keyed (hp.mst.stored k t a' hm') hpre.1 hkd)
            (hp.mst.stored k t a' hm'),
          hp.mst.frames_in, hp.mst.frames_out,
          fun t ht => by
            by_cases hts : t = s
            · subst hts; exact hp.mst.slot_dom t (by rw [hpre.1]; nofun)
            · rw [hget, ite_eq_right hts] at ht; exact hp.mst.slot_dom t ht,
          fun t ht => by
            rw [hget] at ht; split at ht
            · cases ht
            · exact hp.mst.slot_none t ht⟩,
        hp.stack,
        fun fr hfr => by
          have hnoKeyAcc : ∀ a', ¬ KAccFrom fr.O fr.w_e (st.retag s i m) M_st a' (i'.keyEnd s) := fun a' =>
            not_kAccFrom_of_not_loc (hnoEnd fr hfr)
              (fun v iv hv hfp' => hnoOut v ⟨i', by rw [hget, ite_eq_left rfl], iv, hv, hfp'⟩)
          have hne_sh : i.kind ≠ .show := by
            intro hsh; rcases hm with rfl | ⟨hkown, rfl⟩
            · have := hpre.2.2; rw [hsh] at this; exact False.elim this
            · rw [hsh] at hkown; cases hkown
          have hKAcc_back : ∀ a' e, KAccFrom fr.O fr.w_e (st.retag s i m) M_st a' e →
              KAccFrom fr.O fr.w_e st M_st a' e := fun a' e h =>
            kAccFrom_upd_back hget rfl (fun _ _ => ⟨rfl, rfl⟩)
              (fun x hxfp => ⟨fun hp' => absurd hp' (hnoKeyAcc a'),
                fun _ _ _ => ⟨i, hpre.1, hne_sh, hxfp, rfl⟩⟩) h
          exact frameOk_upd_top hget rfl hnoOut (hnoEnd fr hfr)
            (noChain_of_out hX.inv.part hpre.1 hpre.2.1 (fun h => hnePO (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, h⟩)))
            (fun _ _ h _ => h) (fun _ _ _ => rfl) hKAcc_back hnoKeyAcc
            (fun _ _ => ⟨i, hpre.1, rfl⟩) (fun _ _ _ _ => rfl) (hp.frames fr hfr)⟩
    · have hRM : ReadySetInv (GF := GF) st R ⊢ ReadySetInv (GF := GF) (st.retag s i m) R :=
        readySetInv_mono (Finset.Subset.refl R) fun q _ => by
          by_cases hts : q.1 = s
          · unfold ReadyEntry
            rw [hget, ite_eq_left hts, hts, hpre.1]
            dsimp only
            rcases hm with rfl | ⟨hkown, rfl⟩
            · simp only [i', needReadyB, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact Affine.affine
            · cases hnb : needReadyB i' with
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Affine.affine
              | true =>
                rw [hnr_imp hnb]; simp only [↓reduceIte]
                unfold HSlotOk
                iintro ⟨%w₀, %Zs, %R₀, %⟨hw₀, hunf, _, hown⟩, #HZs⟩
                iexists w₀, Zs, R₀
                iframe HZs
                ipureintro
                exact ⟨hw₀, hunf, fun _ => (hown hkown).1, fun h => by simp [i'] at h⟩
          · exact readyEntry_congr rfl (by rw [hget, ite_eq_right hts])
      iapply hRM $$ HR
  ep_drop {P_O st s i} hX hpre hnePO _ := by
    unfold ExState
    iintro ⟨%M_ex, %H, %R, %M_st, %d_top, %H_top, %O_cur, %U_top, %w_top, %D_pers, %Fs, %hp,
      Hex, HH, Hst, HHv, HOw, #HDp, #HR⟩
    set i' : Isl C := { i with keyed := false }
    have hget : ∀ t, (st.drop s i).get t = if t = s then some i' else st.get t :=
      St.get_upd hpre.1 rfl
    have hke : i.keyEnd s = .key s .inert i.code i.prom := by simp [Isl.keyEnd, hpre.2.1]
    have hkO : i.keyEnd s ∈ st.O := hke ▸ hpre.2.2
    have ⟨hkd, hop⟩ := key_agree_of_keyEnd hX.inv.part hpre.1 (.inl hkO)
    have hnoOut := not_keyIn_of_out hX.inv.part hpre.1 hkO hget (fun _ h => h) (.inl rfl)
    have hacc_back : ∀ a' e, AccEnd (st.drop s i) M_st a' e → AccEnd st M_st a' e := by
      intro a' e hacc
      induction hacc with
      | top hm hns => exact .top (Finset.mem_of_mem_erase hm) hns
      | @via_key v iv x hv hfp' _ hns ih =>
        by_cases hvs : v = s
        · subst hvs; rw [hget, ite_eq_left rfl] at hv; cases hv; exact .via_key hpre.1 hfp' ih hns
        · rw [hget, ite_eq_right hvs] at hv; exact .via_key hv hfp' ih hns
      | @via_claim v iv x hv hks hd hfp' _ hns ih =>
        by_cases hvs : v = s
        · subst hvs; rw [hget, ite_eq_left rfl] at hv; cases hv; exact .via_claim hpre.1 hks hd hfp' ih hns
        · rw [hget, ite_eq_right hvs] at hv; exact .via_claim hv hks hd hfp' ih hns
    imodintro
    iexists M_ex, H, R, M_st, d_top, H_top, O_cur, U_top, w_top, D_pers, Fs
    iframe Hex HH Hst HHv HOw HDp
    isplitl []
    · ipureintro
      refine ⟨hp.po_eq,
        fun q hq => by
          rw [hget]; split
          · nofun
          · exact hp.r_dom q hq,
        fun t j hj hop' hked' => by
          rw [hget] at hj; split at hj
          · cases hj; exact absurd hop' hop
          · exact hp.noOpen t j hj hop' hked',
        fun t j hj hop' hked' hnd => by
          rw [hget] at hj; split at hj
          · cases hj; exact absurd hop' hop
          · exact hp.open_unsealed t j hj hop' hked' hnd,
        hp.halves_sub, hp.dom_ex, hp.h_alive, hp.hid_sub, hp.hid_spec, hp.w_top_le, hp.prot_alive, hp.dead_factor,
        fun t it ct ft ht hHS e he => by
          rw [hget] at ht; split at ht
          · rename_i hts; subst hts; cases ht; exact hp.bind_nested t i ct ft hpre.1 hHS e he
          · exact hp.bind_nested t it ct ft ht hHS e he,
        fun t j hj hnr a' haH hnd hle hacc => by
          rw [hget] at hj; split at hj
          · cases hj; simp [i', needReadyB] at hnr
          · exact hp.slotInv t j hj hnr a' haH hnd hle (hacc_back {a'} _ hacc),
        fun u iu hu hnd huh hns K hK hacc => by
          rw [hget] at hu; split at hu
          · rename_i hus; subst hus; cases hu
            exact hp.sealedAtomClaimInv u i hpre.1 hnd huh hns K hK (hacc_back K _ hacc)
          · exact hp.sealedAtomClaimInv u iu hu hnd huh hns K hK (hacc_back K _ hacc),
        ⟨hp.mst.top, fun k t a' hm =>
          storedInv_upd_other hget rfl (storedInv_ne_of_keyed (hp.mst.stored k t a' hm) hpre.1 hkd)
            (hp.mst.stored k t a' hm),
          hp.mst.frames_in, hp.mst.frames_out,
          fun t ht => by
            by_cases hts : t = s
            · subst hts; exact hp.mst.slot_dom t (by rw [hpre.1]; nofun)
            · rw [hget, ite_eq_right hts] at ht; exact hp.mst.slot_dom t ht,
          fun t ht => by
            rw [hget] at ht; split at ht
            · cases ht
            · exact hp.mst.slot_none t ht⟩,
        hp.stack,
        fun fr hfr => by
          have hnoKeyAcc : ∀ a', ¬ KAccFrom fr.O fr.w_e (st.drop s i) M_st a' (i'.keyEnd s) := fun a' =>
            not_kAccFrom_of_not_loc (fun h => hnePO (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, h⟩))
              (fun v iv hv hfp' => hnoOut v ⟨i', by rw [hget, ite_eq_left rfl], iv, hv, hfp'⟩)
          have hKAcc_back : ∀ a' e, KAccFrom fr.O fr.w_e (st.drop s i) M_st a' e →
              KAccFrom fr.O fr.w_e st M_st a' e := fun a' e h =>
            kAccFrom_upd_back hget rfl (fun _ _ => ⟨rfl, rfl⟩)
              (fun x hxfp => ⟨fun _ => ⟨i, hpre.1, hxfp, rfl⟩,
                fun hks _ _ => ⟨i, hpre.1, hks, hxfp, rfl⟩⟩) h
          exact frameOk_upd_top hget rfl hnoOut
            (fun h => hnePO (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, h⟩))
            (noChain_of_out hX.inv.part hpre.1 hkO (fun h => hnePO (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, h⟩)))
            (fun _ _ h _ => h) (fun _ _ _ => rfl) hKAcc_back hnoKeyAcc
            (fun _ _ => ⟨i, hpre.1, rfl⟩) (fun _ _ _ _ => rfl) (hp.frames fr hfr)⟩
    · iapply (readySetInv_upd_false hget rfl (by simp [i', needReadyB])) $$ HR
  ep_dropClaim {P_O st s p} _ _ _ _ := by
    unfold ExState
    iintro ⟨%M_ex, %H, %R, %M_st, %d_top, %H_top, %O_cur, %U_top, %w_top, %D_pers, %Fs, %hp,
      Hex, HH, Hst, HHv, HOw, #HDp, #HR⟩
    have hacc_back : ∀ a' e, AccEnd (st.dropClaim s p) M_st a' e → AccEnd st M_st a' e := by
      intro a' e hacc
      induction hacc with
      | top hm hns => exact .top (Finset.mem_of_mem_erase hm) hns
      | via_key hu he _ hns ih => exact .via_key hu he ih hns
      | via_claim hu hk hd he _ hns ih => exact .via_claim hu hk hd he ih hns
    have hKAcc_back : ∀ O_k w_k a' e, KAccFrom O_k w_k (st.dropClaim s p) M_st a' e → KAccFrom O_k w_k st M_st a' e := by
      intro O_k w_k a' e hacc
      induction hacc with
      | top hm hns => exact .top hm hns
      | via_key hu he _ hns ih => exact .via_key hu he ih hns
      | via_claim_old hu hk hd he _ hns ih => exact .via_claim_old hu hk hd he ih hns
    imodintro
    iexists M_ex, H, R, M_st, d_top, H_top, O_cur, U_top, w_top, D_pers, Fs
    have hRS : ReadySetInv (GF := GF) (st.dropClaim s p) R = ReadySetInv (GF := GF) st R := rfl
    rw [hRS]
    iframe Hex HH Hst HHv HOw HDp HR
    ipureintro
    exact ⟨hp.po_eq, hp.r_dom, hp.noOpen, hp.open_unsealed, hp.halves_sub, hp.dom_ex,
      hp.h_alive, hp.hid_sub, hp.hid_spec, hp.w_top_le, hp.prot_alive, hp.dead_factor, hp.bind_nested,
      fun t j hj hnr a' haH hnd hle hacc => hp.slotInv t j hj hnr a' haH hnd hle (hacc_back {a'} _ hacc),
      fun u iu hu hnd huh hns K hK hacc => hp.sealedAtomClaimInv u iu hu hnd huh hns K hK (hacc_back K _ hacc),
      ⟨hp.mst.top, hp.mst.stored, hp.mst.frames_in, hp.mst.frames_out, hp.mst.slot_dom, hp.mst.slot_none⟩,
      hp.stack, fun fr hfr => by
        obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hp.frames fr hfr
        exact ⟨f1, f2, f3,
          fun t j hj hnr hnd a' haH hah hle hk => f4 t j hj hnr hnd a' haH hah hle (hKAcc_back fr.O fr.w_e {a'} _ hk),
          fun u iu hu hnd huh hns K hK hk => f5 u iu hu hnd huh hns K hK (hKAcc_back fr.O fr.w_e K _ hk),
          fun e ⟨K, hk⟩ => f6 e ⟨K, hKAcc_back fr.O fr.w_e K e hk⟩⟩⟩
  ep_dropShow {P_O L st s i} hX hpre hnePO _ := by
    unfold ExState
    iintro ⟨%M_ex, %H, %R, %M_st, %d_top, %H_top, %O_cur, %U_top, %w_top, %D_pers, %Fs, %hp,
      Hex, HH, Hst, HHv, HOw, #HDp, #HR⟩
    set i' : Isl C := { i with keyed := false }
    have hget : ∀ t, (st.dropShow s i).get t = if t = s then some i' else st.get t :=
      St.get_upd hpre.1 rfl
    have hke : i.keyEnd s = .show s i.code := by simp [Isl.keyEnd, hpre.2.1]
    have hkO : i.keyEnd s ∈ st.O := hke ▸ hpre.2.2.1
    have ⟨hkd, hop⟩ := key_agree_of_keyEnd hX.inv.part hpre.1 (.inl hkO)
    have hnoOut := not_keyIn_of_out hX.inv.part hpre.1 hkO hget (fun _ h => h) (.inl rfl)
    have hacc_back : ∀ a' e, AccEnd (st.dropShow s i) M_st a' e → AccEnd st M_st a' e := by
      intro a' e hacc
      induction hacc with
      | top hm hns => exact .top (Finset.mem_of_mem_erase hm) hns
      | @via_key v iv x hv hfp' _ hns ih =>
        by_cases hvs : v = s
        · subst hvs; rw [hget, ite_eq_left rfl] at hv; cases hv; exact .via_key hpre.1 hfp' ih hns
        · rw [hget, ite_eq_right hvs] at hv; exact .via_key hv hfp' ih hns
      | @via_claim v iv x hv hks hd hfp' _ hns ih =>
        by_cases hvs : v = s
        · subst hvs; rw [hget, ite_eq_left rfl] at hv; cases hv; exact .via_claim hpre.1 hks hd hfp' ih hns
        · rw [hget, ite_eq_right hvs] at hv; exact .via_claim hv hks hd hfp' ih hns
    imodintro
    iexists M_ex, H, R, M_st, d_top, H_top, O_cur, U_top, w_top, D_pers, Fs
    iframe Hex HH Hst HHv HOw HDp
    isplitl []
    · ipureintro
      refine ⟨hp.po_eq,
        fun q hq => by
          rw [hget]; split
          · nofun
          · exact hp.r_dom q hq,
        fun t j hj hop' hked' => by
          rw [hget] at hj; split at hj
          · cases hj; exact absurd hop' hop
          · exact hp.noOpen t j hj hop' hked',
        fun t j hj hop' hked' hnd => by
          rw [hget] at hj; split at hj
          · cases hj; exact absurd hop' hop
          · exact hp.open_unsealed t j hj hop' hked' hnd,
        hp.halves_sub, hp.dom_ex, hp.h_alive, hp.hid_sub, hp.hid_spec, hp.w_top_le, hp.prot_alive, hp.dead_factor,
        fun t it ct ft ht hHS e he => by
          rw [hget] at ht; split at ht
          · rename_i hts; subst hts; cases ht; exact hp.bind_nested t i ct ft hpre.1 hHS e he
          · exact hp.bind_nested t it ct ft ht hHS e he,
        fun t j hj hnr a' haH hnd hle hacc => by
          rw [hget] at hj; split at hj
          · cases hj; simp [i', needReadyB] at hnr
          · exact hp.slotInv t j hj hnr a' haH hnd hle (hacc_back {a'} _ hacc),
        fun u iu hu hnd huh hns K hK hacc => by
          rw [hget] at hu; split at hu
          · rename_i hus; subst hus; cases hu
            exact hp.sealedAtomClaimInv u i hpre.1 hnd huh hns K hK (hacc_back K _ hacc)
          · exact hp.sealedAtomClaimInv u iu hu hnd huh hns K hK (hacc_back K _ hacc),
        ⟨hp.mst.top, fun k t a' hm =>
          storedInv_upd_other hget rfl (storedInv_ne_of_keyed (hp.mst.stored k t a' hm) hpre.1 hkd)
            (hp.mst.stored k t a' hm),
          hp.mst.frames_in, hp.mst.frames_out,
          fun t ht => by
            by_cases hts : t = s
            · subst hts; exact hp.mst.slot_dom t (by rw [hpre.1]; nofun)
            · rw [hget, ite_eq_right hts] at ht; exact hp.mst.slot_dom t ht,
          fun t ht => by
            rw [hget] at ht; split at ht
            · cases ht
            · exact hp.mst.slot_none t ht⟩,
        hp.stack,
        fun fr hfr => by
          have hnoKeyAcc : ∀ a', ¬ KAccFrom fr.O fr.w_e (st.dropShow s i) M_st a' (i'.keyEnd s) := fun a' =>
            not_kAccFrom_of_not_loc (fun h => hnePO (hke ▸ hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, h⟩))
              (fun v iv hv hfp' => hnoOut v ⟨i', by rw [hget, ite_eq_left rfl], iv, hv, hfp'⟩)
          have hKAcc_back : ∀ a' e, KAccFrom fr.O fr.w_e (st.dropShow s i) M_st a' e →
              KAccFrom fr.O fr.w_e st M_st a' e := fun a' e h =>
            kAccFrom_upd_back hget rfl (fun _ _ => ⟨rfl, rfl⟩)
              (fun x hxfp => ⟨fun _ => ⟨i, hpre.1, hxfp, rfl⟩,
                fun hks _ _ => ⟨i, hpre.1, hks, hxfp, rfl⟩⟩) h
          exact frameOk_upd_top hget rfl hnoOut
            (fun h => hnePO (hke ▸ hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, h⟩))
            (noChain_of_out hX.inv.part hpre.1 hkO (fun h => hnePO (hke ▸ hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, h⟩)))
            (fun _ _ h _ => h) (fun _ _ _ => rfl) hKAcc_back hnoKeyAcc
            (fun _ _ => ⟨i, hpre.1, rfl⟩) (fun _ _ _ _ => rfl) (hp.frames fr hfr)⟩
    · iapply (readySetInv_upd_false hget rfl (by simp [i', needReadyB])) $$ HR

/-- Ghost-map key in `γ_st` corresponding to an end's binding token (`SlotBind` / `ClaimBind`). -/
private def endKey : End C → Option Nat
  | .key r _ _ _ | .show r _ => some (4 * r.nat + 2)
  | .claim r _ => some (4 * r.nat + 3)
  | .busy _ => none

/-- Per-end binding resource in `γ_st` for `rebind_endList`. -/
private def endBindElem (mb : End C → Finset Atom) (e : End C) : IProp GF :=
  match e with
  | .key s _ _ _ | .show s _ =>
      ghost_map_elem (GF := GF) (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) (4 * s.nat + 2)
        (ExEntry.slotBind (C := C) (mb e))
  | .claim s _ =>
      ghost_map_elem (GF := GF) (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) (4 * s.nat + 3)
        (ExEntry.claimBind (C := C) (mb e))
  | .busy _ => (emp : IProp GF)

/-- Atomically grow every binding in `l` (`mb e ↦ B ∪ mb e`) inside `γ_st`, given pairwise distinct `endKey`s. -/
private theorem rebind_endList (B : Finset Atom) (mb : End C → Finset Atom) :
    ∀ (l : List (End C)) (M_st : NMap (ExEntry C)),
      (∀ e ∈ l, ∀ t, e ≠ .busy t) →
      l.Pairwise (fun e₁ e₂ => endKey e₁ ≠ endKey e₂) →
      ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st ∗
        ([∗list] e ∈ l, endBindElem (GF := GF) mb e) ⊢
      |==> ∃ M_st' : NMap (ExEntry C),
        ⌜(∀ k, (∀ e ∈ l, endKey e ≠ some k) → get? M_st' k = get? M_st k) ∧
         (∀ e ∈ l, match e with
           | .key r _ _ _ | .show r _ =>
               get? M_st (4 * r.nat + 2) = some (.slotBind (mb e)) ∧
               get? M_st' (4 * r.nat + 2) = some (.slotBind (B ∪ mb e))
           | .claim r _ =>
               get? M_st (4 * r.nat + 3) = some (.claimBind (mb e)) ∧
               get? M_st' (4 * r.nat + 3) = some (.claimBind (B ∪ mb e))
           | .busy _ => True)⌝ ∗
        ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st' ∗
        ([∗list] e ∈ l, endBindElem (GF := GF) (fun x => B ∪ mb x) e)
  | [], M_st, _, _ => by
    iintro ⟨Hst, -⟩
    imodintro
    iexists M_st
    iframe Hst
    isplitl []
    · ipureintro; exact ⟨fun _ _ => rfl, fun _ h => by cases h⟩
    · iempintro
  | e :: l, M_st, hnb, hpw => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.1 hpw
    iintro ⟨Hst, Hlist⟩
    icases (BigSepL.bigSepL_cons (Φ := fun _ x => endBindElem (GF := GF) mb x)).1 $$ Hlist with ⟨He, Hrest⟩
    have step_one : ∀ (k : Nat) (v₀ v₁ : ExEntry C), endKey e = some k →
        (match e with
          | .key s _ _ _ | .show s _ => k = 4 * s.nat + 2 ∧ v₀ = .slotBind (mb e) ∧ v₁ = .slotBind (B ∪ mb e)
          | .claim s _ => k = 4 * s.nat + 3 ∧ v₀ = .claimBind (mb e) ∧ v₁ = .claimBind (B ∪ mb e)
          | .busy _ => False) →
        ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st ∗
          ghost_map_elem (GF := GF) (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) k v₀ ∗
          ([∗list] x ∈ l, endBindElem (GF := GF) mb x) ⊢
        |==> ∃ M_st' : NMap (ExEntry C),
          ⌜(∀ k', (∀ x ∈ e :: l, endKey x ≠ some k') → get? M_st' k' = get? M_st k') ∧
           (∀ x ∈ e :: l, match x with
             | .key r _ _ _ | .show r _ =>
                 get? M_st (4 * r.nat + 2) = some (.slotBind (mb x)) ∧
                 get? M_st' (4 * r.nat + 2) = some (.slotBind (B ∪ mb x))
             | .claim r _ =>
                 get? M_st (4 * r.nat + 3) = some (.claimBind (mb x)) ∧
                 get? M_st' (4 * r.nat + 3) = some (.claimBind (B ∪ mb x))
             | .busy _ => True)⌝ ∗
          ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st' ∗
          ghost_map_elem (GF := GF) (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) k v₁ ∗
          ([∗list] x ∈ l, endBindElem (GF := GF) (fun y => B ∪ mb y) x) := by
      intro k v₀ v₁ hke hspec
      iintro ⟨Hst, He0, Hrest⟩
      icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst He0 with %hget0
      imod (ghost_map_update (GF := GF) (K := Nat) (V := ExEntry C) (H := NMap) v₁) $$ Hst He0 with ⟨Hst, He1⟩
      imod (rebind_endList B mb l (insert M_st k v₁)
        (fun x hx => hnb x (List.mem_cons_of_mem _ hx)) htail) $$ [Hst Hrest] with ⟨%M_st', %hrec, Hst, Hrest'⟩
      · iframe Hst Hrest
      obtain ⟨hunch, hupd⟩ := hrec
      have hk_ne_l : ∀ x ∈ l, endKey x ≠ some k := fun x hx eq => hhead x hx (hke.trans eq.symm)
      imodintro
      iexists M_st'
      iframe Hst He1 Hrest'
      ipureintro
      refine ⟨fun k' hk' => ?_, fun x hx => ?_⟩
      · rw [hunch k' fun y hy => hk' y (List.mem_cons_of_mem _ hy)]
        have hkk' : k ≠ k' := fun eq => hk' e List.mem_cons_self (eq ▸ hke)
        rw [LawfulPartialMap.get?_insert, ite_eq_right hkk']
      · rcases List.mem_cons.1 hx with rfl | hx'
        · have hget_k' : get? M_st' k = some v₁ := by
            rw [hunch k hk_ne_l, LawfulPartialMap.get?_insert, ite_eq_left rfl]
          cases x with
          | key r _ _ _ => obtain ⟨rfl, rfl, rfl⟩ := hspec; exact ⟨hget0, hget_k'⟩
          | «show» r _ => obtain ⟨rfl, rfl, rfl⟩ := hspec; exact ⟨hget0, hget_k'⟩
          | claim r _ => obtain ⟨rfl, rfl, rfl⟩ := hspec; exact ⟨hget0, hget_k'⟩
          | busy _ => exact False.elim hspec
        · have hx_res := hupd x hx'
          have hne_x : endKey x ≠ some k := hk_ne_l x hx'
          cases x with
          | key r _ _ _ =>
            have hne_k : k ≠ 4 * r.nat + 2 := fun eq => hne_x (by simp [endKey, eq])
            dsimp only at hx_res ⊢; rw [LawfulPartialMap.get?_insert, ite_eq_right hne_k] at hx_res; exact hx_res
          | «show» r _ =>
            have hne_k : k ≠ 4 * r.nat + 2 := fun eq => hne_x (by simp [endKey, eq])
            dsimp only at hx_res ⊢; rw [LawfulPartialMap.get?_insert, ite_eq_right hne_k] at hx_res; exact hx_res
          | claim r _ =>
            have hne_k : k ≠ 4 * r.nat + 3 := fun eq => hne_x (by simp [endKey, eq])
            dsimp only at hx_res ⊢; rw [LawfulPartialMap.get?_insert, ite_eq_right hne_k] at hx_res; exact hx_res
          | busy _ => trivial
    cases e with
    | key r m c p =>
      imod (step_one (4 * r.nat + 2) (.slotBind (mb (.key r m c p))) (.slotBind (B ∪ mb (.key r m c p))) rfl ⟨rfl, rfl, rfl⟩)
        $$ [Hst He Hrest] with ⟨%M_st', %hres, Hst, He', Hrest'⟩
      · iframe Hst Hrest; unfold endBindElem; iexact He
      imodintro; iexists M_st'; iframe Hst
      isplitl []; · ipureintro; exact hres
      iapply (BigSepL.bigSepL_cons (Φ := fun _ x => endBindElem (GF := GF) (fun y => B ∪ mb y) x)).2
      iframe Hrest'; unfold endBindElem; iexact He'
    | «show» r c =>
      imod (step_one (4 * r.nat + 2) (.slotBind (mb (.show r c))) (.slotBind (B ∪ mb (.show r c))) rfl ⟨rfl, rfl, rfl⟩)
        $$ [Hst He Hrest] with ⟨%M_st', %hres, Hst, He', Hrest'⟩
      · iframe Hst Hrest; unfold endBindElem; iexact He
      imodintro; iexists M_st'; iframe Hst
      isplitl []; · ipureintro; exact hres
      iapply (BigSepL.bigSepL_cons (Φ := fun _ x => endBindElem (GF := GF) (fun y => B ∪ mb y) x)).2
      iframe Hrest'; unfold endBindElem; iexact He'
    | claim r p =>
      imod (step_one (4 * r.nat + 3) (.claimBind (mb (.claim r p))) (.claimBind (B ∪ mb (.claim r p))) rfl ⟨rfl, rfl, rfl⟩)
        $$ [Hst He Hrest] with ⟨%M_st', %hres, Hst, He', Hrest'⟩
      · iframe Hst Hrest; unfold endBindElem; iexact He
      imodintro; iexists M_st'; iframe Hst
      isplitl []; · ipureintro; exact hres
      iapply (BigSepL.bigSepL_cons (Φ := fun _ x => endBindElem (GF := GF) (fun y => B ∪ mb y) x)).2
      iframe Hrest'; unfold endBindElem; iexact He'
    | busy t => exact absurd rfl (hnb (.busy t) List.mem_cons_self t)

/-- Atomic dead-end `take` (at `.claim` or `.shown`) with arbitrary existential-enclosure binding `B`,
    simultaneously growing every released end's binding in `f` from `mb e` to `B ∪ mb e` so `ExState`
    (`slotInv`, `sealedAtomClaimInv`, `BindNested`, `FrameOk`) is preserved unconditionally. -/
theorem ep_take_rebind {P_O : Finset (End C)} {st : St World C} {s : Slot} {i : Isl C} {P : Port C}
    {c : C} {f : Finset (End C)} {B : Finset Atom} {mb : End C → Finset Atom}
    (hP : P = .claim ∨ P = .shown) (hX : InvXR st) (hpre : st.TakePre s i P c f)
    (hPO : P_O ⊆ st.O) :
    letI : IslandsI.IslandsExTok GF := instIslandsExTokEx (C := C)
    ExState (GF := GF) P_O st ∗
      (if P = .claim then IslandsI.IslandsExTok.ClaimBind s B else IslandsI.IslandsExTok.SlotBind s B) ∗
      IslandsI.EndBinds (GF := GF) f mb ⊢
    |==> (ExState (GF := GF) P_O (st.take s i P c f) ∗
      IslandsI.EndBinds (GF := GF) f (fun e => B ∪ mb e)) := by
  let _ : IslandsI.IslandsExTok GF := instIslandsExTokEx (C := C)
  unfold ExState IslandsI.EndBinds
  iintro ⟨⟨%M_ex, %H, %R, %M_st, %d_top, %H_top, %O_cur, %U_top, %w_top, %D_pers, %Fs, %hp,
    Hex, HH, Hst, HHv, HOw, #HDp, #HR⟩, Htok, Hbinds⟩
  set st' := st.take s i P c f
  set i' : Isl C := { i with stage := Port.after c f P, keyed := Port.keyedAfter i.keyed P }
  have hget : ∀ t, st'.get t = if t = s then some i' else st.get t := St.get_upd hpre.2.1 rfl
  have hgone : i'.stage = .gone := by rcases hP with rfl | rfl <;> simp [i', Port.after]
  have hfp_empty : i'.fp = ∅ := by simp [Isl.fp, Stage.fp, hgone]
  have hdd : dead st.w s.atom := by rcases hP with rfl | rfl <;> exact hpre.1
  have hst_i : i.stage = .stored c f := by rcases hP with rfl | rfl <;> exact hpre.2.2.1
  have hifp : i.fp = f := by simp [Isl.fp, Stage.fp, hst_i]
  have hfits : Codes.fits (W := World) c f := (hX.inv.bound s i c f hpre.2.1 (.inl hst_i)).2
  have hnb_f : ∀ e ∈ f, ∀ t, e ≠ .busy t := fun e he t hbt => Laws.fits_nobusy t hfits (hbt ▸ he)
  -- Look up `B` on the consumed token `s`
  have hTokLookup : ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st ∗
      (if P = .claim then IslandsI.IslandsExTok.ClaimBind (GF := GF) s B
       else IslandsI.IslandsExTok.SlotBind (GF := GF) s B) ⊢
      ⌜(P = .claim → get? M_st (4 * s.nat + 3) = some (.claimBind B)) ∧
       (P = .shown → get? M_st (4 * s.nat + 2) = some (.slotBind B))⌝ ∗
      ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st := by
    rcases hP with rfl | rfl
    · simp only [↓reduceIte]
      iintro ⟨Hst, Hcb⟩
      icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst Hcb with %hm
      iframe Hst; ipureintro; exact ⟨fun _ => hm, by nofun⟩
    · simp only [reduceCtorEq, ↓reduceIte]
      iintro ⟨Hst, Hsb⟩
      icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst Hsb with %hm
      iframe Hst; ipureintro; exact ⟨by nofun, fun _ => hm⟩
  icases hTokLookup $$ [Hst Htok] with ⟨%hB_get, Hst⟩
  · iframe Hst Htok
  obtain ⟨hB_cl, hB_sh⟩ := hB_get
  -- Pairwise distinct `endKey`s in `f.toList`
  have hpw : f.toList.Pairwise fun e₁ e₂ => endKey e₁ ≠ endKey e₂ := by
    refine f.nodup_toList.imp_of_mem fun {e₁ e₂} h1 h2 hne heq => hne ?_
    have hm1 : e₁ ∈ i.fp := hifp ▸ Finset.mem_toList.1 h1
    have hm2 : e₂ ∈ i.fp := hifp ▸ Finset.mem_toList.1 h2
    cases e₁ with
    | key r₁ m₁ c₁ p₁ =>
      cases e₂ with
      | key r₂ m₂ c₂ p₂ =>
        simp only [endKey, Option.some.injEq] at heq
        have hr : r₁ = r₂ := Slot.nat_inj.1 (by omega)
        subst hr
        obtain ⟨j₁, hj₁, -, hk₁, -⟩ := hX.inv.part.key_agree r₁ m₁ c₁ p₁ (.inr ⟨s, i, hpre.2.1, hm1⟩)
        obtain ⟨j₂, hj₂, -, hk₂, -⟩ := hX.inv.part.key_agree r₁ m₂ c₂ p₂ (.inr ⟨s, i, hpre.2.1, hm2⟩)
        rw [hj₁] at hj₂; cases hj₂; exact hk₁.symm.trans hk₂
      | «show» r₂ c₂ =>
        simp only [endKey, Option.some.injEq] at heq
        have hr : r₁ = r₂ := Slot.nat_inj.1 (by omega)
        subst hr
        obtain ⟨j₁, hj₁, -, hk₁, -⟩ := hX.inv.part.key_agree r₁ m₁ c₁ p₁ (.inr ⟨s, i, hpre.2.1, hm1⟩)
        obtain ⟨j₂, hj₂, -, hk₂, -⟩ := hX.inv.part.show_agree r₁ c₂ (.inr ⟨s, i, hpre.2.1, hm2⟩)
        rw [hj₁] at hj₂; cases hj₂; exact hk₁.symm.trans hk₂
      | claim r₂ _ => simp only [endKey, Option.some.injEq] at heq; omega
      | busy _ => simp only [endKey] at heq; cases heq
    | «show» r₁ c₁ =>
      cases e₂ with
      | key r₂ m₂ c₂ p₂ =>
        simp only [endKey, Option.some.injEq] at heq
        have hr : r₁ = r₂ := Slot.nat_inj.1 (by omega)
        subst hr
        obtain ⟨j₁, hj₁, -, hk₁, -⟩ := hX.inv.part.show_agree r₁ c₁ (.inr ⟨s, i, hpre.2.1, hm1⟩)
        obtain ⟨j₂, hj₂, -, hk₂, -⟩ := hX.inv.part.key_agree r₁ m₂ c₂ p₂ (.inr ⟨s, i, hpre.2.1, hm2⟩)
        rw [hj₁] at hj₂; cases hj₂; exact hk₁.symm.trans hk₂
      | «show» r₂ c₂ =>
        simp only [endKey, Option.some.injEq] at heq
        have hr : r₁ = r₂ := Slot.nat_inj.1 (by omega)
        subst hr
        obtain ⟨j₁, hj₁, -, hk₁, -⟩ := hX.inv.part.show_agree r₁ c₁ (.inr ⟨s, i, hpre.2.1, hm1⟩)
        obtain ⟨j₂, hj₂, -, hk₂, -⟩ := hX.inv.part.show_agree r₁ c₂ (.inr ⟨s, i, hpre.2.1, hm2⟩)
        rw [hj₁] at hj₂; cases hj₂; exact hk₁.symm.trans hk₂
      | claim r₂ _ => simp only [endKey, Option.some.injEq] at heq; omega
      | busy _ => simp only [endKey] at heq; cases heq
    | claim r₁ p₁ =>
      cases e₂ with
      | key r₂ _ _ _ => simp only [endKey, Option.some.injEq] at heq; omega
      | «show» r₂ _ => simp only [endKey, Option.some.injEq] at heq; omega
      | claim r₂ p₂ =>
        simp only [endKey, Option.some.injEq] at heq
        have hr : r₁ = r₂ := Slot.nat_inj.1 (by omega)
        subst hr
        obtain ⟨j₁, hj₁, hp₁, -⟩ := hX.inv.part.claim_agree r₁ p₁ (.inr ⟨s, i, hpre.2.1, hm1⟩)
        obtain ⟨j₂, hj₂, hp₂, -⟩ := hX.inv.part.claim_agree r₁ p₂ (.inr ⟨s, i, hpre.2.1, hm2⟩)
        rw [hj₁] at hj₂; cases hj₂; rw [← hp₁, hp₂]
      | busy _ => simp only [endKey] at heq; cases heq
    | busy t => exact absurd rfl (hnb_f _ (Finset.mem_toList.1 h1) t)
  -- Atomically rebind all ends in `f.toList` from `mb e` to `B ∪ mb e`
  have hB_un : ([∗list] e ∈ f.toList, IslandsI.endBindAtom (GF := GF) e (mb e)) ⊢
      ([∗list] e ∈ f.toList, endBindElem (GF := GF) mb e) :=
    bigSepL_mono_mem fun e _ => by cases e <;> exact .rfl
  icases hB_un $$ Hbinds with Hbinds
  imod (rebind_endList B mb f.toList M_st (fun e he => hnb_f e (Finset.mem_toList.1 he)) hpw) $$
    [Hst Hbinds] with ⟨%M_st', %hReb, Hst, Hbinds'⟩
  · iframe Hst Hbinds
  obtain ⟨hM_unch, hM_upd⟩ := hReb
  -- `M_st'` agrees with `M_st` on all keys not matching any `e ∈ f` (in particular all `k % 4 ∈ {0, 1}`)
  have hM_mod : ∀ k, (k % 4 = 0 ∨ k % 4 = 1) → get? M_st' k = get? M_st k := fun k hk =>
    hM_unch k fun e _ hek => by
      cases e with
      | key r _ _ _ => simp only [endKey, Option.some.injEq] at hek; omega
      | «show» r _ => simp only [endKey, Option.some.injEq] at hek; omega
      | claim r _ => simp only [endKey, Option.some.injEq] at hek; omega
      | busy _ => simp only [endKey] at hek; cases hek
  -- Any end in `st.O` or in `iu.fp` for `u ≠ s` has its `endKey` untouched by `M_st'`!
  have hM_ne_of_O : ∀ e' ∈ st.O, ∀ k, endKey e' = some k → ∀ e ∈ f.toList, endKey e ≠ some k := by
    intro e' he'O k hke' e he_l hke
    have he_fp : e ∈ i.fp := hifp ▸ Finset.mem_toList.1 he_l
    cases e' with
    | key r' m' c' p' =>
      simp only [endKey, Option.some.injEq] at hke'; subst hke'
      cases e with
      | key r m c₁ p₁ =>
        simp only [endKey, Option.some.injEq] at hke
        have hr : r = r' := Slot.nat_inj.1 (by omega); subst hr
        obtain ⟨j₁, hj₁, -, hk₁, -⟩ := hX.inv.part.key_agree r m' c' p' (.inl he'O)
        obtain ⟨j₂, hj₂, -, hk₂, -⟩ := hX.inv.part.key_agree r m c₁ p₁ (.inr ⟨s, i, hpre.2.1, he_fp⟩)
        rw [hj₁] at hj₂; cases hj₂
        exact hX.inv.part.disjO _ s ⟨i, hpre.2.1, (hk₂.symm.trans hk₁) ▸ he_fp⟩ he'O
      | «show» r c₁ =>
        simp only [endKey, Option.some.injEq] at hke
        have hr : r = r' := Slot.nat_inj.1 (by omega); subst hr
        obtain ⟨j₁, hj₁, -, hk₁, -⟩ := hX.inv.part.key_agree r m' c' p' (.inl he'O)
        obtain ⟨j₂, hj₂, -, hk₂, -⟩ := hX.inv.part.show_agree r c₁ (.inr ⟨s, i, hpre.2.1, he_fp⟩)
        rw [hj₁] at hj₂; cases hj₂
        exact hX.inv.part.disjO _ s ⟨i, hpre.2.1, (hk₂.symm.trans hk₁) ▸ he_fp⟩ he'O
      | claim r _ => simp only [endKey, Option.some.injEq] at hke; omega
      | busy _ => simp only [endKey] at hke; cases hke
    | «show» r' c' =>
      simp only [endKey, Option.some.injEq] at hke'; subst hke'
      cases e with
      | key r m c₁ p₁ =>
        simp only [endKey, Option.some.injEq] at hke
        have hr : r = r' := Slot.nat_inj.1 (by omega); subst hr
        obtain ⟨j₁, hj₁, -, hk₁, -⟩ := hX.inv.part.show_agree r c' (.inl he'O)
        obtain ⟨j₂, hj₂, -, hk₂, -⟩ := hX.inv.part.key_agree r m c₁ p₁ (.inr ⟨s, i, hpre.2.1, he_fp⟩)
        rw [hj₁] at hj₂; cases hj₂
        exact hX.inv.part.disjO _ s ⟨i, hpre.2.1, (hk₂.symm.trans hk₁) ▸ he_fp⟩ he'O
      | «show» r c₁ =>
        simp only [endKey, Option.some.injEq] at hke
        have hr : r = r' := Slot.nat_inj.1 (by omega); subst hr
        obtain ⟨j₁, hj₁, -, hk₁, -⟩ := hX.inv.part.show_agree r c' (.inl he'O)
        obtain ⟨j₂, hj₂, -, hk₂, -⟩ := hX.inv.part.show_agree r c₁ (.inr ⟨s, i, hpre.2.1, he_fp⟩)
        rw [hj₁] at hj₂; cases hj₂
        exact hX.inv.part.disjO _ s ⟨i, hpre.2.1, (hk₂.symm.trans hk₁) ▸ he_fp⟩ he'O
      | claim r _ => simp only [endKey, Option.some.injEq] at hke; omega
      | busy _ => simp only [endKey] at hke; cases hke
    | claim r' p' =>
      simp only [endKey, Option.some.injEq] at hke'; subst hke'
      cases e with
      | key r _ _ _ => simp only [endKey, Option.some.injEq] at hke; omega
      | «show» r _ => simp only [endKey, Option.some.injEq] at hke; omega
      | claim r p₁ =>
        simp only [endKey, Option.some.injEq] at hke
        have hr : r = r' := Slot.nat_inj.1 (by omega); subst hr
        obtain ⟨j₁, hj₁, hp₁, -⟩ := hX.inv.part.claim_agree r p' (.inl he'O)
        obtain ⟨j₂, hj₂, hp₂, -⟩ := hX.inv.part.claim_agree r p₁ (.inr ⟨s, i, hpre.2.1, he_fp⟩)
        rw [hj₁] at hj₂; cases hj₂
        have hp_eq : p₁ = p' := hp₂.symm.trans hp₁
        exact hX.inv.part.disjO _ s ⟨i, hpre.2.1, hp_eq ▸ he_fp⟩ he'O
      | busy _ => simp only [endKey] at hke; cases hke
    | busy _ => simp only [endKey] at hke'; cases hke'
  have hM_ne_of_fp : ∀ u iu, u ≠ s → st.get u = some iu → ∀ e' ∈ iu.fp, ∀ k, endKey e' = some k →
      ∀ e ∈ f.toList, endKey e ≠ some k := by
    intro u iu hus hu e' he'fp k hke' e he_l hke
    have he_fp : e ∈ i.fp := hifp ▸ Finset.mem_toList.1 he_l
    cases e' with
    | key r' m' c' p' =>
      simp only [endKey, Option.some.injEq] at hke'; subst hke'
      cases e with
      | key r m c₁ p₁ =>
        simp only [endKey, Option.some.injEq] at hke
        have hr : r = r' := Slot.nat_inj.1 (by omega); subst hr
        obtain ⟨j₁, hj₁, -, hk₁, -⟩ := hX.inv.part.key_agree r m' c' p' (.inr ⟨u, iu, hu, he'fp⟩)
        obtain ⟨j₂, hj₂, -, hk₂, -⟩ := hX.inv.part.key_agree r m c₁ p₁ (.inr ⟨s, i, hpre.2.1, he_fp⟩)
        rw [hj₁] at hj₂; cases hj₂
        exact hus (hX.inv.part.disjF _ u s ⟨iu, hu, he'fp⟩ ⟨i, hpre.2.1, (hk₂.symm.trans hk₁) ▸ he_fp⟩)
      | «show» r c₁ =>
        simp only [endKey, Option.some.injEq] at hke
        have hr : r = r' := Slot.nat_inj.1 (by omega); subst hr
        obtain ⟨j₁, hj₁, -, hk₁, -⟩ := hX.inv.part.key_agree r m' c' p' (.inr ⟨u, iu, hu, he'fp⟩)
        obtain ⟨j₂, hj₂, -, hk₂, -⟩ := hX.inv.part.show_agree r c₁ (.inr ⟨s, i, hpre.2.1, he_fp⟩)
        rw [hj₁] at hj₂; cases hj₂
        exact hus (hX.inv.part.disjF _ u s ⟨iu, hu, he'fp⟩ ⟨i, hpre.2.1, (hk₂.symm.trans hk₁) ▸ he_fp⟩)
      | claim r _ => simp only [endKey, Option.some.injEq] at hke; omega
      | busy _ => simp only [endKey] at hke; cases hke
    | «show» r' c' =>
      simp only [endKey, Option.some.injEq] at hke'; subst hke'
      cases e with
      | key r m c₁ p₁ =>
        simp only [endKey, Option.some.injEq] at hke
        have hr : r = r' := Slot.nat_inj.1 (by omega); subst hr
        obtain ⟨j₁, hj₁, -, hk₁, -⟩ := hX.inv.part.show_agree r c' (.inr ⟨u, iu, hu, he'fp⟩)
        obtain ⟨j₂, hj₂, -, hk₂, -⟩ := hX.inv.part.key_agree r m c₁ p₁ (.inr ⟨s, i, hpre.2.1, he_fp⟩)
        rw [hj₁] at hj₂; cases hj₂
        exact hus (hX.inv.part.disjF _ u s ⟨iu, hu, he'fp⟩ ⟨i, hpre.2.1, (hk₂.symm.trans hk₁) ▸ he_fp⟩)
      | «show» r c₁ =>
        simp only [endKey, Option.some.injEq] at hke
        have hr : r = r' := Slot.nat_inj.1 (by omega); subst hr
        obtain ⟨j₁, hj₁, -, hk₁, -⟩ := hX.inv.part.show_agree r c' (.inr ⟨u, iu, hu, he'fp⟩)
        obtain ⟨j₂, hj₂, -, hk₂, -⟩ := hX.inv.part.show_agree r c₁ (.inr ⟨s, i, hpre.2.1, he_fp⟩)
        rw [hj₁] at hj₂; cases hj₂
        exact hus (hX.inv.part.disjF _ u s ⟨iu, hu, he'fp⟩ ⟨i, hpre.2.1, (hk₂.symm.trans hk₁) ▸ he_fp⟩)
      | claim r _ => simp only [endKey, Option.some.injEq] at hke; omega
      | busy _ => simp only [endKey] at hke; cases hke
    | claim r' p' =>
      simp only [endKey, Option.some.injEq] at hke'; subst hke'
      cases e with
      | key r _ _ _ => simp only [endKey, Option.some.injEq] at hke; omega
      | «show» r _ => simp only [endKey, Option.some.injEq] at hke; omega
      | claim r p₁ =>
        simp only [endKey, Option.some.injEq] at hke
        have hr : r = r' := Slot.nat_inj.1 (by omega); subst hr
        obtain ⟨j₁, hj₁, hp₁, -⟩ := hX.inv.part.claim_agree r p' (.inr ⟨u, iu, hu, he'fp⟩)
        obtain ⟨j₂, hj₂, hp₂, -⟩ := hX.inv.part.claim_agree r p₁ (.inr ⟨s, i, hpre.2.1, he_fp⟩)
        rw [hj₁] at hj₂; cases hj₂
        exact hus (hX.inv.part.disjF _ u s ⟨iu, hu, he'fp⟩ ⟨i, hpre.2.1, (hp₂.symm.trans hp₁) ▸ he_fp⟩)
      | busy _ => simp only [endKey] at hke; cases hke
    | busy _ => simp only [endKey] at hke'; cases hke'
  -- Monotonicity of `SealedEnd`: growing `mb e ↦ B ∪ mb e` strictly strengthens `SealedEnd`!
  have hSealed_mono : ∀ K x, SealedEnd st M_st K x → SealedEnd st' M_st' K x := by
    intro K x hs
    cases x with
    | key r m c' p' =>
      obtain ⟨B0, b, hB0, hb, hdb⟩ := hs
      by_cases hex : ∃ e ∈ f.toList, endKey e = some (4 * r.nat + 2)
      · obtain ⟨e, hel, hek⟩ := hex
        have hu := hM_upd e hel
        cases e with
        | key r₀ _ _ _ =>
          simp only [endKey, Option.some.injEq] at hek
          have hreq : r₀.nat = r.nat := by omega
          dsimp only at hu; rw [hreq] at hu; rw [hu.1] at hB0; cases hB0
          exact ⟨B ∪ mb (.key r₀ _ _ _), b, hu.2, Finset.mem_union_right _ hb, hdb⟩
        | «show» r₀ _ =>
          simp only [endKey, Option.some.injEq] at hek
          have hreq : r₀.nat = r.nat := by omega
          dsimp only at hu; rw [hreq] at hu; rw [hu.1] at hB0; cases hB0
          exact ⟨B ∪ mb (.show r₀ _), b, hu.2, Finset.mem_union_right _ hb, hdb⟩
        | claim r₀ _ => simp only [endKey, Option.some.injEq] at hek; omega
        | busy _ => simp only [endKey] at hek; cases hek
      · push Not at hex
        exact ⟨B0, b, by rw [hM_unch _ hex]; exact hB0, hb, hdb⟩
    | «show» r c' =>
      obtain ⟨B0, b, hB0, hb, hdb⟩ := hs
      by_cases hex : ∃ e ∈ f.toList, endKey e = some (4 * r.nat + 2)
      · obtain ⟨e, hel, hek⟩ := hex
        have hu := hM_upd e hel
        cases e with
        | key r₀ _ _ _ =>
          simp only [endKey, Option.some.injEq] at hek
          have hreq : r₀.nat = r.nat := by omega
          dsimp only at hu; rw [hreq] at hu; rw [hu.1] at hB0; cases hB0
          exact ⟨B ∪ mb (.key r₀ _ _ _), b, hu.2, Finset.mem_union_right _ hb, hdb⟩
        | «show» r₀ _ =>
          simp only [endKey, Option.some.injEq] at hek
          have hreq : r₀.nat = r.nat := by omega
          dsimp only at hu; rw [hreq] at hu; rw [hu.1] at hB0; cases hB0
          exact ⟨B ∪ mb (.show r₀ _), b, hu.2, Finset.mem_union_right _ hb, hdb⟩
        | claim r₀ _ => simp only [endKey, Option.some.injEq] at hek; omega
        | busy _ => simp only [endKey] at hek; cases hek
      · push Not at hex
        exact ⟨B0, b, by rw [hM_unch _ hex]; exact hB0, hb, hdb⟩
    | claim r p' =>
      obtain ⟨B0, b, hB0, hb, hdb⟩ := hs
      by_cases hex : ∃ e ∈ f.toList, endKey e = some (4 * r.nat + 3)
      · obtain ⟨e, hel, hek⟩ := hex
        have hu := hM_upd e hel
        cases e with
        | key r₀ _ _ _ => simp only [endKey, Option.some.injEq] at hek; omega
        | «show» r₀ _ => simp only [endKey, Option.some.injEq] at hek; omega
        | claim r₀ _ =>
          simp only [endKey, Option.some.injEq] at hek
          have hreq : r₀.nat = r.nat := by omega
          dsimp only at hu; rw [hreq] at hu; rw [hu.1] at hB0; cases hB0
          exact ⟨B ∪ mb (.claim r₀ _), b, hu.2, Finset.mem_union_right _ hb, hdb⟩
        | busy _ => simp only [endKey] at hek; cases hek
      · push Not at hex
        exact ⟨B0, b, by rw [hM_unch _ hex]; exact hB0, hb, hdb⟩
    | busy _ => exact hs
  -- Backward `AccEnd` preservation (including released ends `x ∈ f`, where `B ⊆ B ∪ mb x` certifies `¬ SealedEnd` of `s`!)
  have hacc_back : ∀ K e, (∀ s', e ≠ .busy s') → AccEnd st' M_st' K e → AccEnd st M_st K e := by
    intro K e hnb_e hacc
    have hgo : ∀ {x}, AccEnd st' M_st' K x → (∀ s', x ≠ .busy s') → AccEnd st M_st K x := by
      intro x h
      induction h with
      | @top x hxO hns =>
        intro hnb_x
        have hns0 : ¬ SealedEnd st M_st K x := fun hs => hns (hSealed_mono K x hs)
        have hx' : x ∈ (st.O \ Port.toks s i P ∪ Port.release f P) ∪
            (if Port.keeps P then {End.busy s} else ∅) := hxO
        rcases Finset.mem_union.1 hx' with h1 | h2
        · rcases Finset.mem_union.1 h1 with h3 | h4
          · exact .top (Finset.mem_sdiff.1 h3).1 hns0
          · have hxf : x ∈ f := by rcases hP with rfl | rfl <;> simpa [Port.release] using h4
            have hB_nd : ∀ b ∈ B, ¬ dead (IslandsI.killT K st.w) b := fun b hb hdb => by
              have hu := hM_upd x (Finset.mem_toList.2 hxf)
              cases x with
              | key r _ _ _ => exact hns ⟨B ∪ mb (.key r _ _ _), b, hu.2, Finset.mem_union_left _ hb, hdb⟩
              | «show» r _ => exact hns ⟨B ∪ mb (.show r _), b, hu.2, Finset.mem_union_left _ hb, hdb⟩
              | claim r _ => exact hns ⟨B ∪ mb (.claim r _), b, hu.2, Finset.mem_union_left _ hb, hdb⟩
              | busy t => exact absurd rfl (hnb_f _ hxf t)
            rcases hP with rfl | rfl
            · have hcO : End.claim s i.prom ∈ st.O := hpre.2.2.2.2 (by simp [Port.toks])
              have hns_c : ¬ SealedEnd st M_st K (.claim s i.prom) := fun ⟨B', b, hB', hb, hdb⟩ => by
                rw [hB_cl rfl] at hB'; cases hB'; exact hB_nd b hb hdb
              exact .via_claim hpre.2.1 hpre.2.2.2.1 hdd (hifp ▸ hxf) (.top hcO hns_c) hns0
            · have hkO : i.keyEnd s ∈ st.O := hpre.2.2.2.2 (by simp [Port.toks])
              have hns_k : ¬ SealedEnd st M_st K (i.keyEnd s) := fun hs => by
                unfold Isl.keyEnd at hs; rw [hpre.2.2.2.1] at hs
                obtain ⟨B', b, hB', hb, hdb⟩ := hs
                rw [hB_sh rfl] at hB'; cases hB'; exact hB_nd b hb hdb
              exact .via_key hpre.2.1 (hifp ▸ hxf) (.top hkO hns_k) hns0
        · rcases hP with rfl | rfl <;> simp [Port.keeps] at h2
      | @via_key v iv x hv hfp _ hns ih =>
        intro _
        have hnb_v : ∀ s', iv.keyEnd v ≠ .busy s' := fun _ => by unfold Isl.keyEnd; cases iv.kind <;> nofun
        by_cases hvs : v = s
        · subst hvs; rw [hget, ite_eq_left rfl] at hv; cases hv; rw [hfp_empty] at hfp; cases hfp
        · rw [hget, ite_eq_right hvs] at hv
          exact .via_key hv hfp (ih hnb_v) fun hs => hns (hSealed_mono K x hs)
      | @via_claim v iv x hv hks hd hfp _ hns ih =>
        intro _
        have hnb_v : ∀ s', End.claim v iv.prom ≠ .busy s' := fun _ => by nofun
        by_cases hvs : v = s
        · subst hvs; rw [hget, ite_eq_left rfl] at hv; cases hv; rw [hfp_empty] at hfp; cases hfp
        · rw [hget, ite_eq_right hvs] at hv
          exact .via_claim hv hks hd hfp (ih hnb_v) fun hs => hns (hSealed_mono K x hs)
    exact hgo hacc hnb_e
  -- Backward `KAccFrom` preservation (strictly monotone `SealedEnd` + `i'.fp = ∅`!)
  have hKAcc_back : ∀ (O_k : Finset (End C)) (w_k : World) K e,
      KAccFrom O_k w_k st' M_st' K e → KAccFrom O_k w_k st M_st K e := by
    intro O_k w_k K e h
    induction h with
    | top hm hns => exact .top hm fun hs => hns (hSealed_mono K _ hs)
    | @via_key v iv x hv hfp _ hns ih =>
      by_cases hvs : v = s
      · subst hvs; rw [hget, ite_eq_left rfl] at hv; cases hv; rw [hfp_empty] at hfp; cases hfp
      · rw [hget, ite_eq_right hvs] at hv
        exact .via_key hv hfp ih fun hs => hns (hSealed_mono K x hs)
    | @via_claim_old v iv x hv hks hd hfp _ hns ih =>
      by_cases hvs : v = s
      · subst hvs; rw [hget, ite_eq_left rfl] at hv; cases hv; rw [hfp_empty] at hfp; cases hfp
      · rw [hget, ite_eq_right hvs] at hv
        exact .via_claim_old hv hks hd hfp ih fun hs => hns (hSealed_mono K x hs)
  have hkin_sub : ∀ x y, st'.KeyIn x y → st.KeyIn x y := by
    intro x y ⟨ix, hix, iy, hiy, hmem⟩
    have hys : y ≠ s := fun heq => by
      subst heq; rw [hget, ite_eq_left rfl] at hiy; cases hiy; rw [hfp_empty] at hmem; cases hmem
    rw [hget, ite_eq_right hys] at hiy
    rw [hget] at hix; split at hix
    · rename_i hxs; subst hxs; cases hix; exact ⟨i, hpre.2.1, iy, hiy, hmem⟩
    · exact ⟨ix, hix, iy, hiy, hmem⟩
  have hnr_false : needReadyB i' = false := by simp [needReadyB, hgone]
  imodintro
  isplitr [Hbinds']
  · iexists M_ex, H, R, M_st', d_top, H_top, O_cur, U_top, w_top, D_pers, Fs
    iframe Hex HH Hst HHv HOw HDp
    isplitl []
    · ipureintro
      refine ⟨hp.po_eq,
        fun q hq => by
          rw [hget]; split
          · nofun
          · exact hp.r_dom q hq,
        fun t j hj hop hked => by
          rw [hget] at hj; split at hj
          · cases hj; rw [hgone] at hop; cases hop
          · exact hp.noOpen t j hj hop hked,
        fun t j hj hop hked hnd => by
          rw [hget] at hj; split at hj
          · cases hj; rw [hgone] at hop; cases hop
          · exact hp.open_unsealed t j hj hop hked hnd,
        hp.halves_sub, hp.dom_ex, hp.h_alive, hp.hid_sub,
        fun a haH hall => hp.hid_spec a haH fun k s_b hm =>
          hall k s_b (by rw [hM_mod (4 * k) (.inl (by omega))]; exact hm),
        hp.w_top_le, hp.prot_alive, hp.dead_factor,
        fun t it ct ft ht hHS e he => by
          rw [hget] at ht; split at ht
          · cases ht; rcases hHS with h | h <;> rw [hgone] at h <;> cases h
          · rename_i hts
            have hb := hp.bind_nested t it ct ft ht hHS e he
            have hefp : e ∈ it.fp := by rcases hHS with h | h <;> simpa [Isl.fp, Stage.fp, h] using he
            cases e with
            | key r _ _ _ =>
              obtain ⟨B0, hB0, h1, h2⟩ := hb
              exact ⟨B0, by rw [hM_unch _ (hM_ne_of_fp t it hts ht _ hefp _ rfl)]; exact hB0, h1, h2⟩
            | «show» r _ =>
              obtain ⟨B0, hB0, h1, h2⟩ := hb
              exact ⟨B0, by rw [hM_unch _ (hM_ne_of_fp t it hts ht _ hefp _ rfl)]; exact hB0, h1, h2⟩
            | claim r _ =>
              obtain ⟨B0, hB0, h1, h2⟩ := hb
              exact ⟨B0, by rw [hM_unch _ (hM_ne_of_fp t it hts ht _ hefp _ rfl)]; exact hB0, h1, h2⟩
            | busy _ => trivial,
        fun t j hj hnr a haH hnd hle hacc => by
          rw [hget] at hj; split at hj
          · cases hj; rw [hnr_false] at hnr; cases hnr
          · have hnb_k : ∀ s', j.keyEnd t ≠ .busy s' := fun _ => by unfold Isl.keyEnd; cases j.kind <;> nofun
            exact hp.slotInv t j hj hnr a haH hnd hle (hacc_back {a} _ hnb_k hacc),
        fun u iu hu hnd huh hns K hK hacc => by
          have hnb_c : ∀ s', End.claim u iu.prom ≠ .busy s' := fun _ => by nofun
          have hns0 : ¬ SealedEnd st M_st {u.atom} (.claim u iu.prom) := fun hs => hns (hSealed_mono {u.atom} _ hs)
          rw [hget] at hu; split at hu
          · rename_i hus; subst hus; cases hu; exact absurd hdd hnd
          · exact hp.sealedAtomClaimInv u iu hu hnd huh hns0 K hK (hacc_back K _ hnb_c hacc),
        ⟨by rw [hM_mod 1 (.inr (by omega))]; exact hp.mst.top,
         fun k t a hm => by
           rw [hM_mod (4 * k) (.inl (by omega))] at hm
           have hS := hp.mst.stored k t a hm
           by_cases hts : t = s
           · subst hts
             obtain ⟨j, hj, hkj, hkd, _⟩ := hS
             rw [hpre.2.1] at hj; cases hj
             exact ⟨i', by rw [hget, ite_eq_left rfl], hkj, by rcases hP with rfl | rfl <;> simp [i', Port.keyedAfter, hkd], .inl hdd⟩
           · exact storedInv_upd_other hget rfl hts hS,
         fun fr hfr => by rw [hM_mod (4 * (fr.k + 1) + 1) (.inr (by omega))]; exact hp.mst.frames_in fr hfr,
         fun k d₀ H₀ O₀ U₀ w₀ d H U w_e O H_hv hm => by
           rw [hM_mod (4 * (k + 1) + 1) (.inr (by omega))] at hm
           exact hp.mst.frames_out k d₀ H₀ O₀ U₀ w₀ d H U w_e O H_hv hm,
         fun t ht => by
           by_cases hex : ∃ e ∈ f.toList, endKey e = some (4 * t.nat + 2)
           · obtain ⟨e, hel, hek⟩ := hex
             have hu := hM_upd e hel
             cases e with
             | key r _ _ _ =>
               simp only [endKey, Option.some.injEq] at hek
               have hreq : r.nat = t.nat := by omega
               exact ⟨B ∪ mb (.key r _ _ _), hreq ▸ hu.2⟩
             | «show» r _ =>
               simp only [endKey, Option.some.injEq] at hek
               have hreq : r.nat = t.nat := by omega
               exact ⟨B ∪ mb (.show r _), hreq ▸ hu.2⟩
             | claim r _ => simp only [endKey, Option.some.injEq] at hek; omega
             | busy _ => simp only [endKey] at hek; cases hek
           · push Not at hex
             have ht0 : st.get t ≠ none := by
               by_cases hts : t = s
               · subst hts; rw [hpre.2.1]; nofun
               · rw [hget, ite_eq_right hts] at ht; exact ht
             obtain ⟨B0, hB0⟩ := hp.mst.slot_dom t ht0
             exact ⟨B0, by rw [hM_unch _ hex]; exact hB0⟩,
         fun t ht => by
           rw [hget] at ht; split at ht
           · cases ht
           · have hnone2 : ∀ e ∈ f.toList, endKey e ≠ some (4 * t.nat + 2) := fun e hel hek => by
               have hefp : e ∈ i.fp := hifp ▸ Finset.mem_toList.1 hel
               cases e with
               | key r m c' p' =>
                 simp only [endKey, Option.some.injEq] at hek
                 have hr : r = t := Slot.nat_inj.1 (by omega); subst hr
                 obtain ⟨j, hj, -⟩ := hX.inv.part.key_agree r m c' p' (.inr ⟨s, i, hpre.2.1, hefp⟩)
                 rw [ht] at hj; cases hj
               | «show» r c' =>
                 simp only [endKey, Option.some.injEq] at hek
                 have hr : r = t := Slot.nat_inj.1 (by omega); subst hr
                 obtain ⟨j, hj, -⟩ := hX.inv.part.show_agree r c' (.inr ⟨s, i, hpre.2.1, hefp⟩)
                 rw [ht] at hj; cases hj
               | claim r _ => simp only [endKey, Option.some.injEq] at hek; omega
               | busy _ => simp only [endKey] at hek; cases hek
             have hnone3 : ∀ e ∈ f.toList, endKey e ≠ some (4 * t.nat + 3) := fun e hel hek => by
               have hefp : e ∈ i.fp := hifp ▸ Finset.mem_toList.1 hel
               cases e with
               | key r _ _ _ => simp only [endKey, Option.some.injEq] at hek; omega
               | «show» r _ => simp only [endKey, Option.some.injEq] at hek; omega
               | claim r p' =>
                 simp only [endKey, Option.some.injEq] at hek
                 have hr : r = t := Slot.nat_inj.1 (by omega); subst hr
                 obtain ⟨j, hj, -⟩ := hX.inv.part.claim_agree r p' (.inr ⟨s, i, hpre.2.1, hefp⟩)
                 rw [ht] at hj; cases hj
               | busy _ => simp only [endKey] at hek; cases hek
             rw [hM_unch _ hnone2, hM_unch _ hnone3]; exact hp.mst.slot_none t ht⟩,
        hp.stack,
        fun fr hfr => by
          obtain ⟨hnb, hcl, hkin, hkR, hkCl, hsupp⟩ := hp.frames fr hfr
          refine ⟨hnb,
            fun u p' hup => by
              have huO : End.claim u p' ∈ st.O := hPO (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, hup⟩)
              obtain ⟨B0, hB0, hsub⟩ := hcl u p' hup
              exact ⟨B0, by rw [hM_unch _ (hM_ne_of_O _ huO _ rfl)]; exact hB0, hsub⟩,
            fun t j hj hnr hki => ?_,
            fun t j hj hnr hnd a haH hah hle hkacc => by
              rw [hget] at hj; split at hj
              · cases hj; rw [hnr_false] at hnr; cases hnr
              · exact hkR t j hj hnr hnd a haH hah hle (hKAcc_back fr.O fr.w_e {a} _ hkacc),
            fun u iu hu hnd huh hns K hK hkacc => by
              have hns0 : ¬ SealedEnd st M_st {u.atom} (.claim u iu.prom) := fun hs => hns (hSealed_mono {u.atom} _ hs)
              rw [hget] at hu; split at hu
              · rename_i hus; subst hus; cases hu
                exact hkCl u i hpre.2.1 hnd huh hns0 K hK (hKAcc_back fr.O fr.w_e K _ hkacc)
              · exact hkCl u iu hu hnd huh hns0 K hK (hKAcc_back fr.O fr.w_e K _ hkacc),
            fun e ⟨K, hkacc⟩ => hsupp e ⟨K, hKAcc_back fr.O fr.w_e K e hkacc⟩⟩
          obtain ⟨r, ir, hstar', hr', hmemr⟩ := hki
          have hts : t ≠ s := fun heq => by
            subst heq; rw [hget, ite_eq_left rfl] at hj; cases hj; rw [hnr_false] at hnr; cases hnr
          rw [hget, ite_eq_right hts] at hj
          have hkin0 := keyInEndsIn_sub hkin_sub (fun r₀ ir₀ hr₀ hm => by
            rw [hget] at hr₀; split at hr₀
            · rename_i h; subst h; cases hr₀; exact ⟨i, hpre.2.1, hm⟩
            · exact ⟨ir₀, hr₀, hm⟩) ⟨r, ir, hstar', hr', hmemr⟩
          have hr_noOut : ∀ y, ¬ st.KeyIn r y := fun y ⟨ir₀, hir₀, hfp⟩ => by
            have hke_eq : ir₀.keyEnd r = ir.keyEnd r := by
              rw [hget] at hr'; split at hr'
              · rename_i h; subst h; cases hr'; rw [hpre.2.1] at hir₀; cases hir₀; rfl
              · rw [hr'] at hir₀; cases hir₀; rfl
            exact hX.inv.part.disjO _ y (hke_eq ▸ hfp) (hPO (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, hmemr⟩))
          obtain ⟨hlt, hrest⟩ := hkin t j hj hnr hkin0
          refine ⟨hlt, fun hnd a haH hle => ?_⟩
          rcases hrest hnd a haH hle with
            hR | hHv | ⟨u, iu, cu, fu, b, htu, _, hu, hHS, hdb, hex⟩ | hprot
          · exact .inl hR
          · exact .inr (.inl hHv)
          · obtain ⟨htu', hur'⟩ := keyInStar_along_unique hX.inv.part hr_noOut hstar' hkin_sub htu
            have hus : u ≠ s := fun heq => by
              subst heq
              cases htu' with
              | refl => exact hts rfl
              | tail _ hzu =>
                obtain ⟨_, _, iu', hiu', hfp_u⟩ := hzu
                rw [hget, ite_eq_left rfl] at hiu'; cases hiu'; rw [hfp_empty] at hfp_u; cases hfp_u
            exact .inr (.inr (.inl ⟨u, iu, cu, fu, b, htu', ⟨r, ir, hur', hr', hmemr⟩,
              by rw [hget, ite_eq_right hus]; exact hu, hHS, hdb, hex⟩))
          · exact .inr (.inr (.inr hprot))⟩
    · iapply (readySetInv_upd_false hget rfl hnr_false) $$ HR
  · iapply (bigSepL_mono_mem fun e _ => by cases e <;> exact .rfl) $$ Hbinds'

/-- Realize `StoreBindReq` for `regXExtraEx` directly from `ExBindInterp`. -/
theorem storeBindReq_of_exBindInterp {interp : C → IslandsI.tProp GF C}
    (hBind : @IslandsI.ExBindInterp GF C _ _ _ (instIslandsExTokEx (C := C)) interp) :
    @StoreBindReq GF World C _ _ _ _ _ regXExtraEx (fun c w => interp c w) :=
  @StoreBindReq.mk GF World C _ _ _ _ _ regXExtraEx (fun c w => interp c w) (fun c w f => by
    refine (hBind c w f).trans (sep_mono_left ?_)
    show _ ⊢ StoreFactEx (GF := GF) c f
    unfold StoreFactEx
    exact bigSepL_mono_mem fun e _ => by cases e <;> exact .rfl)

end ExInv

end BorrowCheck.BL.Islands2
