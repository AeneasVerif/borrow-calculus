module

public import BorrowCheck.BL.Algebra.Graded
public import BorrowCheck.BL.Spec.Syntax
public import Iris.Instances.IProp
public import Iris.ProofMode

@[expose] public section

/-! The heap as types see it: values at locations, cells, pointers, tuple and constructor heads. -/

namespace BorrowCheck.BL

open Iris Graded
open Iris.BI hiding embed

/-- The geometry of locations: fields, constructor fields, addresses. -/
class LocGeom (Loc : Type) where
  field : Loc → Nat → Loc
  cfield : Loc → Nat → Nat → Loc
  /-- The address of a place, as pins record it. -/
  addr : Loc → Nat
  addr_inj : Function.Injective addr
  nonempty : Nonempty Loc

/-- Memory, as far as types see it: values at locations. -/
class Mem (GF : BundledGFunctors) (Loc Val B : outParam Type) [LocGeom Loc] where
  /-- `pt ℓ v`: the place at `ℓ` holds the value `v`. -/
  pt : Loc → Val → IProp GF
  /-- `v` is a value of layout `L`. -/
  Fits : Val → Layout B → Prop
  /-- `v` is a pointer of tag `b` to `ℓ'`, a place of layout `L`. -/
  IsPtr : Val → B → Loc → Layout B → Prop
  tup : List Val → Val
  /-- The head of a tuple of `n` fields. -/
  node : Loc → Nat → IProp GF
  pt_tup' : ∀ {ℓ vs}, pt ℓ (tup vs) ⊣⊢ node ℓ vs.length ∗ [∗list] i ↦ v ∈ vs, pt (LocGeom.field ℓ i) v
  fits_ptr : ∀ {v b ℓ' L}, IsPtr v b ℓ' L → Fits v (.ptr b L)
  fits_tup : ∀ {vs Ls}, List.Forall₂ Fits vs Ls → Fits (tup vs) (.tuple Ls)
  /-- The place at `ℓ` has layout `L`, for ever. -/
  laid : Loc → Layout B → IProp GF
  laid_persistent : ∀ ℓ L, Persistent (laid ℓ L)
  /-- `v` is the constructor `n`, of base layout `b`, applied to `vs`. -/
  IsCon : Val → B → Nat → List Val → Prop
  /-- The head of a constructor `n` of base layout `b` with `k` fields. -/
  cnode : Loc → B → Nat → Nat → IProp GF
  pt_con' : ∀ {ℓ v b n vs}, IsCon v b n vs →
    pt ℓ v ⊢ cnode ℓ b n vs.length ∗ [∗list] i ↦ v ∈ vs, pt (LocGeom.cfield ℓ n i) v
  con_pt' : ∀ {ℓ b n vs}, cnode ℓ b n vs.length ∗ ([∗list] i ↦ v ∈ vs, pt (LocGeom.cfield ℓ n i) v) ⊢
    ∃ v, ⌜IsCon v b n vs⌝ ∗ pt ℓ v
  fits_con : ∀ {v b n vs}, IsCon v b n vs → Fits v (.base b)
  /-- The program state; `state S`: the ghost state agrees with `S`. -/
  St : Type
  state : St → IProp GF
  /-- In the state `S`, the place at `ℓ` holds `v`: a pure observation. -/
  reads : St → Loc → Val → Prop
  pt_reads : ∀ {S ℓ v}, state S ∗ pt ℓ v ⊢ ⌜reads S ℓ v⌝
  node_reads : ∀ {S ℓ n}, state S ∗ node ℓ n ⊢ ⌜∃ vs, vs.length = n ∧ reads S ℓ (tup vs)⌝
  cnode_reads : ∀ {S ℓ b n m}, state S ∗ cnode ℓ b n m ⊢
    ⌜∃ v vs, vs.length = m ∧ IsCon v b n vs ∧ reads S ℓ v⌝
  reads_det : ∀ {S ℓ v v'}, reads S ℓ v → reads S ℓ v' → v = v'
  /-- `isBox b`: the pointer tag `b` is a box (its pointee block is owned with the pointer). -/
  isBox : B → Bool
  /-- `blk ℓ`: the block of the root `ℓ` is allocated (exclusive). -/
  blk : Loc → IProp GF
  blk_reads : ∀ {S ℓ}, state S ∗ blk ℓ ⊢ ⌜∃ v, reads S ℓ v⌝
  /-- Whoever knows the layout of a place knows that what is read there fits it. -/
  laid_fits : ∀ {S ℓ L}, state S ∗ laid ℓ L ⊢ ⌜∀ v, reads S ℓ v → Fits v L⌝
  reads_field' : ∀ {S ℓ vs i} (hi : i < vs.length), reads S ℓ (tup vs) → reads S (LocGeom.field ℓ i) vs[i]
  reads_cfield' : ∀ {S ℓ v b n vs i} (hi : i < vs.length), IsCon v b n vs → reads S ℓ v →
    reads S (LocGeom.cfield ℓ n i) vs[i]
  /-- A field of a tuple place is laid at the tuple's field layout. -/
  laid_field' : ∀ {ℓ Ls i} (hi : i < Ls.length), laid ℓ (.tuple Ls) ⊢ laid (LocGeom.field ℓ i) Ls[i]
  /-- `ConLay b n i L`: under constructor `n` of base layout `b`, field `i` has layout `L`. -/
  ConLay : B → Nat → Nat → Layout B → Prop
  /-- A constructor field is laid under its tag: the tag is part of the place, so nothing is claimed once the variant
      changes (`laid_fits` asks a read with the tag). -/
  laid_cfield' : ∀ {ℓ b n i L}, ConLay b n i L → laid ℓ (.base b) ⊢ laid (LocGeom.cfield ℓ n i) L

attribute [instance] Mem.laid_persistent

section Lists

open Iris.BI.BigSepL

variable {PROP : Type _} [BI PROP] {α β : Type _} {GF : BundledGFunctors}

theorem bigSepL_exists_forall₂ {R : β → α → Prop} : ∀ {l : List α} {X : Nat → α → PROP}
    {Ψ : Nat → β → PROP}, (∀ i x, x ∈ l → X i x ⊢ ∃ y, ⌜R y x⌝ ∧ Ψ i y) →
    ([∗list] i ↦ x ∈ l, X i x) ⊢ ∃ l', ⌜List.Forall₂ R l' l⌝ ∧ [∗list] i ↦ y ∈ l', Ψ i y
  | [], _, Ψ, _ => (and_intro (pure_intro .nil) .rfl).trans
      (exists_intro (Ψ := fun l' => iprop(⌜List.Forall₂ R l' []⌝ ∧ [∗list] i ↦ y ∈ l', Ψ i y)) [])
  | x :: l, _, Ψ, h => by
    refine (sep_mono (h 0 x (List.mem_cons_self ..))
      (bigSepL_exists_forall₂ fun i y hy => h (i + 1) y (List.mem_cons_of_mem _ hy))).trans ?_
    refine sep_exists_right.mp.trans <| exists_elim fun y => sep_exists_left.mp.trans <|
      exists_elim fun l' => pure_and_sep_elim₂ fun h₁ h₂ => ?_
    exact (and_intro (pure_intro (.cons h₁ h₂)) .rfl).trans (exists_intro
      (Ψ := fun l' => iprop(⌜List.Forall₂ R l' (x :: l)⌝ ∧ [∗list] i ↦ y ∈ l', Ψ i y)) (y :: l'))

end Lists

namespace Mem

abbrev field (GF : BundledGFunctors) {Loc Val B : Type} [LocGeom Loc] [Mem GF Loc Val B] : Loc → Nat → Loc :=
  LocGeom.field
abbrev cfield (GF : BundledGFunctors) {Loc Val B : Type} [LocGeom Loc] [Mem GF Loc Val B] : Loc → Nat → Nat → Loc :=
  LocGeom.cfield
abbrev addr (GF : BundledGFunctors) {Loc Val B : Type} [LocGeom Loc] [Mem GF Loc Val B] : Loc → Nat :=
  LocGeom.addr

variable {GF : BundledGFunctors} {Loc Val B : Type} [LocGeom Loc] [Mem GF Loc Val B] {ℓ ℓ' : Loc} {b : B} {L : Layout B}

theorem addr_inj : Function.Injective (addr GF (Loc := Loc)) := LocGeom.addr_inj

theorem pt_tup {vs : List Val} : pt (GF := GF) ℓ (tup GF vs) ⊣⊢ node ℓ vs.length ∗ [∗list] i ↦ v ∈ vs, pt (field GF ℓ i) v :=
  pt_tup'

theorem pt_con {v : Val} {n : Nat} {vs : List Val} : IsCon GF v b n vs →
    pt (GF := GF) ℓ v ⊢ cnode ℓ b n vs.length ∗ [∗list] i ↦ v ∈ vs, pt (cfield GF ℓ n i) v :=
  pt_con'

theorem con_pt {n : Nat} {vs : List Val} : cnode (GF := GF) ℓ b n vs.length ∗ ([∗list] i ↦ v ∈ vs, pt (cfield GF ℓ n i) v) ⊢
    ∃ v, ⌜IsCon GF v b n vs⌝ ∗ pt ℓ v :=
  con_pt'

theorem reads_field {S : St GF} {vs : List Val} {i : Nat} (hi : i < vs.length) :
    reads S ℓ (tup GF vs) → reads S (field GF ℓ i) vs[i] :=
  reads_field' hi

theorem reads_cfield {S : St GF} {v : Val} {n : Nat} {vs : List Val} {i : Nat} (hi : i < vs.length) :
    IsCon GF v b n vs → reads S ℓ v → reads S (cfield GF ℓ n i) vs[i] :=
  reads_cfield' hi

theorem laid_field {Ls : List (Layout B)} {i : Nat} (hi : i < Ls.length) :
    laid (GF := GF) ℓ (.tuple Ls) ⊢ laid (field GF ℓ i) Ls[i] :=
  laid_field' hi

theorem laid_cfield {n i : Nat} : ConLay GF b n i L → laid (GF := GF) ℓ (.base b) ⊢ laid (cfield GF ℓ n i) L :=
  laid_cfield'

/-- A place of layout `L`, whatever it holds. -/
def cell (ℓ : Loc) (L : Layout B) : IProp GF := iprop(∃ v, pt ℓ v ∗ ⌜Fits (GF := GF) (Loc := Loc) v L⌝)
/-- What a pointer node of tag `b` to `ℓ'` holds besides its cell: the block token if it is a box. -/
def boxTok (b : B) (ℓ' : Loc) : IProp GF := if isBox (GF := GF) (Loc := Loc) b then blk ℓ' else iprop(emp)

theorem boxTok_not (h : isBox (GF := GF) (Loc := Loc) b = false) : emp ⊢@{IProp GF} boxTok b ℓ' := by
  unfold boxTok; rw [ite_eq_right (by simp [h])]

def ptr (ℓ : Loc) (b : B) (ℓ' : Loc) (L : Layout B) : IProp GF :=
  iprop(∃ v, pt ℓ v ∗ ⌜IsPtr (GF := GF) v b ℓ' L⌝ ∗ laid ℓ' L)

theorem ptr_laid : ptr (GF := GF) ℓ b ℓ' L ⊢ laid ℓ' L :=
  exists_elim fun _ => sep_elim_right.trans sep_elim_right

theorem ptr_cell : ptr (GF := GF) ℓ b ℓ' L ⊢ cell ℓ (.ptr b L) :=
  exists_mono fun _ => sep_mono_right (sep_elim_left.trans (pure_mono fits_ptr))

theorem tuple_cell {Ls : List (Layout B)} :
    node ℓ Ls.length ∗ ([∗list] i ↦ L ∈ Ls, cell (GF := GF) (field GF ℓ i) L) ⊢ cell ℓ (.tuple Ls) := by
  refine (sep_mono_right (bigSepL_exists_forall₂ (R := fun v L => Fits (GF := GF) (Loc := Loc) v L)
    (Ψ := fun i v => pt (GF := GF) (field GF ℓ i) v) fun _ _ _ =>
      exists_mono fun _ => and_intro sep_elim_right sep_elim_left)).trans ?_
  refine sep_exists_left.mp.trans <| exists_elim fun vs =>
    sep_symm.trans <| Graded.pure_and_sep_elim fun h => ?_
  rw [← h.length_eq]
  exact exists_intro_trans (tup GF vs) <| sep_symm.trans <|
    sep_emp.mpr.trans (sep_mono pt_tup.mpr (pure_intro (fits_tup h)))

theorem con_cell {n : Nat} {Ls : List (Layout B)} :
    cnode ℓ b n Ls.length ∗ ([∗list] i ↦ L ∈ Ls, cell (GF := GF) (cfield GF ℓ n i) L) ⊢ cell ℓ (.base b) := by
  refine (sep_mono_right (bigSepL_exists_forall₂ (R := fun v L => Fits (GF := GF) (Loc := Loc) v L)
    (Ψ := fun i v => pt (GF := GF) (cfield GF ℓ n i) v) fun _ _ _ =>
      exists_mono fun _ => and_intro sep_elim_right sep_elim_left)).trans ?_
  refine sep_exists_left.mp.trans <| exists_elim fun vs =>
    sep_symm.trans <| Graded.pure_and_sep_elim fun h => ?_
  rw [← h.length_eq]
  refine sep_symm.trans <| con_pt.trans <| exists_elim fun v => ?_
  unfold cell
  iintro ⟨%hc, Hp⟩
  iexists v
  iframe Hp
  ipureintro
  exact fits_con hc

end Mem

end BorrowCheck.BL
