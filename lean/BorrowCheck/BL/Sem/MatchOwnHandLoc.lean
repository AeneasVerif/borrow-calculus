module

public import BorrowCheck.BL.Sem.MatchOwnRootLoc
public import BorrowCheck.BL.Sem.ObsPtrPLoc
public import BorrowCheck.BL.Sem.ResOwnerI

@[expose] public noncomputable section

/-! L4, located: C23 (B), THE WALK IN HAND at the resource level, unwired. The witness is walked in hand (pins, tuple
    fields, constructor fields, pinned pointers; the bound's own `loan` / `shr` steps), switching to the look at a live
    lender met in hand; the end is a constructor cell. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI
open Islands2 (Codes)
open Worlds (dead dead_mono)

section Hand

open BorrowCheck.BC FromBC

variable [Adts] {Δ : DeclCtx} [AdtsDecls Δ] {T₀ : String} {T_d : TypeDecl} {αs : List (Option Lifetime)}
  {τs : List Ty} {ι : Interp CAtom}
variable {GF : BundledGFunctors} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val Shape] [DecidableEq Loc]
  [IslandsTok GF (LCode Loc BCK Shape)] [IslandsIdxTok0 GF (LCode Loc BCK Shape)] [IslandsExTok GF] [LeafI GF BCK] [IslandsG GF (LCode Loc BCK Shape) interpI]
  [IslandsO GF (LCode Loc BCK Shape) interpI] [SeatReads GF (LCode Loc BCK Shape) Loc interpI]
  [IslandsIdxTok GF (LCode Loc BCK Shape) interpI] [IslandsIdx GF (LCode Loc BCK Shape) interpI]
  [IslandsFin GF (LCode Loc BCK Shape) interpI] [IslandsIdxW GF (LCode Loc BCK Shape) interpI]
  [IslandsIdxHead GF (LCode Loc BCK Shape) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

local notation "TP" => tProp GF (LCode Loc BCK Shape)

theorem rawI_ptr_loc {b : Shape} {y : Nat} {σ : Share CAtom BCK Shape} {ℓ : Loc} :
    rawI (.ptr b (.pin y σ)) ℓ ⊢@{TP} ∃ ℓ', ⌜Mem.addr GF ℓ' = y⌝ ∧ rawI (.ptr b (.pin y σ)) ℓ := by
  rw [rawI_ptr]
  iintro ⟨%ℓ', Hp, Htk, %hq, HR⟩
  iexists ℓ'
  isplit
  · ipureintro; simp [Share.pinOf] at hq; exact hq.1.symm
  · iexists ℓ'; iframe Hp Htk; isplit; ipureintro; exact hq; iexact HR

/-- A live lender held at an evidence end gives its show key out and takes it back. -/
theorem rawI_showKeyE [RdrSwitch GF Loc Val BCK Shape interpI] {e : EndL Loc BCK Shape} {s : CAtom}
    {X : Share CAtom BCK Shape} {ℓ : Loc} :
    holdsE e (rawI (.life .show s X) ℓ) ⊢@{TP} ∃ pk, IslandsI.Key s KMode.show ((X, ℓ) : LCode Loc BCK Shape) pk ∗
      (IslandsI.Key s KMode.show ((X, ℓ) : LCode Loc BCK Shape) pk -∗ holdsE e (rawI (.life .show s X) ℓ)) := by
  have hk := rawO_showKey (GF := GF) (Val := Val) (g := none) (a := s) (R := X) (ℓ := ℓ)
  rw [rawO_none] at hk
  refine (holdsE_mono hk).trans (holdsE_exists.trans (exists_elim fun pk => ?_))
  refine holdsE_keyS.trans (or_elim ?_ ?_)
  · iintro ⟨%he, HK, HW⟩
    subst he
    iexists pk
    isplitl [HK]; iexact HK
    iintro HK
    have ht : IslandsI.Key s KMode.show ((X, ℓ) : LCode Loc BCK Shape) pk ⊢@{TP}
        holdsE (.show s (X, ℓ)) (IslandsI.Key s KMode.show ((X, ℓ) : LCode Loc BCK Shape) pk) := tokT_holdsE
    ihave HK := ht $$ HK
    ihave H := (holdsE_frame (GF := GF) (C := LCode Loc BCK Shape) (e := .show s (X, ℓ))
      (R := iprop(IslandsI.Key s KMode.show ((X, ℓ) : LCode Loc BCK Shape) pk -∗ rawI (GF := GF) (.life .show s X) ℓ)) (P := IslandsI.Key s KMode.show ((X, ℓ) : LCode Loc BCK Shape) pk)) $$ [HW HK]
    · isplitl [HW]; iexact HW; iexact HK
    iapply (holdsE_mono (GF := GF) (C := LCode Loc BCK Shape) (e := .show s (X, ℓ))
      (wand_elim_left (PROP := TP) (P := IslandsI.Key s KMode.show ((X, ℓ) : LCode Loc BCK Shape) pk) (Q := rawI (GF := GF) (.life .show s X) ℓ))); iexact H
  · iintro ⟨HK, HW⟩
    iexists pk
    isplitl [HK]; iexact HK
    iintro HK
    ihave H := (holdsE_frame (GF := GF) (C := LCode Loc BCK Shape) (e := e) (R := IslandsI.Key s KMode.show ((X, ℓ) : LCode Loc BCK Shape) pk)
      (P := iprop(IslandsI.Key s KMode.show ((X, ℓ) : LCode Loc BCK Shape) pk -∗ rawI (GF := GF) (.life .show s X) ℓ))) $$ [HK HW]
    · isplitl [HK]; iexact HK; iexact HW
    iapply (holdsE_mono (GF := GF) (C := LCode Loc BCK Shape) (e := e)
      (wand_elim_right (PROP := TP) (P := IslandsI.Key s KMode.show ((X, ℓ) : LCode Loc BCK Shape) pk) (Q := rawI (GF := GF) (.life .show s X) ℓ))); iexact H

end Hand

end BorrowCheck.BL.ResCore
