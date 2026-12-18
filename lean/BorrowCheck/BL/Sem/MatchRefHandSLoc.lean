module

public import BorrowCheck.BL.Sem.MatchRefRootPayLoc
public import BorrowCheck.BL.Sem.MatchOwnHandSLoc
public import BorrowCheck.BL.Sem.DeadOwnCertLoc

@[expose] public noncomputable section

/-! L4, located: case (B) of case 4 with a paid run. The walk in hand drops each dead owner it meets
    (`hand_deadOwn_resR`) and lowers the contents of live keys and owners (`DropD`); the run is of the changed code,
    and at a live lender it goes through `run_pay`. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI
open Worlds (dead dead_mono)

section HandS

open BorrowCheck.BC FromBC

variable [Adts] {GF : BundledGFunctors} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val Shape] [DecidableEq Loc]
  [IslandsTok GF (LCode Loc BCK Shape)] [IslandsIdxTok0 GF (LCode Loc BCK Shape)] [IslandsExTok GF] [LeafI GF BCK] [IslandsG GF (LCode Loc BCK Shape) interpI]
  [IslandsO GF (LCode Loc BCK Shape) interpI] [SeatReads GF (LCode Loc BCK Shape) Loc interpI]
  [IslandsIdxTok GF (LCode Loc BCK Shape) interpI] [IslandsIdx GF (LCode Loc BCK Shape) interpI]
  [IslandsFin GF (LCode Loc BCK Shape) interpI] [IslandsIdxW GF (LCode Loc BCK Shape) interpI]
  [IslandsIdxHead GF (LCode Loc BCK Shape) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

local notation "TP" => tProp GF (LCode Loc BCK Shape)

/-- `RefHOut` with the run to the reference cell in place of the plug. -/
def RefHOutS (w : World) (S : Mem.St GF) (c : Share CAtom BCK Shape × Loc) (U : Share CAtom BCK Shape)
    (ss : List SStepG) (old : Share CAtom BCK Shape) (b : Shape) : TP :=
  iprop(∃ (Zs : SLog Loc BCK Shape) (Ds : List Atom) (y : Nat) (ys : List Nat) (ρ ρ_c : Share CAtom BCK Shape)
      (a₀ : CAtom) (L₀ : Layout Shape) (ℓz ℓ_y : Loc) (v : Val) (Ly : Layout Shape),
    ⌜ReadsPLG S c.2 U ss v ∧ Mem.reads S ℓz v ∧ Mem.IsPtr (GF := GF) v b ℓ_y Ly ∧ LocGeom.addr ℓ_y = y ∧
      dead w a₀ = false ∧
      LookInv (finOf Zs) (· ∈ Ds) w (.ptr b (.pin y (pinsR ys (.life (.read ρ) a₀ (.none L₀)))), ℓz) old ∧
      Res (finOf Zs) (· ∈ Ds) (ρ_c, ℓ_y) ρ ∧
      LookDomS w (finOf Zs) (· ∈ Ds) (fun c' => c' = (.ptr b (.pin y (pinsR ys (.life (.read ρ) a₀ (.none L₀)))), ℓz))
        c U ss⌝ ∧
    CertAtR (interp := interpI) {a₀.atom} ℓ_y ρ_c ∗ evLog (GF := GF) Zs Ds)

theorem refHOutS_map {w : World} {S : Mem.St GF} {c c' : Share CAtom BCK Shape × Loc} {old : Share CAtom BCK Shape}
    {b : Shape} {U U' : Share CAtom BCK Shape} {ss ss' : List SStepG}
    (fK : ∀ (L : Slot → (Share CAtom BCK Shape × Loc) → Prop) (D : Atom → Prop)
      (E : Share CAtom BCK Shape × Loc → Prop), LookDomS w L D E c U ss → LookDomS w L D E c' U' ss')
    (fR : ∀ v : Val, ReadsPLG S c.2 U ss v → ReadsPLG S c'.2 U' ss' v) :
    RefHOutS (Val := Val) w S c U ss old b ⊢@{TP} RefHOutS (Val := Val) w S c' U' ss' old b := by
  unfold RefHOutS
  iintro ⟨%Zs, %Ds, %y, %ys, %ρ, %ρ_c, %a₀, %L₀, %ℓz, %ℓ_y, %v, %Ly, %⟨hr, h1, h2, h3, h4, h5, h6, hp⟩, HC⟩
  iexists Zs, Ds, y, ys, ρ, ρ_c, a₀, L₀, ℓz, ℓ_y, v, Ly
  isplit
  · ipureintro; exact ⟨fR v hr, h1, h2, h3, h4, h5, h6, fK _ _ _ hp⟩
  · iexact HC

end HandS

end BorrowCheck.BL.ResCore
