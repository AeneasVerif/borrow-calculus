module

public import BorrowCheck.BL.Sem.MatchOwnHandNLoc
public import BorrowCheck.BL.Sem.MatchOwnPayLoc

@[expose] public noncomputable section

/-! L4, located: the walk in hand with re-normalisation exporting a paid run (`HandOutS`): at a live lender the look's
    run from the lender's root goes through `run_pay`; a dead owner is never met in hand (`dnf`). -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI
open Islands2 (Codes)
open Worlds (dead dead_mono)

section HandS

open BorrowCheck.BC FromBC

variable [Adts]
variable {GF : BundledGFunctors} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val Shape] [DecidableEq Loc]
  [IslandsTok GF (LCode Loc BCK Shape)] [IslandsIdxTok0 GF (LCode Loc BCK Shape)] [IslandsExTok GF] [LeafI GF BCK] [IslandsG GF (LCode Loc BCK Shape) interpI]
  [IslandsO GF (LCode Loc BCK Shape) interpI] [SeatReads GF (LCode Loc BCK Shape) Loc interpI]
  [IslandsIdxTok GF (LCode Loc BCK Shape) interpI] [IslandsIdx GF (LCode Loc BCK Shape) interpI]
  [IslandsFin GF (LCode Loc BCK Shape) interpI] [IslandsIdxW GF (LCode Loc BCK Shape) interpI]
  [IslandsIdxHead GF (LCode Loc BCK Shape) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

local notation "TP" => tProp GF (LCode Loc BCK Shape)

/-- The walk's result with the registry's datum at each crossed dead wrapper. -/
def HandOutS (w : World) (S : Mem.St GF) (c : Share CAtom BCK Shape × Loc) (U : Share CAtom BCK Shape)
    (ss : List SStepG) (old : Share CAtom BCK Shape) : TP :=
  iprop(∃ (Zs : SLog Loc BCK Shape) (Ds : List Atom) (b' : Shape) (m : Nat) (v : Val) (vs : List Val),
    ⌜LookDomS w (finOf Zs) (· ∈ Ds) (fun c => ∃ b xs, c.1 = .con b m xs) c U ss ∧
      ReadsPLG S c.2 U ss v ∧ Mem.IsCon (GF := GF) (Loc := Loc) v b' m vs ∧ TagAt w old b' m⌝ ∧
    evLog (GF := GF) Zs Ds)

theorem handOutS_map {w : World} {S : Mem.St GF} {c c' : Share CAtom BCK Shape × Loc} {old : Share CAtom BCK Shape}
    {U U' : Share CAtom BCK Shape} {ss ss' : List SStepG}
    (f : ∀ (Ds : List Atom) (L : Slot → (Share CAtom BCK Shape × Loc) → Prop) (E : Share CAtom BCK Shape × Loc → Prop)
      (v : Val), LookDomS w L (· ∈ Ds) E c U ss → ReadsPLG S c.2 U ss v →
      LookDomS w L (· ∈ Ds) E c' U' ss' ∧ ReadsPLG S c'.2 U' ss' v) :
    HandOutS (Val := Val) w S c U ss old ⊢@{TP} HandOutS (Val := Val) w S c' U' ss' old := by
  unfold HandOutS
  iintro ⟨%Zs, %Ds, %b', %m, %v, %vs, %⟨hR, hr, h1, h2⟩, Hl⟩
  obtain ⟨hR', hr'⟩ := f Ds _ _ v hR hr
  iexists Zs, Ds, b', m, v, vs
  isplit
  · ipureintro; exact ⟨hR', hr', h1, h2⟩
  · iexact Hl

end HandS

end BorrowCheck.BL.ResCore
