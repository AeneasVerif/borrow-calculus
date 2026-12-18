module

public import BorrowCheck.BL.Sem.RawI
public import BorrowCheck.BL.Sem.CertRefreshLoc
public import BorrowCheck.BL.Sem.CellLoc

@[expose] public noncomputable section

/-! L4, located: the switch hypotheses of the new reader (`complete-proof-final.md` §7, XR2′ … XR6′): `hC` (the
    certificate is `CertAt⁺`), `hX` (a lender is read as its key), `hU` (the meanings' unfolding is the concrete
    `Res`), `hR` (the judgements' reader token is the indexed one). False today, discharged at the kernel stage; a theorem takes `[RdrSwitch …]` only when it uses a field. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI (LCode LeafI)
open Islands2 (Codes)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

class RdrSwitch (GF : BundledGFunctors) (Loc Val K B : Type) [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B]
    [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
    (interp : outParam (LCode Loc K B → tProp GF (LCode Loc K B))) [IslandsG GF (LCode Loc K B) interp]
    [IslandsIdxTok GF (LCode Loc K B) interp] : Prop where
  hC : ∀ (u : Finset Atom) (ℓ : Loc) (r : Share CAtom K B),
    RawI.CertAt (GF := GF) u ℓ r = CertAtR (interp := interp) u ℓ r
  hX : ∀ (s : Slot) (X : Share CAtom K B) (ℓ : Loc),
    RawI.rawI (GF := GF) (Val := Val) (.life .show s X) ℓ = iprop(∃ p : LCode Loc K B, IslandsI.Key (GF := GF) s KMode.show (X, ℓ) p)
  hU : ∀ (L : Slot → LCode Loc K B → Prop) (D : Atom → Prop) (c R : LCode Loc K B),
    Codes.unf (W := World) L D c R ↔ R.2 = c.2 ∧ Res L D c R.1
  hR : RawI.RdI (GF := GF) (Loc := Loc) (K := K) (B := B) = iprop(∃ n : Nat, IslandsIdxTok.RdI (interp := interp) n)

instance rdrSwitchI {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp]
    [IslandsIdxTok GF (LCode Loc K B) interp] : RdrSwitch GF Loc Val K B interp where
  hC _ _ _ := by unfold RawI.CertAt; rfl
  hX _ _ _ := RawI.rawI_show
  hU _ _ _ _ := Iff.rfl
  hR := by unfold RawI.RdI; rfl

theorem rdI_switch {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp]
    [IslandsIdxTok GF (LCode Loc K B) interp] [RdrSwitch GF Loc Val K B interp] :
    RawI.RdI (GF := GF) (Loc := Loc) (K := K) (B := B) ⊣⊢@{T}
      iprop(∃ n : Nat, IslandsIdxTok.RdI (interp := interp) n) := by
  rw [RdrSwitch.hR (GF := GF) (Val := Val) (interp := interp)]; exact .rfl

theorem shrD_switch {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp]
    [IslandsIdxTok GF (LCode Loc K B) interp] [RdrSwitch GF Loc Val K B interp] {U : Share CAtom K B}
    {u : Finset Atom} {ℓ : Loc} :
    RawI.shrD (GF := GF) U u ℓ = shrDR (interp := interp) none U u ℓ := by
  unfold RawI.shrD shrDR RawI.lerD lerR
  simp only [RdrSwitch.hC (GF := GF) (Val := Val) (interp := interp)]

end BorrowCheck.BL.ResCore
