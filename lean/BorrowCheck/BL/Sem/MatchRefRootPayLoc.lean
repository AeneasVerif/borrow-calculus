module

public import BorrowCheck.BL.Sem.MatchRefRootLoc
public import BorrowCheck.BL.Sem.MatchRefPayLoc

@[expose] public noncomputable section

/-! L4, located: the root of case 4 with the pay pass. Case (A) needs no (DEAD-SELF) hypothesis; it is asked only
    on the walks in hand of case (B) (`RefWO`). -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI
open Worlds (dead dead_mono)

section Root

open BorrowCheck.BC FromBC

variable [Adts] {GF : BundledGFunctors} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val Shape] [DecidableEq Loc]
  [IslandsTok GF (LCode Loc BCK Shape)] [IslandsIdxTok0 GF (LCode Loc BCK Shape)] [IslandsExTok GF] [LeafI GF BCK] [IslandsG GF (LCode Loc BCK Shape) interpI]
  [IslandsO GF (LCode Loc BCK Shape) interpI] [SeatReads GF (LCode Loc BCK Shape) Loc interpI]
  [IslandsIdxTok GF (LCode Loc BCK Shape) interpI] [IslandsIdx GF (LCode Loc BCK Shape) interpI]
  [IslandsFin GF (LCode Loc BCK Shape) interpI] [IslandsIdxW GF (LCode Loc BCK Shape) interpI]
  [IslandsIdxHead GF (LCode Loc BCK Shape) interpI]

local notation "TP" => tProp GF (LCode Loc BCK Shape)

/-- Case (A) of case 4 with the pay pass: no (DEAD-SELF) hypothesis. -/
theorem matchRef_rootAS [RdrSwitch GF Loc Val BCK Shape interpI] [IslandsIdxDead GF (LCode Loc BCK Shape) interpI]
    {n : Nat} {w : World} {S : Mem.St GF}
    {g : Option ℚ} {s A β : CAtom} {X T₀ U R : Share CAtom BCK Shape} {ℓ : Loc}
    {Zs₀ : SLog Loc BCK Shape} {Ds₀ : List Atom} {ss : List SStepG} {b : Shape}
    {L₁ : Layout Shape} {p : List NStep}
    (hR : Res (finOf Zs₀) (· ∈ Ds₀) (.life .show s X, ℓ) R) (hle : w ⊩ R ≤ₕ .life .show A T₀)
    (hG : GetAtG (.ptr b (.life (.read U) β (.none L₁))) T₀ ss) (hl : LiveP w T₀ ss)
    (hb : Leaf.isRef (K := BCK) b = true) (hβ : dead w β = false) (hKR : KeyAfterRef ss)
    (hn : U.NarrowPathL p) (hlv : U.LiveOn p w) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗ alive s.atom ∗
      evLog (GF := GF) Zs₀ Ds₀ ∗ rawO g (.life .show s X) ℓ ⊢@{TP}
    upd (interp := interpI) (RefOut (Val := Val) n S g A β T₀ U ℓ ss b L₁ p) := by
  obtain ⟨ρ, rfl, hρ⟩ := ResF.inv_show hR
  iintro ⟨HR, #Hw, HS, #Ha, #Hl, HO⟩
  icases (rawO_showKey (GF := GF) (Val := Val) (g := g) (a := s) (R := X) (ℓ := ℓ)) $$ HO with ⟨%pk, HK, Hb⟩
  imod (match_refS (Val := Val) (n := n) (S := S) (Zs := Zs₀) (Ds := Ds₀) (R := ρ) (pk := pk) hρ
    (show_leHf_left hle) hG hl hb hβ (hKR.keyRP _) hn hlv) $$ [HR HS HK] with ⟨HR, HS, HK, %Zs', %Ds', %v, %ℓz,
      %ℓ_y, %Ly, %U', %k, %ℓk, %vk, %bk, %vs, %⟨h1, h2, h3, h4, h5, h6, h7, -, -, hfin⟩, #Hl'⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Ha
    isplitl [HK]; iexact HK; iexact Hl
  unfold RefOut
  imodintro
  isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
  iexists v, ℓz, ℓ_y, Ly, U', k, ℓk, vk, bk, vs
  isplit
  · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  iintro %T₀' %hS
  obtain ⟨R'', hR'', hle''⟩ := hfin T₀' hS
  iapply (ownOR_ownO (GF := GF) (Loc := Loc) (K := BCK) (B := Shape) (Val := Val))
  unfold ownOR
  iexists (.life .show s X)
  isplitl []
  · iapply (satFR_of_res (GF := GF) (Loc := Loc) (.lend hR'')
      (show_putS hle hS (fun _ => by simp [Share.hd, HdLend]) hle''))
    isplitl []; iexact Hw; iexact Hl'
  · iapply Hb; iexact HK

end Root

end BorrowCheck.BL.ResCore
