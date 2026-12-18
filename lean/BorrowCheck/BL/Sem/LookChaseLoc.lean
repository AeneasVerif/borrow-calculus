module

public import BorrowCheck.BL.Sem.NavRLoc
public import BorrowCheck.BL.Sem.HeadFpLoc
public import BorrowCheck.BL.Sem.HeadCodesLoc
public import BorrowCheck.BL.Sem.LookPureLoc
public import BorrowCheck.BL.Logic.IslandsIdxHead

@[expose] public noncomputable section

/-! L4, located: the head chase (I-18, `IslandsIdxHead`) at the look's dead claim. `nav_claim_deadN` is (NAV-CLAIM)
    keeping the island's certificate; `look_chase` follows it to an island normal at the reader's head.
    `cutLender_normal`: a chase-normal code whose lender's content has a dead claim at its head. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI (LCode LeafI rawI rawsI rawAltsI interpI ownerK)
open Islands2 (Codes HeadNormalR)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

section Chase

variable [IslandsG GF (LCode Loc K B) interpI] [SeatReads GF (LCode Loc K B) Loc interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsFin GF (LCode Loc K B) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

/-- (NAV-CLAIM) with the dead island's certificate at the reader's index. -/
theorem nav_claim_deadN [RdrSwitch GF Loc Val K B interpI] {n : Nat} {u : Finset Atom} {ℓ : Loc} {t : Slot}
    {P : Share CAtom K B} :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ aliveD u ∗ dead t.atom ∗
      CertAtTN (interp := interpI) n u ℓ (.life .none t P) ⊢
      upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
        ∃ (c_t : LCode Loc K B) (f_t : Finset (Islands2.End (LCode Loc K B))) (d : Finset Atom),
          ⌜c_t.2 = ℓ⌝ ∧ (liftI (IslandsTok.FinR t c_t f_t) ∗ SatF c_t ((P, ℓ) : LCode Loc K B) ∗ aliveD d ∗
            liftI (IslandsIdxTok.FzRN (interp := interpI) n t d c_t f_t))) := by
  iintro ⟨HR, #Ha, #Hd, Hc⟩
  imod (nav_st (GF := GF) (n := n) (u := u) (ℓ := ℓ) (r := .life .none t P)) $$ [HR Ha Hc]
    with ⟨%r_c, %Zs, %Ds, %⟨hr, hn⟩, -, HN⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact Hc
  obtain rfl := res_claim_top hr hn
  ihave HN := (navSt_unfold (GF := GF) (n := n) (u := u) (σ := .life .none t P) (ℓ := ℓ)).1 $$ HN
  icases HN with ⟨%t₀, %d, %c, %f, %g, %hg, #Hf, #Hc, HS, HW⟩
  ihave ⟨%he, HS⟩ := (pure_keep (strip_claim_mem (GF := GF) (g := g) (t := t) (P := P) (ℓ := ℓ))) $$ HS
  ihave #Had := (aliveD_covers (GF := GF) (C := LCode Loc K B)) $$ [Ha Hc]
  · isplitl []; iexact Ha; iexact Hc
  ispecialize HW $$ HS
  imod HW with HR
  have hl := IslandsIdx.fz_claimS (GF := GF) (interp := interpI) (n := n) (s := t₀) (d := d) (c := c) (K := .rdI n)
    (hg he) rfl
  simp only [Cap.tok] at hl
  imod hl $$ [HR Hd Had Hf] with ⟨HR, %ct, %ft, HSat, #HFin, #HFz⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hd; isplitl []; iexact Had; iexact Hf
  unfold SatF
  icases HSat with ⟨%R, %Zs', %Ds', %hu, #Hl', #Hle⟩
  have hfe : leF (GF := GF) R ((P, ℓ) : LCode Loc K B) ⊢ now (fun w => Codes.le (W := World) w R ((P, ℓ) : LCode Loc K B)) :=
    fact_elim
  ihave Hw := hfe $$ Hle
  ihave %hloc := (now_elim (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF)
    (ν := fun w => Codes.le (W := World) w R ((P, ℓ) : LCode Loc K B)) (φ := R.2 = ℓ) fun _ h => h.1) $$ Hw
  have hu' := ((RdrSwitch.hU (GF := GF) (Val := Val) (interp := interpI) _ _ _ _).1 hu).1
  imodintro
  isplitl [HR]; iexact HR
  iexists ct, ft, d
  isplit
  · ipureintro; exact hu'.symm.trans hloc
  isplitl []; iexact HFin
  isplitl []
  · iexists R, Zs', Ds'
    isplit
    · ipureintro; exact hu
    isplitl []; iexact Hl'; iexact Hle
  isplitl []; iexact Had; iexact HFz

variable [IslandsIdxHead GF (LCode Loc K B) interpI]

/-- The chase at the look's dead claim: (NAV-CLAIM), then ONE use of I-18 from the claim's island, every island of
    the chain certified at the reader's index, the last one normal at the reader's head. -/
theorem look_chase [RdrSwitch GF Loc Val K B interpI] {n : Nat} {u : Finset Atom} {ℓ : Loc} {t : Slot}
    {P : Share CAtom K B} :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ aliveD u ∗ dead t.atom ∗
      CertAtTN (interp := interpI) n u ℓ (.life .none t P) ⊢
      upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
        ∃ (c_t : LCode Loc K B) (f_t : Finset (Islands2.End (LCode Loc K B))) (d : Finset Atom)
          (L Zs : SLog Loc K B),
          ⌜c_t.2 = ℓ ∧ L.head? = some (t, c_t, f_t)⌝ ∧
          (liftI (IslandsTok.FinR t c_t f_t) ∗ SatF c_t ((P, ℓ) : LCode Loc K B) ∗ aliveD d ∗
            now (fun w => List.IsChain (FzLinkS (C := LCode Loc K B) Zs w) L ∧
              ∀ z, L.getLast? = some z → HeadNormalR w z.2.1 z.2.2) ∗
            evFin (GF := GF) Zs ∗
            [∗list] z ∈ L, liftI (IslandsIdxTok.FzRN (interp := interpI) n z.1 d z.2.1 z.2.2))) := by
  iintro ⟨HR, #Ha, #Hd, #Hc⟩
  imod (nav_claim_deadN (GF := GF) (n := n) (u := u) (ℓ := ℓ) (t := t) (P := P)) $$ [HR Ha Hd Hc]
    with ⟨HR, %c_t, %f_t, %d, %hloc, #HF, HSat, #Had, #HFz⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; isplitl []; iexact Hd; iexact Hc
  have hch := IslandsIdxHead.fz_chaseN (GF := GF) (C := LCode Loc K B) (interp := interpI) (n := n)
    (K := .rdI n) (t := t) (d := d) (c := c_t) (f := f_t) ⟨rfl, rfl⟩
  simp only [Cap.tok] at hch
  imod hch $$ [HR Had HFz] with ⟨HR, %L, %Zs, %hh, Hn, HZ, HL⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Had; iexact HFz
  imodintro
  isplitl [HR]; iexact HR
  iexists c_t, f_t, d, L, Zs
  isplit
  · ipureintro; exact ⟨hloc, hh⟩
  isplitl []; iexact HF
  isplitl [HSat]; iexact HSat
  isplitl []; iexact Had
  isplitl [Hn]; iexact Hn
  isplitl [HZ]; iexact HZ
  iexact HL

end Chase

section Cut

open Worlds (dead)

