module

public import BorrowCheck.BL.Sem.SeatLvlLoc
public import BorrowCheck.BL.Spec.InvertLeEv

@[expose] public noncomputable section

/-! The level of an unguarded place, from its type: a place owned at a share that is solid once every atom is dead
    (the share of every BC type is) is guarded at some level. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

variable {σ τ : Share CAtom K B} {ℓ : Loc}

/-- Below a share solid at the end, a share solid at the end. -/
theorem solid_of_le {w : World} (hl : w ⊩ σ ≤ τ) (hτ : τ.silent (fun _ => true) = false) :
    σ.silent (fun _ => true) = false := by
  obtain ⟨v, hv, hd⟩ := exists_dead_all w (σ.spine ++ τ.spine)
  have h1 := Share.silent_spine σ fun a ha => hd a (List.mem_append_left _ ha)
  have h2 := Share.silent_spine τ fun a ha => hd a (List.mem_append_right _ ha)
  cases hs : σ.silent (fun _ => true)
  · rfl
  · have := silent_of_le (le_mono hl hv) (by rw [h1, hs])
    rw [h2, hτ] at this
    cases this

/-- The head of a share has something to seat on: not vacant, not a key over vacancy. -/
def _root_.BorrowCheck.BL.Share.seatable : Share CAtom K B → Bool
  | .none _ => false
  | .pin _ σ => σ.seatable
  | .life (.edit _ _) _ (.none _) => false
  | .life (.read _) _ (.none _) => false
  | _ => true

theorem seatable_of_solid : ∀ {σ : Share CAtom K B}, σ.silent (fun _ => true) = false → σ.seatable = true
  | .pin _ σ, h => seatable_of_solid (σ := σ) (by simpa [Share.silent] using h)
  | .life (.edit _ _) _ σ, h | .life (.read _) _ σ, h => by
    cases σ <;> simp_all [Share.silent, Share.seatable]
  | .none _, h => by simp [Share.silent] at h
  | .val _, _ | .empty _, _ | .tuple _, _ | .variant _ _, _ | .ptr _ _, _ | .nom _ _ _ _, _ | .fn _ _ _, _
  | .ex _ _, _ | .life .none _ _, _ | .life .show _ _, _ => rfl

/-- An unfolding solid at the end of a deeply normal share leaves its head seatable: the unfolding opens no dead
    claim at the head (the share is normal) and a key over vacancy unfolds to a vacant head. -/
theorem seatable_of_res {L : Slot → LCode Loc K B → Prop} {D : Atom → Prop} {d : CAtom → Bool}
    (hD : ∀ e : Slot, D e.atom → d e = true) :
    ∀ {q : LCode Loc K B} {R : Share CAtom K B}, ResCore.Res L D q R → q.1.dnf d = true →
      R.silent (fun _ => true) = false → q.1.seatable = true := by
  intro q R h
  induction h with
  | keep => exact fun _ hs => seatable_of_solid hs
  | tuple | con | ex | ptr | lend => exact fun _ _ => rfl
  | pin _ ih => exact fun hn hs => ih (by simpa [Share.dnf] using hn) (by simpa [Share.silent] using hs)
  | @edit C P σ R_C e ℓ _ _ =>
    intro _ hs
    cases σ with
    | none L => simp [Share.silent] at hs
    | _ => rfl
  | @editD C P σ R_C R e ℓ _ _ hr _ _ =>
    intro _ hs
    cases σ with
    | none L => cases hr; simp [Share.silent] at hs
    | _ => rfl
  | claim hd => exact fun hn _ => by simp [Share.dnf, hD _ hd] at hn
  | rd => exact fun _ hs => by simp [Share.silent] at hs

/-- A deeply normal content with a seatable head is seated at some level. -/
theorem seat_of_seatable : ∀ (σ : Share CAtom K B), σ.seatable = true →
    dnfN σ ∗ rawI σ ℓ ⊢@{T} upd iprop(∃ l, SeatR l σ ℓ)
  | .val k, _ => seat_cell (.val k)
  | .empty L, _ => seat_cell (.empty L)
  | .tuple σs, _ => seat_cell (.tuple σs)
  | .ptr b ρ, _ => seat_cell (.ptr b ρ)
  | .fn (.decl k) ats b, _ => seat_cell (.fn k ats b)
  | .fn (.ty k) ats b, _ => sep_elim_right.trans (rawI_fnTy.trans false_elim)
  | .variant b alts, _ => by
    rcases alts with _ | ⟨⟨n, σs⟩, _ | ⟨_, _⟩⟩
    · rw [rawI, rawAltsI]; exact sep_elim_right.trans false_elim
    · exact seat_cell (.variant b n σs)
    · rw [rawI, rawAltsI]; exact sep_elim_right.trans false_elim
  | .nom _ _ _ _, _ => by rw [rawI]; exact sep_elim_right.trans false_elim
  | .ex xs ρ, _ => by
    cases ρ with
    | variant b alts =>
      rcases alts with _ | ⟨⟨n, σs⟩, _ | ⟨_, _⟩⟩
      · rw [rawI_ex_variant, rawAltsI_at]; exact sep_elim_right.trans (sep_elim_right.trans false_elim)
      · exact seat_cell (.ex (.variant b n σs))
      · rw [rawI_ex_variant, rawAltsI_at]; exact sep_elim_right.trans (sep_elim_right.trans false_elim)
    | _ => rw [rawI_ex_other (by intro _ _ e; cases e)]; exact sep_elim_right.trans false_elim
  | .none L, h => by simp [Share.seatable] at h
  | .pin x ρ, h => by
    have ih := seat_of_seatable ρ (by simpa [Share.seatable] using h)
    rw [show rawI (GF := GF) (.pin x ρ) ℓ = iprop(⌜Mem.addr GF ℓ = x⌝ ∧ rawI ρ ℓ) by rw [rawI]]
    iintro ⟨#HD, %hx, HR⟩
    imod ih $$ [HR] with ⟨%l, HS⟩
    · isplitl []; iapply (dnfN_pin (GF := GF) (Loc := Loc) (K := K) (B := B) (x := x) (σ := ρ)).1; iexact HD
      iexact HR
    imodintro
    iexists l
    iapply (seatR_pin_mk (GF := GF) (l := l) (x := x) (σ₁ := ρ) (ℓ := ℓ) hx); iexact HS
  | .life .none a P, _ => sep_elim_right.trans seat_loan
  | .life .show a P, _ => sep_elim_right.trans seat_show
  | .life (.read U) a ρ, h => by
    cases ρ with
    | none L => simp [Share.seatable] at h
    | _ =>
      rw [rawI]
      · exact sep_elim_right.trans false_elim
      · intro L e; cases e
  | .life (.edit C P) a ρ, h => by
    by_cases hn : ∃ L, ρ = .none L
    · obtain ⟨L, rfl⟩ := hn
      simp [Share.seatable] at h
    have hnn : ∀ L, ρ ≠ .none L := fun L e => hn ⟨L, e⟩
    rw [rawI_owner hnn]
    iintro ⟨#HD, #HL, HK, HO⟩
    unfold ownerK
    icases HO with (⟨#Hd, HR⟩ | ⟨%t, %U, %lt, %ls, %⟨e, hlt⟩, #Hi, #HLU, HC, #Ht, #Hs⟩)
    · ihave %f := ((dnfN_owner_dead (GF := GF) (Loc := Loc) (K := K) (B := B) (C := C) (P := P) (ρ := ρ) (a := a) hnn :
        dnfN (GF := GF) (Loc := Loc) (.life (.edit C P) a ρ) ∗ †a.atom ⊢@{T} iprop(False)).trans false_elim :
          _ ⊢@{T} ⌜False⌝) $$ [HD Hd]
      · isplitl []; iexact HD; iexact Hd
      exact f.elim
    subst e
    imodintro
    iexists lt - 1
    iapply (seatR_owner_mk (GF := GF) (l := lt - 1) (C := C) (P := P) (σ' := .life .none t U) (a := a) (ℓ := ℓ)
      (fun _ e => by cases e))
    isplitr [HC]
    · isplitl []; iexact HL
      isplitl []
      · unfold ownerGuard; iright; iexists t, U; isplit; ipureintro; rfl; iexact Hi
      iexact HK
    · iapply (seatK_mk_live (GF := GF) (l := lt - 1) (a := a.atom) (s := a) (t := t) (P := P) (U := U) (ℓ := ℓ)
        ⟨hlt, by linarith⟩)

      iframe HC; iframe Hi HLU Ht Hs

/-- A place owned at a share solid at the end is guarded at some level. -/
theorem own_lvl [IslandsTokBind GF (LCode Loc K B)] [IslandsEx GF (LCode Loc K B) interpI]
    [IslandsFin GF (LCode Loc K B) interpI] (hτ : τ.silent (fun _ => true) = false) :
    ownI τ ℓ ⊢@{T} upd iprop(∃ l, ownG l τ ℓ) := by
  iintro HO
  imod (own_dnf (τ := τ) (ℓ := ℓ)) $$ HO with ⟨%σ, Hs, #HD, HR⟩
  ihave ⟨%r, %Zs, %Ds, %hu, HE, #Hle⟩ := satF_openAt (GF := GF) (σ := σ) (ℓ := ℓ) (p := ((τ, ℓ) : LCode Loc K B)) $$ Hs
  ihave ⟨#HDs, HE⟩ := evLog_deaths (GF := GF) (Zs := Zs) (Ds := Ds) $$ HE
  ihave %hd := deaths_dnf (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) (Ds := Ds) $$ [HDs HD]
  · isplitl []; iexact HDs; iexact HD
  have hc : leF (GF := GF) ((r, ℓ) : LCode Loc K B) (τ, ℓ) ⊢@{T} ⌜r.silent (fun _ => true) = false⌝ :=
    fact_elim.trans (now_elim fun _ h => solid_of_le (leHf_le h.2) hτ)
  ihave %hs := hc $$ Hle
  obtain ⟨d, hD, hn⟩ := hd
  have hseat : σ.seatable = true :=
    seatable_of_res (L := finOf Zs) (D := (· ∈ Ds)) hD (q := (σ, ℓ)) (R := r)
      (show ResCore.unfR _ _ ((σ, ℓ) : LCode Loc K B) (r, ℓ) from hu).2 hn hs
  imod seat_of_seatable (GF := GF) (ℓ := ℓ) σ hseat $$ [HR] with ⟨%l, HS⟩
  · isplitl []; iexact HD; iexact HR
  ihave ⟨%hcl, HS⟩ := rawI_seated_celled (GF := GF) (σ := σ) (ℓ := ℓ) (l := l) (ℓ' := ℓ) $$ HS
  imodintro
  iexists l
  unfold ownG
  iexists σ
  unfold GuardR GuardC
  isplitl [HE]
  · unfold SatF
    iexists ((r, ℓ) : LCode Loc K B), Zs, Ds
    isplit; ipureintro; exact hu
    isplitl [HE]; iexact HE; iexact Hle
  isplit; ipureintro; exact ⟨hcl, rfl⟩; iexact HS

end BorrowCheck.BL.RawI
