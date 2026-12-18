module

public import BorrowCheck.BL.Sem.LdFreshEnvLoc
public import BorrowCheck.BL.Spec.LdLoanOrder
public import BorrowCheck.BL.Sem.SeatLoc
public import BorrowCheck.BL.Sem.HeadCodesLoc
public import BorrowCheck.BL.Logic.IslandsIdxHead

@[expose] public noncomputable section

/-! L4, located (`ldloan`): an environment whose shared loan at a place was relent at its own lifetime is the old
    environment (its root is below the old root at the owner's order). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

set_option linter.concreteInstances false

variable [Adts]

open Iris Iris.BI Timed IslandsI
open ResCore
open BorrowCheck.BC FromBC

variable {GF : BundledGFunctors} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val BC.Shape]
  [DecidableEq Loc]
  [IslandsTok GF (LCode Loc BCK BC.Shape)] [IslandsIdxTok0 GF (LCode Loc BCK BC.Shape)] [IslandsExTok GF] [LeafI GF BCK]
  [IslandsG GF (LCode Loc BCK BC.Shape) interpI] [IslandsO GF (LCode Loc BCK BC.Shape) interpI]
  [IslandsFin GF (LCode Loc BCK BC.Shape) interpI]
  [IslandsIdxTok GF (LCode Loc BCK BC.Shape) interpI] [IslandsIdx GF (LCode Loc BCK BC.Shape) interpI]
  [IslandsIdxW GF (LCode Loc BCK BC.Shape) interpI] [IslandsIdxHead GF (LCode Loc BCK BC.Shape) interpI] [RdrSwitch GF Loc Val BCK BC.Shape interpI]

local notation "T" => tProp GF (LCode Loc BCK BC.Shape)

theorem ownI_le {τ τ' : Share CAtom BCK BC.Shape} {ℓ : Loc} (h : ∀ w : World, w ⊩ τ' ≤ₕ τ) :
    ownI τ' ℓ ⊢@{T} ownI τ ℓ := by
  unfold ownI SatF
  refine exists_mono fun _ => sep_mono_left <| exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
    and_mono_right <| sep_mono_right <| fact_mono fun w h' => ⟨h'.1, leHf_trans h'.2 (h w)⟩

/-- The relent environment gives the old one. -/
theorem envOwnL_relend {η : String → Loc} {ι : Interp CAtom} {Γ : LftCtx} {Ω Ω' : Env} {p : Place} {τ_l : Ty}
    {π : Path} {γ : Option LftVar} (hp : Env.PlaceProj Γ Ω p .noDerefShr (.shrLoan γ τ_l) π)
    (hw : Env.Write Ω π (.shrLoan γ (.shrLoan γ τ_l)) Ω') :
    envOwnL η ι Ω' ⊢@{T} envOwnL η ι Ω := by
  obtain ⟨hpx, hπ, hpos, hlook, hP⟩ := hp
  rename_i x P i τx Pi
  obtain ⟨hπ', rfl, hlook', hW⟩ := hw
  rw [hπ] at hπ'
  cases hπ'
  rw [hlook] at hlook'
  cases hlook'
  rename_i τx'
  have hb := env_binding hpos hlook
  have hle := shareIn_write_relend (ι := ι) (W := World) hP hW
  obtain ⟨bs⟩ := Ω
  have hb' : bs[i]? = some (x, τx) := hb
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.1 hb'
  have hs : (bs.set i (x, τx'))[i]? = some (x, τx') := by simp [hi]
  have hacc := BigSepL.bigSepL_insert_acc (PROP := T)
    (Φ := fun _ q => ownI (GF := GF) (shareIn ι q.2) (η q.1)) hs
  have hu : (bs.set i (x, τx')).set i (x, τx) = bs := by rw [List.set_set, ← he, List.set_getElem_self]
  have eU : Env.update ⟨bs⟩ i τx' = ⟨bs.set i (x, τx')⟩ := by simp only [Env.update, hb']
  rw [eU]
  unfold envOwnL
  iintro H
  icases hacc $$ H with ⟨H1, H2⟩
  ihave H1 := (ownI_le (GF := GF) (Loc := Loc) (ℓ := η x) hle) $$ H1
  ihave H2 := H2 $$ %(x, τx) H1
  rw [hu]
  iexact H2

end BorrowCheck.BL.RawI
