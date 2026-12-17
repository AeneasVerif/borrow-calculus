module

public import BorrowCheck.BL.Typing.AdequacyLienI
public import BorrowCheck.BL.Sem.ResCFinLoc
public import BorrowCheck.BL.Logic.ModelLdRdIsl
public import BorrowCheck.BL.Logic.ModelLdBrkSeat
public import BorrowCheck.BL.Logic.IslandsIdx
public import BorrowCheck.BL.Sem.CertRLoc
public import BorrowCheck.BL.Logic.ModelLdTLO

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

/-! L7: the code laws of the lodger's realisation at the real located codes: `LienUnfLaws` (`LCode`, `XCode`),
    `LienSeatLaws` (`LCode`), and the indexed interface's codes at `XCode`; at `LCode` the interface's codes are the
    reader's `idxCodesR`, equal to the lodger's by `rfl` (`idx_eq_liens_loc`). The cell half of the seat fact FAILS
    (`same_celled_fails_loc`). -/

namespace BorrowCheck.BL.Islands2.Lodger

open RawI (LCode)

open IslandsI (IdxCodes)

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K]
  [DecidableEq B]

instance lienUnfLawsLoc : LienUnfLaws World (LCode Loc K B) where
  unfSC_world hw h := ⟨h.1, h.2.1.mono hw (fun _ _ x => x) (fun _ x => x), h.2.2⟩
  unfSC_mono hL hD h := ⟨h.1, h.2.1.mono le_rfl hL hD, ResCore.ResF.mono hL hD h.2.2⟩
  unfSC_fin h := by
    obtain ⟨D₁, h₁, r₁⟩ := ResCore.ResC.fin h.2.1
    obtain ⟨D₂, h₂, r₂⟩ := ResCore.ResF.fin h.2.2
    refine ⟨D₁ ++ D₂, fun a ha => ?_, h.1, r₁.mono le_rfl (fun _ _ x => x) (fun _ ha => List.mem_append_left _ ha),
      ResCore.ResF.mono (fun _ _ x => x) (fun _ ha => List.mem_append_right _ ha) r₂⟩
    rcases List.mem_append.1 ha with ha | ha
    exacts [h₁ a ha, h₂ a ha]

/-- `same` gives `seat c' = seat c` but not `celled c'`, even from a celled `c`. -/
theorem same_celled_fails_loc (s : Slot) (L₀ : Layout B) (ℓ : Loc) :
    ¬ ∀ (L : Slot → LCode Loc K B → Prop) (D : Atom → Prop) (c c' : LCode Loc K B),
      Liens.same (W := World) L D c c' → Seat.SeatCodes.celled c → Seat.SeatCodes.celled c' := fun h =>
  let ⟨hs, hc, hn⟩ := ResCore.same_celled_fails (K := K) (fun _ _ => False) (fun _ => False) s L₀ ℓ
  hn (h _ _ _ _ hs hc)

instance lienSameUnfLoc : LienSameUnf World (LCode Loc K B) where
  same_unf h := h

end BorrowCheck.BL.Islands2.Lodger
