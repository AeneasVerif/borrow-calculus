module

public import BorrowCheck.BL.Typing.FieldsI
public import BorrowCheck.BL.Typing.EntryPL

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

/-! L6: the cells of a function entry, read as places. -/

set_option linter.concreteInstances false

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS pointsTo)
open Iris Iris.BI Timed

variable {GF : BundledGFunctors} [PLHeapGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

local notation "T" => tProp GF CI

/-- A cell holding `⊥` of a well-formed closed type is a place of the empty share of its layout. -/
theorem cell_ownI_empty {ℓ : PLoc} {τ : Ty} {L : Layout BC.Shape} (hwf : τ.WellFormed D .empty)
    (hL : layoutOf τ = L) : liftI (pointsTo (GF := GF) ℓ.kind ℓ.path (.bot τ)) ⊢@{T} ownI (.empty L) ℓ := by
  subst hL
  refine (liftI_mono (pointsTo_cell (D := D) (ℓ := ℓ) (v := .bot τ) (fun _ => nofun)
    (fits_of_hasLayout (by simp [PL.Value.HasLayout, PL.Value.layout]) hwf))).trans ?_
  refine Entails.trans ?_ ownI_of_rawI
  rw [rawI]

theorem cell_ownI_bot {E : PL.Env} {x : String} {τ : Ty} (hwf : τ.WellFormed D .empty) :
    liftI (pointsTo (GF := GF) (envLoc E x).kind (envLoc E x).path (.bot τ)) ⊢@{T}
      ownI (shareIn (Interp.ofLft fun _ => (⟨0, 0⟩ : CAtom)) (.bot τ)) (envLoc E x) := by
  rw [shareIn_ofLft_bot, shareOf_bot, Share.map_empty]
  exact cell_ownI_empty hwf rfl

theorem locals_ownI {E : PL.Env} : ∀ {l : List (String × Ty)}, (∀ q ∈ l, q.2.WellFormed D .empty) →
    liftI ([∗list] q ∈ l, pointsTo (GF := GF) (envLoc E q.1).kind (envLoc E q.1).path (.bot q.2)) ⊢@{T}
      [∗list] q ∈ l, ownI (shareIn (Interp.ofLft fun _ => (⟨0, 0⟩ : CAtom)) (.bot q.2)) (envLoc E q.1)
  | [], _ => .rfl
  | q :: _, hw => liftI_sep.mp.trans (sep_mono (cell_ownI_bot (hw q List.mem_cons_self))
      (locals_ownI fun r hr => hw r (List.mem_cons_of_mem _ hr)))

end BorrowCheck.BL.RulesI
