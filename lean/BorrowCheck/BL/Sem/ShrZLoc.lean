module

public import BorrowCheck.BL.Sem.Mem
public import BorrowCheck.BL.Sem.CodeLoc
public import BorrowCheck.BL.Logic.IslandsFz

@[expose] public noncomputable section

/-! L4, located: structural occurrences inside a located code (`SubX`, `SubD`, `PlugAt`) and contents without
    ends (`NoEnds`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B]

local notation "T" => tProp GF (LCode Loc K B)

variable [IslandsTok GF (LCode Loc K B)]

/-! ## Token-level facts of the share -/

/-! ## Contents without ends -/

section Tok

variable {u : Finset Atom} {t : Slot} {c : LCode Loc K B} {f : Finset (Islands2.End (LCode Loc K B))}

instance lerF_affineZ {c c' : LCode Loc K B} : Affine (lerF (GF := GF) c c') := by unfold lerF; exact fact_affine

end Tok

section Stab

theorem stable_bigSepL {α : Type} {Φ : α → T} (h : ∀ x, Stable (Φ x)) : ∀ l : List α, Stable ([∗list] x ∈ l, Φ x)
  | [] => stable_emp
  | x :: l => stable_sep (h x) (stable_bigSepL h l)

end Stab

end BorrowCheck.BL.RawI
