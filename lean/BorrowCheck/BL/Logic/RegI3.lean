module

public import BorrowCheck.BL.Logic.RegI2

@[expose] public section

/-! The registry, continued: shown islands (the lender's take and put under the writer's token, `lendShow`,
    `done`) and what a held end says of its code. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le ler settles settlesOn fits)

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  {interp : C → W → LPropI GF C} [Laws W C]

/-! The gate. -/

/-! What a held end says of its code. -/

omit [IWorld W] [Codes W C] [DecidableEq C] [RegG GF W C] [Laws W C] in
theorem fresh_view (V : NMap C) (n : Nat) : ∃ k, get? V (Nat.pair n k) = none := by
  refine ⟨((FiniteMap.toList V).map (·.1)).sum + 1, ?_⟩
  refine LawfulFiniteMap.toList_get?_none.mp fun v hv => ?_
  have hsum : ∀ (l : List Nat) x, x ∈ l → x ≤ l.sum := fun l x hx => by
    induction l with
    | nil => simp at hx
    | cons y l ih =>
      rcases List.mem_cons.1 hx with rfl | h
      · simp
      · have := ih h; simp; omega
  have h1 : Nat.pair n (((FiniteMap.toList V).map (·.1)).sum + 1) ≤ ((FiniteMap.toList V).map (·.1)).sum :=
    hsum _ _ (List.mem_map_of_mem (f := (·.1)) hv)
  have h2 := Nat.right_le_pair n (((FiniteMap.toList V).map (·.1)).sum + 1)
  simp only at h1
  omega

/-! `lendShow`: a new island, shown at once, its content of its code. -/

/-! `dropClaim` and `addView`. -/

end BorrowCheck.BL.Islands2
