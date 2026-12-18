module

public import BorrowCheck.BL.Logic.IslandsModel

@[expose] public noncomputable section

/-! L3: lemmas of the lodger's model moved from the old model (`ModelFz`). -/

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Timed
open Islands2 (Codes)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] {interp : C → tProp GF C}

omit [Codes World C] in
theorem out_ex {w : World} {α : Type} {A : α → IProp GF} :
    (Graded.embed iprop(∃ a, A a) : LP GF C) ⊢ (iprop(∃ a, liftI (A a)) : tProp GF C) w :=
  Graded.embed_exists.1.trans <| exists_elim fun a =>
    (exists_intro (Ψ := fun a => (liftI (A a) : tProp GF C) w) a).trans
      (Pw.exists_at (Φ := fun a => (liftI (A a) : tProp GF C))).2

end BorrowCheck.BL.IslandsI
