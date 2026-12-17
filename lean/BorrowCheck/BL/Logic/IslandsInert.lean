module

public import BorrowCheck.BL.Logic.Islands

@[expose] public noncomputable section

/-! L2: two facts of time over the named notions. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Timed
open Islands2 (Codes)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C]

theorem alive_of_incl {a b : Atom} : Timed.incl a b ∗ Timed.alive a ⊢@{tProp GF C} Timed.alive b :=
  Timed.now_sep.1.trans fun w _ => pure_elim_left fun hab => pure_elim_left fun ⟨hf, ha⟩ =>
    and_intro (pure_intro ⟨hf, fun hb => ha (w.dead_down hab hb)⟩) .rfl

/-- Two facts are one. -/
theorem fact_sep_fact {φ ψ : World → Prop} : fact φ ∗ fact ψ ⊢@{tProp GF C} fact fun w => φ w ∧ ψ w :=
  hence_sep.trans <| hence_mono <| now_sep.1.trans fun _ _ => pure_elim_left fun h₁ =>
    pure_elim_left fun ⟨hf, h₂⟩ => and_intro (pure_intro ⟨hf, h₁, h₂⟩) .rfl

end BorrowCheck.BL.IslandsI
