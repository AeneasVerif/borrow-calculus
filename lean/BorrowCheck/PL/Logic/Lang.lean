module

public import BorrowCheck.PL.Step
public import Iris.ProgramLogic.Language

@[expose] public section

namespace BorrowCheck.PL

open Iris Iris.ProgramLogic

variable {D : BC.DeclCtx}

/-- PL's configurations as a language: no observations, no forks; the values are the ends
    under the empty stack. -/
instance instLanguage (D : BC.DeclCtx) : Language (Cfg D) State Empty Final where
  primStep x _ y := y.2.2 = [] ∧ Step D x (y.1, y.2.1)
  toVal := Cfg.final?
  ofVal o := ⟨.fin o, []⟩
  coe_of_toVal_eq_some h := (Cfg.final?_eq_some.mp h).symm
  toVal_coe _ := rfl
  val_stuck h := h.2.not_final

/-- A deeper stack is an evaluation context. -/
instance instContext (K₀ : List Kont) : Language.Context (Cfg.under K₀ : Cfg D → Cfg D) where
  toVal_eq_none_fill {c} h := by
    obtain ⟨code, K⟩ := c
    cases code with
    | stmt s => rfl
    | block b => rfl
    | fin o =>
      cases K with
      | nil => simp [ToVal.toVal, Cfg.final?] at h
      | cons k K => rfl
  primStep_fill h := ⟨h.1, h.2.under K₀⟩
  primStep_fill_inv hv h := by
    obtain ⟨c', rfl, hs⟩ := Step.under_inv hv h.2
    exact ⟨c', rfl, h.1, hs⟩

theorem primStep_iff {c c' : Cfg D} {S S' : State} {obs : List Empty} {efs : List (Cfg D)} :
    PrimStep.primStep (c, S) obs (c', S', efs) ↔ efs = [] ∧ Step D (c, S) (c', S') := Iff.rfl

/-- Safety of the language is safety of the small-step semantics. -/
theorem notStuck_iff {c : Cfg D} {S : State} :
    PrimStep.NotStuck (c, S) ↔ ¬ Stuck D (c, S) := by
  constructor
  · rintro (hv | ⟨obs, c', S', efs, -, hs⟩) ⟨hf, hn⟩
    · rw [show ToVal.toVal c = c.final? from rfl, hf] at hv
      cases hv
    · exact hn _ hs
  · intro h
    by_cases hf : c.final? = none
    · right
      by_contra hr
      exact h ⟨hf, fun y hy => hr ⟨[], y.1, y.2, [], rfl, hy⟩⟩
    · left
      exact Option.isSome_iff_ne_none.mpr hf

end BorrowCheck.PL

end
