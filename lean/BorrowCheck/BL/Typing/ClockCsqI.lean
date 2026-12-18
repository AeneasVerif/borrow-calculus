module

public import BorrowCheck.BL.Typing.ClockPtrI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L5: consequence relative to `Γ`. The ghost part of a rule is one entailment `now φ ∗ P ⊢ upd Q` in the
    registry's logic, with the facts `φ` the clock gives about `Γ`; plain Iris resources cross by OUT / IN. -/

namespace BorrowCheck.BL.Clock

variable [Adts]

open Iris Iris.BI BorrowCheck.BC BorrowCheck.BL.Timed BorrowCheck.BL.IslandsI FromBC RawI

universe uG

section Csq

variable {GF : BundledGFunctors.{uG, uG, uG}} {ι : Interp CAtom} {F : Iface} {Γ : LftCtx}
  {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B]
  [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF]
  [IslandsTokBind GF (LCode Loc K B)]
  {interpR : LCode Loc K B → tProp GF (LCode Loc K B)}
  [IslandsG GF (LCode Loc K B) interpR] [IslandsEx GF (LCode Loc K B) interpR]
  {P P' Q J : tProp GF (LCode Loc K B)} {R : IProp GF} {φ : World → Prop}

theorem clG_upd' (h : P ⊢ upd (interp := interpR) Q) :
    ClG (interpR := interpR) ι F Γ P ⊢ |==> ClG (interpR := interpR) ι F Γ Q :=
  (clG_mono h).trans clG_run

theorem clG_updE' (hE : ClExists GF (LCode Loc K B) interpR) {X : Type} {Q : X → tProp GF (LCode Loc K B)}
    (h : P ⊢ upd (interp := interpR) iprop(∃ x, Q x)) :
    ClG (interpR := interpR) ι F Γ P ⊢ |==> ∃ x, ClG (interpR := interpR) ι F Γ (Q x) :=
  (clG_upd' h).trans (BIUpdate.mono (clG_exists hE))

/-- EX, then OUT of two plain resources that depend on the witness. -/
theorem clG_updEOut2 (hE : ClExists GF (LCode Loc K B) interpR) {X : Type} {R₁ R₂ : X → IProp GF}
    {Q : X → tProp GF (LCode Loc K B)} (h : P ⊢ upd (interp := interpR) iprop(∃ x, liftI (R₁ x) ∗ liftI (R₂ x) ∗ Q x)) :
    ClG (interpR := interpR) ι F Γ P ⊢ |==> ∃ x, R₁ x ∗ R₂ x ∗ ClG (interpR := interpR) ι F Γ (Q x) :=
  (clG_updE' hE h).trans (BIUpdate.mono (exists_mono fun _ => clG_embed.mp.trans (sep_mono_right clG_embed.mp)))

theorem clG_in' (h : iprop(liftI R ∗ P') ⊢ P) :
    R ∗ ClG (interpR := interpR) ι F Γ P' ⊢ ClG (interpR := interpR) ι F Γ P :=
  clG_embed.mpr.trans (clG_mono h)

/-- IN, curried (no update). -/
theorem clG_inC (h : iprop(liftI R ∗ P') ⊢ P) :
    R ⊢ ClG (interpR := interpR) ι F Γ P' -∗ ClG (interpR := interpR) ι F Γ P :=
  wand_intro (clG_in' h)

theorem clG_updIn2 {R' : IProp GF} (h : iprop(liftI R ∗ liftI R' ∗ P) ⊢ upd (interp := interpR) Q) :
    R ⊢ R' -∗ ClG (interpR := interpR) ι F Γ P -∗ |==> ClG (interpR := interpR) ι F Γ Q :=
  wand_intro (wand_intro (sep_assoc.1.trans ((sep_mono_right (clG_in' .rfl)).trans
    ((clG_in' .rfl).trans (clG_upd' h)))))

/-- The open form (the reader's token in the registry, e.g. inside a read's give-back). -/
theorem clGo_updInE (hE : ClExists GF (LCode Loc K B) interpR) {X : Type} {Q : X → tProp GF (LCode Loc K B)}
    (h : iprop(liftI R ∗ P) ⊢ upd (interp := interpR) iprop(∃ x, Q x)) :
    R ⊢ ClGo (interp := interpR) ι F Γ P -∗ |==> ∃ x, ClGo (interp := interpR) ι F Γ (Q x) :=
  wand_intro (clGo_embed.mpr.trans ((clGo_mono h).trans (clGo_run.trans (BIUpdate.mono (clGo_exists hE)))))

end Csq

end BorrowCheck.BL.Clock
