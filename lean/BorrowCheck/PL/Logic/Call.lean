module

public import BorrowCheck.PL.Logic.Assign
public import BorrowCheck.PL.Logic.Frame

@[expose] public section

namespace BorrowCheck.PL.Logic

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF]

/-- The body of a call under its frame: it returns with `R`, from which the return is
    made: the value of the output variable, the caller's state once the frame is popped,
    and the cell of the destination; `Q` is what holds once the cell is written. -/
theorem wp_callee {D : BC.DeclCtx} {p : BC.Place} {b : BC.Block} {Q R : IProp GF}
    {Φ : BC.Result → IProp GF} :
    wpB D b (fun res => iprop(⌜res = .«return»⌝ ∗ R)) ∗
      (∀ S₁, stateInterp D S₁ -∗ R ={⊤}=∗ ∃ v_out S₂ v_dest k π,
        ⌜EvalOp D S₁ (.move BC.outPlace) v_out ∧ PopFrame S₁ S₂ ∧ Place D S₂ p v_dest π ∧
          ValuesCompatible D v_out v_dest⌝ ∗
        stateInterp D S₂ ∗ pointsTo k π v_dest ∗ (pointsTo k π v_out -∗ Q)) ∗
      (Q -∗ Φ .unit) ⊢@{IProp GF}
    WP (⟨.block b, [.call p]⟩ : Cfg D) {{ finalPost Φ }} := by
  unfold wpB
  iintro ⟨Hwp, Hret, HΦ⟩
  iapply wp_under [.call p]
  iapply Iris.wp_wand $$ Hwp
  iintro %o H
  cases o with
  | abort =>
    iapply wp_pop (o' := .abort) (fun _ => .unwind) (fun _ _ h => by cases h; rfl)
    simp only [finalPost]
    ipureintro
    trivial
  | res r =>
    simp only [finalPost]
    icases H with ⟨%hr, HR⟩
    subst hr
    iapply wp_lift rfl
    iintro %S₁ HS₁
    icases +keep stateInterp_laid $$ HS₁ with %hS₁
    imod Hret $$ %S₁ HS₁ HR with ⟨%v_out, %S₂, %v_dest, %k, %π, %hf, HS₂, Hpt, Hclose⟩
    imod pointsTo_write (D := D) (Pi := []) (w := v_out) (.empty rfl rfl) (.empty rfl rfl)
      hf.2.2.2 (hS₁.evalOp hf.1) $$ HS₂ Hpt with ⟨%S₃, %hw, HS₃, Hpt⟩
    have hw' := Path.append_nil π ▸ hw
    imodintro
    isplitr
    · ipureintro
      exact ⟨_, .callReturn hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 hw'⟩
    · iintro !> %c' %S' %hstep -
      cases hstep with
      | callReturn h₁ h₂ h₃ h₄ h₅ =>
        cases hf.1.deterministic _ h₁
        cases hf.2.1.deterministic _ h₂
        obtain ⟨rfl, rfl⟩ := hf.2.2.1.deterministic h₃
        cases StateWrite.deterministic hw' h₅
        imodintro
        iframe HS₃
        iapply wp_final
        simp only [finalPost]
        iapply HΦ
        iapply Hclose $$ Hpt

/-- A call. From the state interpretation and `P`: the call can be initialized, and for
    any frame that `CallInit` chooses, one step later, the weakest precondition of the body,
    which returns with `R`. The return is that of `wp_callee`. -/
theorem wp_call {D : BC.DeclCtx} {p : BC.Place} {f : String}
    {αs : List BC.Lifetime} {τs : List BC.Ty} {ops : List BC.Operand}
    {P Q R : IProp GF} {Φ : BC.Result → IProp GF}
    (hinit : ∀ S, ⊢@{IProp GF} stateInterp D S -∗ P ={⊤}=∗
      ⌜∃ S_e b, CallInit D S f αs τs ops S_e b⌝ ∗
      ▷ ∀ S_e b, ⌜CallInit D S f αs τs ops S_e b⌝ ={⊤}=∗ stateInterp D S_e ∗
        wpB D b (fun res => iprop(⌜res = .«return»⌝ ∗ R)))
    (hret : ∀ S₁, ⊢@{IProp GF} stateInterp D S₁ -∗ R ={⊤}=∗ ∃ v_out S₂ v_dest k π,
      ⌜EvalOp D S₁ (.move BC.outPlace) v_out ∧ PopFrame S₁ S₂ ∧ Place D S₂ p v_dest π ∧
        ValuesCompatible D v_out v_dest⌝ ∗
      stateInterp D S₂ ∗ pointsTo k π v_dest ∗ (pointsTo k π v_out -∗ Q)) :
    P ∗ (Q -∗ Φ .unit) ⊢@{IProp GF} wp D (.call p f αs τs ops) Φ := by
  unfold wp
  iintro ⟨HP, HΦ⟩
  iapply wp_lift rfl
  iintro %S HS
  imod hinit S $$ HS HP with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    obtain ⟨S_e, b, hi⟩ := hred
    exact ⟨_, .call hi⟩
  · iintro !> %c' %S' %hstep -
    cases hstep with
    | call hi =>
      imod H $$ %_ %_ %hi with ⟨HSe, Hwp⟩
      imodintro
      iframe HSe
      iapply wp_callee (Q := Q) (R := R)
      iframe Hwp HΦ
      iintro %S₁ HS₁ HR
      iapply hret S₁ $$ HS₁ HR

end

end BorrowCheck.PL.Logic

end
