module

public import BorrowCheck.PL.Logic.Call

@[expose] public section

namespace BorrowCheck.PL.Logic

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF]

/-- Match, the branch run from what depends on the constructor read. -/
theorem wp_match_dep {D : BC.DeclCtx} {p : BC.Place} {branches : BC.PartialMap Nat BC.Block}
    {P : IProp GF} {R : Nat → IProp GF} {Φ : BC.Result → IProp GF}
    (hplace : ∀ S, ⊢@{IProp GF} stateInterp D S -∗ P ={⊤}=∗ ∃ c,
      ⌜(∃ T τs vs π, Place D S p (.adt T c τs vs) π) ∧ ∃ b, branches[c]? = some b⌝ ∗
        stateInterp D S ∗ R c)
    (hbranch : ∀ c b, branches[c]? = some b → R c ⊢@{IProp GF} wpB D b Φ) :
    P ⊢@{IProp GF} wp D (.match p branches) Φ := by
  unfold wp
  unfold wpB at hbranch
  iintro HP
  iapply wp_lift rfl
  iintro %S HS
  imod hplace S $$ HS HP with ⟨%c, %hc, HS, HR⟩
  obtain ⟨⟨T, τs, vs, π, hpl⟩, b, hb⟩ := hc
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, .match hpl hb⟩
  · iintro !> %c' %S' %hstep -
    imodintro
    cases hstep with
    | «match» hpl' hb' =>
      obtain ⟨hv, -⟩ := hpl.deterministic hpl'
      cases hv
      iframe HS
      iapply hbranch c _ hb' $$ HR

/-- Match: `P` gives the constructor at the place, known to satisfy `Cn`, and is kept; the
    branch of every such constructor runs from `P`. -/
theorem wp_match {D : BC.DeclCtx} {p : BC.Place}
    {branches : BC.PartialMap Nat BC.Block} {P : IProp GF} {Φ : BC.Result → IProp GF}
    {Cn : Nat → Prop}
    (hplace : ∀ S, ⊢@{IProp GF} stateInterp D S -∗ P ={⊤}=∗
      ⌜∃ T c τs vs π, Place D S p (.adt T c τs vs) π ∧ Cn c⌝ ∗ stateInterp D S ∗ P)
    (hbranch : ∀ c b, Cn c → branches[c]? = some b → P ⊢@{IProp GF} wpB D b Φ)
    (hcover : ∀ c, Cn c → ∃ b, branches[c]? = some b) :
    P ⊢@{IProp GF} wp D (.match p branches) Φ := by
  refine wp_match_dep (R := fun c => iprop(⌜Cn c⌝ ∗ P)) (fun S => ?_) (fun c b hb => ?_)
  · iintro HS HP
    imod hplace S $$ HS HP with ⟨%hc, HS, HP⟩
    obtain ⟨T, c, τs, vs, π, hpl, hCn⟩ := hc
    imodintro
    iexists c
    iframe HS HP
    ipureintro
    exact ⟨⟨⟨T, τs, vs, π, hpl⟩, hcover c hCn⟩, hCn⟩
  · iintro ⟨%hCn, HP⟩
    iapply hbranch c b hCn hb $$ HP

/-- A call through a pointer: as `wp_call`, the function and its type arguments being
    those of the pointer that the operand evaluates to; the return is chosen with the
    frame. -/
theorem wp_call_ptr {D : BC.DeclCtx} {p : BC.Place} {op : BC.Operand}
    {αs : List BC.Lifetime} {ops : List BC.Operand}
    {P Q : IProp GF} {Φ : BC.Result → IProp GF}
    (hinit : ∀ S, ⊢@{IProp GF} stateInterp D S -∗ P ={⊤}=∗
      ∃ (f : String) (f_d : BC.FunDecl) (τs : List BC.Ty),
      ⌜EvalOp D S op (.fnPtr f τs) ∧ D.HasFunDecl f f_d ∧
        ∃ S_e b, CallInit D S f (FunDecl.erasedArgs f_d) τs ops S_e b⌝ ∗
      ▷ ∀ S_e b, ⌜CallInit D S f (FunDecl.erasedArgs f_d) τs ops S_e b⌝ ={⊤}=∗
        ∃ R : IProp GF, stateInterp D S_e ∗
        wpB D b (fun res => iprop(⌜res = .«return»⌝ ∗ R)) ∗
        (∀ S₁, stateInterp D S₁ -∗ R ={⊤}=∗ ∃ v_out S₂ v_dest k π,
          ⌜EvalOp D S₁ (.move BC.outPlace) v_out ∧ PopFrame S₁ S₂ ∧ Place D S₂ p v_dest π ∧
            ValuesCompatible D v_out v_dest⌝ ∗
          stateInterp D S₂ ∗ pointsTo k π v_dest ∗ (pointsTo k π v_out -∗ Q))) :
    P ∗ (Q -∗ Φ .unit) ⊢@{IProp GF} wp D (.callPtr p op αs ops) Φ := by
  unfold wp
  iintro ⟨HP, HΦ⟩
  iapply wp_lift rfl
  iintro %S HS
  imod hinit S $$ HS HP with ⟨%f, %f_d, %τs, %hred, H⟩
  obtain ⟨ho, hf, S_e, b, hi⟩ := hred
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, .callPtr ho hf hi⟩
  · iintro !> %c' %S' %hstep -
    cases hstep with
    | callPtr ho' hf' hi' =>
      cases ho.deterministic _ ho'
      cases BC.DeclCtx.HasFunDecl.unique hf hf'
      imod H $$ %_ %_ %hi' with ⟨%R, HSe, Hwp, Hret⟩
      imodintro
      iframe HSe
      iapply wp_callee (Q := Q) (R := R)
      iframe Hwp HΦ Hret

end

end BorrowCheck.PL.Logic

end
