module

public import BorrowCheck.PL.Logic.Lang
public import BorrowCheck.PL.Proofs.Bridge
public import Iris.Instances.IProp
public import Iris.Instances.UPred.Instance
public import Iris.Instances.IProp.Instance
public import Iris.ProofMode
public import Iris.ProgramLogic.Lifting
public import Iris.ProgramLogic.Adequacy

@[expose] public section

/-! The program logic of PL: iris-lean's weakest precondition over the small-step semantics,
    and on top of it weakest preconditions for a statement and for a block, with a
    postcondition on results. -/

namespace BorrowCheck.PL.Logic

open Iris Iris.BI Iris.ProgramLogic Iris.Std

/-- The state interpretation of the program logic. -/
class PLGS (GF : BundledGFunctors) where
  stateInterp : BC.DeclCtx → State → IProp GF

export PLGS (stateInterp)

/-- What the weakest precondition needs besides the state interpretation: invariants with
    later credits, and the number of additional laters of a step. -/
class WpGS (GF : BundledGFunctors) where
  [invGS : InvGS GF]
  laters : Nat

attribute [reducible, instance] WpGS.invGS

section

variable {GF : BundledGFunctors} [PLGS GF] [WpGS GF] {D : BC.DeclCtx}

/-- The state interpretation ignores the step counter, the observations and the forks. -/
instance instIrisGS (D : BC.DeclCtx) : IrisGS_gen .hasLC (Cfg D) GF where
  stateInterp S _ _ _ := stateInterp D S
  numLatersPerStep _ := WpGS.laters GF
  forkPost _ := iprop(True)
  stateInterp_mono _ _ _ _ := fupd_intro

/-- The postcondition of an end: an abort is accepted. -/
def finalPost (Φ : BC.Result → IProp GF) : Final → IProp GF
  | .abort => iprop(True)
  | .res r => Φ r

/-- The statement runs safely under the empty stack, to an abort or to a result with `Φ`. -/
def wp (D : BC.DeclCtx) (s : BC.Statement) (Φ : BC.Result → IProp GF) : IProp GF :=
  WP (⟨.stmt s, []⟩ : Cfg D) {{ finalPost Φ }}

/-- `wp` for a block. -/
def wpB (D : BC.DeclCtx) (b : BC.Block) (Φ : BC.Result → IProp GF) : IProp GF :=
  WP (⟨.block b, []⟩ : Cfg D) {{ finalPost Φ }}

omit [PLGS GF] [WpGS GF] in
theorem finalPost_wand {Φ Ψ : BC.Result → IProp GF} {o : Final} :
    finalPost Φ o ⊢ (∀ res, Φ res -∗ Ψ res) -∗ finalPost Ψ o := by
  cases o with
  | abort => simp only [finalPost]; iintro _ _; ipureintro; trivial
  | res r => simp only [finalPost]; iintro HΦ H; iapply H $$ HΦ

/-! ### Steps of a configuration -/

/-- A step of a configuration that is not terminal. From the state interpretation: it can
    step, which may be shown by updates that are then undone (for the steps that choose);
    and after any of its steps, one later on, with a later credit, the rest runs. -/
theorem wp_lift_and {c : Cfg D} {Ψ : Final → IProp GF} (hc : c.final? = none) :
    (∀ S, stateInterp D S -∗ (|={⊤}=> ⌜∃ y, Step D (c, S) y⌝) ∧
      |={⊤}=> ▷ ∀ c' S', ⌜Step D (c, S) (c', S')⌝ -∗ £ 1 ={⊤}=∗
        stateInterp D S' ∗ WP c' {{ Ψ }})
    ⊢ WP c {{ Ψ }} := by
  iintro H
  iapply wp_lift_step (e₁ := c) hc
  iintro %S %ns %obs %obs' %nt HS
  ispecialize H $$ %S HS
  iapply fupd_keep_pure (∃ y, Step D (c, S) y) ⊤
  isplit
  · icases H with ⟨H, -⟩
    iexact H
  · icases H with ⟨-, H⟩
    iintro %hred
    imod H
    iapply fupd_mask_intro LawfulSet.empty_subset
    iintro Hclose
    isplitr
    · ipureintro
      obtain ⟨y, hy⟩ := hred
      exact ⟨[], y.1, y.2, [], rfl, hy⟩
    · inext
      iintro %c' %S' %efs %hstep Hc
      obtain ⟨rfl, hs⟩ := hstep
      imod Hclose with -
      imod H $$ %c' %S' %hs Hc with ⟨HS, Hwp⟩
      imodintro
      iframe HS Hwp
      iapply BigSepL.bigSepL_nil.2
      iempintro

/-- `wp_lift_and` for a step shown by the updates that are kept. -/
theorem wp_lift {c : Cfg D} {Ψ : Final → IProp GF} (hc : c.final? = none) :
    (∀ S, stateInterp D S ={⊤}=∗ ⌜∃ y, Step D (c, S) y⌝ ∗
      ▷ ∀ c' S', ⌜Step D (c, S) (c', S')⌝ -∗ £ 1 ={⊤}=∗ stateInterp D S' ∗ WP c' {{ Ψ }})
    ⊢ WP c {{ Ψ }} := by
  iintro H
  iapply wp_lift_and hc
  iintro %S HS
  isplit
  · imod H $$ %S HS with ⟨%h, -⟩
    imodintro
    ipureintro
    exact h
  · imod H $$ %S HS with ⟨-, H⟩
    imodintro
    iexact H

/-- A step that does not read the state. -/
theorem wp_pure {c c' : Cfg D} {Ψ : Final → IProp GF} (hs : ∀ S, Step D (c, S) (c', S))
    (hd : ∀ S y, Step D (c, S) y → y = (c', S)) :
    ▷ (£ 1 -∗ WP c' {{ Ψ }}) ⊢ WP c {{ Ψ }} := by
  iintro H
  iapply wp_lift (hs default).not_final
  iintro %S HS
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, hs S⟩
  · inext
    iintro %c'' %S' %hstep Hc
    cases hd S _ hstep
    imodintro
    iframe HS
    iapply H $$ Hc

/-- A terminal configuration. -/
theorem wp_final {o : Final} {Ψ : Final → IProp GF} :
    Ψ o ⊢ WP (⟨.fin o, []⟩ : Cfg D) {{ Ψ }} :=
  wp_value' (v := o)

/-- Bind: what runs under the empty stack runs under any stack, which then gets its end. -/
theorem wp_under (K : List Kont) {code : Code} {Ψ : Final → IProp GF} :
    WP (⟨code, []⟩ : Cfg D) {{ o, WP (⟨.fin o, K⟩ : Cfg D) {{ Ψ }} }} ⊢
      WP (⟨code, K⟩ : Cfg D) {{ Ψ }} :=
  wp_bind (Cfg.under K) (e := ⟨code, []⟩)

/-- An update before a configuration that is not terminal may read the state. -/
theorem fupd_wp_state_cfg {c : Cfg D} (hc : c.final? = none) {P : IProp GF}
    {Ψ : Final → IProp GF}
    (h : ∀ S, stateInterp D S ∗ P ⊢ |={⊤}=> (stateInterp D S ∗ WP c {{ Ψ }})) :
    P ⊢ WP c {{ Ψ }} := by
  rw [wp_unfold.to_eq] at h ⊢
  simp only [wp.pre, show ToVal.toVal c = none from hc] at h ⊢
  iintro HP %S %ns %obs %obs' %nt HS
  imod (h S) $$ [$HS $HP] with ⟨HS, Hwp⟩
  iapply Hwp $$ %S %ns %obs %obs' %nt HS

/-- An update on the postcondition of a configuration that is not terminal may read the
    final state. -/
theorem wp_post_state_cfg {Φ Ψ : Final → IProp GF} {c : Cfg D} (hc : c.final? = none) :
    WP c {{ Φ }} ⊢ (∀ o S, stateInterp D S -∗ Φ o ={⊤}=∗ stateInterp D S ∗ Ψ o) -∗
      WP c {{ Ψ }} := by
  iintro H Hpost
  iloeb as IH generalizing %c %hc H Hpost
  rw [wp_unfold.to_eq, wp_unfold.to_eq]
  simp only [wp.pre, show ToVal.toVal c = none from hc]
  iintro %S %ns %obs %obs' %nt HS
  imod H $$ HS with ⟨%hred, H⟩
  imodintro
  isplit
  · ipureintro
    exact hred
  · iintro %c' %S' %efs %hstep Hc
    dsimp only [step_fupdN]
    imod H $$ %c' %S' %efs %hstep Hc with H
    iintro !> !>
    imod H
    iintro !>
    iapply step_fupdN_wand $$ H
    iintro >⟨HS, Hwp, Hefs⟩
    iframe Hefs
    cases hf : c'.final? with
    | none =>
      imodintro
      iframe HS
      iapply IH $$ %c' %hf Hwp Hpost
    | some o =>
      cases Cfg.final?_eq_some.mp hf
      icases wp_value_fupd'.1 $$ Hwp with >HΦ
      imod Hpost $$ %o %S' HS HΦ with ⟨HS, HΨ⟩
      imodintro
      iframe HS
      iapply wp_final $$ HΨ

/-! ### The structured weakest preconditions -/

theorem wp_wand {s : BC.Statement} {Φ Ψ : BC.Result → IProp GF} :
    wp D s Φ ⊢ (∀ res, Φ res -∗ Ψ res) -∗ wp D s Ψ := by
  unfold wp
  iintro Hwp H
  iapply Iris.wp_wand $$ Hwp
  iintro %o HΦ
  iapply finalPost_wand $$ HΦ H

theorem wpB_wand {b : BC.Block} {Φ Ψ : BC.Result → IProp GF} :
    wpB D b Φ ⊢ (∀ res, Φ res -∗ Ψ res) -∗ wpB D b Ψ := by
  unfold wpB
  iintro Hwp H
  iapply Iris.wp_wand $$ Hwp
  iintro %o HΦ
  iapply finalPost_wand $$ HΦ H

theorem fupd_wp {s : BC.Statement} {Φ : BC.Result → IProp GF} :
    (|={⊤}=> wp D s Φ) ⊢ wp D s Φ :=
  Iris.fupd_wp

theorem fupd_wpB {b : BC.Block} {Φ : BC.Result → IProp GF} :
    (|={⊤}=> wpB D b Φ) ⊢ wpB D b Φ :=
  Iris.fupd_wp

theorem bupd_wp {s : BC.Statement} {Φ : BC.Result → IProp GF} :
    (|==> wp D s Φ) ⊢ wp D s Φ := by
  iintro H
  iapply fupd_wp
  imod H
  imodintro
  iexact H

theorem bupd_wpB {b : BC.Block} {Φ : BC.Result → IProp GF} :
    (|==> wpB D b Φ) ⊢ wpB D b Φ := by
  iintro H
  iapply fupd_wpB
  imod H
  imodintro
  iexact H

/-- An update before a statement may read the state. -/
theorem fupd_wp_state {s : BC.Statement} {P : IProp GF} {Φ : BC.Result → IProp GF}
    (h : ∀ S, stateInterp D S ∗ P ⊢ |={⊤}=> (stateInterp D S ∗ wp D s Φ)) :
    P ⊢ wp D s Φ :=
  fupd_wp_state_cfg rfl h

theorem fupd_wpB_state {b : BC.Block} {P : IProp GF} {Φ : BC.Result → IProp GF}
    (h : ∀ S, stateInterp D S ∗ P ⊢ |={⊤}=> (stateInterp D S ∗ wpB D b Φ)) :
    P ⊢ wpB D b Φ :=
  fupd_wp_state_cfg rfl h

theorem bupd_wp_state {s : BC.Statement} {P : IProp GF} {Φ : BC.Result → IProp GF}
    (h : ∀ S, stateInterp D S ∗ P ⊢ |==> (stateInterp D S ∗ wp D s Φ)) :
    P ⊢ wp D s Φ :=
  fupd_wp_state fun S => (h S).trans BIUpdateFUpdate.fupd_of_bupd

theorem bupd_wpB_state {b : BC.Block} {P : IProp GF} {Φ : BC.Result → IProp GF}
    (h : ∀ S, stateInterp D S ∗ P ⊢ |==> (stateInterp D S ∗ wpB D b Φ)) :
    P ⊢ wpB D b Φ :=
  fupd_wpB_state fun S => (h S).trans BIUpdateFUpdate.fupd_of_bupd

/-- An update on the postcondition may read the final state. -/
theorem wp_post_state_wand {s : BC.Statement} {Φ Ψ : BC.Result → IProp GF} :
    wp D s Φ ⊢ (∀ res S, stateInterp D S -∗ Φ res ={⊤}=∗ stateInterp D S ∗ Ψ res) -∗
      wp D s Ψ := by
  unfold wp
  iintro Hwp H
  iapply wp_post_state_cfg rfl $$ Hwp
  iintro %o %S HS HΦ
  cases o with
  | abort => simp only [finalPost]; imodintro; iframe HS
  | res r => simp only [finalPost]; iapply H $$ HS HΦ

theorem wpB_post_state_wand {b : BC.Block} {Φ Ψ : BC.Result → IProp GF} :
    wpB D b Φ ⊢ (∀ res S, stateInterp D S -∗ Φ res ={⊤}=∗ stateInterp D S ∗ Ψ res) -∗
      wpB D b Ψ := by
  unfold wpB
  iintro Hwp H
  iapply wp_post_state_cfg rfl $$ Hwp
  iintro %o %S HS HΦ
  cases o with
  | abort => simp only [finalPost]; imodintro; iframe HS
  | res r => simp only [finalPost]; iapply H $$ HS HΦ

theorem wp_post_state {s : BC.Statement} {Φ Ψ : BC.Result → IProp GF}
    (h : ∀ res S, stateInterp D S ∗ Φ res ⊢ |={⊤}=> (stateInterp D S ∗ Ψ res)) :
    wp D s Φ ⊢ wp D s Ψ := by
  iintro Hwp
  iapply wp_post_state_wand $$ Hwp
  iintro %res %S HS HΦ
  iapply h res S
  iframe HS HΦ

theorem wpB_post_state {b : BC.Block} {Φ Ψ : BC.Result → IProp GF}
    (h : ∀ res S, stateInterp D S ∗ Φ res ⊢ |={⊤}=> (stateInterp D S ∗ Ψ res)) :
    wpB D b Φ ⊢ wpB D b Ψ := by
  iintro Hwp
  iapply wpB_post_state_wand $$ Hwp
  iintro %res %S HS HΦ
  iapply h res S
  iframe HS HΦ

theorem wp_frame_l {s : BC.Statement} {Φ : BC.Result → IProp GF} {R : IProp GF} :
    R ∗ wp D s Φ ⊢ wp D s (fun res => iprop(R ∗ Φ res)) := by
  iintro ⟨HR, Hwp⟩
  iapply wp_wand $$ Hwp
  iintro %res HΦ
  iframe

/-- An end under one frame that leaves by one step, whatever the state. -/
theorem wp_pop {o o' : Final} {k : Kont} {Ψ : Final → IProp GF}
    (hs : ∀ S, Step D (⟨.fin o, [k]⟩, S) (⟨.fin o', []⟩, S))
    (hd : ∀ S y, Step D (⟨.fin o, [k]⟩, S) y → y = (⟨.fin o', []⟩, S)) :
    Ψ o' ⊢ WP (⟨.fin o, [k]⟩ : Cfg D) {{ Ψ }} := by
  iintro H
  iapply wp_pure hs hd
  iintro !> _
  iapply wp_final $$ H

/-- A statement that ends in one step, whatever the state. -/
theorem wp_ctl {s : BC.Statement} {o : Final} {Φ : BC.Result → IProp GF}
    (hs : ∀ S, Step D (⟨.stmt s, []⟩, S) (⟨.fin o, []⟩, S))
    (hd : ∀ S y, Step D (⟨.stmt s, []⟩, S) y → y = (⟨.fin o, []⟩, S)) :
    finalPost Φ o ⊢ wp D s Φ := by
  unfold wp
  iintro H
  iapply wp_pure hs hd
  iintro !> _
  iapply wp_final $$ H

theorem wp_nop {Φ : BC.Result → IProp GF} : Φ .unit ⊢ wp D .nop Φ :=
  wp_ctl (o := .res .unit) (fun _ => .nop) (fun _ _ h => by cases h; rfl)

theorem wp_return {Φ : BC.Result → IProp GF} : Φ .«return» ⊢ wp D .«return» Φ :=
  wp_ctl (o := .res .«return») (fun _ => .«return») (fun _ _ h => by cases h; rfl)

theorem wp_break {m : Nat} {Φ : BC.Result → IProp GF} : Φ (.break m) ⊢ wp D (.break m) Φ :=
  wp_ctl (o := .res (.break m)) (fun _ => .«break») (fun _ _ h => by cases h; rfl)

theorem wp_continue {m : Nat} {Φ : BC.Result → IProp GF} :
    Φ (.continue m) ⊢ wp D (.continue m) Φ :=
  wp_ctl (o := .res (.continue m)) (fun _ => .«continue») (fun _ _ h => by cases h; rfl)

theorem wp_abort {Φ : BC.Result → IProp GF} : ⊢ wp D .abort Φ := by
  iapply wp_ctl (o := .abort) (fun _ => .abort) (fun _ _ h => by cases h; rfl)
  simp only [finalPost]
  ipureintro
  trivial

theorem wpB_nil {Φ : BC.Result → IProp GF} : Φ .unit ⊢ wpB D [] Φ := by
  unfold wpB
  iintro H
  iapply wp_pure (c' := ⟨.fin (.res .unit), []⟩) (fun _ => .blockEmpty)
    (fun _ _ h => by cases h; rfl)
  iintro !> _
  iapply wp_final
  simp only [finalPost]
  iexact H

theorem wpB_cons {s : BC.Statement} {b : BC.Block} {Φ : BC.Result → IProp GF} :
    wp D s (fun res => if res = .unit then wpB D b Φ else Φ res) ⊢ wpB D (s :: b) Φ := by
  unfold wp
  iintro Hwp
  unfold wpB
  iapply wp_pure (c' := ⟨.stmt s, [.seq b]⟩) (fun _ => .blockSeq)
    (fun _ _ h => by cases h; rfl)
  iintro !> _
  iapply wp_under [.seq b]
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
    by_cases hr : r = .unit
    · subst hr
      rw [ite_eq_left rfl]
      iapply wp_pure (c' := ⟨.block b, []⟩) (fun _ => .seqUnit)
        (fun _ _ h => by
          cases h with
          | seqUnit => rfl
          | seqExit h => exact absurd rfl h)
      iintro !> _
      iexact H
    · rw [ite_eq_right hr]
      iapply wp_pop (o' := .res r) (fun _ => .seqExit hr)
        (fun _ _ h => by
          cases h with
          | seqUnit => exact absurd rfl hr
          | seqExit => rfl)
      simp only [finalPost]
      iexact H

/-- The postcondition of a loop body: `continue 0` runs the loop again, the other results
    leave the loop. -/
def loopPost (Φ : BC.Result → IProp GF) (again : IProp GF) (res : BC.Result) : IProp GF :=
  if res = .continue 0 then again else iprop(∃ res', ⌜liftResult res = some res'⌝ ∗ Φ res')

/-- A loop: its body, one step later; `continue 0` runs the loop again. -/
theorem wp_loop {b : BC.Block} {Φ : BC.Result → IProp GF} :
    ▷ wpB D b (loopPost Φ (wp D (.loop b) Φ)) ⊢ wp D (.loop b) Φ := by
  unfold wpB
  iintro Hwp
  rw [show wp D (.loop b) Φ = WP (⟨.stmt (.loop b), []⟩ : Cfg D) {{ finalPost Φ }} from rfl]
  iapply wp_pure (c' := ⟨.block b, [.loop b]⟩) (fun _ => .loop) (fun _ _ h => by cases h; rfl)
  iintro !> _
  iapply wp_under [.loop b]
  iapply Iris.wp_wand $$ Hwp
  iintro %o H
  cases o with
  | abort =>
    iapply wp_pop (o' := .abort) (fun _ => .unwind) (fun _ _ h => by cases h; rfl)
    simp only [finalPost]
    ipureintro
    trivial
  | res r =>
    simp only [finalPost, loopPost]
    by_cases hr : r = .continue 0
    · subst hr
      rw [ite_eq_left rfl]
      iapply wp_pure (c' := ⟨.stmt (.loop b), []⟩) (fun _ => .loopContinue)
        (fun _ _ h => by
          cases h with
          | loopContinue => rfl
          | loopExit hl => cases hl)
      iintro !> _
      iexact H
    · rw [ite_eq_right hr]
      icases H with ⟨%res', %hl, HΦ⟩
      iapply wp_pop (o' := .res res') (fun _ => .loopExit hl)
        (fun _ _ h => by
          cases h with
          | loopContinue => exact absurd rfl hr
          | loopExit hl' =>
            rw [hl] at hl'
            cases hl'
            rfl)
      simp only [finalPost]
      iexact HΦ



end

/-- Steps of the semantics are steps of the language, in a pool of one thread. -/
theorem nsteps_of_steps {D : BC.DeclCtx} {c c' : Cfg D} {S S' : State}
    (h : Steps D (c, S) (c', S')) : ∃ n, Language.NSteps n ([c], S) [] ([c'], S') := by
  generalize hx : (c, S) = x at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing c S with
  | refl => cases hx; exact ⟨0, .refl _⟩
  | @head x z hs _ ih =>
    cases hx
    obtain ⟨c₁, S₁⟩ := z
    obtain ⟨n, hn⟩ := ih rfl
    exact ⟨n + 1, .cons (obs := []) (obs' := [])
      (Language.Step.atomic (e := c) (e' := c₁) (eₜ := []) (primStep_iff.mpr ⟨rfl, hs⟩) [] []) hn⟩

/-- Adequacy of the weakest precondition: the block is safe, and where it ends the
    postcondition holds of the final state. `k`: the laters of a step. -/
theorem wpB_safe {GF : BundledGFunctors} [InvGpreS GF] {D : BC.DeclCtx} {b : BC.Block}
    {S : State} {φ : BC.Result → State → Prop} (k : Nat)
    (h : ∀ [WpGS GF], WpGS.laters GF = k →
      ⊢@{IProp GF} |={⊤}=> ∃ (_ : PLGS GF) (Φ : BC.Result → IProp GF),
        stateInterp D S ∗ wpB D b Φ ∗ ∀ res S', stateInterp D S' -∗ Φ res -∗ ⌜φ res S'⌝) :
    Safe D (Cfg.init b, S) ∧
      ∀ res S', Steps D (Cfg.init b, S) (⟨.fin (.res res), []⟩, S') → φ res S' := by
  suffices H : ∀ c' S', Steps D (Cfg.init b, S) (c', S') →
      ¬ Stuck D (c', S') ∧ ∀ res, c' = ⟨.fin (.res res), []⟩ → φ res S' from
    ⟨fun y hy => (H y.1 y.2 hy).1, fun res S' hs => (H _ S' hs).2 res rfl⟩
  intro c' S' hsteps
  obtain ⟨n, hn⟩ := nsteps_of_steps hsteps
  refine wp_strong_adequacy_gen (GF := GF) (hlc := .hasLC) .NotStuck [Cfg.init b] S n []
    [c'] S' _ (fun _ => k) ?_ hn
  intro Hinv
  let _ : WpGS GF := ⟨k⟩
  imod h rfl with ⟨%inst, %Φ, HS, Hwp, Hφ⟩
  iexists (fun σ _ _ _ => stateInterp D σ), [finalPost Φ], (fun _ => iprop(True)),
    (fun _ _ _ _ => fupd_intro)
  imodintro
  iframe HS
  isplitl [Hwp]
  · iapply BigSepL2.bigSepL2_singleton
    iapply (show wpB D b Φ ⊢ WP (Cfg.init b : Cfg D) {{ finalPost Φ }} from .rfl) $$ Hwp
  · iintro %es' %t2' %heq %hlen %hns HS' Hpost _
    iapply fupd_mask_intro_discard LawfulSet.empty_subset
    icases BigSepL2.bigSepL2_cons_inv_right $$ Hpost with ⟨%e', %es'', %heq', Hpost, Hnil⟩
    subst heq'
    icases BigSepL2.bigSepL2_nil_inv_right $$ Hnil with %heq''
    subst heq''
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hnot : ¬ Stuck D (c', S') :=
      notStuck_iff.mp (hns c' rfl List.mem_cons_self)
    cases hf : c'.final? with
    | none =>
      ipureintro
      refine ⟨hnot, fun res hres => ?_⟩
      subst hres
      cases hf
    | some o =>
      cases Cfg.final?_eq_some.mp hf
      cases o with
      | abort =>
        ipureintro
        exact ⟨hnot, fun res hres => by cases hres⟩
      | res r =>
        ihave HΦ := (show (toVal (⟨.fin (.res r), []⟩ : Cfg D)).elim iprop(True) (finalPost Φ) ⊢
          Φ r from .rfl) $$ Hpost
        icases Hφ $$ %r %S' HS' HΦ with %hφ
        ipureintro
        refine ⟨hnot, fun res hres => ?_⟩
        cases hres
        exact hφ

/-- Adequacy against the big-step semantics: the block has an outcome at every fuel, and
    the postcondition holds of a `state` outcome. -/
theorem wpB_adequacy {GF : BundledGFunctors} [InvGpreS GF] {D : BC.DeclCtx} {b : BC.Block}
    {S : State} {φ : BC.Result → State → Prop} (k : Nat)
    (h : ∀ [WpGS GF], WpGS.laters GF = k →
      ⊢@{IProp GF} |={⊤}=> ∃ (_ : PLGS GF) (Φ : BC.Result → IProp GF),
        stateInterp D S ∗ wpB D b Φ ∗ ∀ res S', stateInterp D S' -∗ Φ res -∗ ⌜φ res S'⌝)
    (n : Nat) : ∃ o, EvalBlock D S n b o ∧ ∀ res S', o = .state res S' → φ res S' := by
  obtain ⟨hsafe, hφ⟩ := wpB_safe k h
  obtain ⟨o, he, hr⟩ := evalBlock_of_safe hsafe n
  exact ⟨o, he, fun res S' ho => hφ res S' (hr res S' ho)⟩

/-- Adequacy for a program: its body has a weakest precondition from the initial state,
    whose postcondition is a return with a `u32` in the output variable. -/
theorem wpB_program {GF : BundledGFunctors} [InvGpreS GF] {D : BC.DeclCtx} {f : String}
    {v : UInt32} {S_e : State} {b : BC.Block} (hinit : ProgramInit D f v S_e b) (k : Nat)
    (h : ∀ [WpGS GF], WpGS.laters GF = k →
      ⊢@{IProp GF} |={⊤}=> ∃ (_ : PLGS GF) (Φ : BC.Result → IProp GF),
        stateInterp D S_e ∗ wpB D b Φ ∗ ∀ res S', stateInterp D S' -∗ Φ res -∗
          ⌜res = .«return» ∧ ∃ v' : UInt32,
            EvalOp D S' (.move BC.outPlace) (.lit (.int .u32 v'.toBitVec))⌝)
    (n : Nat) : ∃ o_p, EvalProgram D n f v o_p :=
  let ⟨hsafe, hφ⟩ := wpB_safe k h
  evalProgram_of_safe hinit hsafe hφ n

end BorrowCheck.PL.Logic

namespace BorrowCheck

/- The names that iris-lean also has: under `BorrowCheck`, they are those of this logic. -/
export PL.Logic (stateInterp wp_wand wp_frame_l fupd_wp)

end BorrowCheck

end
