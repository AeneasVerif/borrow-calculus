module

public import BorrowCheck.PL.Logic.Heap
public import BorrowCheck.PL.EvalStatement
public import BorrowCheck.PL.Proofs.Determinism.Rvalue

@[expose] public section

namespace BorrowCheck.PL.Logic

open Iris Iris.BI Iris.ProgramLogic Iris.Std

theorem Path.append_nil (π : Path) : π ++ ([] : PathElems) = π := by
  obtain ⟨b, P⟩ := π
  show Path.mk b (P ++ []) = Path.mk b P
  rw [List.append_nil]

section

variable {GF : BundledGFunctors} [PLHeapGS GF]

section

variable [WpGS GF]

/-- Assignment, general form. That the rvalue aborts or evaluates is shown by updates that
    are then undone. For any of its evaluations, from the state interpretation and `P`:
    the destination and its cell; `Q` is what holds once the cell is written. -/
theorem wp_assign_acc {D : BC.DeclCtx} {p : BC.Place} {rv : BC.Rvalue}
    {P Q : IProp GF} {Φ : BC.Result → IProp GF}
    (h : ∀ S, ⊢@{IProp GF} stateInterp D S -∗ P -∗
      (|={⊤}=> ⌜EvalRvAbort D S rv ∨ ∃ v S₁, EvalRv D S rv v S₁⌝) ∧
      ∀ v_rv S₁, ⌜EvalRv D S rv v_rv S₁⌝ ={⊤}=∗ ∃ v_dest k π,
        ⌜Place D S₁ p v_dest π ∧ ValuesCompatible D v_rv v_dest⌝ ∗
        stateInterp D S₁ ∗ pointsTo k π v_dest ∗ (pointsTo k π v_rv -∗ Q)) :
    P ∗ (Q -∗ Φ .unit) ⊢@{IProp GF} wp D (.assign p rv) Φ := by
  unfold wp
  iintro ⟨HP, HΦ⟩
  iapply wp_lift_and rfl
  iintro %S HS
  icases +keep stateInterp_laid $$ HS with %hS
  isplit
  · ihave H := h S $$ HS HP
    iapply fupd_keep_pure (EvalRvAbort D S rv ∨ ∃ v S₁, EvalRv D S rv v S₁) ⊤
    isplit
    · icases H with ⟨H, -⟩
      iexact H
    · icases H with ⟨-, H⟩
      iintro %hred
      rcases hred with hab | ⟨v, S₁, hev⟩
      · imodintro
        ipureintro
        exact ⟨_, .assignAbort hab⟩
      · imod H $$ %v %S₁ %hev with ⟨%v_dest, %k, %π, %hf, HS, Hpt, -⟩
        imod pointsTo_write (D := D) (Pi := []) (w := v) (.empty rfl rfl) (.empty rfl rfl)
          hf.2 (hS.evalRv hev).1 $$ HS Hpt with ⟨%S', %hw, -, -⟩
        imodintro
        ipureintro
        exact ⟨_, .assign hev hf.1 hf.2 (Path.append_nil π ▸ hw)⟩
  · iintro !> !> %c' %S' %hstep -
    cases hstep with
    | assignAbort hab =>
      imodintro
      iframe HS
      iapply wp_final
      simp only [finalPost]
      ipureintro
      trivial
    | assign hev hpl hc hw =>
      icases h S $$ HS HP with ⟨-, H⟩
      imod H $$ %_ %_ %hev with ⟨%v_dest, %k, %π, %hf, HS, Hpt, Hclose⟩
      obtain ⟨rfl, rfl⟩ := hf.1.deterministic hpl
      imod pointsTo_write (D := D) (Pi := []) (.empty rfl rfl) (.empty rfl rfl)
        hf.2 (hS.evalRv hev).1 $$ HS Hpt with ⟨%S'', %hw', HS, Hpt⟩
      cases StateWrite.deterministic (Path.append_nil π ▸ hw') hw
      imodintro
      iframe HS
      iapply wp_final
      simp only [finalPost]
      iapply HΦ
      iapply Hclose $$ Hpt

/-- Assignment of an rvalue other than `new` that leaves the state unchanged. `P` is
    whatever the evaluation of the rvalue and of the place needs. -/
theorem wp_assign {D : BC.DeclCtx} {p : BC.Place} {rv : BC.Rvalue}
    {k : CellKind} {π : Path} {v_rv v_dest : Value} {P : IProp GF}
    {Φ : BC.Result → IProp GF} (hcompat : ValuesCompatible D v_rv v_dest)
    (heval : ∀ S, ⊢@{IProp GF} stateInterp D S -∗ P -∗ pointsTo k π v_dest -∗
      ⌜EvalRv D S rv v_rv S ∧ Place D S p v_dest π⌝)
    (hn : ∀ op, rv ≠ .new op := by intro _ h; cases h) :
    P ∗ pointsTo k π v_dest ∗ (P -∗ pointsTo k π v_rv -∗ Φ .unit) ⊢@{IProp GF}
      wp D (.assign p rv) Φ := by
  refine .trans ?_ (wp_assign_acc (P := iprop(P ∗ pointsTo k π v_dest))
    (Q := iprop(P ∗ pointsTo k π v_rv)) ?_)
  · iintro ⟨HP, Hpt, HΦ⟩
    iframe HP Hpt
    iintro ⟨HP, Hpt⟩
    iapply HΦ $$ HP Hpt
  · intro S
    iintro HS ⟨HP, Hpt⟩
    icases +keep heval S $$ HS HP Hpt with %h
    isplit
    · imodintro
      ipureintro
      exact .inr ⟨_, _, h.1⟩
    · iintro %v' %S₁ %hev
      obtain ⟨rfl, rfl⟩ := EvalRv.deterministic hn h.1 hev
      imodintro
      iexists v_dest, k, π
      iframe HS Hpt
      isplitr
      · ipureintro
        exact ⟨h.2, hcompat⟩
      · iintro Hpt
        iframe HP Hpt

end

theorem place_var' {D : BC.DeclCtx} {S : State} {x : String} {b : BlockId}
    {k : CellKind} {v : Value} (hx : S.env.lookup x = some b) :
    ⊢@{IProp GF} stateInterp D S -∗ pointsTo k ⟨b, []⟩ v -∗
      ⌜Place D S ⟨x, []⟩ v ⟨b, []⟩⌝ := by
  iintro HS Hpt
  icases +keep pointsTo_read $$ HS Hpt with %hread
  ipureintro
  exact .base rfl hx hread (.base rfl rfl rfl)

theorem place_deref' {D : BC.DeclCtx} {S : State} {x : String} {b : BlockId}
    {k k' : CellKind} {π : Path} {τ τ' : BC.Ty} {v : Value} (hx : S.env.lookup x = some b)
    (hptr : IsPointerOf D τ τ') (hc : v.Compatible D τ') :
    ⊢@{IProp GF} stateInterp D S -∗ pointsTo k ⟨b, []⟩ (.ptr π τ) -∗
      pointsTo k' π v -∗ ⌜Place D S ⟨x, [.deref]⟩ v π⌝ := by
  iintro HS Hptr Hpt
  icases +keep pointsTo_read $$ HS Hptr with %hread
  icases +keep pointsTo_read $$ HS Hpt with %hread'
  ipureintro
  exact .base rfl hx hread (.deref rfl rfl hread' hptr hc (.base rfl rfl rfl))

theorem place_var {D : BC.DeclCtx} {S : State} {E : Env} {x : String} {b : BlockId}
    {k : CellKind} {v : Value} (hx : E.lookup x = some b) :
    ⊢@{IProp GF} stateInterp D S -∗ curEnv E -∗ pointsTo k ⟨b, []⟩ v -∗
      ⌜Place D S ⟨x, []⟩ v ⟨b, []⟩⌝ := by
  iintro HS Hcur Hpt
  icases +keep curEnv_agree $$ HS Hcur with %henv
  icases +keep pointsTo_read $$ HS Hpt with %hread
  ipureintro
  exact .base rfl (henv ▸ hx) hread (.base rfl rfl rfl)

theorem place_deref {D : BC.DeclCtx} {S : State} {E : Env} {x : String} {b : BlockId}
    {k k' : CellKind} {π : Path} {τ τ' : BC.Ty} {v : Value} (hx : E.lookup x = some b)
    (hptr : IsPointerOf D τ τ') (hc : v.Compatible D τ') :
    ⊢@{IProp GF} stateInterp D S -∗ curEnv E -∗ pointsTo k ⟨b, []⟩ (.ptr π τ) -∗
      pointsTo k' π v -∗ ⌜Place D S ⟨x, [.deref]⟩ v π⌝ := by
  iintro HS Hcur Hptr Hpt
  icases +keep curEnv_agree $$ HS Hcur with %henv
  icases +keep pointsTo_read $$ HS Hptr with %hread
  icases +keep pointsTo_read $$ HS Hpt with %hread'
  ipureintro
  exact .base rfl (henv ▸ hx) hread (.deref rfl rfl hread' hptr hc (.base rfl rfl rfl))

end

end BorrowCheck.PL.Logic

end
