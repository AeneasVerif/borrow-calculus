/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenSaturated — saturation of the hidden
  constraints (Lean-only simulation structure).

  Before each statement and before each reorganization step, the simulation takes
  Reorg-AddHiddenConstraint steps until every hidden constraint `λ ≤ η` justified as in
  `hidden_constraints_valid` (`λ` visible to BC, `η` hidden) is entailed by `Γ`. The
  statement and operand contracts then assume `HiddenSaturated Γ Ω`. Saturation is
  transported along every environment change whose shared loans (with their contents) are
  shared loans of the previous environment, and it implies `shc_closed`.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedHiddenConstraints
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenMove

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Lean-only: the constraint `c` (`λ ≤ η`) is justified in `Γ` and `Ω` as in
    `hidden_constraints_valid`: a shared loan `ρ` of `Ω` with `Γ ⊢ λ ≤ ρ` holds logically
    (`HiddenLogicalRead`, possibly jumping through the cyclic pairs of `Ω`) an ADT value whose
    hidden list contains `η`. -/
def HiddenConstraintJustified (Γ : LftCtx) (Ω : Env) (c : BC.LftConstraint) : Prop :=
  ∃ (π_l : Path) (vis : Bool) (ℓ : LoanId) (ρ : Option Lifetime) (v_l : Value) (v : Value),
    EnvRead Ω π_l (.shrLoan vis ℓ ρ v_l) ∧ BC.LftLe Γ (some c.shorter) ρ ∧
    (∃ T n cons αs? τs vs ηs, v = .adt T n cons αs? τs vs ηs ∧ c.longer ∈ ηs) ∧
    HiddenLogicalRead Γ Ω c.shorter v_l v

/-- Lean-only: `Γ` is *saturated* for `Ω`: it entails every hidden constraint `λ ≤ η` with
    `λ` visible to BC and `η` hidden that is justified by a shared loan as in
    `hidden_constraints_valid` (`HiddenConstraintJustified`; the constraints rooted at forgotten
    values are recorded when the values are forgotten, not by saturation). -/
def HiddenSaturated (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ c : BC.LftConstraint, BC.LftLive Γ.toBC c.shorter → c.longer ∈ Γ.hidden →
    HiddenConstraintJustified Γ Ω c → BC.LftLe Γ (some c.shorter) (some c.longer)

/-- Lean-only: the constraint `c` (`λ ≤ η`) has a witness of `hidden_constraints_valid` in `Γ`
    and `Ω`: a root (`HiddenRoot`: shared loan, anonymous binding or bottom content) holding
    logically an ADT value whose hidden list contains `η`. -/
def HiddenConstraintRooted (Γ : LftCtx) (Ω : Env) (c : BC.LftConstraint) : Prop :=
  ∃ (v₀ : Value) (v : Value),
    (∃ T n cons αs? τs vs ηs, v = .adt T n cons αs? τs vs ηs ∧ c.longer ∈ ηs) ∧
    HiddenRoot Γ Ω c.shorter v₀ ∧ HiddenLogicalRead Γ Ω c.shorter v₀ v

/-- Lean-only: `Γ` entails every hidden constraint `λ ≤ η` with `λ` visible to BC and `η`
    hidden that has a witness of `hidden_constraints_valid` (`HiddenConstraintRooted`), the
    forgotten roots included. -/
def HiddenRootSaturated (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ c : BC.LftConstraint, BC.LftLive Γ.toBC c.shorter → c.longer ∈ Γ.hidden →
    HiddenConstraintRooted Γ Ω c → BC.LftLe Γ (some c.shorter) (some c.longer)

theorem HiddenConstraintRooted.mono {Γ Γ' : LftCtx} {Ω : Env} {c : BC.LftConstraint}
    (hle : BC.Ctx.Le Γ Γ') (h : HiddenConstraintRooted Γ Ω c) : HiddenConstraintRooted Γ' Ω c := by
  obtain ⟨v₀, v, hadt, hroot, hlog⟩ := h
  exact ⟨v₀, v, hadt, hroot.mono hle.lftLe, hlog.mono hle⟩

/-- Lean-only: every shared loan of `Ω'` (with its content) is a shared loan of `Ω`, and every
    jump target of `Ω'` (cyclic mutable borrow, cyclic reserved loan, with its content) is one
    of `Ω`. -/
def Env.SharedLoansIn (Ω' Ω : Env) : Prop :=
  (∀ {π : Path} {vis : Bool} {ℓ : LoanId} {ρ : Option Lifetime} {v_l : Value},
    EnvRead Ω' π (.shrLoan vis ℓ ρ v_l) → ∃ π', EnvRead Ω π' (.shrLoan vis ℓ ρ v_l)) ∧
  Env.JumpsIn Ω' Ω

/-- A constraint justified by a shared loan is justified as in `hidden_constraints_valid`, with
    the shared loan as its root. -/
theorem HiddenConstraintJustified.valid {Γ : LftCtx} {Ω : Env} {c : BC.LftConstraint}
    (h : HiddenConstraintJustified Γ Ω c) :
    ∃ (v₀ : Value) (v : Value),
      (∃ T n cons αs? τs vs ηs, v = .adt T n cons αs? τs vs ηs ∧ c.longer ∈ ηs) ∧
      HiddenRoot Γ Ω c.shorter v₀ ∧ HiddenLogicalRead Γ Ω c.shorter v₀ v := by
  obtain ⟨π_l, vis, ℓ, ρ, v_l, v, hl, hρ, hadt, hr⟩ := h
  exact ⟨v_l, v, hadt, .sharedLoan hl hρ, hr⟩

/-- A constraint justified by a shared loan has a witness of `hidden_constraints_valid`. -/
theorem HiddenConstraintJustified.rooted {Γ : LftCtx} {Ω : Env} {c : BC.LftConstraint}
    (h : HiddenConstraintJustified Γ Ω c) : HiddenConstraintRooted Γ Ω c :=
  h.valid

/-- Saturation for every witness implies saturation for the shared-loan witnesses. -/
theorem HiddenRootSaturated.saturated {Γ : LftCtx} {Ω : Env} (h : HiddenRootSaturated Γ Ω) :
    HiddenSaturated Γ Ω :=
  fun c hlive hη hj => h c hlive hη hj.rooted

theorem HiddenConstraintJustified.mono {Γ Γ' : LftCtx} {Ω : Env} {c : BC.LftConstraint}
    (hle : BC.Ctx.Le Γ Γ') (h : HiddenConstraintJustified Γ Ω c) : HiddenConstraintJustified Γ' Ω c := by
  obtain ⟨π_l, vis, ℓ, ρ, v_l, v, hl, hρ, hadt, hr⟩ := h
  exact ⟨π_l, vis, ℓ, ρ, v_l, v, hl, hle.lftLe hρ, hadt, hr.mono hle⟩

theorem HiddenConstraintJustified.of_sharedLoansIn {Γ : LftCtx} {Ω Ω' : Env} {c : BC.LftConstraint}
    (hin : Env.SharedLoansIn Ω' Ω) (h : HiddenConstraintJustified Γ Ω' c) : HiddenConstraintJustified Γ Ω c := by
  obtain ⟨π_l, vis, ℓ, ρ, v_l, v, hl, hρ, hadt, hr⟩ := h
  obtain ⟨π', hl'⟩ := hin.1 hl
  exact ⟨π', vis, ℓ, ρ, v_l, v, hl', hρ, hadt, hr.of_jumpsIn hin.2⟩

/-- Saturation is transported to an environment whose shared loans are shared loans of `Ω`. -/
theorem HiddenSaturated.of_sharedLoansIn {Γ : LftCtx} {Ω Ω' : Env}
    (h : HiddenSaturated Γ Ω) (hin : Env.SharedLoansIn Ω' Ω) : HiddenSaturated Γ Ω' :=
  fun c hlive hη hj => h c hlive hη (hj.of_sharedLoansIn hin)

theorem Env.SharedLoansIn.refl (Ω : Env) : Env.SharedLoansIn Ω Ω :=
  ⟨fun {π _ _ _ _} hr => ⟨π, hr⟩, Env.JumpsIn.refl Ω⟩

theorem Env.SharedLoansIn.trans {Ω₁ Ω₂ Ω₃ : Env} (h₁₂ : Env.SharedLoansIn Ω₁ Ω₂)
    (h₂₃ : Env.SharedLoansIn Ω₂ Ω₃) : Env.SharedLoansIn Ω₁ Ω₃ := by
  refine ⟨fun hr => ?_, h₁₂.2.trans h₂₃.2⟩
  obtain ⟨π', hr'⟩ := h₁₂.1 hr
  exact h₂₃.1 hr'

/-- Dropping the head anonymous binding reads no new shared loan. -/
theorem Env.SharedLoansIn.of_consAnon (v : Value) (Ω : Env) :
    Env.SharedLoansIn Ω (Env.consAnon v Ω) :=
  ⟨fun {π _ _ _ _} hr => ⟨⟨π.pos + 1, π.projs⟩, consAnon_envRead_succ.mpr hr⟩,
    fun {π _ _ _ _ _ _ _ _} hr => ⟨⟨π.pos + 1, π.projs⟩, consAnon_envRead_succ.mpr hr⟩,
    fun {π _ _ _ _ _ _ _ _} hr => ⟨⟨π.pos + 1, π.projs⟩, consAnon_envRead_succ.mpr hr⟩⟩

/-- Pushing a value that holds no shared loan and no jump target reads no new shared loan and
    no new jump target. -/
theorem Env.SharedLoansIn.consAnon {v : Value} (Ω : Env)
    (hl : ∀ P vis ℓ ρ v_l, ¬ Read v P (.shrLoan vis ℓ ρ v_l))
    (hb : ∀ P ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c,
      ¬ Read v P (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hr : ∀ P vis ℓ Α β₀ β τ_f τs v_c, ¬ Read v P (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c)) :
    Env.SharedLoansIn (Env.consAnon v Ω) Ω := by
  refine ⟨?_, ?_, ?_⟩
  · intro π vis ℓ ρ v_l hrd
    obtain ⟨pos, P⟩ := π
    cases pos with
    | zero => exact absurd (consAnon_envRead_zero.mp hrd) (hl _ _ _ _ _)
    | succ i => exact ⟨⟨i, P⟩, consAnon_envRead_succ.mp hrd⟩
  · intro π ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c hrd
    obtain ⟨pos, P⟩ := π
    cases pos with
    | zero => exact absurd (consAnon_envRead_zero.mp hrd) (hb _ _ _ _ _ _ _ _ _)
    | succ i => exact ⟨⟨i, P⟩, consAnon_envRead_succ.mp hrd⟩
  · intro π vis ℓ Α β₀ β τ_f τs v_c hrd
    obtain ⟨pos, P⟩ := π
    cases pos with
    | zero => exact absurd (consAnon_envRead_zero.mp hrd) (hr _ _ _ _ _ _ _ _ _)
    | succ i => exact ⟨⟨i, P⟩, consAnon_envRead_succ.mp hrd⟩

/-- Pushing values that hold no shared loan and no jump target reads no new shared loan and no
    new jump target. -/
theorem Env.SharedLoansIn.consAnonList {vs : List Value} (Ω : Env)
    (h : ∀ v ∈ vs, (∀ P vis ℓ ρ v_l, ¬ Read v P (.shrLoan vis ℓ ρ v_l)) ∧
      (∀ P ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c,
        ¬ Read v P (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c)) ∧
      (∀ P vis ℓ Α β₀ β τ_f τs v_c, ¬ Read v P (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c))) :
    Env.SharedLoansIn (Env.consAnonList vs Ω) Ω := by
  induction vs with
  | nil =>
      rw [Env.consAnonList_nil]
      exact Env.SharedLoansIn.refl Ω
  | cons v vs ih =>
      rw [Env.consAnonList_cons]
      obtain ⟨h₁, h₂, h₃⟩ := h v List.mem_cons_self
      exact (Env.SharedLoansIn.consAnon _ h₁ h₂ h₃).trans
        (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

/-- A write strictly below a cyclic mutable borrow or a cyclic reserved loan leaves its
    constructor and its other components. -/
theorem Write.out_jump_of_cons {old new out : Value} {e : PathElem} {S : PathElems}
    (h : Write old (e :: S) new out) :
    (∀ ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v', out = .cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v' →
      ∃ v₀, old = .cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v₀) ∧
    (∀ vis ℓ Α β₀ β τ_f τs v', out = .cyclicResLoan vis ℓ Α β₀ β τ_f τs v' →
      ∃ v₀, old = .cyclicResLoan vis ℓ Α β₀ β τ_f τs v₀) := by
  cases h with
  | base hP _ => cases hP
  | cyclicMutBorrow hv _ hout _ =>
      subst hout
      subst hv
      refine ⟨fun _ _ _ _ _ _ _ _ he => ?_, fun _ _ _ _ _ _ _ _ he => by cases he⟩
      cases he
      exact ⟨_, rfl⟩
  | cyclicResLoan hv _ hout _ =>
      subst hout
      subst hv
      refine ⟨fun _ _ _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ _ _ _ he => ?_⟩
      cases he
      exact ⟨_, rfl⟩
  | var _ _ hout _ | derefBox _ _ hout _ | derefMutBorrow _ _ hout _
  | virtualMutLoan _ _ hout _ | fakeMutLoan _ _ hout _
  | bot _ _ hout _ | activatedResBorrow _ _ hout _
  | resLoan _ _ hout _ | activatedResLoan _ _ hout _ | ghost _ _ hout _
  | ifThenElse _ _ hout _ | fieldTuple _ _ _ hout _
  | fieldAdt _ _ _ hout _ | shrLoan _ _ hout _ =>
      subst hout
      exact ⟨fun _ _ _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ _ _ _ he => by cases he⟩

/-- **Swapping the value at a mutable place reads no new shared loan** when every shared loan
    of the pushed value `u` is one of the replaced value `old` (as `ShcClosed.swap`). -/
theorem Env.SharedLoansIn.swap {Ω Ω' : Env} {π : Path} {root old u w : Value}
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root π.projs old)
    (hul : ∀ R vis ℓ ρ v_l, Read u R (.shrLoan vis ℓ ρ v_l) →
      ∃ Q, Read old Q (.shrLoan vis ℓ ρ v_l))
    (hub : ∀ R ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c, Read u R (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ Q, Read old Q (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hur : ∀ R vis ℓ Α β₀ β τ_f τs v_c, Read u R (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c) →
      ∃ Q, Read old Q (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c))
    (hw : EnvWrite Ω π w Ω') :
    Env.SharedLoansIn (Env.consAnon u Ω') (Env.consAnon w Ω) := by
  have hro : Read root π.projs old := hmr.toRead
  have hold : ∀ {Q x}, Read old Q x → EnvRead (Env.consAnon w Ω) ⟨π.pos + 1, π.projs ++ Q⟩ x :=
    fun hr => consAnon_envRead_succ.mpr (EnvRead.base hl (hro.append hr))
  refine ⟨?_, ?_, ?_⟩
  case refine_2 =>
    intro q ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c hr
    obtain ⟨pos, R⟩ := q
    cases pos with
    | zero =>
        obtain ⟨Q, hQ⟩ := hub R ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c (consAnon_envRead_zero.mp hr)
        exact ⟨_, hold hQ⟩
    | succ j =>
        have hq := consAnon_envRead_succ.mp hr
        rcases hw.read_cases hq with ⟨-, hΩ⟩ | ⟨S, -, hnew⟩ | ⟨S, hπ, hSne, old', hold', hwr⟩
        case inl => exact ⟨⟨j + 1, R⟩, consAnon_envRead_succ.mpr hΩ⟩
        case inr.inl => exact ⟨⟨0, S⟩, consAnon_envRead_zero.mpr hnew⟩
        case inr.inr =>
          cases S with
          | nil => exact absurd rfl hSne
          | cons e S =>
              obtain ⟨v₀, rfl⟩ := (Write.out_jump_of_cons hwr).1 ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c rfl
              obtain ⟨pos₀, P₀⟩ := π
              have hπ' : pos₀ = j ∧ P₀ = R ++ e :: S := by
                simp only [HAppend.hAppend, Path.mk.injEq] at hπ
                exact hπ
              obtain ⟨rfl, rfl⟩ := hπ'
              cases hold' with
              | base hl' hrd =>
                  obtain rfl := Option.some.inj (hl.symm.trans hl')
                  exact ((hmr.not_jump_above rfl (List.cons_ne_nil e S) hrd).1
                    ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v₀ rfl).elim
  case refine_3 =>
    intro q vis ℓ Α β₀ β τ_f τs v_c hr
    obtain ⟨pos, R⟩ := q
    cases pos with
    | zero =>
        obtain ⟨Q, hQ⟩ := hur R vis ℓ Α β₀ β τ_f τs v_c (consAnon_envRead_zero.mp hr)
        exact ⟨_, hold hQ⟩
    | succ j =>
        have hq := consAnon_envRead_succ.mp hr
        rcases hw.read_cases hq with ⟨-, hΩ⟩ | ⟨S, -, hnew⟩ | ⟨S, hπ, hSne, old', hold', hwr⟩
        case inl => exact ⟨⟨j + 1, R⟩, consAnon_envRead_succ.mpr hΩ⟩
        case inr.inl => exact ⟨⟨0, S⟩, consAnon_envRead_zero.mpr hnew⟩
        case inr.inr =>
          cases S with
          | nil => exact absurd rfl hSne
          | cons e S =>
              obtain ⟨v₀, rfl⟩ := (Write.out_jump_of_cons hwr).2 vis ℓ Α β₀ β τ_f τs v_c rfl
              obtain ⟨pos₀, P₀⟩ := π
              have hπ' : pos₀ = j ∧ P₀ = R ++ e :: S := by
                simp only [HAppend.hAppend, Path.mk.injEq] at hπ
                exact hπ
              obtain ⟨rfl, rfl⟩ := hπ'
              cases hold' with
              | base hl' hrd =>
                  obtain rfl := Option.some.inj (hl.symm.trans hl')
                  exact ((hmr.not_jump_above rfl (List.cons_ne_nil e S) hrd).2
                    vis ℓ Α β₀ β τ_f τs v₀ rfl).elim
  case refine_1 =>
    intro q vis ℓ ρ v_l hr
    obtain ⟨pos, R⟩ := q
    cases pos with
    | zero =>
        obtain ⟨Q, hQ⟩ := hul R vis ℓ ρ v_l (consAnon_envRead_zero.mp hr)
        exact ⟨_, hold hQ⟩
    | succ j =>
        have hq := consAnon_envRead_succ.mp hr
        rcases hw.read_cases hq with ⟨-, hΩ⟩ | ⟨S, -, hnew⟩ | ⟨S, hπ, hSne, old', hold', hwr⟩
        case inl => exact ⟨⟨j + 1, R⟩, consAnon_envRead_succ.mpr hΩ⟩
        case inr.inl => exact ⟨⟨0, S⟩, consAnon_envRead_zero.mpr hnew⟩
        case inr.inr =>
          cases S with
          | nil => exact absurd rfl hSne
          | cons e S =>
              obtain ⟨v₀, rfl⟩ := (Write.out_shared_of_cons hwr).2 vis ℓ ρ v_l rfl
              obtain ⟨pos₀, P₀⟩ := π
              have hπ' : pos₀ = j ∧ P₀ = R ++ e :: S := by
                simp only [HAppend.hAppend, Path.mk.injEq] at hπ
                exact hπ
              obtain ⟨rfl, rfl⟩ := hπ'
              cases hold' with
              | base hl' hrd =>
                  obtain rfl := Option.some.inj (hl.symm.trans hl')
                  exact (hmr.not_shrLoan_above rfl (List.cons_ne_nil e S) hrd vis ℓ ρ v₀ rfl).elim

/-- Moving a value out of a mutable place (an empty bottom is written at `π` and the moved
    value is pushed) reads no new shared loan. -/
theorem Env.SharedLoansIn.moveOut {Ω Ω' : Env} {π : Path} {root old : Value} {τ : BC.Value}
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root π.projs old)
    (hw : EnvWrite Ω π (.bot none τ) Ω') :
    Env.SharedLoansIn (Env.consAnon old Ω') Ω :=
  Env.SharedLoansIn.trans (Env.SharedLoansIn.swap hl hmr (fun R _ _ _ _ hr => ⟨R, hr⟩)
      (fun R _ _ _ _ _ _ _ _ hr => ⟨R, hr⟩) (fun R _ _ _ _ _ _ _ _ hr => ⟨R, hr⟩) hw)
    (Env.SharedLoansIn.consAnon Ω (fun _ _ _ _ _ hr => by cases Read.leaf_eq (fun _ => rfl) hr)
      (fun _ _ _ _ _ _ _ _ _ hr => by cases Read.leaf_eq (fun _ => rfl) hr)
      (fun _ _ _ _ _ _ _ _ _ hr => by cases Read.leaf_eq (fun _ => rfl) hr))

/-- A shared borrow is below its loan: the facts `shc_closed` needs from the well-formedness
    of `Ω` (`sbToSl`, with the unicity of loans). -/
def Env.SharedBorrowsBelowLoans (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime}
    {τ : BC.Value} {π_l : Path} {vis : Bool} {ρ : Option Lifetime} {v_l : Value},
    EnvRead Ω π_b (.shrBorrow ℓ α₀ τ₀ α τ) → EnvRead Ω π_l (.shrLoan vis ℓ ρ v_l) →
    BC.LftLe Γ (some α₀) ρ

theorem Env.WellFormed.sharedBorrowsBelowLoans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {allowDead : Bool} (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    Env.SharedBorrowsBelowLoans Γ Ω := by
  intro π_b ℓ α₀ τ₀ α τ π_l vis ρ v_l hb hl
  obtain ⟨π_l', vis', β, v_l', hl', hle, -⟩ := hwf.sbToSl hb
  have hπ : π_l = π_l' := hwf.loanUnique hl' hl rfl rfl
  subst hπ
  obtain ⟨pos, P⟩ := π_l
  have heq := EnvRead.det hl hl'
  cases heq
  exact hle

theorem Env.SharedBorrowsBelowLoans.mono {Γ Γ' : LftCtx} {Ω : Env}
    (hle : BC.Ctx.Le Γ Γ') (h : Env.SharedBorrowsBelowLoans Γ Ω) :
    Env.SharedBorrowsBelowLoans Γ' Ω :=
  fun hb hl => hle.lftLe (h hb hl)

/-- **Saturation implies `shc_closed`**: every constraint of
    `shared_hidden_constraints(Γ, shared-exists(α₀), v_l)` for a shared borrow of initial
    lifetime `α₀ ∉ hidden(Γ)` and its loan `SL(ℓ, ρ, v_l)` is justified by that loan
    (`α₀ ≤ ρ`), its shorter lifetime is not hidden (it is below `α₀`), and its longer
    lifetime is a hidden lifetime of an ADT value of `Ω`; a dead shorter lifetime is below
    every lifetime. -/
theorem ShcClosed.of_saturated {Γ : LftCtx} {Ω : Env}
    (hsb : Env.SharedBorrowsBelowLoans Γ Ω) (hH : Ω.hiddenOf.toFinset ⊆ Γ.hidden)
    (hsat : HiddenSaturated Γ Ω) : ShcClosed Γ Ω := by
  intro π_b ℓ α₀ τ₀ α τ π_l vis ρ v_l hb hα₀ hl c hc
  obtain ⟨ρ', hm, hle, P, T, n, cons, αs?, τs, vs, ηs, hr, hη, hP⟩ :=
    Value.sharedHiddenConstraints_witness v_l _ c hc
  cases hm
  have hnh : c.shorter ∉ Γ.hidden := LftCtx.not_hidden_of_le hle hα₀
  have hadt : EnvRead Ω (π_l ++ [PathElem.loan] ++ P) (.adt T n cons αs? τs vs ηs) :=
    (hl.append (Read.shrLoan rfl rfl (Read.base rfl rfl))).append hr
  have hlong : c.longer ∈ Γ.hidden := by
    apply hH
    apply hadt.hiddenOf_subset
    apply Multiset.mem_toFinset.mpr
    apply Multiset.mem_add.mpr
    left
    show c.longer ∈ (Value.adt T n cons αs? τs vs ηs).hiddenAdt
    simp only [Value.hiddenAdt, Finset.mem_union, List.mem_toFinset]
    right
    exact hη
  by_cases hlive : c.shorter ∈ Γ.live
  case pos =>
    refine hsat c (Finset.mem_sdiff.mpr ⟨hlive, hnh⟩) hlong ?_
    exact ⟨π_l, vis, ℓ, ρ, v_l, _, hl, hle.trans (hsb hb hl),
      ⟨T, n, cons, αs?, τs, vs, ηs, rfl, hη⟩, .read hr hP⟩
  case neg =>
    exact BC.LftLe.deadLe (BC.LftDead.mem hlive)

/-- The saturation of the contents of the shared loans is kept by an environment change whose
    shared loans and jump targets are those of `Ω`. -/
theorem Env.LoansHiddenSat.of_sharedLoansIn {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.LoansHiddenSat Γ Ω) (hin : Env.SharedLoansIn Ω' Ω) : Env.LoansHiddenSat Γ Ω' := by
  intro π_l vis ℓ ρ_ℓ v_l ρ hl hρ hρh lam η w hlam hlog hadt
  obtain ⟨π', hl'⟩ := hin.1 hl
  exact h hl' hρ hρh lam η w hlam (hlog.of_jumpsIn hin.2) hadt

/-- The saturation of the contents of the shared loans only depends on the orderings and the
    hidden lifetimes of the context. -/
theorem Env.LoansHiddenSat.equiv {Γ Γ' : LftCtx} {Ω : Env} (h : Env.LoansHiddenSat Γ Ω)
    (hle : BC.Ctx.Le Γ Γ') (hle' : BC.Ctx.Le Γ' Γ) (hH : Γ'.hidden = Γ.hidden) :
    Env.LoansHiddenSat Γ' Ω := by
  intro π_l vis ℓ ρ_ℓ v_l ρ hl hρ hρh lam η w hlam hlog hadt
  rw [hH] at hρh
  exact hle.lftLe (h hl (hle'.lftLe hρ) hρh lam η w (hle'.lftLe hlam) (hlog.mono hle') hadt)

/-- **The contents of the shared loans of a saturated environment are saturated** below every
    lifetime `ρ` which is not hidden and is below the loan's lifetime: a constraint `λ ≤ η`
    with `λ ≤ ρ` justified inside the content is justified by the loan; `λ` is not hidden
    (below `ρ`), `η` is a hidden lifetime of an ADT value of `Ω`, and a dead `λ` is below
    every lifetime. -/
theorem HiddenSaturated.loansHiddenSat {Γ : LftCtx} {Ω : Env}
    (hsat : HiddenSaturated Γ Ω) (hH : Ω.hiddenOf.toFinset ⊆ Γ.hidden) :
    Env.LoansHiddenSat Γ Ω := by
  intro π_l vis ℓ ρ_ℓ v_l ρ hl hρ hρh lam η w hlam hlog hadt
  obtain ⟨T, n, cons, αs?, τs, vs, ηs, rfl, hη⟩ := hadt
  have hnh : lam ∉ Γ.hidden := LftCtx.not_hidden_of_le hlam hρh
  obtain ⟨π_a, hadtR⟩ := hlog.envRead (hl.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
  have hlong : η ∈ Γ.hidden := by
    apply hH
    apply hadtR.hiddenOf_subset
    apply Multiset.mem_toFinset.mpr
    apply Multiset.mem_add.mpr
    left
    show η ∈ (Value.adt T n cons αs? τs vs ηs).hiddenAdt
    simp only [Value.hiddenAdt, Finset.mem_union, List.mem_toFinset]
    right
    exact hη
  by_cases hlive : lam ∈ Γ.live
  case pos =>
    exact hsat ⟨lam, η⟩ (Finset.mem_sdiff.mpr ⟨hlive, hnh⟩) hlong
      ⟨π_l, vis, ℓ, ρ_ℓ, v_l, _, hl, hlam.trans hρ,
        ⟨T, n, cons, αs?, τs, vs, ηs, rfl, hη⟩, hlog⟩
  case neg =>
    exact BC.LftLe.deadLe (BC.LftDead.mem hlive)

end BorrowCheck.LLBCA

end
