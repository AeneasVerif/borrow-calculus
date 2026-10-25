module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Operand
public import BorrowCheck.PL.Proofs.Simulation.Proofs.PopRoot
public import BorrowCheck.PL.Proofs.Simulation.Proofs.ResBorrow
public import BorrowCheck.PL.Proofs.Simulation.Proofs.BoxRoot

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Rvalues

An LLBC rvalue evaluation from a related state is matched by the PL evaluation of
the rvalue; the LLBC result is a pending root of a virtual state over the new PL
state. -/

variable {D : BC.DeclCtx}

theorem _root_.BorrowCheck.PL.PlaceEval.append {S : State} {π π₁ π₂ : Path} {v w₁ w₂ : Value}
    {P Q : BC.Projs} (h : PL.PlaceEval D S π v P w₁ π₁) (h' : PL.PlaceEval D S π₁ w₁ Q w₂ π₂) :
    PL.PlaceEval D S π v (P ++ Q) w₂ π₂ := by
  induction h with
  | base hP hw hπ =>
      subst hP hw hπ
      exact h'
  | deref hv hP hread hptr hcompat _ ih =>
      subst hP
      exact .deref hv rfl hread hptr hcompat (ih h')
  | fieldTuple hv hi hP _ ih =>
      subst hP
      exact .fieldTuple hv hi rfl (ih h')
  | fieldAdt hv hi hP _ ih =>
      subst hP
      exact .fieldAdt hv hi rfl (ih h')

theorem _root_.BorrowCheck.PL.Place.append {S : State} {p : BC.Place} {π₁ π₂ : Path}
    {w₁ w₂ : Value} {Q : BC.Projs} (h : PL.Place D S p w₁ π₁)
    (h' : PL.PlaceEval D S π₁ w₁ Q w₂ π₂) : PL.Place D S (p ++ Q) w₂ π₂ := by
  cases h with
  | base hl hr he => exact .base hl hr (he.append h')

/-- The PL place, storage location and reachability of a borrowed place that ends below a
    shared loan's content. -/
theorem shrPlace_sim {S : State} {Ω : LLBC.Env} {σ : IdSubst}
    (hn : NInv D S.heap S.env Ω σ) {π_l π : LLBC.Path} {π_t : Path} {x : Value}
    {ℓ : LLBC.LoanId} {v_l v_c : LLBC.Value} {P : BC.Projs}
    (hsl : LLBC.EnvRead Ω π_l (.shrLoan ℓ v_l)) (hreach : Reach Ω (π_l ++ [LLBC.PathElem.loan]))
    (hσ : σ.loan ℓ = some π_t) (hx : HeapRead S.heap π_t x)
    (hrel : ∀ n, Rel D S.heap Ω σ n π_t x v_l)
    (hpe : LLBC.PlaceEval Ω (π_l ++ [LLBC.PathElem.loan]) v_l P .deref v_c π) :
    ∃ v_p π_p, PL.PlaceEval D S π_t x P v_p π_p ∧ Loc S.env Ω σ π π_p ∧
      HeapRead S.heap π_p v_p ∧ LayoutCompat D v_p v_c ∧ Reach Ω π ∧
      LLBC.EnvRead Ω π v_c := by
  have hrd : LLBC.EnvRead Ω (π_l ++ [LLBC.PathElem.loan]) v_l :=
    hsl.append (.shrLoan rfl rfl (.base rfl rfl))
  have hloc : Loc S.env Ω σ (π_l ++ [LLBC.PathElem.loan]) π_t :=
    .transparentLoan (.loan hsl rfl hσ) hsl (.inl ⟨_, _, rfl⟩) rfl
  obtain ⟨v_p, π_p, hpl, hrel', hloc'⟩ := PlaceEval.simLoc (S := S) hn.env hpe hrel hrd hloc
  exact ⟨v_p, π_p, hpl, hloc', hpl.read hx, (hrel' 1).localOK.1,
    PlaceEval.reach hpe hreach hrd, LLBC.PlaceEval.read_at_output hpe hrd⟩

theorem EvalRv.simV (hD : D.WellFormed)
    {S : State} {tmp : String} {Ω Ω₁ : LLBC.Env} {rv : BC.Rvalue} {v : LLBC.Value}
    (hinv : EnvInv D Ω ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω σ ∧
      ∀ n, EnvRel D S.heap Ω σ n S.env Ω)
    (hrv : LLBC.EvalRv D Ω rv v Ω₁) (hx : tmp ∉ rvVars rv) :
    ∃ v_l S₁ φ, PL.EvalRv D S rv v_l S₁ ∧ S₁.env = S.env ∧ φ ∉ S₁.heap.dom ∧
      VInv D S₁ tmp (S₁.heap.update φ (.value v_l)) [.binding tmp φ]
        (Ω₁.cons (.named tmp) v) := by
  cases hrv with
  | op hrv hop =>
      subst hrv
      obtain ⟨v_l, φ, hev, hφ, hvi⟩ := EvalOp.simV hD hop (m := 0) (VInv.init hinv) hx
      exact ⟨v_l, S, φ, .operand rfl hev rfl, rfl, hφ, hvi⟩
  | @mutBorrow _ _ p _ v_c π ℓ τ hrv hplace hfresh hc hw hv =>
      subst hrv hv
      obtain ⟨σ, hn⟩ := (VInv.init (tmp := tmp) hinv).nInv
      obtain ⟨v_p, π_p, hpl, hrel, hloc⟩ := Place.simLoc (S := S) hn.env hn.rel hplace
      obtain ⟨τ_p, τ_r, hτp, _, _⟩ := (hrel 1).localOK.1
      have hrd := hplace.read_at_output
      obtain ⟨Ω_r, hwr⟩ : ∃ Ω_r, LLBC.EnvWrite Ω π (.resLoan ℓ v_c τ) Ω_r := by
        cases hw with
        | @base v₀ _ hl _ _ =>
            have h0 : LLBC.EnvRead Ω ⟨π.pos, []⟩ v₀ := .base hl (.base rfl rfl)
            have hrd' : LLBC.EnvRead Ω ((⟨π.pos, []⟩ : LLBC.Path) ++ π.projs) v_c := hrd
            obtain ⟨v₁, hv₁⟩ := llbcWrite_exists (w := .resLoan ℓ v_c τ) (EnvRead.split h0 hrd')
            exact ⟨_, .base hl hv₁ rfl⟩
      obtain ⟨φ, hφ, hvi⟩ := VInv.resBorrowStep hinv.2.1 hn hrd (Place.reach (hn.rel 1) hplace)
        hloc hpl.read (hrel 1).localOK.1 hτp hfresh hc hwr
      have hreorg : LLBC.Reorg D (Ω_r.cons (.named tmp) (.resBorrow ℓ τ))
          (Ω₁.cons (.named tmp) (.mutBorrow ℓ v_c)) :=
        .resBorrow (EnvRead.cons_succ.mpr (EnvWrite.read_self hwr)) (root_read Ω_r tmp _)
          ⟨fun h => Nat.succ_ne_zero _ h.1, fun h => Nat.succ_ne_zero _ h.1.symm⟩
          (EnvWrite.consShift (EnvWrite.resThenMut hwr hw)) EnvWrite.root
      exact ⟨_, S, φ, .mutBorrow rfl hpl hτp rfl rfl rfl, rfl, hφ, hvi.reorg hreorg⟩
  | shrBorrowFresh hrv hplace hfresh hc hw hv =>
      subst hrv hv
      obtain ⟨σ, hn⟩ := (VInv.init (tmp := tmp) hinv).nInv
      obtain ⟨v_p, π_p, hpl, hrel, hloc⟩ := Place.simLoc (S := S) hn.env hn.rel hplace
      obtain ⟨τ_p, τ_r, hτp, _, _⟩ := (hrel 1).localOK.1
      obtain ⟨φ, hφ, hvi⟩ := VInv.shrBorrowStep hinv.2.1 hn hplace.read_at_output
        (Place.reach (hn.rel 1) hplace) hloc hpl.read (hrel 1).localOK.1 hτp hfresh hc hw
      exact ⟨_, S, φ, .shrBorrow rfl hpl hτp rfl rfl rfl, rfl, hφ, hvi⟩
  | resBorrow hrv hplace hfresh hc hw hv =>
      subst hrv hv
      obtain ⟨σ, hn⟩ := (VInv.init (tmp := tmp) hinv).nInv
      obtain ⟨v_p, π_p, hpl, hrel, hloc⟩ := Place.simLoc (S := S) hn.env hn.rel hplace
      obtain ⟨τ_p, τ_r, hτp, _, _⟩ := (hrel 1).localOK.1
      obtain ⟨φ, hφ, hvi⟩ := VInv.resBorrowStep hinv.2.1 hn hplace.read_at_output
        (Place.reach (hn.rel 1) hplace) hloc hpl.read (hrel 1).localOK.1 hτp hfresh hc hw
      exact ⟨_, S, φ, .resBorrow rfl hpl hτp rfl rfl rfl, rfl, hφ, hvi⟩
  | @shrBorrowBorrow _ _ p v v_l v_c π_b π_l π ℓ ℓ' P τ_b τ hrv hplace hsl hpe hc hfresh hw hv =>
      subst hrv hv
      obtain ⟨σ, hn⟩ := (VInv.init (tmp := tmp) hinv).nInv
      obtain ⟨w_l, π_b', hpl, hrel, _⟩ := Place.simLoc (S := S) hn.env hn.rel hplace
      obtain ⟨π_t, τ_l, hwl, hσ, htgt⟩ := (hrel 1).shrBorrow_inv
      have hlc := (hrel 1).localOK.1
      subst hwl
      obtain ⟨x, hx, hxc, _⟩ := (htgt _ _ hsl).elim
      have hrelx : ∀ n, Rel D S.heap Ω σ n π_t x v_l := by
        intro n
        obtain ⟨π_t', τ_l', hwl', hσ', htgt'⟩ := (hrel (n + 1)).shrBorrow_inv
        cases hwl'
        obtain ⟨x', hx', _, hr'⟩ := (htgt' _ _ hsl).elim
        cases HeapRead.deterministic hx hx'
        exact hr'
      have hreachL : Reach Ω (π_l ++ [LLBC.PathElem.loan]) :=
        .shrBorrow (Place.reach (hn.rel 1) hplace) hplace.read_at_output hsl rfl
      obtain ⟨v_p, π_p, hpe', hloc, hvp, hlay, hreach, hrd⟩ :=
        shrPlace_sim hn hsl hreachL hσ hx hrelx hpe
      obtain ⟨τ_p, τ_r, hτp, _, _⟩ := hlay
      obtain ⟨φ, hφ, hvi⟩ := VInv.shrBorrowStep hinv.2.1 hn hrd hreach hloc hvp
        ⟨τ_p, τ_r, hτp, by assumption, by assumption⟩ hτp hfresh hc hw
      refine ⟨_, S, φ, .shrBorrow rfl (hpl.append (.deref rfl rfl hx hlc.ptr_shrBorrow hxc hpe'))
        hτp rfl rfl rfl, rfl, hφ, hvi⟩
  | @shrBorrowLoan _ _ p v v_l v_c π_l π ℓ ℓ' P τ hrv hplace hpe hc hfresh hw hv =>
      subst hrv hv
      obtain ⟨σ, hn⟩ := (VInv.init (tmp := tmp) hinv).nInv
      obtain ⟨w_l, π_t, hpl, hrel, hlocl⟩ := Place.simLoc (S := S) hn.env hn.rel hplace
      have hsl := hplace.read_at_output
      have hσ : σ.loan ℓ = some π_t := (hrel 1).shrLoan_inv.1
      have hrelx : ∀ n, Rel D S.heap Ω σ n π_t w_l v_l := by
        intro n
        cases n with
        | zero => exact .zero rfl
        | succ n => exact (hrel (n + 1)).shrLoan_inv.2
      have hreachL : Reach Ω (π_l ++ [LLBC.PathElem.loan]) :=
        .child (Place.reach (hn.rel 1) hplace) hsl (.shrLoan rfl rfl (.base rfl rfl)) (by simp) rfl
      obtain ⟨v_p, π_p, hpe', hloc, hvp, hlay, hreach, hrd⟩ :=
        shrPlace_sim hn hsl hreachL hσ hpl.read hrelx hpe
      obtain ⟨τ_p, τ_r, hτp, hτr, hcp⟩ := hlay
      obtain ⟨φ, hφ, hvi⟩ := VInv.shrBorrowStep hinv.2.1 hn hrd hreach hloc hvp
        ⟨τ_p, τ_r, hτp, hτr, hcp⟩ hτp hfresh hc hw
      exact ⟨_, S, φ, .shrBorrow rfl (hpl.append hpe') hτp rfl rfl rfl, rfl, hφ, hvi⟩
  | boolNot hrv hop hv =>
      subst hrv hv
      obtain ⟨v_l, φ, hev, _, hvi⟩ := EvalOp.simV hD hop (m := 0) (VInv.init hinv) hx
      have hvl := hvi.rootLit
      subst hvl
      obtain ⟨φ', hφ', hvi'⟩ := (VInv.init (tmp := tmp) hvi.popLit).pushLit (.bool _)
      exact ⟨_, S, φ', .boolNot rfl hev rfl rfl, rfl, hφ', hvi'⟩
  | binOpArith hrv hop₀ hop₁ hab hv =>
      subst hrv hv
      have hx₀ : tmp ∉ opVars _ := fun h => hx (List.mem_append_left _ h)
      have hx₁ : tmp ∉ opVars _ := fun h => hx (List.mem_append_right _ h)
      obtain ⟨v_l₀, φ₀, hev₀, _, hvi₀⟩ := EvalOp.simV hD hop₀ (m := 0) (VInv.init hinv) hx₀
      have hvl₀ := hvi₀.rootLit
      subst hvl₀
      obtain ⟨v_l₁, φ₁, hev₁, _, hvi₁⟩ :=
        EvalOp.simV hD hop₁ (m := 0) (VInv.init (tmp := tmp) hvi₀.popLit) hx₁
      have hvl₁ := hvi₁.rootLit
      subst hvl₁
      obtain ⟨φ', hφ', hvi'⟩ :=
        (VInv.init (tmp := tmp) hvi₁.popLit).pushLit (BC.Literal.arith _ _ _ _)
      exact ⟨_, S, φ', .binOpArith rfl hev₀ hev₁ hab rfl rfl, rfl, hφ', hvi'⟩
  | binOpCmp hrv hop₀ hop₁ hv =>
      subst hrv hv
      have hx₀ : tmp ∉ opVars _ := fun h => hx (List.mem_append_left _ h)
      have hx₁ : tmp ∉ opVars _ := fun h => hx (List.mem_append_right _ h)
      obtain ⟨v_l₀, φ₀, hev₀, _, hvi₀⟩ := EvalOp.simV hD hop₀ (m := 0) (VInv.init hinv) hx₀
      have hvl₀ := hvi₀.rootLit
      subst hvl₀
      obtain ⟨v_l₁, φ₁, hev₁, _, hvi₁⟩ :=
        EvalOp.simV hD hop₁ (m := 0) (VInv.init (tmp := tmp) hvi₀.popLit) hx₁
      have hvl₁ := hvi₁.rootLit
      subst hvl₁
      obtain ⟨φ', hφ', hvi'⟩ :=
        (VInv.init (tmp := tmp) hvi₁.popLit).pushLit (BC.Literal.cmp _ _ _ _)
      exact ⟨_, S, φ', .binOpCmp rfl hev₀ hev₁ rfl rfl, rfl, hφ', hvi'⟩
  | binOpBoolCmp hrv hop₀ hop₁ hv =>
      subst hrv hv
      have hx₀ : tmp ∉ opVars _ := fun h => hx (List.mem_append_left _ h)
      have hx₁ : tmp ∉ opVars _ := fun h => hx (List.mem_append_right _ h)
      obtain ⟨v_l₀, φ₀, hev₀, _, hvi₀⟩ := EvalOp.simV hD hop₀ (m := 0) (VInv.init hinv) hx₀
      have hvl₀ := hvi₀.rootLit
      subst hvl₀
      obtain ⟨v_l₁, φ₁, hev₁, _, hvi₁⟩ :=
        EvalOp.simV hD hop₁ (m := 0) (VInv.init (tmp := tmp) hvi₀.popLit) hx₁
      have hvl₁ := hvi₁.rootLit
      subst hvl₁
      obtain ⟨φ', hφ', hvi'⟩ :=
        (VInv.init (tmp := tmp) hvi₁.popLit).pushLit (BC.Literal.cmpBool _ _ _)
      exact ⟨_, S, φ', .binOpBoolCmp rfl hev₀ hev₁ rfl rfl, rfl, hφ', hvi'⟩
  | intNot hrv hop hv =>
      subst hrv hv
      obtain ⟨v_l, φ, hev, _, hvi⟩ := EvalOp.simV hD hop (m := 0) (VInv.init hinv) hx
      have hvl := hvi.rootLit
      subst hvl
      obtain ⟨φ', hφ', hvi'⟩ :=
        (VInv.init (tmp := tmp) hvi.popLit).pushLit (BC.Literal.intNot _ _)
      exact ⟨_, S, φ', .intNot rfl hev rfl rfl, rfl, hφ', hvi'⟩
  | intNeg hrv hop hsigned hv =>
      subst hrv hv
      obtain ⟨v_l, φ, hev, _, hvi⟩ := EvalOp.simV hD hop (m := 0) (VInv.init hinv) hx
      have hvl := hvi.rootLit
      subst hvl
      obtain ⟨φ', hφ', hvi'⟩ :=
        (VInv.init (tmp := tmp) hvi.popLit).pushLit (BC.Literal.neg _ _)
      exact ⟨_, S, φ', .intNeg rfl hev hsigned rfl rfl, rfl, hφ', hvi'⟩
  | binOpBit hrv hop₀ hop₁ hv =>
      subst hrv hv
      have hx₀ : tmp ∉ opVars _ := fun h => hx (List.mem_append_left _ h)
      have hx₁ : tmp ∉ opVars _ := fun h => hx (List.mem_append_right _ h)
      obtain ⟨v_l₀, φ₀, hev₀, _, hvi₀⟩ := EvalOp.simV hD hop₀ (m := 0) (VInv.init hinv) hx₀
      have hvl₀ := hvi₀.rootLit
      subst hvl₀
      obtain ⟨v_l₁, φ₁, hev₁, _, hvi₁⟩ :=
        EvalOp.simV hD hop₁ (m := 0) (VInv.init (tmp := tmp) hvi₀.popLit) hx₁
      have hvl₁ := hvi₁.rootLit
      subst hvl₁
      obtain ⟨φ', hφ', hvi'⟩ :=
        (VInv.init (tmp := tmp) hvi₁.popLit).pushLit (BC.Literal.bit _ _ _ _)
      exact ⟨_, S, φ', .binOpBit rfl hev₀ hev₁ rfl rfl, rfl, hφ', hvi'⟩
  | binOpBoolBit hrv hop₀ hop₁ hv =>
      subst hrv hv
      have hx₀ : tmp ∉ opVars _ := fun h => hx (List.mem_append_left _ h)
      have hx₁ : tmp ∉ opVars _ := fun h => hx (List.mem_append_right _ h)
      obtain ⟨v_l₀, φ₀, hev₀, _, hvi₀⟩ := EvalOp.simV hD hop₀ (m := 0) (VInv.init hinv) hx₀
      have hvl₀ := hvi₀.rootLit
      subst hvl₀
      obtain ⟨v_l₁, φ₁, hev₁, _, hvi₁⟩ :=
        EvalOp.simV hD hop₁ (m := 0) (VInv.init (tmp := tmp) hvi₀.popLit) hx₁
      have hvl₁ := hvi₁.rootLit
      subst hvl₁
      obtain ⟨φ', hφ', hvi'⟩ :=
        (VInv.init (tmp := tmp) hvi₁.popLit).pushLit (BC.Literal.bitBool _ _ _)
      exact ⟨_, S, φ', .binOpBoolBit rfl hev₀ hev₁ rfl rfl, rfl, hφ', hvi'⟩
  | binOpShift hrv hop₀ hop₁ hv =>
      subst hrv hv
      have hx₀ : tmp ∉ opVars _ := fun h => hx (List.mem_append_left _ h)
      have hx₁ : tmp ∉ opVars _ := fun h => hx (List.mem_append_right _ h)
      obtain ⟨v_l₀, φ₀, hev₀, _, hvi₀⟩ := EvalOp.simV hD hop₀ (m := 0) (VInv.init hinv) hx₀
      have hvl₀ := hvi₀.rootLit
      subst hvl₀
      obtain ⟨v_l₁, φ₁, hev₁, _, hvi₁⟩ :=
        EvalOp.simV hD hop₁ (m := 0) (VInv.init (tmp := tmp) hvi₀.popLit) hx₁
      have hvl₁ := hvi₁.rootLit
      subst hvl₁
      obtain ⟨φ', hφ', hvi'⟩ :=
        (VInv.init (tmp := tmp) hvi₁.popLit).pushLit (BC.Literal.shift _ _ _ _ _)
      exact ⟨_, S, φ', .binOpShift rfl hev₀ hev₁ rfl rfl, rfl, hφ', hvi'⟩
  | intCast hrv hop hv =>
      subst hrv hv
      obtain ⟨v_l, φ, hev, _, hvi⟩ := EvalOp.simV hD hop (m := 0) (VInv.init hinv) hx
      have hvl := hvi.rootLit
      subst hvl
      obtain ⟨φ', hφ', hvi'⟩ :=
        (VInv.init (tmp := tmp) hvi.popLit).pushLit (BC.Literal.cast _ _ _)
      exact ⟨_, S, φ', .intCast rfl hev rfl rfl, rfl, hφ', hvi'⟩
  | boolCast hrv hop hv =>
      subst hrv hv
      obtain ⟨v_l, φ, hev, _, hvi⟩ := EvalOp.simV hD hop (m := 0) (VInv.init hinv) hx
      have hvl := hvi.rootLit
      subst hvl
      obtain ⟨φ', hφ', hvi'⟩ :=
        (VInv.init (tmp := tmp) hvi.popLit).pushLit (BC.Literal.castBool _ _)
      exact ⟨_, S, φ', .boolCast rfl hev rfl rfl, rfl, hφ', hvi'⟩
  | new hrv hop hfresh hv =>
      subst hrv hv
      obtain ⟨v_l, φ, hev, hφ, hvi⟩ := EvalOp.simV hD hop (m := 0) (VInv.init hinv) hx
      obtain ⟨σ, hn⟩ := hvi.nInv
      obtain ⟨τ_op, _, hτ, _, _⟩ := NInv.rootLay hn
      obtain ⟨φ', hφ', hvi'⟩ := VInv.boxWrap hvi hfresh hτ
      exact ⟨_, ⟨S.heap.update φ (.value v_l), S.env⟩, φ', .new rfl hev hφ rfl hτ rfl rfl rfl,
        rfl, hφ', hvi'⟩
  | fnPtr hrv hf hlα hlτ hv hΩ =>
      subst hrv hv hΩ
      obtain ⟨φ, hφ, hvi⟩ := (VInv.init (tmp := tmp) hinv).pushFnPtr hf hlτ
      exact ⟨_, S, φ, .fnPtr rfl hf hlα hlτ rfl rfl, rfl, hφ, hvi⟩

/-- An aborting LLBC rvalue evaluation is simulated by an aborting PL one: the
    operands evaluate to the same literals. -/
theorem EvalRvAbort.simV (hD : D.WellFormed)
    {S : State} {tmp : String} {Ω : LLBC.Env} {rv : BC.Rvalue}
    (hinv : EnvInv D Ω ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω σ ∧
      ∀ n, EnvRel D S.heap Ω σ n S.env Ω)
    (hrv : LLBC.EvalRvAbort D Ω rv) (hx : tmp ∉ rvVars rv) :
    PL.EvalRvAbort D S rv := by
  cases hrv with
  | binOpAbort hrv hop₀ hop₁ hab =>
      subst hrv
      have hx₀ : tmp ∉ opVars _ := fun h => hx (List.mem_append_left _ h)
      have hx₁ : tmp ∉ opVars _ := fun h => hx (List.mem_append_right _ h)
      obtain ⟨v_l₀, φ₀, hev₀, _, hvi₀⟩ := EvalOp.simV hD hop₀ (m := 0) (VInv.init hinv) hx₀
      have hvl₀ := hvi₀.rootLit
      subst hvl₀
      obtain ⟨v_l₁, φ₁, hev₁, _, hvi₁⟩ :=
        EvalOp.simV hD hop₁ (m := 0) (VInv.init (tmp := tmp) hvi₀.popLit) hx₁
      have hvl₁ := hvi₁.rootLit
      subst hvl₁
      exact .binOpAbort rfl hev₀ hev₁ hab

end BorrowCheck.PL.Sim

end
