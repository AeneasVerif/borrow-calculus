module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.MatchFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.CleanupRunFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WriteSame

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Proof-only relation: same frame layout and binders, binding values equal
    up to the lifetimes of hidden shared loans (`eraseHiddenLoanLifetimes`) and
    the sets stored in cyclic values (`eraseCyclicSets`); `ReorgEnd-EnlargeCyclicSets`
    keeps environments in this relation. -/
def HiddenEq (Ω Ω' : Env) : Prop :=
  Ω.frames = Ω'.frames ∧ List.Forall₂ (fun p q : Binder × Value =>
    p.1 = q.1 ∧ p.2.eraseHiddenLoanLifetimes.eraseCyclicSets =
        q.2.eraseHiddenLoanLifetimes.eraseCyclicSets)
    Ω.bindings Ω'.bindings

theorem HiddenEq.of_eq {Ω Ω' : Env} (h : Ω' = Ω) : HiddenEq Ω Ω' := by
  subst h
  refine ⟨rfl, ?_⟩
  generalize Ω'.bindings = bs
  induction bs with
  | nil => exact .nil
  | cons p ps ih => exact .cons ⟨rfl, rfl⟩ ih

theorem HiddenEq.trans {Ω Ω₁ Ω₂ : Env}
    (h₁ : HiddenEq Ω Ω₁) (h₂ : HiddenEq Ω₁ Ω₂) :
    HiddenEq Ω Ω₂ := by
  refine ⟨h₁.1.trans h₂.1, ?_⟩
  have key : ∀ {xs ys zs : List (Binder × Value)},
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ p.2.eraseHiddenLoanLifetimes.eraseCyclicSets =
        q.2.eraseHiddenLoanLifetimes.eraseCyclicSets) xs ys →
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ p.2.eraseHiddenLoanLifetimes.eraseCyclicSets =
        q.2.eraseHiddenLoanLifetimes.eraseCyclicSets) ys zs →
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ p.2.eraseHiddenLoanLifetimes.eraseCyclicSets =
        q.2.eraseHiddenLoanLifetimes.eraseCyclicSets) xs zs := by
    intro xs ys zs h h'
    induction h generalizing zs with
    | nil =>
        cases h' with
        | nil => exact .nil
    | cons hp ht ih =>
        cases h' with
        | cons hq htail => exact .cons ⟨hp.1.trans hq.1, hp.2.trans hq.2⟩ (ih htail)
  exact key h₁.2 h₂.2

theorem HiddenEq.outFrames {Ω Ω' : Env} (h : HiddenEq Ω Ω') :
    HiddenEq Ω.outFrames Ω'.outFrames :=
  related_outFrames h.1 h.2

/-- Transport a per-binding property that only depends on the erased value. -/
theorem HiddenEq.forall {P : Value → Prop}
    (hP : ∀ v w, v.eraseHiddenLoanLifetimes.eraseCyclicSets =
      w.eraseHiddenLoanLifetimes.eraseCyclicSets → P v → P w)
    {Ω Ω' : Env} (h : HiddenEq Ω Ω') (hx : ∀ b ∈ Ω.bindings, P b.2) :
    ∀ b ∈ Ω'.bindings, P b.2 := by
  have key : ∀ {xs ys : List (Binder × Value)},
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ p.2.eraseHiddenLoanLifetimes.eraseCyclicSets =
        q.2.eraseHiddenLoanLifetimes.eraseCyclicSets) xs ys →
      (∀ b ∈ xs, P b.2) → ∀ b ∈ ys, P b.2 := by
    intro xs ys hr
    induction hr with
    | nil => simp
    | @cons x y xs ys hxy hrest ih =>
        intro hx z hz
        rcases List.mem_cons.mp hz with he | ht
        · subst z
          exact hP _ _ hxy.2 (hx x (by simp))
        · exact ih (fun w hw => hx w (List.mem_cons_of_mem x hw)) z ht
  exact key h.2 hx

theorem Value.closedCycles_eraseHidden {v : Value} (h : v.ClosedCycles) :
    v.eraseHiddenLoanLifetimes.ClosedCycles := by
  refine ⟨?_, ?_⟩
  · intro Q vis ℓ A α τ_f τs hr
    obtain ⟨r, hr', hreq⟩ := Read.of_eraseHidden hr
    have hrv := Value.eq_cyclicMutLoan_of_eraseHidden hreq.symm
    subst hrv
    obtain ⟨Q_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hpre⟩ := h.1 hr'
    exact ⟨Q_b, β, τ_p_0, τ_p, τ_c_0, τ_c, _, hb.eraseHidden, hpre⟩
  · intro Q ℓ A β₀ β τ_f_0 τ_f τ_p τs hr
    obtain ⟨r, hr', hreq⟩ := Read.of_eraseHidden hr
    have hrv := Value.eq_cyclicResBorrow_of_eraseHidden hreq.symm
    subst hrv
    obtain ⟨Q_l, vis, β_l, τ_l, τ_l_s, v_c, hl, hpre⟩ := h.2 hr'
    exact ⟨Q_l, vis, β_l, τ_l, τ_l_s, _, hl.eraseHidden, hpre⟩

/-- Erasing the stored cyclic sets keeps the cycles closed. -/
theorem _root_.BorrowCheck.LLBCA.Value.ClosedCycles.eraseCyclicSets {v : Value}
    (h : v.ClosedCycles) :
    v.eraseCyclicSets.ClosedCycles := by
  refine ⟨?_, ?_⟩
  · intro Q vis ℓ A α τ_f τs hr
    obtain ⟨r, hr', hreq⟩ := Read.of_eraseCyclicSets hr
    obtain ⟨A', rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets hreq.symm
    simp only [Value.eraseCyclicSets, Value.cyclicMutLoan.injEq] at hreq
    obtain ⟨-, -, rfl, -⟩ := hreq
    obtain ⟨Q_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hpre⟩ := h.1 hr'
    exact ⟨Q_b, β, τ_p_0, τ_p, τ_c_0, τ_c, _, hb.eraseCyclicSets, hpre⟩
  · intro Q ℓ A β₀ β τ_f_0 τ_f τ_p τs hr
    obtain ⟨r, hr', hreq⟩ := Read.of_eraseCyclicSets hr
    obtain ⟨A', rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets hreq.symm
    simp only [Value.eraseCyclicSets, Value.cyclicResBorrow.injEq] at hreq
    obtain ⟨-, rfl, -⟩ := hreq
    obtain ⟨Q_l, vis, β_l, τ_l, τ_l_s, v_c, hl, hpre⟩ := h.2 hr'
    exact ⟨Q_l, vis, β_l, τ_l, τ_l_s, _, hl.eraseCyclicSets, hpre⟩

/-- The closed-cycle property of the doubly erased value, which ignores the
    stored cyclic sets and is therefore transported by `HiddenEq`. -/
theorem _root_.BorrowCheck.LLBCA.Value.ClosedCycles.erased {v : Value}
    (h : v.ClosedCycles) :
    v.eraseHiddenLoanLifetimes.eraseCyclicSets.ClosedCycles :=
  (Value.closedCycles_eraseHidden h).eraseCyclicSets

/-- Writing, in place of a value, one that is equal up to hidden-loan
    lifetimes and stored cyclic sets keeps the environment `HiddenEq`. -/
theorem write_hiddenEq {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (he : new.eraseHiddenLoanLifetimes.eraseCyclicSets =
      old.eraseHiddenLoanLifetimes.eraseCyclicSets) :
    HiddenEq Ω Ω' := by
  cases hw with
  | @base root target hl hwr hΩ =>
      subst Ω'
      cases hr with
      | @base root' hl' hrd =>
          have hroot := Option.some.inj (hl'.symm.trans hl)
          subst root'
          have hte : target.eraseHiddenLoanLifetimes.eraseCyclicSets =
              root.eraseHiddenLoanLifetimes.eraseCyclicSets := by
            have hw' := hwr.eraseHidden.eraseCyclicSets
            rw [he] at hw'
            exact Write.same_of_read hrd.eraseHidden.eraseCyclicSets hw'
          obtain ⟨⟨b, w₀⟩, hg, heq⟩ := Option.map_eq_some_iff.mp hl
          change w₀ = root at heq
          subst w₀
          refine ⟨(Env.frames_update _ _ _).symm, ?_⟩
          rw [Env.bindings_update _ _ _ hg]
          apply List.forall₂_iff_get.mpr
          refine ⟨by simp, ?_⟩
          intro i hi hi'
          simp only [List.get_eq_getElem]
          by_cases hpos : i = π.pos
          · subst i
            simp only [List.getElem_set_self]
            rw [(List.getElem?_eq_some_iff.mp hg).2]
            exact ⟨rfl, hte.symm⟩
          · simp [Ne.symm hpos]

theorem closedCycles_outer_bindings {Ω : Env} (h : Ω.ClosedCycles) :
    ∀ b ∈ Ω.outFrames.bindings, b.2.ClosedCycles := by
  intro b hb
  rw [Ω.outFrames_bindings] at hb
  have hm : b ∈ Ω.bindings := by
    rw [Ω.bindings_eq_curFrame_append]
    exact List.mem_append_right _ hb
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  have hr : EnvRead Ω ⟨i, []⟩ b.2 :=
    .base (by simp [Env.lookup, hi]) (.base rfl rfl)
  exact h.envRead hr (fun _ _ => trivial)

/-- The cyclic head of a value with its stored set dropped. -/
def headShape : Option (Nat × LoanId × Option Lifetime × BC.LftSet) →
    Option (Nat × LoanId × Option Lifetime × BC.LftSet) :=
  Option.map fun p => (p.1, p.2.1, p.2.2.1, ∅)

private theorem path_disjoint_ne {p q : Path} (h : Path.Disjoint p q) : q ≠ p := by
  rintro rfl
  exact h.1 ⟨rfl, List.prefix_refl _⟩

private theorem path_append_ne_self {π : Path} {S : PathElems} (hS : S ≠ []) :
    π ++ S ≠ π := by
  intro he
  have hp : π.projs ++ S = π.projs := congrArg Path.projs he
  exact hS (by simpa using hp)

/-- Reads after a write that keeps the children and the cyclic head up to its
    stored set, related to reads before it at the same path. -/
theorem _root_.BorrowCheck.LLBCA.EnvWrite.read_headShape_back {Ω Ω' : Env} {p : Path}
    {old new : Value}
    (hw : EnvWrite Ω p new Ω') (hr : EnvRead Ω p old)
    (hchildren : ∀ e, old.childAt e = new.childAt e)
    (hnew : headShape new.cycleHead = headShape old.cycleHead)
    {π : Path} {w : Value} (hv : EnvRead Ω' π w) :
    ∃ v, EnvRead Ω π v ∧ headShape w.cycleHead = headShape v.cycleHead := by
  rcases hw.read_cases hv with ⟨_, hold⟩ | ⟨S, rfl, hnew'⟩ |
    ⟨S, _, hS, u, hu, hwrite⟩
  case inl => exact ⟨w, hold, rfl⟩
  case inr.inl =>
    cases S with
    | nil =>
        have he := hnew'.det (.base rfl rfl)
        subst w
        exact ⟨old, hr.append (.base rfl rfl), hnew⟩
    | cons e S =>
        obtain ⟨child, he, hchild⟩ := Read.cons_iff.mp hnew'
        have hold : Read old (e :: S) w :=
          Read.cons_iff.mpr ⟨child, (hchildren e).trans he, hchild⟩
        exact ⟨w, hr.append hold, rfl⟩
  case inr.inr => exact ⟨u, hu, congrArg headShape (hwrite.cycleHead_eq hS).symm⟩

/-- A write that keeps the children and the cyclic head up to its stored set
    keeps the cyclic pairs in the same frame. -/
theorem _root_.BorrowCheck.LLBCA.Env.CyclicPairsSameFrame.shapeWrite {Ω Ω' : Env} {p : Path}
    {old new : Value}
    (h : Ω.CyclicPairsSameFrame) (hw : EnvWrite Ω p new Ω') (hr : EnvRead Ω p old)
    (hchildren : ∀ e, old.childAt e = new.childAt e)
    (hnew : headShape new.cycleHead = headShape old.cycleHead) :
    Ω'.CyclicPairsSameFrame := by
  have hlen := hw.curFrame_bindings_length
  have hinv : ∀ {v : Value} {k ℓ o},
      headShape v.cycleHead = some (k, ℓ, o, ∅) → ∃ B, v.cycleHead = some (k, ℓ, o, B) := by
    intro v k ℓ o he
    obtain ⟨⟨k', ℓ', o', B⟩, hq, he'⟩ := Option.map_eq_some_iff.mp he
    simp only [Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl, rfl, -⟩ := he'
    exact ⟨B, hq⟩
  rw [Env.CyclicPairsSameFrame, hlen]
  refine ⟨?_, ?_⟩
  case refine_1 =>
    intro π_l π_b vis ℓ Α_l Α_b α β τ_f τ_p_0 τ_p τ_c_0 τ_c τs v_c hl hb
    obtain ⟨vl, hvl, el⟩ := hw.read_headShape_back hr hchildren hnew hl
    obtain ⟨vb, hvb, eb⟩ := hw.read_headShape_back hr hchildren hnew hb
    obtain ⟨Bl, hBl⟩ := hinv el.symm
    obtain ⟨Bb, hBb⟩ := hinv eb.symm
    obtain ⟨_, _, _, _, rfl⟩ := Value.cycleHead_cml hBl
    obtain ⟨_, _, _, _, _, _, rfl⟩ := Value.cycleHead_cmb hBb
    exact h.1 hvl hvb
  case refine_2 =>
    intro π_l π_b vis ℓ Α_l Α_b β_l₀ β_l β_b₀ β_b τ_f_l τ_f_b₀ τ_f_b τ_p τ_s_l τ_s_b v_c hl hb
    obtain ⟨vl, hvl, el⟩ := hw.read_headShape_back hr hchildren hnew hl
    obtain ⟨vb, hvb, eb⟩ := hw.read_headShape_back hr hchildren hnew hb
    obtain ⟨Bl, hBl⟩ := hinv el.symm
    obtain ⟨Bb, hBb⟩ := hinv eb.symm
    obtain ⟨_, _, _, _, _, rfl⟩ := Value.cycleHead_crl hBl
    obtain ⟨_, _, _, _, _, rfl⟩ := Value.cycleHead_crb hBb
    exact h.2 hvl hvb

/-- Enlarging stored cyclic sets only rewrites stored sets: the environment
    stays `HiddenEq` and the cyclic pairs stay in the same frame. -/
theorem enlargeCyclicSets_hiddenEq {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : EnlargeCyclicSets Γ Ω Ω') :
    HiddenEq Ω Ω' ∧ (Ω.CyclicPairsSameFrame → Ω'.CyclicPairsSameFrame) := by
  refine EnlargeCyclicSets.lift
    (R := fun Ω Ω' => HiddenEq Ω Ω' ∧ (Ω.CyclicPairsSameFrame → Ω'.CyclicPairsSameFrame))
    (fun _ => ⟨HiddenEq.of_eq rfl, id⟩)
    (fun h₁ h₂ => ⟨h₁.1.trans h₂.1, h₂.2 ∘ h₁.2⟩) ?_ h
  intro Ω Ω' hd
  cases hd with
  | @mutable π_b π_l vis _ _ _ _ _ _ _ _ _ _ _ _ _ hb hl _ _ hwb hwl =>
      have hl₁ := hwb.enlargeMut_loan_read hb hl
      refine ⟨(write_hiddenEq hb hwb ?_).trans (write_hiddenEq hl₁ hwl ?_), ?_⟩
      case refine_1 => simp [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets]
      case refine_2 => simp [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets]
      case refine_3 =>
        intro hp
        refine (hp.shapeWrite hwb hb (PathElem.forall_of_cases rfl rfl rfl rfl rfl
          (fun _ => rfl) rfl) rfl).shapeWrite hwl hl₁ ?_ rfl
        exact PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  | @reserved π_l π_b vis _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl hb _ _ hwl hwb =>
      have hb₁ := hwl.enlargeRes_borrow_read hl hb
      refine ⟨(write_hiddenEq hl hwl ?_).trans (write_hiddenEq hb₁ hwb ?_), ?_⟩
      case refine_1 => simp [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets]
      case refine_2 => simp [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets]
      case refine_3 =>
        intro hp
        refine (hp.shapeWrite hwl hl (PathElem.forall_of_cases rfl rfl rfl rfl rfl
          (fun _ => rfl) rfl) rfl).shapeWrite hwb hb₁ ?_ rfl
        exact PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl

theorem batch_outFrames (Γ : BC.LftCtx) (Ω : Env) :
    (Ω.endHardShrBorrows Γ).outFrames = Ω.outFrames.endHardShrBorrows Γ := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v => exact ih

end BorrowCheck.LLBCA.Call
