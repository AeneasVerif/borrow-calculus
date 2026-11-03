module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SameShapeWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.EnlargeRead
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Place
public import BorrowCheck.LLBCA.Proofs.EraseCyclicSets
public import BorrowCheck.LLBCA.Proofs.EnlargeCyclicSets
public import BorrowCheck.LLBCA.Proofs.ReadWriteSelf

@[expose] public section

/-! # Reads back across `Γ ⊢ Ω ≈_cyclic Ω'`

A direct enlargement step rewrites the stored set of the two halves of one
cyclic pair. Every read after the step is, up to `Value.eraseCyclicSets`, a read
at the same path before it; the halves of every cyclic pair keep agreeing on
their stored set, provided loan and borrow identifiers are unique. Together
these transport closedness of cycles inside `var` payloads along the closure,
even though the intermediate state between the two writes of a step is not
closed. -/

namespace BorrowCheck.LLBCA

private theorem path_ne_of_disjoint {p q : Path} (h : Path.Disjoint p q) : q ≠ p := by
  rintro rfl
  exact h.1 ⟨rfl, List.prefix_refl _⟩

private theorem path_append_ne {π : Path} {S : PathElems} (hS : S ≠ []) :
    π ++ S ≠ π := by
  intro he
  have hp : π.projs ++ S = π.projs := congrArg Path.projs he
  exact hS (by simpa using hp)

private theorem path_append_nil (π : Path) : π ++ ([] : PathElems) = π := by
  obtain ⟨pos, projs⟩ := π
  show Path.mk pos (projs ++ []) = Path.mk pos projs
  rw [List.append_nil]

/-- Reads after a write of a node with the same children and the same erasure
    are reads before it, up to erasure; away from the written path they keep
    their cyclic head. -/
theorem EnvWrite.read_back_sameChildren {Ω Ω' : Env} {p : Path} {old new : Value}
    (hw : EnvWrite Ω p new Ω') (hr : EnvRead Ω p old)
    (hc : ∀ e, old.childAt e = new.childAt e)
    (he : new.eraseCyclicSets = old.eraseCyclicSets)
    {q : Path} {w : Value} (hv : EnvRead Ω' q w) :
    ∃ v, EnvRead Ω q v ∧ w.eraseCyclicSets = v.eraseCyclicSets ∧
      (q = p → w = new) ∧ (q ≠ p → w.cycleHead = v.cycleHead) := by
  rcases hw.read_cases hv with ⟨hd, hold⟩ | ⟨S, rfl, hnew⟩ |
    ⟨S, rfl, hS, u, hu, hwrite⟩
  case inl =>
    exact ⟨w, hold, rfl, fun h => (path_ne_of_disjoint hd h).elim, fun _ => rfl⟩
  case inr.inl =>
    cases S with
    | nil =>
        have hwe := hnew.det (.base rfl rfl)
        subst hwe
        rw [path_append_nil]
        exact ⟨old, hr, he, fun _ => rfl, fun h => (h rfl).elim⟩
    | cons e S =>
        obtain ⟨child, hce, hchild⟩ := Read.cons_iff.mp hnew
        have hold : Read old (e :: S) w :=
          Read.cons_iff.mpr ⟨child, (hc e).trans hce, hchild⟩
        exact ⟨w, hr.append hold, rfl,
          fun h => (path_append_ne (List.cons_ne_nil e S) h).elim, fun _ => rfl⟩
  case inr.inr =>
    obtain ⟨u', hu', hro⟩ := EnvRead.split (π₀ := q.projs) (pos := q.pos) hr
    have hue := hu'.det hu
    subst hue
    have hself := hro.write_self.eraseCyclicSets
    have hnw := hwrite.eraseCyclicSets
    rw [he] at hnw
    refine ⟨u', hu, hnw.det hself, fun h => ?_, fun _ => (hwrite.cycleHead_eq hS).symm⟩
    exact (path_append_ne hS h.symm).elim

/-- Every read of `Ω'` is a read of `Ω` at the same path, up to erasing stored
    cyclic sets. -/
def Env.ReadsBack (Ω' Ω : Env) : Prop :=
  ∀ {q : Path} {w : Value}, EnvRead Ω' q w →
    ∃ v, EnvRead Ω q v ∧ w.eraseCyclicSets = v.eraseCyclicSets

theorem Env.ReadsBack.refl (Ω : Env) : Env.ReadsBack Ω Ω :=
  fun hv => ⟨_, hv, rfl⟩

theorem Env.ReadsBack.trans {Ω₂ Ω₁ Ω : Env} (h₂ : Env.ReadsBack Ω₂ Ω₁)
    (h₁ : Env.ReadsBack Ω₁ Ω) : Env.ReadsBack Ω₂ Ω := by
  intro q w hv
  obtain ⟨v₁, hv₁, he₁⟩ := h₂ hv
  obtain ⟨v, hv', he⟩ := h₁ hv₁
  exact ⟨v, hv', he₁.trans he⟩

/-- The two halves of every cyclic pair store the same set. -/
def Env.CyclicSetsAgree (Ω : Env) : Prop :=
  (∀ {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {Α_l Α_b : BC.LftSet}
      {α β : Option Lifetime} {τ_f τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {τs : List BC.Value}
      {v_c : Value},
    EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_l α τ_f τs) →
    EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_b β τ_p_0 τ_p τ_c_0 τ_c v_c) → Α_l = Α_b) ∧
  (∀ {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {Α_l Α_b : BC.LftSet}
      {β₀ β₀' β_l : Lifetime} {β_b : Option Lifetime}
      {τ_f_b_0 τ_f_l τ_f_b τ_p : BC.Value} {τ_s_l τ_s_b : List BC.Value} {v_c : Value},
    EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_l β₀ β_l τ_f_l τ_s_l v_c) →
    EnvRead Ω π_b (.cyclicResBorrow ℓ Α_b β₀' β_b τ_f_b_0 τ_f_b τ_p τ_s_b) → Α_l = Α_b)

/-- Loan identifiers designate at most one loan. -/
def Env.LoansUnique (Ω : Env) : Prop :=
  ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
    EnvRead Ω π v → EnvRead Ω π' v' → v.loanId = some ℓ → v'.loanId = some ℓ → π' = π

/-- Mutable-borrow identifiers designate at most one borrow. -/
def Env.BorrowsUnique (Ω : Env) : Prop :=
  ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
    EnvRead Ω π v → EnvRead Ω π' v' →
      v.mutBorrowId = some ℓ → v'.mutBorrowId = some ℓ → π' = π

theorem Value.loanId_eraseCyclicSets (v : Value) :
    v.eraseCyclicSets.loanId = v.loanId := by
  match v with
  | .lit .. | .var .. | .tuple .. | .mutLoan .. | .mutBorrow .. | .cyclicMutLoan ..
  | .cyclicMutBorrow .. | .virtualMutLoan .. | .fakeMutLoan .. | .shrLoan ..
  | .shrBorrow .. | .resBorrow .. | .activatedResBorrow .. | .cyclicResBorrow ..
  | .resLoan .. | .activatedResLoan .. | .cyclicResLoan .. | .box .. | .ifThenElse ..
  | .adt .. | .deadMutBorrow _ _ _ _ _
  | .deadShrBorrow _ _ _ | .bot none _
  | .bot (some _) _ | .fnPtr .. => rfl

theorem Value.mutBorrowId_eraseCyclicSets (v : Value) :
    v.eraseCyclicSets.mutBorrowId = v.mutBorrowId := by
  match v with
  | .lit .. | .var .. | .tuple .. | .mutLoan .. | .mutBorrow .. | .cyclicMutLoan ..
  | .cyclicMutBorrow .. | .virtualMutLoan .. | .fakeMutLoan .. | .shrLoan ..
  | .shrBorrow .. | .resBorrow .. | .activatedResBorrow .. | .cyclicResBorrow ..
  | .resLoan .. | .activatedResLoan .. | .cyclicResLoan .. | .box .. | .ifThenElse ..
  | .adt .. | .deadMutBorrow _ _ _ _ _
  | .deadShrBorrow _ _ _ | .bot none _
  | .bot (some _) _ | .fnPtr .. => rfl

theorem Env.ReadsBack.loansUnique {Ω' Ω : Env} (hb : Env.ReadsBack Ω' Ω)
    (hu : Ω.LoansUnique) : Ω'.LoansUnique := by
  intro π π' ℓ v v' hv hv' hl hl'
  obtain ⟨u, hu₁, he⟩ := hb hv
  obtain ⟨u', hu₁', he'⟩ := hb hv'
  refine hu (ℓ := ℓ) hu₁ hu₁' ?_ ?_
  case refine_1 => rw [← Value.loanId_eraseCyclicSets, ← he, Value.loanId_eraseCyclicSets, hl]
  case refine_2 =>
    rw [← Value.loanId_eraseCyclicSets, ← he', Value.loanId_eraseCyclicSets, hl']

theorem Env.ReadsBack.borrowsUnique {Ω' Ω : Env} (hb : Env.ReadsBack Ω' Ω)
    (hu : Ω.BorrowsUnique) : Ω'.BorrowsUnique := by
  intro π π' ℓ v v' hv hv' hl hl'
  obtain ⟨u, hu₁, he⟩ := hb hv
  obtain ⟨u', hu₁', he'⟩ := hb hv'
  refine hu (ℓ := ℓ) hu₁ hu₁' ?_ ?_
  case refine_1 =>
    rw [← Value.mutBorrowId_eraseCyclicSets, ← he, Value.mutBorrowId_eraseCyclicSets, hl]
  case refine_2 =>
    rw [← Value.mutBorrowId_eraseCyclicSets, ← he', Value.mutBorrowId_eraseCyclicSets, hl']

/-- Reads after the two writes of a direct enlargement step. -/
private theorem two_writes_back {Ω Ω₁ Ω' : Env} {p₁ p₂ : Path} {o₁ n₁ o₂ n₂ : Value}
    (hr₁ : EnvRead Ω p₁ o₁) (hw₁ : EnvWrite Ω p₁ n₁ Ω₁)
    (hr₂ : EnvRead Ω₁ p₂ o₂) (hw₂ : EnvWrite Ω₁ p₂ n₂ Ω')
    (hc₁ : ∀ e, o₁.childAt e = n₁.childAt e) (he₁ : n₁.eraseCyclicSets = o₁.eraseCyclicSets)
    (hc₂ : ∀ e, o₂.childAt e = n₂.childAt e) (he₂ : n₂.eraseCyclicSets = o₂.eraseCyclicSets)
    (hne : p₂ ≠ p₁)
    {q : Path} {w : Value} (hv : EnvRead Ω' q w) :
    ∃ v, EnvRead Ω q v ∧ w.eraseCyclicSets = v.eraseCyclicSets ∧
      (q = p₁ → w.cycleHead = n₁.cycleHead) ∧ (q = p₂ → w = n₂) ∧
      (q ≠ p₁ → q ≠ p₂ → w.cycleHead = v.cycleHead) := by
  obtain ⟨v₁, hv₁, hev₁, heq₂, hne₂⟩ := hw₂.read_back_sameChildren hr₂ hc₂ he₂ hv
  obtain ⟨v, hv', hev, heq₁, hne₁⟩ := hw₁.read_back_sameChildren hr₁ hc₁ he₁ hv₁
  refine ⟨v, hv', hev₁.trans hev, ?_, heq₂, fun h₁ h₂ => (hne₂ h₂).trans (hne₁ h₁)⟩
  intro hq
  subst hq
  rw [hne₂ (fun h => hne h.symm), heq₁ rfl]

theorem DirectEnlargeCyclicSets.readsBack {Γ : LftCtx} {Ω Ω' : Env}
    (h : DirectEnlargeCyclicSets Γ Ω Ω') : Env.ReadsBack Ω' Ω := by
  intro q w hv
  cases h with
  | mutable hb hl _ _ hwb hwl =>
      have hl₁ := hwb.enlargeMut_loan_read hb hl
      obtain ⟨v, hv', he, -⟩ := two_writes_back hb hwb hl₁ hwl
        (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
        (by simp [Value.eraseCyclicSets])
        (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
        (by simp [Value.eraseCyclicSets]) (hl.ne_of_ne hb (by simp)) hv
      exact ⟨v, hv', he⟩
  | reserved hl hb _ _ hwl hwb =>
      have hb₁ := hwl.enlargeRes_borrow_read hl hb
      obtain ⟨v, hv', he, -⟩ := two_writes_back hl hwl hb₁ hwb
        (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
        (by simp [Value.eraseCyclicSets])
        (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
        (by simp [Value.eraseCyclicSets]) (hb.ne_of_ne hl (by simp)) hv
      exact ⟨v, hv', he⟩

theorem DirectEnlargeCyclicSets.cyclicSetsAgree {Γ : LftCtx} {Ω Ω' : Env}
    (h : DirectEnlargeCyclicSets Γ Ω Ω') (ha : Ω.CyclicSetsAgree)
    (hlu : Ω.LoansUnique) (hbu : Ω.BorrowsUnique) : Ω'.CyclicSetsAgree := by
  cases h with
  | @mutable π_b π_l vis ℓ A A' α β τ_p_0 τ_p τ_c_0 τ_c τ_f τ_s v_c Ω₁ hb hl _ _ hwb hwl =>
      have hl₁ := hwb.enlargeMut_loan_read hb hl
      have tw := @fun q w (hv : EnvRead Ω' q w) => two_writes_back hb hwb hl₁ hwl
        (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
        (by simp [Value.eraseCyclicSets])
        (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
        (by simp [Value.eraseCyclicSets]) (hl.ne_of_ne hb (by simp)) (q := q) (w := w) hv
      refine ⟨?_, ?_⟩
      case refine_1 =>
        intro q_l q_b vis' ℓ' Α_l Α_b α' β' τ_f' τ_p_0' τ_p' τ_c_0' τ_c' τs' v_c' hrl hrb
        obtain ⟨vl, hvl, -, hl₁', hl₂', hl₃'⟩ := tw _ _ hrl
        obtain ⟨vb, hvb, -, hb₁', hb₂', hb₃'⟩ := tw _ _ hrb
        by_cases hqb : q_b = π_b
        · subst hqb
          have he := hb₁' rfl
          simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨-, rfl, -, rfl⟩ := he
          by_cases hql : q_l = π_l
          · subst hql
            cases hl₂' rfl
            rfl
          · have hql' : q_l ≠ q_b := fun hq => by
              have he := hl₁' hq
              simp [Value.cycleHead] at he
            obtain ⟨_, _, _, _, rfl⟩ := Value.cycleHead_cml (hl₃' hql' hql).symm
            exact (hql (hlu hl hvl rfl rfl)).elim
        · have hqb' : q_b ≠ π_l := fun hq => by cases hb₂' hq
          obtain ⟨_, _, _, _, _, _, rfl⟩ := Value.cycleHead_cmb (hb₃' hqb hqb').symm
          by_cases hql : q_l = π_l
          · subst hql
            cases hl₂' rfl
            exact (hqb (hbu hb hvb rfl rfl)).elim
          · have hql' : q_l ≠ π_b := fun hq => by
              have he := hl₁' hq
              simp [Value.cycleHead] at he
            obtain ⟨_, _, _, _, rfl⟩ := Value.cycleHead_cml (hl₃' hql' hql).symm
            exact ha.1 hvl hvb
      case refine_2 =>
        intro q_l q_b vis' ℓ' Α_l Α_b β₀ β₀' β_l β_b τ_f_b_0 τ_f_l τ_f_b τ_p' τ_s_l τ_s_b v_c' hrl hrb
        obtain ⟨vl, hvl, -, hl₁', hl₂', hl₃'⟩ := tw _ _ hrl
        obtain ⟨vb, hvb, -, hb₁', hb₂', hb₃'⟩ := tw _ _ hrb
        have hql : q_l ≠ π_b := fun hq => by
          have he := hl₁' hq
          simp [Value.cycleHead] at he
        have hql' : q_l ≠ π_l := fun hq => by cases hl₂' hq
        have hqb : q_b ≠ π_b := fun hq => by
          have he := hb₁' hq
          simp [Value.cycleHead] at he
        have hqb' : q_b ≠ π_l := fun hq => by cases hb₂' hq
        obtain ⟨_, _, _, _, _, rfl⟩ := Value.cycleHead_crl (hl₃' hql hql').symm
        obtain ⟨_, _, _, _, _, rfl⟩ := Value.cycleHead_crb (hb₃' hqb hqb').symm
        exact ha.2 hvl hvb
  | @reserved π_l π_b vis ℓ A A' β₀ β β_b τ_f τ_b_0 τ_b τ_p τ_s τ'_s v_c Ω₁ hl hb _ _ hwl hwb =>
      have hb₁ := hwl.enlargeRes_borrow_read hl hb
      have tw := @fun q w (hv : EnvRead Ω' q w) => two_writes_back hl hwl hb₁ hwb
        (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
        (by simp [Value.eraseCyclicSets])
        (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
        (by simp [Value.eraseCyclicSets]) (hb.ne_of_ne hl (by simp)) (q := q) (w := w) hv
      refine ⟨?_, ?_⟩
      case refine_1 =>
        intro q_l q_b vis' ℓ' Α_l Α_b α' β' τ_f' τ_p_0' τ_p' τ_c_0' τ_c' τs' v_c' hrl hrb
        obtain ⟨vl, hvl, -, hl₁', hl₂', hl₃'⟩ := tw _ _ hrl
        obtain ⟨vb, hvb, -, hb₁', hb₂', hb₃'⟩ := tw _ _ hrb
        have hql : q_l ≠ π_l := fun hq => by
          have he := hl₁' hq
          simp [Value.cycleHead] at he
        have hql' : q_l ≠ π_b := fun hq => by cases hl₂' hq
        have hqb : q_b ≠ π_l := fun hq => by
          have he := hb₁' hq
          simp [Value.cycleHead] at he
        have hqb' : q_b ≠ π_b := fun hq => by cases hb₂' hq
        obtain ⟨_, _, _, _, rfl⟩ := Value.cycleHead_cml (hl₃' hql hql').symm
        obtain ⟨_, _, _, _, _, _, rfl⟩ := Value.cycleHead_cmb (hb₃' hqb hqb').symm
        exact ha.1 hvl hvb
      case refine_2 =>
        intro q_l q_b vis' ℓ' Α_l Α_b β₀₁ β₀' β_l β_b' τ_f_b_0 τ_f_l τ_f_b τ_p' τ_s_l τ_s_b v_c' hrl hrb
        obtain ⟨vl, hvl, -, hl₁', hl₂', hl₃'⟩ := tw _ _ hrl
        obtain ⟨vb, hvb, -, hb₁', hb₂', hb₃'⟩ := tw _ _ hrb
        by_cases hql : q_l = π_l
        · subst hql
          have he := hl₁' rfl
          simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨-, rfl, -, rfl⟩ := he
          by_cases hqb : q_b = π_b
          · subst hqb
            cases hb₂' rfl
            rfl
          · have hqb' : q_b ≠ q_l := fun hq => by
              have he := hb₁' hq
              simp [Value.cycleHead] at he
            obtain ⟨_, _, _, _, _, rfl⟩ := Value.cycleHead_crb (hb₃' hqb' hqb).symm
            exact (hqb (hbu hb hvb rfl rfl)).elim
        · have hql' : q_l ≠ π_b := fun hq => by cases hl₂' hq
          obtain ⟨_, _, _, _, _, rfl⟩ := Value.cycleHead_crl (hl₃' hql hql').symm
          by_cases hqb : q_b = π_b
          · subst hqb
            cases hb₂' rfl
            exact (hql (hlu hl hvl rfl rfl)).elim
          · have hqb' : q_b ≠ π_l := fun hq => by
              have he := hb₁' hq
              simp [Value.cycleHead] at he
            obtain ⟨_, _, _, _, _, rfl⟩ := Value.cycleHead_crb (hb₃' hqb' hqb).symm
            exact ha.2 hvl hvb

theorem Env.WellFormed.cyclicSetsAgree {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {allowDead : Bool} (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    Ω.CyclicSetsAgree := by
  refine ⟨?_, ?_⟩
  case refine_1 =>
    intro π_l π_b vis ℓ Α_l Α_b α β τ_f τ_p_0 τ_p τ_c_0 τ_c τs v_c hl hb
    obtain ⟨π_b', _, _, _, _, _, _, hb', -⟩ := hwf.cmlToCmb hl
    have hπ := hwf.borrowUnique (ℓ := ℓ) hb hb' rfl rfl
    subst hπ
    cases EnvRead.det hb hb'
    rfl
  case refine_2 =>
    intro π_l π_b vis ℓ Α_l Α_b β₀ β₀' β_l β_b τ_f_b_0 τ_f_l τ_f_b τ_p τ_s_l τ_s_b v_c hl hb
    obtain ⟨π_b', _, _, _, _, _, hb', -⟩ := hwf.crlToCrb hl
    have hπ := hwf.borrowUnique (ℓ := ℓ) hb hb' rfl rfl
    subst hπ
    cases EnvRead.det hb hb'
    rfl

/-- Along `Γ ⊢ Ω ≈_cyclic Ω'`, every read is a read of `Ω` up to erasure and
    the halves of every cyclic pair keep storing the same set. -/
theorem EnlargeCyclicSets.readsBack_agree {Γ : LftCtx} {Ω Ω' : Env}
    (h : EnlargeCyclicSets Γ Ω Ω') (ha : Ω.CyclicSetsAgree)
    (hlu : Ω.LoansUnique) (hbu : Ω.BorrowsUnique) :
    Env.ReadsBack Ω' Ω ∧ Ω'.CyclicSetsAgree := by
  induction h with
  | refl => exact ⟨Env.ReadsBack.refl _, ha⟩
  | tail _ hstep ih =>
      exact ⟨Env.ReadsBack.trans hstep.readsBack ih.1,
        hstep.cyclicSetsAgree ih.2 (Env.ReadsBack.loansUnique ih.1 hlu)
          (Env.ReadsBack.borrowsUnique ih.1 hbu)⟩

theorem Value.eq_var_of_eraseCyclicSets {v : Value} {name : String} {w : Value}
    (h : v.eraseCyclicSets = .var name w) :
    ∃ w', v = .var name w' ∧ w = w'.eraseCyclicSets := by
  match v, h with
  | .var _ w', h =>
      simp only [Value.eraseCyclicSets, Value.var.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨w', rfl, rfl⟩
  | .lit .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _, h
  | .deadShrBorrow _ _ _, h
  | .bot none _, h | .bot (some _) _, h =>
      simp only [Value.eraseCyclicSets, reduceCtorEq] at h

/-- A value with the same erasure as a value with closed cycles has closed
    cycles, provided the halves of its cyclic pairs store the same set. -/
theorem Value.ClosedCycles.of_eraseCyclicSets {v v' : Value} (hc : v.ClosedCycles)
    (he : v'.eraseCyclicSets = v.eraseCyclicSets)
    (hm : ∀ {Q Q_b : PathElems} {vis : Bool} {ℓ : LoanId} {Α_l Α_b : BC.LftSet}
      {α β : Option Lifetime} {τ_f τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {τs : List BC.Value} {v_c : Value},
      Read v' Q (.cyclicMutLoan vis ℓ Α_l α τ_f τs) →
      Read v' Q_b (.cyclicMutBorrow ℓ Α_b β τ_p_0 τ_p τ_c_0 τ_c v_c) → Α_l = Α_b)
    (hr : ∀ {Q Q_l : PathElems} {vis : Bool} {ℓ : LoanId} {Α_l Α_b : BC.LftSet}
      {β₀ β₀' β_l : Lifetime} {β_b : Option Lifetime}
      {τ_f_b_0 τ_f_l τ_f_b τ_p : BC.Value} {τ_s_l τ_s_b : List BC.Value} {v_c : Value},
      Read v' Q_l (.cyclicResLoan vis ℓ Α_l β₀ β_l τ_f_l τ_s_l v_c) →
      Read v' Q (.cyclicResBorrow ℓ Α_b β₀' β_b τ_f_b_0 τ_f_b τ_p τ_s_b) → Α_l = Α_b) :
    v'.ClosedCycles := by
  have back : ∀ {Q : PathElems} {r : Value}, Read v' Q r →
      ∃ r', Read v Q r' ∧ r.eraseCyclicSets = r'.eraseCyclicSets := by
    intro Q r h
    have h' := h.eraseCyclicSets
    rw [he] at h'
    obtain ⟨r', hr', hre⟩ := Read.of_eraseCyclicSets h'
    exact ⟨r', hr', hre⟩
  have fwd : ∀ {Q : PathElems} {r : Value}, Read v Q r →
      ∃ r', Read v' Q r' ∧ r'.eraseCyclicSets = r.eraseCyclicSets := by
    intro Q r h
    have h' := h.eraseCyclicSets
    rw [← he] at h'
    obtain ⟨r', hr', hre⟩ := Read.of_eraseCyclicSets h'
    exact ⟨r', hr', hre.symm⟩
  refine ⟨?_, ?_⟩
  case refine_1 =>
    intro Q vis ℓ A α τ_f τs hl
    obtain ⟨r, hr₁, hre⟩ := back hl
    obtain ⟨A', rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets hre.symm
    obtain ⟨Q_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hpre⟩ := hc.1 hr₁
    obtain ⟨r', hr₂, hre'⟩ := fwd hb
    obtain ⟨A'', w', rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets hre'
    have hA := hm hl hr₂
    subst hA
    exact ⟨Q_b, β, τ_p_0, τ_p, τ_c_0, τ_c, w', hr₂, hpre⟩
  case refine_2 =>
    intro Q ℓ A β₀ β τ_f₀ τ_f τ_p τs hb
    obtain ⟨r, hr₁, hre⟩ := back hb
    obtain ⟨A', rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets hre.symm
    obtain ⟨Q_l, vis, β_l, τ_l, τ_l_s, v_c, hl, hpre⟩ := hc.2 hr₁
    obtain ⟨r', hr₂, hre'⟩ := fwd hl
    obtain ⟨A'', w', rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets hre'
    have hA := hr hr₂ hb
    subst hA
    exact ⟨Q_l, vis, β_l, τ_l, τ_l_s, w', hr₂, hpre⟩

/-- `var` payloads after `Γ ⊢ Ω ≈_cyclic Ω'` are payloads of `Ω` up to
    erasure, and keep closed cycles. -/
theorem EnlargeCyclicSets.var_payload_back {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ω Ω' : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) (h : EnlargeCyclicSets Γ' Ω Ω')
    (hclosed : ∀ {π name payload}, EnvRead Ω π (.var name payload) → payload.ClosedCycles)
    {ρ : Path} {name : String} {payload' : Value}
    (hv : EnvRead Ω' ρ (.var name payload')) :
    ∃ payload, EnvRead Ω ρ (.var name payload) ∧
      payload'.eraseCyclicSets = payload.eraseCyclicSets ∧ payload'.ClosedCycles := by
  obtain ⟨hback, hagree⟩ := h.readsBack_agree hwf.cyclicSetsAgree
    (fun h₁ h₂ e₁ e₂ => hwf.loanUnique h₁ h₂ e₁ e₂)
    (fun h₁ h₂ e₁ e₂ => hwf.borrowUnique h₁ h₂ e₁ e₂)
  obtain ⟨v, hv₀, hev⟩ := hback hv
  have hev' : v.eraseCyclicSets = .var name payload'.eraseCyclicSets := by
    rw [← hev]
    rfl
  obtain ⟨payload, rfl, hpe⟩ := Value.eq_var_of_eraseCyclicSets hev'
  refine ⟨payload, hv₀, hpe, ?_⟩
  obtain ⟨pos, projs⟩ := ρ
  refine (hclosed hv₀).of_eraseCyclicSets hpe ?_ ?_
  case refine_1 =>
    intro Q Q_b vis ℓ Α_l Α_b α β τ_f τ_p_0 τ_p τ_c_0 τ_c τs v_c hl hb
    exact hagree.1 (hv.append (.var rfl rfl hl)) (hv.append (.var rfl rfl hb))
  case refine_2 =>
    intro Q Q_l vis ℓ Α_l Α_b β₀ β₀' β_l β_b τ_f_b_0 τ_f_l τ_f_b τ_p τ_s_l τ_s_b v_c hl hb
    exact hagree.2 (hv.append (.var rfl rfl hl)) (hv.append (.var rfl rfl hb))

mutual
/-- `Value.FrozenIn` ignores the stored cyclic sets. -/
theorem Value.frozenIn_eraseCyclicSets {Γ : BC.LftCtx} :
    ∀ (v : Value), v.eraseCyclicSets.FrozenIn Γ ↔ v.FrozenIn Γ
  | .lit .. | .mutLoan .. | .shrBorrow .. | .resBorrow .. | .deadMutBorrow _ _ _ _ _
  | .deadShrBorrow _ _ _ | .bot none _ | .fnPtr .. => Iff.rfl
  | .cyclicMutLoan .. | .cyclicResBorrow .. => Iff.rfl
  | .var _ w | .box w | .bot (some w) _ => by
      simp only [Value.eraseCyclicSets, Value.FrozenIn]
      exact Value.frozenIn_eraseCyclicSets w
  | .tuple vs => by
      simp only [Value.eraseCyclicSets, Value.FrozenIn]
      exact Values.frozenIn_eraseCyclicSets vs
  | .adt _ _ _ _ _ vs _ _ => by
      simp only [Value.eraseCyclicSets, Value.FrozenIn, Values.frozenIn_eraseCyclicSets vs]
  | .mutBorrow _ _ _ _ _ w | .cyclicMutBorrow _ _ _ _ _ _ _ w
  | .virtualMutLoan _ _ w _ _ | .fakeMutLoan _ w | .shrLoan _ _ _ w
  | .activatedResBorrow _ _ _ _ w
  | .resLoan _ _ _ _ _ w _ _ _ _ _ | .activatedResLoan _ _ _ _ _ w
  | .cyclicResLoan _ _ _ _ _ _ _ w | .ifThenElse _ _ w _ _ => by
      simp only [Value.eraseCyclicSets, Value.FrozenIn, Value.frozenIn_eraseCyclicSets w]

theorem Values.frozenIn_eraseCyclicSets {Γ : BC.LftCtx} :
    ∀ (vs : List Value), Values.FrozenIn Γ (Values.eraseCyclicSets vs) ↔ Values.FrozenIn Γ vs
  | [] => Iff.rfl
  | v :: vs => by
      simp only [Values.eraseCyclicSets, Values.FrozenIn, Value.frozenIn_eraseCyclicSets v,
        Values.frozenIn_eraseCyclicSets vs]
end

mutual
/-- `frozen_local` ignores the stored cyclic sets. -/
theorem Value.frozenLocal_eraseCyclicSets :
    ∀ {Γ : BC.LftCtx} (v : Value), v.eraseCyclicSets.FrozenLocal Γ ↔ v.FrozenLocal Γ
  | _, .lit .. | _, .mutLoan .. | _, .shrBorrow .. | _, .resBorrow ..
  | _, .deadMutBorrow _ _ _ _ _ | _, .deadShrBorrow _ _ _ | _, .bot none _ | _, .fnPtr .. =>
      Iff.rfl
  | _, .cyclicMutLoan .. | _, .cyclicResBorrow .. => Iff.rfl
  | _, .var _ w | _, .box w | _, .bot (some w) _ => by
      simp only [Value.eraseCyclicSets, Value.FrozenLocal]
      exact Value.frozenLocal_eraseCyclicSets w
  | _, .tuple vs => by
      simp only [Value.eraseCyclicSets, Value.FrozenLocal]
      exact Values.frozenLocal_eraseCyclicSets vs
  | _, .adt _ _ true _ _ vs _ _ => by
      simp only [Value.eraseCyclicSets, Value.FrozenLocal, Values.frozenLocal_eraseCyclicSets vs]
  | _, .adt _ _ false _ _ vs _ _ => by
      simp only [Value.eraseCyclicSets, Value.FrozenLocal, Values.frozenLocal_eraseCyclicSets vs]
  | _, .mutBorrow _ _ _ _ _ w | _, .cyclicMutBorrow _ _ _ _ _ _ _ w
  | _, .virtualMutLoan _ _ w _ _ | _, .fakeMutLoan _ w | _, .shrLoan _ _ _ w
  | _, .activatedResBorrow _ _ _ _ w
  | _, .resLoan _ _ _ _ _ w _ _ _ _ _ | _, .activatedResLoan _ _ _ _ _ w
  | _, .cyclicResLoan _ _ _ _ _ _ _ w | _, .ifThenElse _ _ w _ _ => by
      simp only [Value.eraseCyclicSets, Value.FrozenLocal, Value.frozenLocal_eraseCyclicSets w]

theorem Values.frozenLocal_eraseCyclicSets :
    ∀ {Γ : BC.LftCtx} (vs : List Value),
      Values.FrozenLocal Γ (Values.eraseCyclicSets vs) ↔ Values.FrozenLocal Γ vs
  | _, [] => Iff.rfl
  | _, v :: vs => by
      simp only [Values.eraseCyclicSets, Values.FrozenLocal, Value.frozenLocal_eraseCyclicSets v,
        Values.frozenLocal_eraseCyclicSets vs]
end

/-- `Value.FrozenLocal` up to the stored cyclic sets. -/
theorem Value.FrozenLocal.of_eraseCyclicSets {Γ : BC.LftCtx} {v v' : Value}
    (h : v.FrozenLocal Γ) (he : v'.eraseCyclicSets = v.eraseCyclicSets) : v'.FrozenLocal Γ := by
  rw [← Value.frozenLocal_eraseCyclicSets, he, Value.frozenLocal_eraseCyclicSets]
  exact h

/-- `Value.Frozen` ignores the stored cyclic sets. -/
theorem Value.frozen_eraseCyclicSets {Γ : LftCtx} (v : Value) :
    v.eraseCyclicSets.Frozen Γ ↔ v.Frozen Γ :=
  Value.frozenIn_eraseCyclicSets v

theorem Value.Frozen.of_eraseCyclicSets {Γ : LftCtx} {v v' : Value} (h : v.Frozen Γ)
    (he : v'.eraseCyclicSets = v.eraseCyclicSets) : v'.Frozen Γ := by
  rw [← Value.frozen_eraseCyclicSets, he, Value.frozen_eraseCyclicSets]
  exact h

/-- `Value.Frozen.of_eraseCyclicSets` in the shape of a payload-stability
    hypothesis. -/
theorem Value.Frozen.stableErase {Γ : LftCtx} {v v' : Value} (h : v.Frozen Γ)
    (he : v'.eraseCyclicSets = v.eraseCyclicSets) (_ : v'.ClosedCycles) : v'.Frozen Γ :=
  h.of_eraseCyclicSets he

end BorrowCheck.LLBCA

end
