module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.RuntimeMetadata
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.FutureSequence
public import BorrowCheck.LLBC.Proofs.Sim.Operand.RawRelocation
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Relocation
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedActivate

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Read.weakActivation_leaf {leaf v : Value} {P : PathElems}
    (hr : Read leaf P v) (hleaf : ∀ e, leaf.childAt e = none) : v = leaf := by
  cases P with
  | nil => exact hr.det (.base rfl rfl)
  | cons e P =>
      obtain ⟨child, hc, hi⟩ := Read.cons_iff.mp hr
      rw [hleaf e] at hc
      cases hc

theorem identity_links (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Λ : Finset LoanId) (v : Value) : SequenceLinks D Δ Γ Λ v v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ReservedRecords.rel_refl _⟩
  · constructor
    intro Q res ℓ α₀ α tf ts hr
    exact ⟨Q, res, α, ts, hr, rfl, .refl rfl, ∅, .refl rfl⟩
  · constructor
    intro Q res ℓ α₀ α tf ts hr
    exact ⟨Q, res, α, ts, hr, rfl, .refl rfl, ∅, .refl rfl⟩
  · constructor
    intro Q ℓ α₀ α p₀ p c hr
    exact ⟨Q, α, p, c, hr, rfl, .refl rfl, .refl rfl, .refl⟩
  · exact (Subtype.refl (D := D) (Δ := Δ) (Γ := Γ) (Α := ∅) (Λ := Λ) (v := v) rfl).mutBorrowOrigins
  · exact (Subtype.refl (D := D) (Δ := Δ) (Γ := Γ) (Α := ∅) (Λ := Λ) (v := v) rfl).sharedLoanTargets
  · exact (Subtype.refl (D := D) (Δ := Δ) (Γ := Γ) (Α := ∅) (Λ := Λ) (v := v) rfl).sharedLoanOriginsOrFresh
  · constructor
    intro Q ℓ α₀ τ₀ α τ hr
    exact ⟨Q, α, τ, hr, rfl, .refl rfl, .refl rfl⟩
  · exact (Subtype.refl (D := D) (Δ := Δ) (Γ := Γ) (Α := ∅) (Λ := Λ) (v := v) rfl).cyclicLinks

theorem Env.activateReserved_identity_weak
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ Ω₂ : Env}
    {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value}
    {current : Value}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hcurrent : BC.Compat D current.toBC (latestFuture p_b ts_b))
    (hwLoan : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
    (hwBorrow : EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b current)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b current) Ω₂) :
    Ω₂.WeakWellFormed D Δ Γ := by
  have hlinks := identity_links D Δ Γ Ω.loanSet current
  have hlwf := hs.read hloan
  have hbw := hs.read hborrow
  have hbase := (weak_latestFuture hbw.2.1.toL (fun _x _hx => ⟨(hbw.2.2.2.2.2 _x _hx).1.toL, (hbw.2.2.2.2.2 _x _hx).2⟩)).2
  have hcfb := hcurrent.trans (hbase.symm.trans hbw.1)
  have hcfl := hlwf.2.1.trans hlwf.2.2.1
  have hfuture : BC.Compat D f_l f_b := hcfl.symm.trans hcfb
  have hnewLoan : (Value.activationMutLoan vis ℓ β₀ β_l f_l ts_l).WeakWellFormed D Δ :=
    Value.activationMutLoan_weakWellFormed hlwf.2.2.2.2
  have hseqf := (weak_latestFuture hlwf.2.2.2.2.1.toL (fun _x _hx => ⟨(hlwf.2.2.2.2.2 _x _hx).1.toL, (hlwf.2.2.2.2.2 _x _hx).2⟩)).2
  have hroot : (if res then Value.activatedResLoan α_l p_l current.toBC β_l
      (latestFuture f_l ts_l) (.activationMutLoan vis ℓ β₀ β_l f_l ts_l)
      else .activationMutLoan vis ℓ β₀ β_l f_l ts_l).WeakWellFormed D Δ := by
    cases res with
    | false => exact hnewLoan
    | true =>
        refine ⟨?_, hnewLoan, ?_⟩
        · simpa only [Value.toBC] using hlwf.toBCWF
        · cases vis with
          | true => exact .refl (by simp)
          | false =>
              change BC.Compat D (Value.activationMutLoan false ℓ β₀ β_l f_l ts_l).toBC
                (.mutLoan β_l (latestFuture f_l ts_l))
              simp only [Value.activationMutLoan_toBC, Bool.false_eq_true, ↓reduceIte]
              exact (BC.Compat.mutLoan rfl (.refl rfl)).symm
  have hrootCompat : BC.Compat D
      (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).toBC
      (if res then Value.activatedResLoan α_l p_l current.toBC β_l
      (latestFuture f_l ts_l) (.activationMutLoan vis ℓ β₀ β_l f_l ts_l)
      else .activationMutLoan vis ℓ β₀ β_l f_l ts_l).toBC := by
    cases res with
    | false =>
        cases vis with
        | false => exact .refl (by simp [Value.toBC])
        | true => exact .refl (by simp [Value.toBC])
    | true => exact .refl (by simp [Value.toBC])
  have hb₁ := hwLoan.weak_bindings hs.declsWf hs.tyVarsWf hs.bindingsWf hroot hloan hrootCompat
  have hnewBorrow :
      (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b current)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b current).WeakWellFormed D Δ := by
    cases res_b with
    | false => exact ⟨hcfb, hlwf.1, hbw.2.2.1, hbw.2.2.2.1, hbw.2.2.2.2.1⟩
    | true =>
        refine ⟨?_, ⟨hcfb, hlwf.1, hbw.2.2.1, hbw.2.2.2.1, hbw.2.2.2.2.1⟩, ?_⟩
        · simpa only [Value.toBC, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
            using hbw.toBCWF
        · simp only [CompatType, Value.toBC]
          exact .mutBorrow rfl rfl (.refl rfl) hcurrent
  have hborrowCompat : BC.Compat D
      (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).toBC
      (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b current)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b current).toBC := by
    cases res_b with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC]
        exact .mutBorrow rfl rfl (.refl rfl) hcurrent.symm
    | true => exact .refl (by simp only [↓reduceIte, Value.toBC]; rfl)
  have hborrow₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
  have hb₂ := hwBorrow.weak_bindings hs.declsWf hs.tyVarsWf hb₁ hnewBorrow hborrow₁
    hborrowCompat
  have hshared : current.SharedLoanUnique := by
    intro P Q vis₀ vis₁ k a b u u' hp hq
    have he := hs.loanUnique (hloan.append (.resLoan rfl rfl hp))
      (hloan.append (.resLoan rfl rfl hq)) rfl rfl
    exact (List.cons.inj (List.append_cancel_left (congrArg Path.projs he))).2
  have hmidBack : ∀ {π v}, EnvRead Ω₁ π v →
      (WeakHeads.loan v ≠ none ∨ WeakHeads.borrow v ≠ none) →
      WeakHeads.loan v ≠ some (0, ℓ, f_l.shape, ∅) →
      ∃ before, EnvRead Ω π before ∧
        WeakHeads.loan before = WeakHeads.loan v ∧ WeakHeads.borrow before = WeakHeads.borrow v := by
    intro π v hr hptr hforeign
    rcases hwLoan.weak_heads_back_or_new hs.declsWf hs.tyVarsWf hs.bindingsWf
        hloan hrootCompat hr with hbefore | ⟨Q, hread⟩
    · exact hbefore
    · obtain ⟨R, hQ, hi⟩ := Read.reservedLoanActivation_payload
        (inner := .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) f_l ts_l)
        hread
        (by intro he; subst v; simp [WeakHeads.loan, WeakHeads.borrow] at hptr)
        (by intro he; subst v; simp [WeakHeads.loan, WeakHeads.borrow] at hptr)
      have he := hi.weakActivation_leaf (by
        intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      subst v
      exact (hforeign rfl).elim
  have hback : ∀ {π v}, EnvRead Ω₂ π v →
      (WeakHeads.loan v ≠ none ∨ WeakHeads.borrow v ≠ none) →
      WeakHeads.loan v ≠ some (0, ℓ, f_l.shape, ∅) →
      WeakHeads.borrow v ≠ some (0, ℓ, f_b.shape, ∅) →
      ∃ ρ before, EnvRead Ω ρ before ∧
        WeakHeads.loan before = WeakHeads.loan v ∧ WeakHeads.borrow before = WeakHeads.borrow v := by
    intro π v hr hptr hforeignL hforeignB
    rcases hwBorrow.weak_heads_back_or_new hs.declsWf hs.tyVarsWf hb₁
        hborrow₁ hborrowCompat hr with ⟨before, hb, hl, hbr⟩ | ⟨Q, hread⟩
    · obtain ⟨original, ho, hl₀, hb₀⟩ := hmidBack hb
        (by simpa only [hl, hbr] using hptr)
        (by simpa only [hl] using hforeignL)
      exact ⟨π, original, ho, hl₀.trans hl, hb₀.trans hbr⟩
    · have hinner : ∃ R, Read (.mutBorrow ℓ β₀ β_b f_b_0 f_b current) R v := by
        cases res_b with
        | false => exact ⟨Q, hread⟩
        | true =>
            rcases hread.single_child (Value.single_child_of_equations (e := .loan)
                (inner := .mutBorrow ℓ β₀ β_b f_b_0 f_b current)
                (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
              ⟨hQ, he⟩ | ⟨R, hQ, hi⟩
            · subst v
              simp [WeakHeads.loan, WeakHeads.borrow] at hptr
            · exact ⟨R, hi⟩
      obtain ⟨R, hi⟩ := hinner
      rcases hi.single_child (Value.single_child_of_equations (e := .deref) (inner := current)
          (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
        ⟨hR, he⟩ | ⟨S, hR, hv⟩
      · subst v
        exact (hforeignB rfl).elim
      · exact ⟨π_l ++ (.loan :: S), v, hloan.append (.resLoan rfl rfl hv), rfl, rfl⟩
  have htargetCmb : ∀ {π k b p₀ p c₀ c body Α_c}, EnvRead Ω π (.cyclicMutBorrow k Α_c b p₀ p c₀ c body) →
      ∃ ρ b' p'₀ p' c'₀ c' body', EnvRead Ω₂ ρ (.cyclicMutBorrow k Α_c b' p'₀ p' c'₀ c' body') ∧
        BC.Compat D body'.toBC body.toBC := by
    intro π k b p₀ p c₀ c body Α_c hr
    by_cases hp : Path.IsPrefix π_l π
    · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current)
        hloan hr hp
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (by intro he; cases he)
      exact ⟨_, b, p₀, p, c₀, c, body, Env.activateReserved_returned_read hwBorrow hi, .refl rfl⟩
    · obtain ⟨middle, hm, hlm, hbm⟩ := hwLoan.weak_heads_outside
        hs.declsWf hs.tyVarsWf hb₁ hloan hrootCompat hr hp
      have hn : ¬ π_b.IsPrefix π := by
        intro hpre
        have he := (hborrow₁.leaf_prefix_eq hm hpre
          (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
        rw [he] at hbm
        cases hbm
      obtain ⟨last, ht, hlt, hbt⟩ := hwBorrow.weak_heads_outside
        hs.declsWf hs.tyVarsWf hb₂ hborrow₁ hborrowCompat hm hn
      obtain ⟨b', p'₀, p', c'₀, c', body', rfl, hshape⟩ :=
        WeakHeads.cyclicBorrow (hbm.trans hbt).symm
      exact ⟨π, b', p'₀, p', c'₀, c', body', ht,
        BC.Compat.ofShapeRec (ht.weak_value hb₂).2.2.1.toBC (hs.read hr).2.2.1.toBC
          (ht.weak_value hb₂).2.2.1.toBC_closed (hs.read hr).2.2.1.toBC_closed hshape⟩
  have hcurSA : current.StrongAdt D := by
    rw [Value.StrongAdt, Value.ReadProperty.eq_def]
    intro Q w hw
    exact hs.strongAdt (hloan.append (.resLoan rfl rfl hw))
  have hrootSA : (if res then Value.activatedResLoan α_l p_l current.toBC β_l
      (latestFuture f_l ts_l) (.activationMutLoan vis ℓ β₀ β_l f_l ts_l)
      else .activationMutLoan vis ℓ β₀ β_l f_l ts_l).StrongAdt D := by
    rw [Value.StrongAdt, Value.ReadProperty.eq_def]
    intro Q w hw
    by_cases h₁ : w = .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l)
    · subst w
      intro _ _ _ _ _ _ _ _ he
      cases he
    by_cases h₂ : w = .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) f_l ts_l)
    · subst w
      intro _ _ _ _ _ _ _ _ he
      cases he
    obtain ⟨R, -, hi⟩ := Read.reservedLoanActivation_payload
      (inner := .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) f_l ts_l) hw h₁ h₂
    have he := hi.weakActivation_leaf (by
      intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    subst w
    intro _ _ _ _ _ _ _ _ he
    cases he
  have hmutSA : (Value.mutBorrow ℓ β₀ β_b f_b_0 f_b current).StrongAdt D := by
    apply Value.ReadProperty.of_children (fun _ _ _ _ _ _ _ _ he => by cases he)
    intro e c h
    cases e with
    | deref =>
        simp only [Value.childAt, Option.some.injEq] at h
        subst h
        exact hcurSA
    | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  have hborrowSA : (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b current)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b current).StrongAdt D := by
    cases res_b with
    | false => exact hmutSA
    | true =>
        apply Value.ReadProperty.of_children (fun _ _ _ _ _ _ _ _ he => by cases he)
        intro e c h
        cases e with
        | loan =>
            simp only [↓reduceIte, Value.childAt, Option.some.injEq] at h
            subst h
            exact hmutSA
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  refine ⟨hs.declsWf, hs.tyVarsWf, hb₂,
    hwBorrow.strongAdt_of_new (hwLoan.strongAdt_of_new hs.strongAdt hrootSA) hborrowSA,
    Env.activateReserved_loanUnique_of_unique hloan hdisj hlinks hwLoan hwBorrow hs.loanUnique hshared,
    Env.activateReserved_borrowUnique_of_unique hloan hborrow hdisj hlinks hwLoan hwBorrow hs.borrowUnique,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π visible k a₀ a future suffix hr
    rcases Env.activateReserved_mutLoan_origin hloan hlinks hwLoan hwBorrow hr with he |
      ⟨π₀, visible₀, a₁, suffix₀, ho⟩
    · cases he
      exact ⟨π_b ++ (if res_b then [PathElem.loan] else []), β₀, β_b, f_b_0, f_b, current,
        Env.activateReserved_ownBorrow hwBorrow, hfuture⟩
    · obtain ⟨ρ, b₀, b, p₀, p, c, hb, hc⟩ := hs.mlToMb ho
      obtain ⟨ρ', b', p', c', hb', hp⟩ :=
        Env.activateReserved_mutBorrow_target hloan hborrow hdisj hlinks hwLoan hwBorrow hb
      have hpwf := (hb'.weak_value hb₂).2.2.1
      exact ⟨ρ', b₀, b', p₀, p', c', hb', hc.trans (hp.toCompatRec hs.declsWf hpwf.toL).symm⟩
  · intro π k b₀ b p₀ p c hr
    rcases Env.activateReserved_mutBorrow_origin hloan hlinks hwLoan hwBorrow hr with he |
      ⟨π₀, b', p', c', ho, hp⟩
    · cases he
      obtain ⟨ρ, hl⟩ := Env.activateReserved_ownLoan hdisj hwLoan hwBorrow
      exact ⟨ρ, vis && β_l.isSome, β₀, β_l.getD β₀, f_l, ts_l, hl, hfuture⟩
    · obtain ⟨ρ, visible, a₀, a, future, suffix, hl, hc⟩ := hs.mbToMl ho
      obtain ⟨ρ', visible', a', suffix', hl'⟩ :=
        Env.activateReserved_mutLoan_target hloan hborrow hdisj hlinks hwLoan hwBorrow hl
      have hpwf := (hr.weak_value hb₂).2.2.1
      exact ⟨ρ', visible', a₀, a', future, suffix', hl', hc.trans (hp.toCompatRec hs.declsWf hpwf.toL).symm⟩
  · intro π visible k A a future suffix hr
    obtain ⟨π₀, visible₀, a₀, suffix₀, ho⟩ :=
      Env.activateReserved_cml_origin hloan hlinks hwLoan hwBorrow hr
    obtain ⟨ρ, b, p₀, p, c₀, c, body, hb, hc⟩ := hs.cmlToCmb ho
    obtain ⟨ρ', b', p'₀, p', c'₀, c', body', hb', ht⟩ := htargetCmb hb
    exact ⟨ρ', b', p'₀, p', c'₀, c', body', hb', ht.trans hc⟩
  · intro π k A b p₀ p c₀ c body hr
    obtain ⟨π₀, before, ho, hlo, hbo⟩ := hback hr
      (by simp [WeakHeads.borrow]) (by simp [WeakHeads.loan]) (by simp [WeakHeads.borrow])
    obtain ⟨b₀, sp₀, sp, sc₀, sc, body₀, rfl, hshape⟩ := WeakHeads.cyclicBorrow hbo
    obtain ⟨ρ, visible, a, future, suffix, hl, hc⟩ := hs.cmbToCml ho
    obtain ⟨ρ', visible', a', suffix', hl'⟩ :=
      Env.activateReserved_cml_target hloan hborrow hdisj hlinks hwLoan hwBorrow hl
    have hwbody := (hr.weak_value hb₂).2.2.1
    have hcomp := BC.Compat.ofShapeRec hwbody.toBC (hs.read ho).2.2.1.toBC
      hwbody.toBC_closed (hs.read ho).2.2.1.toBC_closed hshape.symm
    exact ⟨ρ', visible', a', future, suffix', hl', hcomp.trans hc⟩

  · intros; rename_i hl hb
    obtain ⟨ρ_l, vl, hl₀, hheads_l, hborrow_l⟩ := hback hl
      (by simp [WeakHeads.loan]) (by simp [WeakHeads.loan]) (by simp [WeakHeads.borrow])
    obtain ⟨ρ_b, vb, hb₀, hloan_b, hheads_b⟩ := hback hb
      (by simp [WeakHeads.borrow]) (by simp [WeakHeads.loan]) (by simp [WeakHeads.borrow])
    have hwl := hl.weak_value hb₂
    have hwb := hb.weak_value hb₂
    exact hs.reserved_heads hl₀ hb₀ hheads_l hheads_b hwl.2.2.2.2.1 hwb.1 hwb.2.2.1
  · intros; rename_i hl hb
    obtain ⟨ρ_l, vl, hl₀, hheads_l, hborrow_l⟩ := hback hl
      (by simp [WeakHeads.loan]) (by simp [WeakHeads.loan]) (by simp [WeakHeads.borrow])
    obtain ⟨ρ_b, vb, hb₀, hloan_b, hheads_b⟩ := hback hb
      (by simp [WeakHeads.borrow]) (by simp [WeakHeads.loan]) (by simp [WeakHeads.borrow])
    have hwl := hl.weak_value hb₂
    have hwb := hb.weak_value hb₂
    exact hs.cyclic_reserved_heads hl₀ hb₀ hheads_l hheads_b hwl.2.1 hwb.1 hwb.2.1

theorem Env.activateReserved_weak
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ Ω₂ : Env}
    {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value}
    {current returned : Value}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdisj : Path.Disjoint π_l π_b)
    {Αs : BC.LftSet}
    (hseq : subtypedValSequence D Δ Γ Αs Ω.loanSet current (p_b :: ts_b) returned)
    (hwLoan : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
    (hwBorrow : EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂) :
    Ω₂.WeakWellFormed D Δ Γ := by
  have hwc := (hs.read hloan).1
  have hwret : returned.WeakWellFormed D Δ := by
    obtain ⟨vl, hlen, hfirst, hlast, hsubs, htos⟩ := subtypedValSequence.exists_chain hseq
    have hwalk : ∀ i (hi : i < vl.length), vl[i].WeakWellFormed D Δ := by
      intro i
      induction i with
      | zero => intro hi; rw [hfirst]; exact hwc
      | succ i ih =>
          intro hi
          exact ((hsubs i (by omega)).weak_compat hs.declsWf (ih (by omega))).1
    rw [← hlast]
    exact hwalk _ (by omega)
  have hcomp : BC.Compat D current.toBC returned.toBC :=
    BC.Compat.ofShapeRec hwc.toBC hwret.toBC
      hwc.toBC_closed hwret.toBC_closed (hseq.toBC_shape hs.declsWf hwc)
  have hcurrent : BC.Compat D current.toBC (latestFuture p_b ts_b) := by
    simpa only [hseq.latest_toBC] using hcomp
  have hborrow₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
  obtain ⟨Ωpre, hpre⟩ := hborrow₁.write_exists
    (new := if res_b then
      .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.mutBorrow ℓ β₀ β_b f_b_0 f_b current)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b current)
  have hsp := Env.activateReserved_identity_weak hs hloan hborrow hdisj hcurrent hwLoan hpre
  have hown : ℓ ∈ Ω.loanSet := hloan.loanSet_subset (Value.loanId_mem_loanSet rfl)
  have hcids : current.loanSet ⊆ Ω.loanSet :=
    (hloan.append (.resLoan rfl rfl (.base rfl rfl))).loanSet_subset
  have hfirstCover : Ω₁.loanSet ⊆ Ω.loanSet := by
    apply hwLoan.loanSet_cover (Finset.Subset.refl _)
    cases res with
    | false => simpa [Value.loanSet, Value.loans] using hown
    | true => simpa [Value.loanSet, Value.loans] using hown
  have hcover : Ωpre.loanSet ⊆ Ω.loanSet := by
    apply hpre.loanSet_cover hfirstCover
    intro k hk
    simp only [Value.loanSet, apply_ite, Value.loans, ite_self,
      List.toFinset_cons, Finset.mem_insert] at hk
    rcases hk with rfl | hk
    · exact hown
    · exact hcids hk
  have hreplace := hpre.replace hwBorrow
  have hinner : Write
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b current)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b current)
      (if res_b then [.loan, .deref] else [.deref]) returned
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) := by
    cases res_b with
    | false => exact .derefMutBorrow rfl rfl rfl (.base rfl rfl)
    | true => exact .activatedResBorrow rfl rfl rfl (.derefMutBorrow rfl rfl rfl (.base rfl rfl))
  have hcurrentRead : Read
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b current)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b current)
      (if res_b then [.loan, .deref] else [.deref]) current := by
    cases res_b with
    | false => exact .derefMutBorrow rfl rfl (.base rfl rfl)
    | true => exact .activatedResBorrow rfl rfl (.derefMutBorrow rfl rfl (.base rfl rfl))
  have hread := hpre.readback.append hcurrentRead
  exact hseq.write_weak hcover hsp hread (EnvWrite.append hpre.readback hinner hreplace)

end BorrowCheck.LLBCA

end
