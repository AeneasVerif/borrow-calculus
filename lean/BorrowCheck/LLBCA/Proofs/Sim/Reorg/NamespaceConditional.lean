module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic
public import BorrowCheck.LLBCA.Proofs.RetargetLinks

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem conditional_leaf_read {v w : Value} {P : PathElems}
    (hleaf : ∀ e, v.childAt e = none) (h : Read v P w) : w = v := by
  cases P with
  | nil => exact h.det (.base rfl rfl)
  | cons e P =>
      obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp h
      rw [hleaf] at hc
      cases hc

private def conditionalFixtureHead (b wrapped : Bool) : Value :=
  if wrapped then
    .ifThenElse ⟨0⟩ b (.symbolic ⟨0⟩ ⟨true, .bool b⟩) (.symbolic ⟨3⟩ .bool)
  else .symbolic ⟨0⟩ ⟨true, .bool b⟩

private def conditionalFixtureEnv (b wrapped : Bool) : Env := ⟨[
  .binding (.named "x") (conditionalFixtureHead b wrapped),
  .binding (.named "visible") (.symbolic ⟨1⟩ ⟨false, .bool b⟩),
  .frame,
  .binding .anon (.symbolic ⟨2⟩ ⟨false, .bool b⟩)]⟩

private theorem conditionalFixture_compat (b : Bool) :
    BC.Compat BC.DeclCtx.empty (.symbolic ⟨0⟩ (.val (.bool b)))
      (.symbolic ⟨3⟩ .bool) := by
  apply BC.Compat.symbolic rfl
  apply BC.Compat.symm
  exact .symbolic rfl (.symm (.literalValue rfl rfl))

private theorem conditionalFixture_read {b wrapped : Bool} {π : Path} {v : Value}
    (hr : EnvRead (conditionalFixtureEnv b wrapped) π v) :
    v = .symbolic ⟨0⟩ ⟨true, .bool b⟩ ∨
      v = .symbolic ⟨1⟩ ⟨false, .bool b⟩ ∨
      v = .symbolic ⟨2⟩ ⟨false, .bool b⟩ ∨
      v = .ifThenElse ⟨0⟩ b (.symbolic ⟨0⟩ ⟨true, .bool b⟩) (.symbolic ⟨3⟩ .bool) := by
  cases hr with
  | base hl hi =>
      obtain ⟨binder, hm⟩ := Env.mem_bindings_of_lookup hl
      simp only [conditionalFixtureEnv, Env.bindings, List.filterMap_cons,
        List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases wrapped with
        | false =>
            exact Or.inl (conditional_leaf_read (by intro e; simp [Value.childAt]) hi)
        | true =>
            by_cases he : v = conditionalFixtureHead b true
            · exact Or.inr (Or.inr (Or.inr he))
            · obtain ⟨Q, hQ, hread⟩ := hi.ifThenElse_payload (Ne.symm he)
              exact Or.inl (conditional_leaf_read (by intro e; simp [Value.childAt]) hread)
      · exact Or.inr (Or.inl (conditional_leaf_read (by intro e; simp [Value.childAt]) hi))
      · exact Or.inr (Or.inr (Or.inl (conditional_leaf_read (by intro e; simp [Value.childAt]) hi)))

private theorem conditionalFixture_invariant (b wrapped : Bool) :
    Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty []
      (conditionalFixtureEnv b wrapped) := by
  have noLoans {π : Path} {v : Value} (hr : EnvRead (conditionalFixtureEnv b wrapped) π v) :
      v.loans = [] := by
    rcases conditionalFixture_read hr with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have symbolRaw {π : Path} {s : SymbolId} {lv : Literal}
      (hr : EnvRead (conditionalFixtureEnv b wrapped) π (.symbolic s lv)) :
      lv.lit = .bool b := by
    rcases conditionalFixture_read hr with he | he | he | he
    · cases he; rfl
    · cases he; rfl
    · cases he; rfl
    · cases he
  have conditionBit {π : Path} {s : SymbolId} {b' : Bool} {v : Value} {τ : BC.Value}
      (hr : EnvRead (conditionalFixtureEnv b wrapped) π (.ifThenElse s b' v τ)) : b' = b := by
    rcases conditionalFixture_read hr with he | he | he | he
    · cases he
    · cases he
    · cases he
    · cases he; rfl
  have hhead : (conditionalFixtureHead b wrapped).WellFormed BC.DeclCtx.empty
      TyVarCtx.empty BC.LftCtx.empty ∅ := by
    cases wrapped with
    | false => trivial
    | true =>
        refine ⟨trivial, ?_, ?_⟩
        · simp
        · simpa only [CompatType, Value.toBC, Literal.toBC] using conditionalFixture_compat b
  have hfull : Env.WellFormedAndLive BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty
      (conditionalFixtureEnv b wrapped) := by
    refine {
      declsWf := ?_
      tyVarsWf := TyVarCtx.WellFormed.empty _ _
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := ?_
      rbToRl := ?_
      crlToCrb := ?_
      crbToCrl := ?_
      loanUnique := ?_
      borrowUnique := ?_
      sbToSl := ?_
      symbolicAgreement := fun hr hr' => (symbolRaw hr).trans (symbolRaw hr').symm
      symbolicConditionalAgreement := fun hr hr' => (conditionBit hr') ▸ symbolRaw hr
      allLive := ?_ }
    · simp [BC.DeclCtx.WellFormed, BC.DeclCtx.empty, BC.DeclCtx.HasTypeDecl, BC.DeclCtx.HasFunDecl]
    · intro p hp
      simp only [conditionalFixtureEnv, Env.bindings, List.filterMap_cons,
        List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hhead
      · trivial
      · trivial
    · intro π vis ℓ a₀ a f fs hr
      simpa [Value.loans] using noLoans hr
    · intro π ℓ a₀ a p c hr
      simpa [Value.loans] using noLoans hr
    · intro π vis ℓ a f fs hr
      simpa [Value.loans] using noLoans hr
    · intro π ℓ b p c v hr
      simpa [Value.loans] using noLoans hr
    · intro π res vis ℓ a₀ b₀ b a p f fs c hr
      simpa [Value.loans] using noLoans hr
    · intro π res ℓ a₀ a b₀ b p f fs hr
      simpa [Value.loans] using noLoans hr
    · intro π vis ℓ b₀ b f fs c hr
      simpa [Value.loans] using noLoans hr
    · intro π ℓ b₀ b f p fs hr
      simpa [Value.loans] using noLoans hr
    · intro π π' ℓ v v' hr hr' hi hi'
      rcases conditionalFixture_read hr with rfl | rfl | rfl | rfl
      · cases hi
      · cases hi
      · cases hi
      · cases hi
    · intro π π' ℓ v v' hr hr' hi hi'
      rcases conditionalFixture_read hr with rfl | rfl | rfl | rfl
      · cases hi
      · cases hi
      · cases hi
      · cases hi
    · intro π ℓ P a₀ τ₀ a τ hr
      simpa [Value.loans] using noLoans hr
    · cases wrapped with
      | false | true =>
          simp [Env.AllValidLifetimes, conditionalFixtureEnv, Env.bindings,
            conditionalFixtureHead, Value.AllValidLifetimes, BC.Value.AllValidLifetimes]
  refine ⟨⟨hfull, ?_, ?_⟩, ?_, ?_⟩
  · intro binder v hm he
    subst binder
    simp only [conditionalFixtureEnv, Env.bindings, List.filterMap_cons,
      List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, reduceCtorEq, false_and, false_or, true_and] at hm
    subst v
    exact .symbolic rfl
  · simp [Env.OuterFramesFrozen, conditionalFixtureEnv, Env.outFrames,
      Env.bindings, Value.FrozenLifetimes, Value.AllValidLifetimes]
  · apply Env.ClosedCycles.of_roots
    intro i v hl
    obtain ⟨binder, hm⟩ := Env.mem_bindings_of_lookup hl
    change (binder, v) ∈ (conditionalFixtureEnv b wrapped).bindings at hm
    simp only [conditionalFixtureEnv, Env.bindings, List.filterMap_cons,
      List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases wrapped with
      | false => exact .symbolic
      | true => exact .ifThenElse .symbolic
    · exact .symbolic
    · exact .symbolic
  · apply Env.BorrowBound.acyclic (R := fun _ _ => False)
    · intro i v hl
      obtain ⟨binder, hm⟩ := Env.mem_bindings_of_lookup hl
      change (binder, v) ∈ (conditionalFixtureEnv b wrapped).bindings at hm
      simp only [conditionalFixtureEnv, Env.bindings, List.filterMap_cons,
        List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases wrapped with
        | false | true => trivial
      · trivial
      · trivial
    · intro a b c h
      exact h.elim
    · intro ℓ h
      exact h

/-- Both conditional branches admit genuine overlapping flag/target steps.
    This regression uses visible support `{0,2}`, hidden internal ID2 with
    external image4, and a newly introduced alternative using external ID4.
    It is deliberately a concrete regression, not general-place simulation. -/
theorem conditional_overlap_namespace_regression (b : Bool) :
    let Ω : Env := ⟨[
      .binding (.named "x") (.symbolic ⟨0⟩ ⟨true, .bool b⟩),
      .binding (.named "visible") (.symbolic ⟨1⟩ ⟨false, .bool b⟩),
      .frame,
      .binding .anon (.symbolic ⟨2⟩ ⟨false, .bool b⟩)]⟩
    let σ : SymbolId → SymbolId := fun s => ⟨2 * s.id⟩
    let target : BC.Env := ⟨[
      ("x", if b then .ifThenElse ⟨0⟩ (.symbolic ⟨0⟩ (.val (.bool b))) (.symbolic ⟨4⟩ .bool)
        else .ifThenElse ⟨0⟩ (.symbolic ⟨4⟩ .bool) (.symbolic ⟨0⟩ (.val (.bool b)))),
      ("visible", .symbolic ⟨2⟩ .bool)]⟩
    Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty [] Ω ∧
      Function.Injective σ ∧ ¬ Function.Surjective σ ∧
      (⟨2⟩ : SymbolId) ∈ Ω.symbols ∧ σ ⟨2⟩ = ⟨4⟩ ∧
      (Ω.toBCWithSymbols σ).symbols = {⟨0⟩, ⟨2⟩} ∧
      (⟨4⟩ : SymbolId) ∉ (Ω.toBCWithSymbols σ).symbols ∧
      BC.DirectReorg BC.DeclCtx.empty TyVarCtx.empty.toBC BC.LftCtx.empty
        (Ω.toBCWithSymbols σ) BC.LftCtx.empty target ∧
      ReorgSimWithSymbols BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty
        Ω BC.LftCtx.empty target := by
  dsimp only
  let σ : SymbolId → SymbolId := fun s => ⟨2 * s.id⟩
  let σ' : SymbolId → SymbolId := Equiv.swap ⟨4⟩ ⟨6⟩ ∘ σ
  have hi : Function.Injective σ := by
    intro a c he
    have he' := congrArg BC.SymbolId.id he
    have hid : a.id = c.id := by change 2 * a.id = 2 * c.id at he'; omega
    cases a; cases c; cases hid; rfl
  have hi' : Function.Injective σ' := (Equiv.swap ⟨4⟩ ⟨6⟩).injective.comp hi
  have hns : ¬ Function.Surjective σ := by
    intro h
    obtain ⟨s, hs⟩ := h ⟨1⟩
    have he := congrArg BC.SymbolId.id hs
    change 2 * s.id = 1 at he
    omega
  have hview : (conditionalFixtureEnv b false).toBCWithSymbols σ =
      ⟨[("x", .symbolic ⟨0⟩ (.val (.bool b))), ("visible", .symbolic ⟨2⟩ .bool)]⟩ := by
    simp [conditionalFixtureEnv, conditionalFixtureHead, Env.toBCWithSymbols, Env.toBC,
      bindingsToBC, Env.curFrame, Env.bindings, Value.toBC, Literal.toBC,
      BC.Env.substSymbols, BC.Value.substSymbols, BC.Literal.Val.ty, σ]
  have hsymbols : ((conditionalFixtureEnv b false).toBCWithSymbols σ).symbols = {⟨0⟩, ⟨2⟩} := by
    rw [hview]
    simp [BC.Env.symbols, BC.Value.symbols]
  have hplace (k : Capa) : Place BC.LftCtx.empty (conditionalFixtureEnv b false)
      ⟨"x", []⟩ k (.symbolic ⟨0⟩ ⟨true, .bool b⟩) ⟨0, []⟩ := by
    exact .base rfl rfl (.base rfl rfl)
  have hwrite : EnvWrite (conditionalFixtureEnv b false) ⟨0, []⟩
      (.ifThenElse ⟨0⟩ b (.symbolic ⟨0⟩ ⟨true, .bool b⟩) (.symbolic ⟨3⟩ .bool))
      (conditionalFixtureEnv b true) := .base rfl (.base rfl rfl) rfl
  have hcomp : BC.Compat BC.DeclCtx.empty
      (Value.symbolic ⟨0⟩ ⟨true, .bool b⟩).toBC (.symbolic ⟨3⟩ .bool) := by
    simpa only [Value.toBC, Literal.toBC] using conditionalFixture_compat b
  have hstep : DirectReorg BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty
      (conditionalFixtureEnv b false) BC.LftCtx.empty (conditionalFixtureEnv b true) := by
    cases b with
    | false => exact .addIfThenElseFalse (hplace .immut) (hplace .mut) hcomp (by trivial) (by simp) hwrite rfl
    | true => exact .addIfThenElseTrue (hplace .immut) (hplace .mut) hcomp (by trivial) (by simp) hwrite rfl
  have ha (k : BC.Capa) : BC.EnvAccess BC.LftCtx.empty
      ((conditionalFixtureEnv b false).toBCWithSymbols σ) ⟨"x", []⟩ k
      (.symbolic ⟨0⟩ (.val (.bool b))) ⟨0, []⟩ := by
    rw [hview]
    exact .base rfl rfl (.base rfl rfl rfl) rfl
  have hc : BC.Compat BC.DeclCtx.empty (.symbolic ⟨0⟩ (.val (.bool b)))
      (.symbolic ⟨4⟩ .bool) :=
    .symbolic rfl (.symm (.symbolic rfl (.symm (.literalValue rfl rfl))))
  have hbwrite :
      BC.EnvWrite ((conditionalFixtureEnv b false).toBCWithSymbols σ) ⟨0, []⟩
        (if b then .ifThenElse ⟨0⟩ (.symbolic ⟨0⟩ (.val (.bool b))) (.symbolic ⟨4⟩ .bool)
          else .ifThenElse ⟨0⟩ (.symbolic ⟨4⟩ .bool) (.symbolic ⟨0⟩ (.val (.bool b))))
        ⟨[("x", if b then .ifThenElse ⟨0⟩ (.symbolic ⟨0⟩ (.val (.bool b))) (.symbolic ⟨4⟩ .bool)
          else .ifThenElse ⟨0⟩ (.symbolic ⟨4⟩ .bool) (.symbolic ⟨0⟩ (.val (.bool b)))),
          ("visible", .symbolic ⟨2⟩ .bool)]⟩ := by
    rw [hview]
    exact .base rfl (.base rfl rfl) rfl
  refine ⟨conditionalFixture_invariant b false, hi, hns, ?_, rfl,
    hsymbols, ?_, ?_, conditionalFixtureEnv b true, .single hstep,
    conditionalFixture_invariant b true, σ', hi', ?_⟩
  · simp [Env.symbols, Env.bindings, Value.symbols]
  · change (⟨4⟩ : SymbolId) ∉ ((conditionalFixtureEnv b false).toBCWithSymbols σ).symbols
    rw [hsymbols]
    decide
  · cases b with
    | false => exact .addIfThenElseFalse (ha .immut) (ha .mut) hc (by trivial) (by simp) hbwrite rfl
    | true => exact .addIfThenElseTrue (ha .immut) (ha .mut) hc (by trivial) (by simp) hbwrite rfl
  · cases b with
    | false | true =>
        simp [conditionalFixtureEnv, conditionalFixtureHead, Env.toBCWithSymbols, Env.toBC,
          bindingsToBC, Env.curFrame, Env.bindings, Value.toBC, Literal.toBC,
          BC.Env.substSymbols, BC.Value.substSymbols, BC.Literal.Val.ty, σ', σ,
          Function.comp_def, Equiv.swap_apply_def]

private def reflectedFlagContext : BC.LftCtx :=
  ⟨{⟨"a"⟩}, ∅, ∅, by simp, by simp⟩

private def reflectedFlagBorrow (b : Bool) : Value :=
  .shrBorrow ⟨0⟩ [] ⟨"a"⟩ (.symbolic ⟨1⟩ (.val (.bool b))) (some ⟨"a"⟩)
    (.symbolic ⟨1⟩ (.val (.bool b)))

private def reflectedFlagPayload (b : Bool) : Value :=
  .ifThenElse ⟨0⟩ b (.symbolic ⟨1⟩ ⟨true, .bool b⟩) (.symbolic ⟨1⟩ (.val (.bool b)))

private def reflectedFlagLoan (b : Bool) : Value :=
  .shrLoan true ⟨0⟩ (some ⟨"a"⟩) (reflectedFlagPayload b)

private def reflectedFlagEnv (b : Bool) : Env :=
  ⟨[.binding (.named "r") (reflectedFlagBorrow b),
    .binding (.named "l") (reflectedFlagLoan b)]⟩

private theorem conditional_leaf_path {v w : Value} {P : PathElems}
    (hleaf : ∀ e, v.childAt e = none) (h : Read v P w) : P = [] := by
  cases P with
  | nil => rfl
  | cons e P =>
      obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp h
      rw [hleaf] at hc
      cases hc

private theorem reflectedFlag_read {b : Bool} {π : Path} {v : Value}
    (hr : EnvRead (reflectedFlagEnv b) π v) :
    (π = ⟨0, []⟩ ∧ v = reflectedFlagBorrow b) ∨
      (π = ⟨1, []⟩ ∧ v = reflectedFlagLoan b) ∨
      (π = ⟨1, [.loan]⟩ ∧ v = reflectedFlagPayload b) ∨
      (π = ⟨1, [.loan, .ifThenElse]⟩ ∧ v = .symbolic ⟨1⟩ ⟨true, .bool b⟩) := by
  obtain ⟨i, P⟩ := π
  cases hr with
  | base hl hi =>
      cases i with
      | zero =>
          change some (reflectedFlagBorrow b) = _ at hl
          cases hl
          have hleaf : ∀ e, (reflectedFlagBorrow b).childAt e = none := by
            intro e
            simp [reflectedFlagBorrow, Value.childAt]
          have hP := conditional_leaf_path hleaf hi
          change P = [] at hP
          subst P
          exact Or.inl ⟨rfl, conditional_leaf_read hleaf hi⟩
      | succ i =>
          cases i with
          | succ i =>
              change ([] : List (Binder × Value))[i]?.map Prod.snd = _ at hl
              cases hl
          | zero =>
              change some (reflectedFlagLoan b) = _ at hl
              cases hl
              cases P with
              | nil => exact Or.inr (Or.inl ⟨rfl, hi.det (.base rfl rfl)⟩)
              | cons e P =>
                  obtain ⟨c, hc, hread⟩ := Read.cons_iff.mp hi
                  cases e with
                  | loan =>
                      simp only [reflectedFlagLoan, Value.childAt, Option.some.injEq] at hc
                      subst c
                      cases P with
                      | nil => exact Or.inr (Or.inr (Or.inl ⟨rfl, hread.det (.base rfl rfl)⟩))
                      | cons e P =>
                          obtain ⟨c, hc, hread⟩ := Read.cons_iff.mp hread
                          cases e with
                          | ifThenElse =>
                              simp only [reflectedFlagPayload, Value.childAt, Option.some.injEq] at hc
                              subst c
                              have hP := conditional_leaf_path (by intro e; simp [Value.childAt]) hread
                              subst P
                              exact Or.inr (Or.inr (Or.inr ⟨rfl, hread.det (.base rfl rfl)⟩))
                          | deref | loan | bot | cycle | var | field i =>
                              simp [reflectedFlagPayload, Value.childAt] at hc
                  | deref | bot | cycle | var | field i | ifThenElse =>
                      simp [reflectedFlagLoan, Value.childAt] at hc

private theorem reflectedFlag_loan_origin {b : Bool} {π : Path} {v : Value} {ℓ : LoanId}
    (hr : EnvRead (reflectedFlagEnv b) π v) (hid : v.loanId = some ℓ) :
    π = ⟨1, []⟩ ∧ v = reflectedFlagLoan b := by
  rcases reflectedFlag_read hr with ⟨hp, hv⟩ | h | ⟨hp, hv⟩ | ⟨hp, hv⟩
  · subst v
    cases hid
  · exact h
  · subst v
    cases hid
  · subst v
    cases hid

private theorem reflectedFlag_invariant (b : Bool) :
    Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty reflectedFlagContext [] (reflectedFlagEnv b) := by
  have hpayload : ∀ Α, (reflectedFlagPayload b).WellFormed BC.DeclCtx.empty
      TyVarCtx.empty reflectedFlagContext Α := by
    intro Α
    refine ⟨trivial, ?_, ?_⟩
    · simp
    · simp only [CompatType, Value.toBC, Literal.toBC]
      exact .refl rfl
  have hborrow : (reflectedFlagBorrow b).WellFormed BC.DeclCtx.empty TyVarCtx.empty
      reflectedFlagContext ∅ := by
    refine ⟨.refl rfl, .refl rfl, ?_, ?_⟩
    · simp
    · simp
  have hloan : (reflectedFlagLoan b).WellFormed BC.DeclCtx.empty TyVarCtx.empty
      reflectedFlagContext ∅ := ⟨by simp, hpayload _⟩
  have hfull : Env.WellFormedAndLive BC.DeclCtx.empty TyVarCtx.empty
      reflectedFlagContext (reflectedFlagEnv b) := by
    refine {
      declsWf := ?_
      tyVarsWf := TyVarCtx.WellFormed.empty _ _
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := ?_
      rbToRl := ?_
      crlToCrb := ?_
      crbToCrl := ?_
      loanUnique := ?_
      borrowUnique := ?_
      sbToSl := ?_
      symbolicAgreement := ?_
      symbolicConditionalAgreement := ?_
      allLive := ?_ }
    · simp [BC.DeclCtx.WellFormed, BC.DeclCtx.empty, BC.DeclCtx.HasTypeDecl, BC.DeclCtx.HasFunDecl]
    · intro p hp
      simp only [reflectedFlagEnv, Env.bindings, List.filterMap_cons,
        List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hborrow
      · exact hloan
    · intro π vis ℓ a₀ a f fs hr
      have hc := reflectedFlag_read hr
      simp [reflectedFlagBorrow, reflectedFlagLoan, reflectedFlagPayload] at hc
    · intro π ℓ a₀ a p c hr
      have hc := reflectedFlag_read hr
      simp [reflectedFlagBorrow, reflectedFlagLoan, reflectedFlagPayload] at hc
    · intro π vis ℓ a f fs hr
      have hc := reflectedFlag_read hr
      simp [reflectedFlagBorrow, reflectedFlagLoan, reflectedFlagPayload] at hc
    · intro π ℓ b p c v hr
      have hc := reflectedFlag_read hr
      simp [reflectedFlagBorrow, reflectedFlagLoan, reflectedFlagPayload] at hc
    · intro π res vis ℓ a₀ b₀ b a p f fs c hr
      have hc := reflectedFlag_read hr
      simp [reflectedFlagBorrow, reflectedFlagLoan, reflectedFlagPayload] at hc
    · intro π res ℓ a₀ a b₀ b p f fs hr
      have hc := reflectedFlag_read hr
      simp [reflectedFlagBorrow, reflectedFlagLoan, reflectedFlagPayload] at hc
    · intro π vis ℓ b₀ b f fs c hr
      have hc := reflectedFlag_read hr
      simp [reflectedFlagBorrow, reflectedFlagLoan, reflectedFlagPayload] at hc
    · intro π ℓ b₀ b f p fs hr
      have hc := reflectedFlag_read hr
      simp [reflectedFlagBorrow, reflectedFlagLoan, reflectedFlagPayload] at hc
    · intro π π' ℓ v v' hr hr' hi hi'
      exact (reflectedFlag_loan_origin hr' hi').1.trans (reflectedFlag_loan_origin hr hi).1.symm
    · intro π π' ℓ v v' hr hr' hi hi'
      rcases reflectedFlag_read hr with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
      · cases hi
      · cases hi
      · cases hi
      · cases hi
    · intro π ℓ P a₀ τ₀ a τ hr
      have hh := reflectedFlag_read hr
      simp only [reflectedFlagBorrow, reflectedFlagLoan, reflectedFlagPayload,
        reduceCtorEq, and_false, or_false] at hh
      obtain ⟨hp, he⟩ := hh
      cases he
      refine ⟨⟨1, []⟩, ⟨1, [.loan]⟩, true, some ⟨"a"⟩,
        reflectedFlagPayload b, reflectedFlagPayload b, .base rfl (.base rfl rfl),
        .refl rfl, .base rfl rfl, ?_⟩
      apply SharedSubtypeVT.ifThenElseElim rfl
      · apply SharedSubtypeVT.symbolicSubtype rfl rfl
        apply SharedSubtypeVT.lit rfl rfl
        exact .refl rfl
      · exact .refl rfl
    · intro π π' s lv lv' hr hr'
      have hh := reflectedFlag_read hr
      have hh' := reflectedFlag_read hr'
      simp only [reflectedFlagBorrow, reflectedFlagLoan, reflectedFlagPayload,
        reduceCtorEq, and_false, false_or] at hh hh'
      obtain ⟨hp, he⟩ := hh
      obtain ⟨hp', he'⟩ := hh'
      cases he; cases he'; rfl
    · intro π π' s lv b' v τ hr hr'
      have hh := reflectedFlag_read hr
      have hh' := reflectedFlag_read hr'
      simp only [reflectedFlagBorrow, reflectedFlagLoan, reflectedFlagPayload,
        reduceCtorEq, and_false, false_or, or_false] at hh hh'
      obtain ⟨hp, he⟩ := hh
      obtain ⟨hp', he'⟩ := hh'
      cases he
      cases he'
    · simp [Env.AllValidLifetimes, reflectedFlagEnv, Env.bindings, reflectedFlagBorrow,
        reflectedFlagLoan, reflectedFlagPayload, Value.AllValidLifetimes,
        BC.Value.AllValidLifetimes, BC.LftLiveOpt, BC.LftLive, reflectedFlagContext]
  refine ⟨⟨hfull, ?_, ?_⟩, ?_, ?_⟩
  · intro binder v hm he
    subst binder
    simp [reflectedFlagEnv, Env.bindings] at hm
  · simp [Env.OuterFramesFrozen, reflectedFlagEnv, Env.outFrames, Env.bindings]
  · apply Env.ClosedCycles.of_roots
    intro i v hl
    obtain ⟨binder, hm⟩ := Env.mem_bindings_of_lookup hl
    change (binder, v) ∈ (reflectedFlagEnv b).bindings at hm
    simp only [reflectedFlagEnv, Env.bindings, List.filterMap_cons, List.filterMap_nil,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .shrBorrow
    · exact .shrLoan (.ifThenElse .symbolic)
  · apply Env.BorrowBound.acyclic (R := fun _ _ => False)
    · intro i v hl
      obtain ⟨binder, hm⟩ := Env.mem_bindings_of_lookup hl
      change (binder, v) ∈ (reflectedFlagEnv b).bindings at hm
      simp only [reflectedFlagEnv, Env.bindings, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [reflectedFlagBorrow, Value.BorrowBound]
      · trivial
    · intro a b c h
      exact h.elim
    · intro ℓ h
      exact h

/-- Source-place evaluation has no projection through an unresolved conditional.
    The physical `.ifThenElse` path element does not add a PlaceEval rule. -/
theorem PlaceEval.ifThenElse_result {Γ : BC.LftCtx} {Ω : Env}
    {π π' : Path} {s : SymbolId} {b : Bool} {v out : Value} {τ : BC.Value}
    {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π (.ifThenElse s b v τ) P k out π') :
    out = .ifThenElse s b v τ := by
  cases h with
  | base hp hv => exact hv
  | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
  | enterDeadMutBorrow hv | enterDeadShrBorrow hv | enterSharedLoan hv
  | enterVirtualMutLoan hv | enterFakeMutLoan hv | cyclicMutLoan hv
  | enterVirtualBottom hv | enterActivatedResBorrow hv | cyclicResBorrow hv
  | enterReservedLoan hv | enterActivatedResLoan hv | fieldTuple hv | fieldAdt hv => cases hv

private theorem reflectedFlag_no_exact_place (b : Bool) :
    ¬ ∃ π, Place reflectedFlagContext (reflectedFlagEnv b) ⟨"r", [.deref]⟩ .immut
      (.symbolic ⟨1⟩ ⟨true, .bool b⟩) π := by
  rintro ⟨π, hp⟩
  cases hp with
  | base hf hl hi =>
      change some 0 = _ at hf
      cases hf
      change some (reflectedFlagBorrow b) = _ at hl
      cases hl
      simp only [reflectedFlagBorrow] at hi
      cases hi with
      | base hp hv => cases hp
      | derefShrBorrow hv hr hP hk hi =>
          cases hv
          obtain ⟨hπ, he⟩ := reflectedFlag_loan_origin hr rfl
          simp only [reflectedFlagLoan, Value.shrLoan.injEq, true_and] at he
          obtain ⟨rfl, rfl, he⟩ := he
          subst he
          have hbad := hi.ifThenElse_result
          cases hbad
      | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv | enterSharedLoan hv
      | enterVirtualMutLoan hv | enterFakeMutLoan hv | cyclicMutLoan hv
      | enterVirtualBottom hv | enterActivatedResBorrow hv | cyclicResBorrow hv
      | enterReservedLoan hv | enterActivatedResLoan hv | fieldTuple hv | fieldAdt hv => cases hv

/-- Full-invariant counterexample to *exact same-place flag reflection* for
    either AddIfThenElse branch: shared elimination exposes a singleton symbol
    type while the concrete place still returns an unresolved conditional.
    This does not claim impossibility of a preparatory multi-step Reorg. -/
theorem conditional_flag_reflection_counterexample (b : Bool) :
    ∃ (Γ : BC.LftCtx) (Ω : Env) (target : BC.Env),
      Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty Γ [] Ω ∧
      BC.EnvAccess Γ Ω.toBC ⟨"r", [.deref]⟩ .immut
        (.symbolic ⟨1⟩ (.val (.bool b))) ⟨0, [.deref]⟩ ∧
      BC.DirectReorg BC.DeclCtx.empty TyVarCtx.empty.toBC Γ Ω.toBC Γ target ∧
      ¬ ∃ π, Place Γ Ω ⟨"r", [.deref]⟩ .immut (.symbolic ⟨1⟩ ⟨true, .bool b⟩) π := by
  let τ : BC.Value := .shrBorrow (some ⟨"a"⟩) (.symbolic ⟨1⟩ (.val (.bool b)))
  let out : BC.Value := if b then .ifThenElse ⟨1⟩ τ τ else .ifThenElse ⟨1⟩ τ τ
  have hlookup : (reflectedFlagEnv b).toBC.lookup 0 = some τ := by
    simp [reflectedFlagEnv, reflectedFlagBorrow, Env.toBC, Env.curFrame,
      Env.bindings, bindingsToBC, BC.Env.lookup, Value.toBC, τ]
  have hfind : (reflectedFlagEnv b).toBC.findVarPos "r" = some 0 := by
    simp [reflectedFlagEnv, reflectedFlagBorrow, Env.toBC, Env.curFrame,
      Env.bindings, bindingsToBC, BC.Env.findVarPos, List.findIdx?_cons]
  have hflag : BC.EnvAccess reflectedFlagContext (reflectedFlagEnv b).toBC
      ⟨"r", [.deref]⟩ .immut (.symbolic ⟨1⟩ (.val (.bool b))) ⟨0, [.deref]⟩ :=
    .base hfind hlookup (.derefSharedBorrow rfl rfl rfl (Or.inl rfl) (.base rfl rfl rfl)) rfl
  have htarget : BC.EnvAccess reflectedFlagContext (reflectedFlagEnv b).toBC
      ⟨"r", []⟩ .mut τ ⟨0, []⟩ :=
    .base hfind hlookup (.base rfl rfl rfl) rfl
  have hvalid : τ.AllValidLifetimes reflectedFlagContext := by
    simp [τ, BC.Value.AllValidLifetimes, BC.LftLiveOpt, BC.LftLive, reflectedFlagContext]
  have hwell : τ.WellFormed BC.DeclCtx.empty TyVarCtx.empty.toBC := by
    simp [τ]
  have hwrite : BC.EnvWrite (reflectedFlagEnv b).toBC ⟨0, []⟩ out
      ((reflectedFlagEnv b).toBC.update 0 out) :=
    .base hlookup (.base rfl rfl) rfl
  refine ⟨reflectedFlagContext, reflectedFlagEnv b, (reflectedFlagEnv b).toBC.update 0 out,
    reflectedFlag_invariant b,
    hflag, ?_, reflectedFlag_no_exact_place b⟩
  cases b with
  | false => exact .addIfThenElseFalse hflag htarget (.refl rfl) hvalid hwell hwrite rfl
  | true => exact .addIfThenElseTrue hflag htarget (.refl rfl) hvalid hwell hwrite rfl

end BorrowCheck.LLBCA

end
