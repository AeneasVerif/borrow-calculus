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
    .ifThenElse ⟨0⟩ b (.lit (some (⟨0⟩, true)) ⟨true, .bool b⟩) (.symbolic ⟨3⟩ .bool)
      (.symbolic ⟨3⟩ .bool)
  else .lit (some (⟨0⟩, true)) ⟨true, .bool b⟩

private def conditionalFixtureEnv (b wrapped : Bool) : Env := ⟨[
  .binding (.named "x") (conditionalFixtureHead b wrapped),
  .binding (.named "visible") (.lit (some (⟨1⟩, true)) ⟨false, .bool b⟩),
  .frame,
  .binding .anon (.lit (some (⟨2⟩, true)) ⟨false, .bool b⟩)]⟩

private theorem conditionalFixture_compat (b : Bool) :
    BC.Compat BC.DeclCtx.empty (.symbolic ⟨0⟩ (.val (.bool b)))
      (.symbolic ⟨3⟩ .bool) := by
  apply BC.Compat.symbolic rfl
  apply BC.Compat.symm
  exact .symbolic rfl (.symm (.literalValue rfl rfl))

private theorem conditionalFixture_read {b wrapped : Bool} {π : Path} {v : Value}
    (hr : EnvRead (conditionalFixtureEnv b wrapped) π v) :
    v = .lit (some (⟨0⟩, true)) ⟨true, .bool b⟩ ∨
      v = .lit (some (⟨1⟩, true)) ⟨false, .bool b⟩ ∨
      v = .lit (some (⟨2⟩, true)) ⟨false, .bool b⟩ ∨
      v = .ifThenElse ⟨0⟩ b (.lit (some (⟨0⟩, true)) ⟨true, .bool b⟩) (.symbolic ⟨3⟩ .bool)
      (.symbolic ⟨3⟩ .bool) := by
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
    Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty (LftCtx.ofBC BC.LftCtx.empty) []
      (conditionalFixtureEnv b wrapped) := by
  have noLoans {π : Path} {v : Value} (hr : EnvRead (conditionalFixtureEnv b wrapped) π v) :
      v.loans = [] := by
    rcases conditionalFixture_read hr with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have symbolRaw {π : Path} {s : SymbolId} {vis : Bool} {lv : Literal}
      (hr : EnvRead (conditionalFixtureEnv b wrapped) π (.lit (some (s, vis)) lv)) :
      lv.lit = .bool b := by
    rcases conditionalFixture_read hr with he | he | he | he
    · cases he; rfl
    · cases he; rfl
    · cases he; rfl
    · cases he
  have conditionBit {π : Path} {s : SymbolId} {b' : Bool} {v : Value} {τ_i_0 τ : BC.Value}
      (hr : EnvRead (conditionalFixtureEnv b wrapped) π (.ifThenElse s b' v τ_i_0 τ)) : b' = b := by
    rcases conditionalFixture_read hr with he | he | he | he
    · cases he
    · cases he
    · cases he
    · cases he; rfl
  have hhead : (conditionalFixtureHead b wrapped).WellFormed BC.DeclCtx.empty
      TyVarCtx.empty (LftCtx.ofBC BC.LftCtx.empty) ∅ := by
    cases wrapped with
    | false => trivial
    | true =>
        refine ⟨trivial, ?_, ?_⟩
        · simp
        · refine ⟨?_, pinned_refl _, by simp⟩
          simpa only [CompatType, Value.toBC, Literal.toBC] using conditionalFixture_compat b
  have hfull : Env.WellFormedAndLive BC.DeclCtx.empty TyVarCtx.empty (LftCtx.ofBC BC.LftCtx.empty)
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
      conditionalAgreement := fun hr hr' => (conditionBit hr).trans (conditionBit hr').symm
      cmbContent := fun hr => by simpa [Value.loans] using noLoans hr
      crlContent := fun hr => by simpa [Value.loans] using noLoans hr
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
    · intro π ℓ a₀ a p₀ p c hr
      simpa [Value.loans] using noLoans hr
    · intro π vis ℓ A a f fs hr
      simpa [Value.loans] using noLoans hr
    · intro π ℓ A b p₀ p c₀ c v hr
      simpa [Value.loans] using noLoans hr
    · intro π res vis ℓ a₀ b₀ b a p f fs c hr
      simpa [Value.loans] using noLoans hr
    · intro π res ℓ a₀ a b₀ b p f₀ f fs hr
      simpa [Value.loans] using noLoans hr
    · intro π vis ℓ A b₀ b f fs c hr
      simpa [Value.loans] using noLoans hr
    · intro π ℓ A b₀ b f₀ f p fs hr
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
    · intro π ℓ a₀ τ₀ a τ hr
      simpa [Value.loans] using noLoans hr
    · cases wrapped with
      | false | true =>
          simp [Env.AllValidLifetimes, conditionalFixtureEnv, Env.bindings,
            conditionalFixtureHead, Value.AllValidLifetimes]
  have noAdt {π : Path} {T : String} {n : Nat} {c : Bool}
      {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
      {ηs : List Lifetime}
      (hr : EnvRead (conditionalFixtureEnv b wrapped) π (.adt T n c αs τs vs ηs)) : False := by
    rcases conditionalFixture_read hr with he | he | he | he
    · cases he
    · cases he
    · cases he
    · cases he
  refine ⟨⟨hfull, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · unfold HiddenWf
    refine ⟨fun π T n c αs τs vs ηs hr => (noAdt hr).elim,
      ⟨fun π T n c αs τs vs ηs hr => (noAdt hr).elim,
        fun π π' T T' n n' c c' αs αs' τs τs' vs vs' ηs ηs' hr => (noAdt hr).elim, ?_⟩,
      fun x w _ => by simp [LftCtx.ofBC], ?_, ?_⟩
    · cases wrapped with
      | false | true =>
          simp [Env.consAnonList, Env.hiddenOf, conditionalFixtureEnv,
            conditionalFixtureHead, Env.bindings, Value.hiddenAdt, Value.hiddenOf, Value.retained,
            LftCtx.ofBC]
    · intro π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
      rcases conditionalFixture_read hr with he | he | he | he
      · cases he
      · cases he
      · cases he
      · cases he
    · intro v_c τ_l hv
      cases hv with
      | virtualMutLoan hr _ | resLoan hr _ | cyclicResLoan hr _ | activatedResBorrow hr _
      | mutLoan hr _ _ | cyclicMutLoan hr _ _ | resLoanResBorrow hr _ _
      | cyclicResLoanCyclicResBorrow hr _ _ =>
          rcases conditionalFixture_read hr with he | he | he | he
          · cases he
          · cases he
          · cases he
          · cases he
  · intro c hc
    simp [LftCtx.hconstraints, LftCtx.ofBC] at hc
  · rw [Env.consAnonList_nil]
    constructor
    · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c π_l vis α τ_f τs hb hl
      rcases conditionalFixture_read hb with he | he | he | he
      · cases he
      · cases he
      · cases he
      · cases he
    · intro π_l vis ℓ Α_c β₀ β τ_f τs v_c π_b β_b τ_b_0 τ_b τ_p τs' hl hb
      rcases conditionalFixture_read hl with he | he | he | he
      · cases he
      · cases he
      · cases he
      · cases he
  · intro π_b ℓ α₀ τ₀ α τ π_l vis ρ v_l hb
    rcases conditionalFixture_read hb with he | he | he | he
    · cases he
    · cases he
    · cases he
    · cases he
  · intro binder v hm he
    subst binder
    simp only [conditionalFixtureEnv, Env.bindings, List.filterMap_cons,
      List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, reduceCtorEq, false_and, false_or, true_and] at hm
    subst v
    exact .lit rfl
  · simp [Env.OuterFramesFrozen, conditionalFixtureEnv, Env.outFrames,
      Env.bindings, Value.FrozenLifetimes, Value.eraseHiddenLoanLifetimes,
      Value.eraseCyclicSets, Value.AllValidLifetimes]
  · apply Env.ClosedCycles.of_roots
    intro i v hl
    obtain ⟨binder, hm⟩ := Env.mem_bindings_of_lookup hl
    change (binder, v) ∈ (conditionalFixtureEnv b wrapped).bindings at hm
    simp only [conditionalFixtureEnv, Env.bindings, List.filterMap_cons,
      List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases wrapped with
      | false => exact .lit
      | true => exact .ifThenElse .lit
    · exact .lit
    · exact .lit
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
      .binding (.named "x") (.lit (some (⟨0⟩, true)) ⟨true, .bool b⟩),
      .binding (.named "visible") (.lit (some (⟨1⟩, true)) ⟨false, .bool b⟩),
      .frame,
      .binding .anon (.lit (some (⟨2⟩, true)) ⟨false, .bool b⟩)]⟩
    let σ : SymbolId → SymbolId := fun s => ⟨2 * s.id⟩
    let target : BC.Env := ⟨[
      ("x", if b then .ifThenElse ⟨0⟩ (.symbolic ⟨0⟩ (.val (.bool b))) (.symbolic ⟨4⟩ .bool)
        else .ifThenElse ⟨0⟩ (.symbolic ⟨4⟩ .bool) (.symbolic ⟨0⟩ (.val (.bool b)))),
      ("visible", .symbolic ⟨2⟩ .bool)]⟩
    Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty (LftCtx.ofBC BC.LftCtx.empty) [] Ω ∧
      Function.Injective σ ∧ ¬ Function.Surjective σ ∧
      (⟨2⟩ : SymbolId) ∈ Ω.symbols ∧ σ ⟨2⟩ = ⟨4⟩ ∧
      (Ω.toBCWithSymbols σ).symbols = {⟨0⟩, ⟨2⟩} ∧
      (⟨4⟩ : SymbolId) ∉ (Ω.toBCWithSymbols σ).symbols ∧
      BC.DirectReorg BC.DeclCtx.empty TyVarCtx.empty.toBC BC.LftCtx.empty
        (Ω.toBCWithSymbols σ) BC.LftCtx.empty target ∧
      ReorgSimWithSymbols BC.DeclCtx.empty TyVarCtx.empty (LftCtx.ofBC BC.LftCtx.empty)
        Ω (LftCtx.ofBC BC.LftCtx.empty) target := by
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
  have hplace (k : Capa) : Place (LftCtx.ofBC BC.LftCtx.empty) (conditionalFixtureEnv b false)
      ⟨"x", []⟩ k (.lit (some (⟨0⟩, true)) ⟨true, .bool b⟩) ⟨0, []⟩ := by
    exact .base rfl rfl (.base rfl rfl)
  have hwrite : EnvWrite (conditionalFixtureEnv b false) ⟨0, []⟩
      (.ifThenElse ⟨0⟩ b (.lit (some (⟨0⟩, true)) ⟨true, .bool b⟩) (.symbolic ⟨3⟩ .bool)
      (.symbolic ⟨3⟩ .bool))
      (conditionalFixtureEnv b true) := .base rfl (.base rfl rfl) rfl
  have hcomp : BC.Compat BC.DeclCtx.empty
      (Value.lit (some (⟨0⟩, true)) ⟨true, .bool b⟩).toBC (.symbolic ⟨3⟩ .bool) := by
    simpa only [Value.toBC, Literal.toBC] using conditionalFixture_compat b
  have hstep : DirectReorg BC.DeclCtx.empty TyVarCtx.empty (LftCtx.ofBC BC.LftCtx.empty)
      (conditionalFixtureEnv b false) (LftCtx.ofBC BC.LftCtx.empty) (conditionalFixtureEnv b true) := by
    cases b with
    | false => exact .addIfThenElseFalse (hplace .immut) rfl (hplace .mut) hcomp (.symbolic rfl) (by simp) hwrite rfl
    | true => exact .addIfThenElseTrue (hplace .immut) rfl (hplace .mut) hcomp (.symbolic rfl) (by simp) hwrite rfl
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
    | false => exact .addIfThenElseFalse (ha .immut) (ha .mut) hc (.symbolic rfl) (by simp) hbwrite rfl
    | true => exact .addIfThenElseTrue (ha .immut) (ha .mut) hc (.symbolic rfl) (by simp) hbwrite rfl
  · cases b with
    | false | true =>
        simp [conditionalFixtureEnv, conditionalFixtureHead, Env.toBCWithSymbols, Env.toBC,
          bindingsToBC, Env.curFrame, Env.bindings, Value.toBC, Literal.toBC,
          BC.Env.substSymbols, BC.Value.substSymbols, BC.Literal.Val.ty, σ', σ,
          Function.comp_def, Equiv.swap_apply_def]

/-- A conditional-root place evaluation either stops at the wrapper or
    evaluates its actual payload at the physical conditional child path. -/
theorem PlaceEval.ifThenElse_result {Γ : LftCtx} {Ω : Env}
    {π π' : Path} {s : SymbolId} {b : Bool} {v out : Value} {τ_i_0 τ : BC.Value}
    {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π (.ifThenElse s b v τ_i_0 τ) P k out π') :
    (P = [] ∧ out = .ifThenElse s b v τ_i_0 τ ∧ π' = π) ∨
      PlaceEval Γ Ω (π ++ [PathElem.ifThenElse]) v P k out π' := by
  cases h with
  | ifThenElse hv hi =>
      injection hv
      subst_vars
      exact Or.inr hi
  | base hp hv => exact Or.inl ⟨hp, hv, rfl⟩
  | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
  | enterSharedLoan hv
  | enterVirtualMutLoan hv | enterFakeMutLoan hv | cyclicMutLoan hv
  | enterVirtualBottom hv | enterActivatedResBorrow hv | cyclicResBorrow hv
  | enterReservedLoan hv | enterActivatedResLoan hv | fieldTuple hv | fieldAdt hv => cases hv

  | enterGhost hv => cases hv

end BorrowCheck.LLBCA

end
