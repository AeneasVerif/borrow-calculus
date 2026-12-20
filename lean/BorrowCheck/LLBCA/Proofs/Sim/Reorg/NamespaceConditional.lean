module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitBase
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic
public import BorrowCheck.LLBCA.Proofs.RetargetLinks
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Stage7Env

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
  .binding .anon (.lit (some (⟨2⟩, true)) ⟨false, .bool b⟩)], ∅⟩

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

/-- The invariant kit of the fixture: it reads no mutable borrow, pinned mutable borrow nor
    `φ`-fold. -/
private theorem conditionalFixture_kit (b wrapped : Bool) :
    Env.SimKitH BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty [] (conditionalFixtureEnv b wrapped) := by
  refine Env.SimKitH.of_noReads (fun hr => ?_) (fun hr => ?_) (fun hr => ?_)
  · rcases conditionalFixture_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
  · rcases conditionalFixture_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
  · rcases conditionalFixture_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h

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
  have symbolRaw {π : Path} {s : SymbolicId} {vis : Bool} {lv : Literal}
      (hr : EnvRead (conditionalFixtureEnv b wrapped) π (.lit (some (s, vis)) lv)) :
      lv.lit = .bool b := by
    rcases conditionalFixture_read hr with he | he | he | he
    · cases he; rfl
    · cases he; rfl
    · cases he; rfl
    · cases he
  have conditionBit {π : Path} {s : SymbolicId} {b' : Bool} {v : Value} {τ_i_0 τ : BC.Ty}
      (hr : EnvRead (conditionalFixtureEnv b wrapped) π (.ifThenElse s b' v τ_i_0 τ)) : b' = b := by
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
        · refine ⟨?_, .refl, by simp⟩
          simpa only [CompatType, Value.toBC, Literal.toBC] using conditionalFixture_compat b
  have hh : (conditionalFixtureEnv b wrapped).hidden = [] := by
    cases wrapped with
    | false => simp [conditionalFixtureEnv, Env.hidden, Env.bindings, conditionalFixtureHead,
        Value.hidden]
    | true => simp [conditionalFixtureEnv, Env.hidden, Env.bindings, conditionalFixtureHead,
        Value.hidden]
  have hΓ : BC.LftCtx.empty.extend (conditionalFixtureEnv b wrapped).hidden [] =
      BC.LftCtx.empty := by
    rw [hh]
    exact BC.LftCtx.extend_nil_nil _
  have hfull : Env.WellFormedAndLive BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty
      (conditionalFixtureEnv b wrapped) := by
    refine {
      declsWf := ?_
      tyVarsWf := TyVarCtx.WellFormed.empty _ _
      bindingsWf := ?_
      mlToMbH := ?_
      mbToMlH := ?_
      cmlToCmbH := ?_
      cmbToCmlH := ?_
      rlToRbH := ?_
      rbToRlH := ?_
      crlToCrbH := ?_
      crbToCrlH := ?_
      loanUnique := ?_
      borrowUnique := ?_
      sbToSlH := ?_
      symbolicAgreement := fun hr hr' => (symbolRaw hr).trans (symbolRaw hr').symm
      symbolicConditionalAgreement := fun hr hr' => (conditionBit hr') ▸ symbolRaw hr
      conditionalAgreement := fun hr hr' => (conditionBit hr).trans (conditionBit hr').symm
      allLive := ?_ }
    · simp [BC.DeclCtx.WellFormed, BC.DeclCtx.empty]
    · rw [Env.hctx_of_hidden_nil hh]
      intro p hp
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
    · unfold Env.AllValidLifetimes
      simp only [Value.AllValidLifetimes.hctx_iff]
      rw [hΓ]
      cases wrapped with
      | false | true =>
          simp [conditionalFixtureEnv, Env.bindings,
            conditionalFixtureHead, Value.AllValidLifetimes]
  have hpin : Env.HiddenPinned .empty (Env.consAnonList [] (conditionalFixtureEnv b wrapped)) := by
    intro x v hm
    cases wrapped with
    | false | true =>
      simp [conditionalFixtureEnv, conditionalFixtureHead, Env.consAnonList, Env.hidden,
        Env.bindings, Value.hidden]
  have hlinks : Env.PinnedLinks .empty .empty .empty
      (Env.consAnonList [] (conditionalFixtureEnv b wrapped)) := by
    intro π_b ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr
    rcases conditionalFixture_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
  have hfks : Env.FrozenKillStepsV1 .empty .empty .empty
      (Env.consAnonList [] (conditionalFixtureEnv b wrapped)) := by
    rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, -⟩
    rcases conditionalFixture_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
  -- the fixture has no mutable borrow and no mutable loan: TU, `loans_landed`, F-OUT2, P2-K
  have hnmb : ∀ π ℓ α₀ α τ_p_0 τ_p w,
      ¬ EnvRead (conditionalFixtureEnv b wrapped) π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    intro π ℓ α₀ α τ_p_0 τ_p w hr
    rcases conditionalFixture_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
  have hnml : ∀ π vis ℓ α₀ α τ_f τs,
      ¬ EnvRead (conditionalFixtureEnv b wrapped) π (.mutLoan vis ℓ α₀ α τ_f τs) := by
    intro π vis ℓ α₀ α τ_f τs hr
    rcases conditionalFixture_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
  have hnvml : ∀ π α₀ α v τ_f τs,
      ¬ EnvRead (conditionalFixtureEnv b wrapped) π (.virtualMutLoan α₀ α v τ_f τs) := by
    intro π α₀ α v τ_f τs hr
    rcases conditionalFixture_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
  have hnrl : ∀ π res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs,
      ¬ EnvRead (conditionalFixtureEnv b wrapped) π
        (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) := by
    intro π res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs hr
    rcases conditionalFixture_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
  have hncrl : ∀ π vis ℓ Α_c β₀ β τ_f τs v_c,
      ¬ EnvRead (conditionalFixtureEnv b wrapped) π
        (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) := by
    intro π vis ℓ Α_c β₀ β τ_f τs v_c hr
    rcases conditionalFixture_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
  have hnrb : ∀ π res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f,
      ¬ EnvRead (conditionalFixtureEnv b wrapped) π (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) := by
    intro π res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f hr
    rcases conditionalFixture_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
  refine Env.SimInvariant.PreFlip.toSimH (hvf := Env.VarPayloadsFrozen.of_read fun hr => by
    rcases conditionalFixture_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h)
    (hkh := conditionalFixture_kit b wrapped)
    (hlo := (Env.SimKitP3.of_noMutBorrowLoan hnml hnvml hnrl hncrl).loansLanded.toOuter)
    (hplo := (Env.SimKitPL.of_noMutBorrow hnmb).promiseLanded.toOuter)
    (hks := Env.SimKitKS.of_noMutBorrow hnmb)
    (hfva := Env.FksViewHidUnprot_m112D.of_noMutBorrow_m114D hnmb)
    /- round m268B: `outer_unexposed` (the empty context has no member lifetime; formerly the
       builder default) -/
    (hou := Env.MembersUnexposed_m210C.of_live_frozen_m238I (by simp [BC.LftCtx.empty]))
    /- round m354A: `outer_nf_syn` (the fixture reads no loan, so it has no landing subject) -/
    (hnf := Env.OuterNFSyn_m349I.of_noLoans_m354A hnml hnvml hnrl hncrl hnrb)
    /- round m367B: `outer_mb_syn` (the fixture reads no mutable borrow) -/
    (hmb := Env.OuterMbSyn_m353I.of_noMB_m367B hnmb)
    /- round m418B: `rb_hidden_eq` (the fixture reads no reserved borrow) -/
    (hrb := by
      rw [Env.consAnonList_nil]
      exact fun π res ℓ a₀ α τ_p τs b₀ β g f hr _ => absurd hr (hnrb π res ℓ a₀ α τ_p τs b₀ β g f))
    (hpin2V := by
      rw [Env.consAnonList_nil]
      exact fun π ℓ α₀ a τ_p_0 τ_p w hr _ _ _ => absurd hr (hnmb π ℓ α₀ (some a) τ_p_0 τ_p w))
    ?_
  refine ⟨⟨hfull, ?_, ?_, fun x root hmem => by
      simp [Env.consAnonList, conditionalFixtureEnv, Env.outFrames, Env.bindings] at hmem⟩,
    ?_, ?_, ?_, hpin, hlinks, Env.frozenKillStepsHeld_zero.mpr hfks,
    fun x root Q₀ e R y c u hmem => by
      simp [Env.consAnonList, conditionalFixtureEnv, Env.outFrames, Env.bindings] at hmem,
    fun bnd v hm => by
      have hm' : (bnd, v) ∈ [(BC.Binder.named "x", conditionalFixtureHead b wrapped),
          (BC.Binder.named "visible", Value.lit (some (⟨1⟩, true)) ⟨false, .bool b⟩),
          (BC.Binder.anon, Value.lit (some (⟨2⟩, true)) ⟨false, .bool b⟩)] := hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm'
      rcases hm' with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · cases wrapped with | false | true => simp [conditionalFixtureHead, Value.AnchorsContained]
      · trivial
      · trivial,
    Env.HiddenPinned2W.ofReal (fun _ _ _ _ _ _ _ hr _ _ => by
      rcases conditionalFixture_read hr with h | h | h | h
      · cases h
      · cases h
      · cases h
      · cases h),
    Env.AnchorsAcyclicW.ofReal (Env.AnchorsAcyclic.of_hidden_nil (by
      cases wrapped with | false | true => simp [conditionalFixtureEnv, conditionalFixtureHead, Env.consAnonList, Env.hidden,
          Env.bindings, Value.hidden])),
    Env.FrozenKillSteps2W.ofReal (Env.FrozenKillStepsHeld2.of_noMutBorrow fun hr => by
      rcases conditionalFixture_read hr with h | h | h | h
      · cases h
      · cases h
      · cases h
      · cases h),
    Env.UpWf.empty (by simp [conditionalFixtureEnv, Env.consAnonList])⟩
  · intro binder v hm he
    subst binder
    simp only [conditionalFixtureEnv, Env.bindings, List.filterMap_cons,
      List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, reduceCtorEq, false_and, false_or, true_and] at hm
    subst v
    exact .lit rfl
  · simp [Env.OuterFrozen, conditionalFixtureEnv, Env.outFrames, Env.bindings]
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
  · have hh' : (Env.consAnonList [] (conditionalFixtureEnv b wrapped)).hidden = [] := hh
    refine ⟨by rw [hh']; exact List.nodup_nil, by rw [hh']; rfl,
      fun x v _ => by rw [hh']; rfl, fun binder v hm => ?_⟩
    change (binder, v) ∈ (conditionalFixtureEnv b wrapped).bindings at hm
    simp only [conditionalFixtureEnv, Env.bindings, List.filterMap_cons,
      List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases wrapped with
      | false => trivial
      | true => trivial
    · trivial
    · trivial



/-- Both conditional branches admit genuine overlapping flag/target steps.
    This regression uses visible support `{0,2}`, hidden internal ID2 with
    external image4, and a newly introduced alternative using external ID4.
    It is deliberately a concrete regression, not general-place simulation. -/
theorem conditional_overlap_namespace_regression (b : Bool) :
    let Ω : Env := ⟨[
      .binding (.named "x") (.lit (some (⟨0⟩, true)) ⟨true, .bool b⟩),
      .binding (.named "visible") (.lit (some (⟨1⟩, true)) ⟨false, .bool b⟩),
      .frame,
      .binding .anon (.lit (some (⟨2⟩, true)) ⟨false, .bool b⟩)], ∅⟩
    let σ : SymbolicId → SymbolicId := fun s => ⟨2 * s.id⟩
    let target : BC.Env := ⟨[
      ("x", if b then .ifThenElse ⟨0⟩ (.symbolic ⟨0⟩ (.val (.bool b))) (.symbolic ⟨4⟩ .bool)
        else .ifThenElse ⟨0⟩ (.symbolic ⟨4⟩ .bool) (.symbolic ⟨0⟩ (.val (.bool b)))),
      ("visible", .symbolic ⟨2⟩ .bool)]⟩
    Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty [] Ω ∧
      Function.Injective σ ∧ ¬ Function.Surjective σ ∧
      (⟨2⟩ : SymbolicId) ∈ Ω.symbolicIds ∧ σ ⟨2⟩ = ⟨4⟩ ∧
      (Ω.toBCWithSymbolicIds σ).symbolicIds = {⟨0⟩, ⟨2⟩} ∧
      (⟨4⟩ : SymbolicId) ∉ (Ω.toBCWithSymbolicIds σ).symbolicIds ∧
      BC.DirectReorg BC.DeclCtx.empty TyVarCtx.empty.toBC BC.LftCtx.empty
        (Ω.toBCWithSymbolicIds σ) BC.LftCtx.empty target ∧
      ReorgSimWithSymbolicIds BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty
        Ω BC.LftCtx.empty target := by
  dsimp only
  let σ : SymbolicId → SymbolicId := fun s => ⟨2 * s.id⟩
  let σ' : SymbolicId → SymbolicId := Equiv.swap ⟨4⟩ ⟨6⟩ ∘ σ
  have hi : Function.Injective σ := by
    intro a c he
    have he' := congrArg BC.SymbolicId.id he
    have hid : a.id = c.id := by change 2 * a.id = 2 * c.id at he'; omega
    cases a; cases c; cases hid; rfl
  have hi' : Function.Injective σ' := (Equiv.swap ⟨4⟩ ⟨6⟩).injective.comp hi
  have hns : ¬ Function.Surjective σ := by
    intro h
    obtain ⟨s, hs⟩ := h ⟨1⟩
    have he := congrArg BC.SymbolicId.id hs
    change 2 * s.id = 1 at he
    omega
  have hview : (conditionalFixtureEnv b false).toBCWithSymbolicIds σ =
      ⟨[("x", .symbolic ⟨0⟩ (.val (.bool b))), ("visible", .symbolic ⟨2⟩ .bool)]⟩ := by
    simp [conditionalFixtureEnv, conditionalFixtureHead, Env.toBCWithSymbolicIds, Env.toBC,
      bindingsToBC, Env.curFrame, Env.bindings, Value.toBC, Literal.toBC,
      BC.Env.substSymbolicIds, BC.Ty.substSymbolicIds, BC.Literal.Val.ty, σ]
  have hsymbols : ((conditionalFixtureEnv b false).toBCWithSymbolicIds σ).symbolicIds = {⟨0⟩, ⟨2⟩} := by
    rw [hview]
    simp [BC.Env.symbolicIds, BC.Ty.symbolicIds]
  have hplace (k : Capa) : Place BC.LftCtx.empty (conditionalFixtureEnv b false)
      ⟨"x", []⟩ k (.lit (some (⟨0⟩, true)) ⟨true, .bool b⟩) ⟨0, []⟩ := by
    exact .base rfl rfl (.base rfl rfl)
  have hwrite : EnvWrite (conditionalFixtureEnv b false) ⟨0, []⟩
      (.ifThenElse ⟨0⟩ b (.lit (some (⟨0⟩, true)) ⟨true, .bool b⟩) (.symbolic ⟨3⟩ .bool)
      (.symbolic ⟨3⟩ .bool))
      (conditionalFixtureEnv b true) := .base rfl (.base rfl rfl) rfl
  have hcomp : BC.Compat BC.DeclCtx.empty
      (Value.lit (some (⟨0⟩, true)) ⟨true, .bool b⟩).toBC (.symbolic ⟨3⟩ .bool) := by
    simpa only [Value.toBC, Literal.toBC] using conditionalFixture_compat b
  have hstep : DirectReorg BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty
      (conditionalFixtureEnv b false) BC.LftCtx.empty (conditionalFixtureEnv b true) := by
    cases b with
    | false =>
        exact .addIfThenElseFalse (hplace .immut) (hplace .mut) hcomp (.symbolic rfl) (by simp) hwrite rfl
    | true =>
        exact .addIfThenElseTrue (hplace .immut) (hplace .mut) hcomp (.symbolic rfl) (by simp) hwrite rfl
  have ha (k : BC.Capa) : BC.Env.PlaceProj BC.LftCtx.empty
      ((conditionalFixtureEnv b false).toBCWithSymbolicIds σ) ⟨"x", []⟩ k
      (.symbolic ⟨0⟩ (.val (.bool b))) ⟨0, []⟩ := by
    rw [hview]
    exact .base rfl rfl rfl rfl (.base rfl rfl)
  have hc : BC.Compat BC.DeclCtx.empty (.symbolic ⟨0⟩ (.val (.bool b)))
      (.symbolic ⟨4⟩ .bool) :=
    .symbolic rfl (.symm (.symbolic rfl (.symm (.literalValue rfl rfl))))
  have hbwrite :
      BC.Env.Write ((conditionalFixtureEnv b false).toBCWithSymbolicIds σ) ⟨0, []⟩
        (if b then .ifThenElse ⟨0⟩ (.symbolic ⟨0⟩ (.val (.bool b))) (.symbolic ⟨4⟩ .bool)
          else .ifThenElse ⟨0⟩ (.symbolic ⟨4⟩ .bool) (.symbolic ⟨0⟩ (.val (.bool b))))
        ⟨[("x", if b then .ifThenElse ⟨0⟩ (.symbolic ⟨0⟩ (.val (.bool b))) (.symbolic ⟨4⟩ .bool)
          else .ifThenElse ⟨0⟩ (.symbolic ⟨4⟩ .bool) (.symbolic ⟨0⟩ (.val (.bool b)))),
          ("visible", .symbolic ⟨2⟩ .bool)]⟩ := by
    rw [hview]
    exact .base rfl rfl rfl (.empty rfl)
  refine ⟨conditionalFixture_invariant b false, hi, hns, ?_, rfl,
    hsymbols, ?_, ?_, conditionalFixtureEnv b true, .single hstep,
    conditionalFixture_invariant b true, σ', hi', ?_⟩
  · simp [Env.symbolicIds, Env.bindings, Value.symbolicIds]
  · change (⟨4⟩ : SymbolicId) ∉ ((conditionalFixtureEnv b false).toBCWithSymbolicIds σ).symbolicIds
    rw [hsymbols]
    decide
  · cases b with
    | false =>
        exact .addIfThenElseFalse (ha .immut) (ha .mut) hc (.symbolic rfl) (by simp) hbwrite rfl
    | true =>
        exact .addIfThenElseTrue (ha .immut) (ha .mut) hc (.symbolic rfl) (by simp) hbwrite rfl
  · cases b with
    | false | true =>
        simp [conditionalFixtureEnv, conditionalFixtureHead, Env.toBCWithSymbolicIds, Env.toBC,
          bindingsToBC, Env.curFrame, Env.bindings, Value.toBC, Literal.toBC,
          BC.Env.substSymbolicIds, BC.Ty.substSymbolicIds, BC.Literal.Val.ty, σ', σ,
          Function.comp_def, Equiv.swap_apply_def]

/-- A conditional-root place evaluation either stops at the wrapper or
    evaluates its actual payload at the physical conditional child path. -/
theorem PlaceEval.ifThenElse_result {Γ : BC.LftCtx} {Ω : Env}
    {π π' : Path} {s : SymbolicId} {b : Bool} {v out : Value} {τ_i_0 τ : BC.Ty}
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
  | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefPinnedMutBorrow hv
  | derefShrBorrow hv | enterSharedLoan hv
  | enterVirtualMutLoan hv | enterFakeMutLoan hv | cyclicMutLoan hv
  | enterVirtualBottom hv | enterDeadMutBorrow hv | enterDeadShrBorrow hv | enterActivatedResBorrow hv | cyclicResBorrow hv
  | enterReservedLoan hv | enterActivatedResLoan hv | fieldTuple hv | fieldAdt hv
      | fieldVariants hv => cases hv

end BorrowCheck.LLBCA

end
