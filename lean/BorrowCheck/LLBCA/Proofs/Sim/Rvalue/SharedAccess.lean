module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ZeroBorrowGraph

@[expose] public section

/-! # The shared-access simulation

`access_shared`: whenever BC reads a place through an immutable capability,
LLBC^α can evaluate the same place and the resulting value shared-subtypes the
BC result. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem bc_valid_get {Γ : LftCtx}
    {τs : List BC.Value} (h : BC.Values.AllValidLifetimes Γ τs)
    (i : Nat) (hi : i < τs.length) :
    BC.Value.AllValidLifetimes Γ τs[i] := by
  induction τs generalizing i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

namespace SharedAccessCounterexample

private def context : LftCtx := ⟨{⟨"a"⟩}, ∅, ∅, by simp, by simp⟩

private def borrow : Value :=
  .shrBorrow ⟨0⟩ [] ⟨"a"⟩ (.tuple [.lit .bool]) (some ⟨"a"⟩) (.tuple [.lit .bool])

private def payload : Value :=
  .ifThenElse ⟨0⟩ true (.tuple [.lit ⟨false, .bool true⟩]) (.tuple [.lit .bool])

private def loan : Value := .shrLoan true ⟨0⟩ (some ⟨"a"⟩) payload

private def env : Env :=
  ⟨[.binding (.named "r") borrow, .binding (.named "l") loan]⟩

private theorem leaf_read {v w : Value} {P : PathElems}
    (hleaf : ∀ e, v.childAt e = none) (h : Read v P w) : P = [] ∧ w = v := by
  cases P with
  | nil => exact ⟨rfl, h.det (.base rfl rfl)⟩
  | cons e P =>
      obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp h
      rw [hleaf] at hc
      cases hc

private theorem reads {π : Path} {v : Value} (hr : EnvRead env π v) :
    (π = ⟨0, []⟩ ∧ v = borrow) ∨
      (π = ⟨1, []⟩ ∧ v = loan) ∨
      (π = ⟨1, [.loan]⟩ ∧ v = payload) ∨
      (π = ⟨1, [.loan, .ifThenElse]⟩ ∧ v = .tuple [.lit ⟨false, .bool true⟩]) ∨
      (π = ⟨1, [.loan, .ifThenElse, .field 0]⟩ ∧ v = .lit ⟨false, .bool true⟩) := by
  obtain ⟨i, P⟩ := π
  cases hr with
  | base hl hi =>
      cases i with
      | zero =>
          change some borrow = _ at hl
          cases hl
          obtain ⟨hp, hv⟩ := leaf_read (by intro e; simp [borrow, Value.childAt]) hi
          change P = [] at hp
          subst P
          exact Or.inl ⟨rfl, hv⟩
      | succ i =>
          cases i with
          | succ i =>
              change ([] : List (Binder × Value))[i]?.map Prod.snd = _ at hl
              cases hl
          | zero =>
              change some loan = _ at hl
              cases hl
              cases P with
              | nil => exact Or.inr (Or.inl ⟨rfl, hi.det (.base rfl rfl)⟩)
              | cons e P =>
                  obtain ⟨c, hc, hread⟩ := Read.cons_iff.mp hi
                  cases e with
                  | loan =>
                      simp only [loan, Value.childAt, Option.some.injEq] at hc
                      subst c
                      cases P with
                      | nil => exact Or.inr (Or.inr (Or.inl ⟨rfl, hread.det (.base rfl rfl)⟩))
                      | cons e P =>
                          obtain ⟨c, hc, hread⟩ := Read.cons_iff.mp hread
                          cases e with
                          | ifThenElse =>
                              simp only [payload, Value.childAt, Option.some.injEq] at hc
                              subst c
                              cases P with
                              | nil => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hread.det (.base rfl rfl)⟩)))
                              | cons e P =>
                                  obtain ⟨c, hc, hread⟩ := Read.cons_iff.mp hread
                                  cases e with
                                  | field i =>
                                      cases i with
                                      | succ i => simp [Value.childAt] at hc
                                      | zero =>
                                          simp only [Value.childAt, List.getElem?_cons_zero, Option.some.injEq] at hc
                                          subst c
                                          obtain ⟨rfl, hv⟩ := leaf_read (by intro e; simp [Value.childAt]) hread
                                          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hv⟩)))
                                  | deref | loan | bot | cycle | var | ifThenElse => simp [Value.childAt] at hc
                          | deref | loan | bot | cycle | var | field i => simp [payload, Value.childAt] at hc
                  | deref | bot | cycle | var | field i | ifThenElse => simp [loan, Value.childAt] at hc

private theorem loan_origin {π : Path} {v : Value} {ℓ : LoanId}
    (hr : EnvRead env π v) (hid : v.loanId = some ℓ) :
    π = ⟨1, []⟩ ∧ v = loan := by
  rcases reads hr with ⟨hp, rfl⟩ | h | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
  · cases hid
  · exact h
  · cases hid
  · cases hid
  · cases hid

private theorem payload_shared :
    SharedSubtypeVT BC.DeclCtx.empty TyVarCtx.empty context payload (.tuple [.lit .bool]) := by
  apply SharedSubtypeVT.ifThenElseElim rfl
  · apply SharedSubtypeVT.tuple rfl rfl rfl
    intro i hi
    have he : i = 0 := by simpa using hi
    subst i
    exact .lit rfl rfl (.refl rfl)
  · exact .refl rfl

private theorem invariant : Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty context [] env := by
  have htuple : ∀ Α, (Value.tuple [.lit ⟨false, .bool true⟩]).WellFormed BC.DeclCtx.empty
      TyVarCtx.empty context Α := by intro Α; simp [Value.WellFormed, Values.WellFormed]
  have hpayload : ∀ Α, payload.WellFormed BC.DeclCtx.empty TyVarCtx.empty context Α := by
    intro Α
    refine ⟨htuple Α, ?_, ?_⟩
    · simp
    · simp only [CompatType, Value.toBC, Literal.toBC, BC.Literal.Val.ty, List.map_cons, List.map_nil]
      exact .refl rfl
  have hborrow : borrow.WellFormed BC.DeclCtx.empty TyVarCtx.empty context ∅ := by
    refine ⟨.refl rfl, .refl rfl, ?_, ?_⟩
    · simp
    · simp
  have hloan : loan.WellFormed BC.DeclCtx.empty TyVarCtx.empty context ∅ := ⟨by simp, hpayload _⟩
  have hfull : Env.WellFormedAndLive BC.DeclCtx.empty TyVarCtx.empty context env := by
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
      simp only [env, Env.bindings, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hborrow
      · exact hloan
    · intro π vis ℓ a₀ a f fs hr
      have hc := reads hr
      simp [borrow, loan, payload] at hc
    · intro π ℓ a₀ a p c hr
      have hc := reads hr
      simp [borrow, loan, payload] at hc
    · intro π vis ℓ a f fs hr
      have hc := reads hr
      simp [borrow, loan, payload] at hc
    · intro π ℓ b p c v hr
      have hc := reads hr
      simp [borrow, loan, payload] at hc
    · intro π res vis ℓ a₀ b₀ b a p f fs c hr
      have hc := reads hr
      simp [borrow, loan, payload] at hc
    · intro π res ℓ a₀ a b₀ b p f fs hr
      have hc := reads hr
      simp [borrow, loan, payload] at hc
    · intro π vis ℓ b₀ b f fs c hr
      have hc := reads hr
      simp [borrow, loan, payload] at hc
    · intro π ℓ b₀ b f p fs hr
      have hc := reads hr
      simp [borrow, loan, payload] at hc
    · intro π π' ℓ v v' hr hr' hi hi'
      exact (loan_origin hr' hi').1.trans (loan_origin hr hi).1.symm
    · intro π π' ℓ v v' hr hr' hi hi'
      rcases reads hr with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
      · cases hi
      · cases hi
      · cases hi
      · cases hi
      · cases hi
    · intro π ℓ P a₀ τ₀ a τ hr
      have hh := reads hr
      simp only [borrow, loan, payload, reduceCtorEq, and_false, or_false] at hh
      obtain ⟨hp, he⟩ := hh
      cases he
      exact ⟨⟨1, []⟩, ⟨1, [.loan]⟩, true, some ⟨"a"⟩, payload, payload,
        .base rfl (.base rfl rfl), .refl rfl, .base rfl rfl, payload_shared⟩
    · intro π π' s lv lv' hr hr'
      have hh := reads hr
      simp [borrow, loan, payload] at hh
    · intro π π' s lv b v τ hr hr'
      have hh := reads hr
      simp [borrow, loan, payload] at hh
    · simp [Env.AllValidLifetimes, env, Env.bindings, borrow, loan, payload,
        Value.AllValidLifetimes, Values.AllValidLifetimes, BC.Value.AllValidLifetimes,
        BC.Values.AllValidLifetimes,
        BC.LftLiveOpt, BC.LftLive, context]
  refine ⟨⟨hfull, ?_, ?_⟩, ?_, ?_⟩
  · intro binder v hm he
    subst binder
    simp [env, Env.bindings] at hm
  · simp [Env.OuterFramesFrozen, env, Env.outFrames, Env.bindings]
  · apply Env.ClosedCycles.of_roots
    intro i v hl
    obtain ⟨binder, hm⟩ := Env.mem_bindings_of_lookup hl
    change (binder, v) ∈ env.bindings at hm
    simp only [env, Env.bindings, List.filterMap_cons, List.filterMap_nil,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .shrBorrow
    · apply Value.ClosedCycles.shrLoan
      apply Value.ClosedCycles.ifThenElse
      apply Value.ClosedCycles.tuple
      intro i hi
      have he : i = 0 := by simpa using hi
      subst i
      exact .lit
  · apply Env.BorrowBound.acyclic (R := fun _ _ => False)
    · intro i v hl
      obtain ⟨binder, hm⟩ := Env.mem_bindings_of_lookup hl
      change (binder, v) ∈ env.bindings at hm
      simp only [env, Env.bindings, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [borrow, Value.BorrowBound]
      · simp [loan, payload, Value.BorrowBound, Values.BorrowBound]
    · intro a b c h
      exact h.elim
    · intro ℓ h
      exact h

private theorem conditional_no_projection {Γ : LftCtx} {Ω : Env}
    {π π' : Path} {s : SymbolId} {b : Bool} {v out : Value} {τ : BC.Value}
    {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π (.ifThenElse s b v τ) P k out π') : P = [] := by
  cases h with
  | base hp hv => exact hp
  | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
  | enterDeadMutBorrow hv | enterDeadShrBorrow hv | enterSharedLoan hv
  | enterVirtualMutLoan hv | enterFakeMutLoan hv | cyclicMutLoan hv
  | enterVirtualBottom hv | enterActivatedResBorrow hv | cyclicResBorrow hv
  | enterReservedLoan hv | enterActivatedResLoan hv | fieldTuple hv | fieldAdt hv => cases hv

private theorem no_place :
    ¬ ∃ v π, Place context env ⟨"r", [.deref, .field 0]⟩ .immut v π := by
  rintro ⟨v, π, hp⟩
  cases hp with
  | base hf hl hi =>
      change some 0 = _ at hf
      cases hf
      change some borrow = _ at hl
      cases hl
      simp only [borrow] at hi
      cases hi with
      | base hp hv => cases hp
      | derefShrBorrow hv hr hP hk hi =>
          cases hv
          obtain ⟨hπ, he⟩ := loan_origin hr rfl
          simp only [loan, Value.shrLoan.injEq, true_and] at he
          obtain ⟨rfl, rfl, he⟩ := he
          subst he
          have hbad := conditional_no_projection hi
          rw [hP] at hbad
          cases hbad
      | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv | enterSharedLoan hv
      | enterVirtualMutLoan hv | enterFakeMutLoan hv | cyclicMutLoan hv
      | enterVirtualBottom hv | enterActivatedResBorrow hv | cyclicResBorrow hv
      | enterReservedLoan hv | enterActivatedResLoan hv | fieldTuple hv | fieldAdt hv => cases hv

/-- The original access_shared hypotheses hold, but no concrete result exists:
    the shared tuple view permits a field projection that the actual unresolved
    conditional blocks. This does not refute preparatory Reorg simulation. -/
theorem full_invariant_counterexample :
    ∃ (Γ : LftCtx) (Ω : Env),
      Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty Γ [] Ω ∧
      BC.EnvAccess Γ Ω.toBC ⟨"r", [.deref, .field 0]⟩ .immut (.lit .bool) ⟨0, [.deref, .field 0]⟩ ∧
      ¬ ∃ v π, Place Γ Ω ⟨"r", [.deref, .field 0]⟩ .immut v π := by
  refine ⟨context, env, invariant, ?_, no_place⟩
  have hf : env.toBC.findVarPos "r" = some 0 := by
    simp [env, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
      BC.Env.findVarPos, List.findIdx?_cons]
  have hl : env.toBC.lookup 0 = some (.shrBorrow (some ⟨"a"⟩) (.tuple [.lit .bool])) := by
    simp [env, borrow, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
      BC.Env.lookup, Value.toBC]
  exact .base hf hl (.derefSharedBorrow rfl rfl rfl (Or.inl rfl)
    (.fieldTuple rfl rfl rfl rfl (.base rfl rfl rfl))) rfl

/-- Complete premises of the shared-subtype access kernel, including its
    well-formed source, physical origin, valid view and empty zero-reach set. -/
theorem kernel_counterexample :
    ∃ (Γ : LftCtx) (Ω : Env) (v : Value) (ρ : Path),
      Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty Γ [] Ω ∧
      SharedSubtypeVT BC.DeclCtx.empty TyVarCtx.empty Γ v (.tuple [.lit .bool]) ∧
      v.AllValidLifetimes Γ ∧
      BC.Value.AllValidLifetimes Γ (.tuple [.lit .bool]) ∧ EnvRead Ω ρ v ∧
      Env.ZeroReach Ω ∅ v ∧
      AccessFuel Γ 1 (.tuple [.lit .bool]) [.field 0] .immut (.lit .bool) [.field 0] ∧
      ¬ ∃ out π, PlaceEval Γ Ω ρ v [.field 0] .immut out π := by
  refine ⟨context, env, payload, ⟨1, [.loan]⟩, invariant, payload_shared,
    ?_, ?_, .base rfl (.shrLoan rfl rfl (.base rfl rfl)), Env.ZeroReach.empty,
    .fieldTuple rfl rfl rfl rfl (.base rfl rfl rfl), ?_⟩
  · simp [payload, Value.AllValidLifetimes, Values.AllValidLifetimes,
      BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes]
  · simp [BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes]
  · rintro ⟨out, π, hp⟩
    cases conditional_no_projection hp

end SharedAccessCounterexample

set_option maxHeartbeats 3000000 in
/-- The lexicographic measure is `(n, |Ω.loanSet| - |V|)`: `n` is the BC access
    fuel, and `V` is the set of cyclic mutable loans already jumped through by
    `PlaceProj-CyclicMutableLoan`. `Env.ZeroReach Ω V v` (see
    `Proofs/Sim/BorrowGraph/BorrowDep.lean`) says every mutable or cyclic mutable loan still
    reachable from `v` without crossing an indirection is at borrow-distance `0`
    from every identifier of `V`; `Env.BorrowDepAcyclic` then forbids revisiting
    one, so `V` strictly grows at every jump.

    Every step that leaves the access fuel unchanged extends the environment read
    path by a `.bot` or a `.loan`, neither of which `PathElems.derefCount`
    counts, so `Env.ZeroReach` survives them (`Env.ZeroReach.elem`). Every step
    that consumes fuel resets `V` to `∅`. -/
private theorem placeEval_shared_subtype_aux {Δ : TyVarCtx} :
    ∀ (n m : Nat) {Γ : LftCtx} {Ω : Env} {V : Finset LoanId}
      {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {k' : Capa}
      {τ : BC.Value} {Pi : BC.PathElems},
    Env.WellFormedAndLive D Δ Γ Ω →
    Ω.BorrowDepAcyclic → V ⊆ Ω.loanSet → Ω.loanSet.card - V.card ≤ m →
    AccessFuel Γ n σ P k τ Pi → Capa.Sim k k' → ∀ (v : Value),
    SharedSubtypeVT D Δ Γ v σ →
    ∀ (P₀ : BC.Projs), P = P₀ → ∀ (σ₀ : BC.Value), σ = σ₀ →
    ∀ (pre ρ : Path),
      Value.AllValidLifetimes Γ v → BC.Value.AllValidLifetimes Γ σ → EnvRead Ω ρ v →
      Env.ZeroReach Ω V v →
    ∃ v_a π',
      PlaceEval Γ Ω pre v P k' v_a π' ∧
      SharedSubtypeVT D Δ Γ v_a τ ∧ Value.AllValidLifetimes Γ v_a := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n decr => {
  intro m
  induction m using Nat.strong_induction_on with
  | h m decrV => {
  intro Γ Ω V σ P k k' τ Pi hwf hacyc hVsub hVcard hacc hcap v hrel P₀ hP₀ σ₀ hσ₀
  intro pre ρ hal halσ hread hzr
  subst P
  have hVempty : (∅ : Finset LoanId) ⊆ Ω.loanSet := Finset.empty_subset _
  have hCardEmpty : Ω.loanSet.card - (∅ : Finset LoanId).card ≤ Ω.loanSet.card := by
    simp
  have hwhole := hrel
  induction hrel generalizing τ Pi pre ρ P₀ with
  | resLoanDeadRight ht hd hp hf hi ih =>
      subst ht
      cases hacc with
      | base hP hτ hPi =>
          subst P₀; subst τ
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | enterReservedLoan hs hl =>
          cases hs
          cases hd with
          | empty => cases hl
          | mem hn => exact (hn hl).elim
      | derefBox hs | derefMutBorrow hs | derefSharedBorrow hs | enterMutableLoan hs
      | enterSharedLoan hs | fieldTuple hs | fieldCons hs => cases hs
  | resBorrowDeadRight ht hi ih =>
      subst ht
      cases hacc with
      | base hP hτ hPi =>
          subst P₀; subst τ
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | derefBox hs | derefMutBorrow hs | derefSharedBorrow hs | enterMutableLoan hs
      | enterSharedLoan hs | enterReservedLoan hs | fieldTuple hs | fieldCons hs => cases hs
  | resLoan hv ha hb hp hc hm hs ih =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hal.2.2.1
      have hroot := SharedReservedRoot.resLoan hnotDead hs
      rcases hroot.access halσ hacc with ⟨hP, ht⟩ |
          ⟨m', inner, Q, hm', hac, hali, hsi⟩ |
          ⟨m', inner, Q, hm', hac, hali, ho, hsi, hbound⟩
      · subst P₀; subst τ
        exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      · obtain ⟨Α, hwr⟩ := hwf.wellFormed_of_envRead hread
        have hs' := SharedSubtypeVT.trans hwf.declsWf hwr hwhole hsi
        exact decr m' hm' Ω.loanSet.card hwf hacyc hVempty hCardEmpty hac hcap _ hs'
          P₀ rfl inner rfl pre ρ hal hali hread Env.ZeroReach.empty
      · have hrc := hread.append (.resLoan rfl rfl (.base rfl rfl))
        obtain ⟨Α, hwc⟩ := hwf.wellFormed_of_envRead hrc
        have hc' := SharedSubtypeVT.trans hwf.declsWf hwc hc hsi
        obtain ⟨va, π', he, ht, hl⟩ := decr m' hm' Ω.loanSet.card hwf hacyc hVempty hCardEmpty
          hac hcap _ hc' P₀ rfl inner rfl (pre ++ [PathElem.loan]) _ hal.2.2.2.2.1 hali hrc
          Env.ZeroReach.empty
        refine ⟨va, π', .enterReservedLoan rfl ?_ he, ht, hl⟩
        cases hcap with
        | immut hk hk' => exact .inr (.inl hk')
        | deref δ hk hk' => exact .inr (.inr (.inr ⟨δ, hk', .trans (hbound δ hk) ha⟩))
  | resBorrow hv ha hb hm hf hs =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd ha).not_live hal.1
      have hroot := SharedReservedRoot.resBorrow (current := .tuple []) hnotDead hs
      rcases hroot.access halσ hacc with ⟨hP, ht⟩ |
          ⟨m', inner, Q, hm', hac, hali, hsi⟩ |
          ⟨m', inner, Q, hm', hac, hali, ho, hsi⟩
      · subst P₀; subst τ
        exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      · obtain ⟨Α, hwr⟩ := hwf.wellFormed_of_envRead hread
        have hs' := SharedSubtypeVT.trans hwf.declsWf hwr hwhole hsi
        exact decr m' hm' Ω.loanSet.card hwf hacyc hVempty hCardEmpty hac hcap _ hs'
          P₀ rfl inner rfl pre ρ hal hali hread Env.ZeroReach.empty
      · cases ho
  | cyclicResLoan hv hb hm hs =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hal.1
      obtain ⟨hP, hfinal⟩ := hs.access_usableMutLoan_base hnotDead halσ hacc.toAccess
      subst P₀
      exact ⟨_, pre, .base rfl rfl, .cyclicResLoan rfl hb hm hfinal, hal⟩
  | activatedResLoanSkip hv hi ih =>
      subst hv
      obtain ⟨va, π', he, ht, hl⟩ := ih hwf _ hσ₀ (pre ++ [PathElem.loan]) _
        hal.2.2.1 halσ (hread.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        (hzr.elem (.activatedResLoan rfl rfl (.base rfl rfl)) rfl) hacc hi
      exact ⟨va, π', .enterActivatedResLoan rfl he, ht, hl⟩
  | activatedResBorrowSkip hv hi ih =>
      subst hv
      obtain ⟨va, π', he, ht, hl⟩ := ih hwf _ hσ₀ (pre ++ [PathElem.loan]) _
        hal.2.2.1 halσ (hread.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
        (hzr.elem (.activatedResBorrow rfl rfl (.base rfl rfl)) rfl) hacc hi
      exact ⟨va, π', .enterActivatedResBorrow rfl he, ht, hl⟩
  | activatedResLoan hv ht hd hp hc hl ih =>
      subst hv; subst ht; subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst P₀; subst τ
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | enterReservedLoan hv hl hk hp hPi hi =>
          cases hv
          exact (BC.LftDead.iff_not_liveNonempty.mp hd hl).elim
      | _ => simp only [reduceCtorEq] at *
  | activatedResBorrow hv ht hl ih =>
      subst hv; subst ht; subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst P₀; subst τ
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | _ => simp only [reduceCtorEq] at *
  | @cyclicResBorrow Γ₀ source target f f' p c' view ts ℓ b₀ β β' hv ht hb hm hf hc =>
      subst hv; subst ht; subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst P₀; subst τ
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | derefMutBorrow hv hp hPi hk hi =>
          cases hv
          obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, hty, hf⟩ := hwf.crbToCrl hread
          obtain ⟨Α, hwb⟩ := hwf.wellFormed_of_envRead hread
          have hrc := hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))
          obtain ⟨Α_c, hwc⟩ := hwf.wellFormed_of_envRead hrc
          have hview := HasType.sharedView hwf.declsWf hwc hwb.2.2.2.2.1 hwb.2.2.1 hm hty
          have hview' := SharedSubtypeVT.trans hwf.declsWf hwc hview hc
          obtain ⟨va, π', he, ht, hla⟩ := decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
            hwf hacyc hVempty hCardEmpty hi hcap c hview' _ rfl _ rfl
            (π_l ++ [PathElem.loan]) _ (hwf.allLive_read hrc) halσ.2.2 hrc Env.ZeroReach.empty
          have hk' : k' = .mut ∨ k' = .immut ∨ k' = .noShrDeref ∨
              ∃ γ, k' = .deref γ ∧ BC.LftLe Γ₀ (some γ) (some b₀) := by
            cases hcap with
            | immut hk hk' => subst k'; exact Or.inr (Or.inl rfl)
            | deref γ he he' =>
                subst k; subst k'
                rcases hk with hm | hi | hn | ⟨γ', he, hle⟩
                · cases hm
                · cases hi
                · cases hn
                · cases he
                  exact Or.inr (Or.inr (Or.inr ⟨γ, rfl, .trans hle hb⟩))
          exact ⟨va, π', .cyclicResBorrow rfl hp hk' hl he, ht, hla⟩
      | _ => simp only [reduceCtorEq] at *
  | lit hv hσ hshared =>
      subst_vars
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, hwhole, hal⟩
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | @var _ _ _ name v_inner hv hσ hcontains =>
      subst_vars
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            SharedSubtypeVT.var rfl rfl hcontains, hal⟩
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | @tuple _ _ _ vs τs hv hσ hlen hcomponents ih =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            .tuple rfl rfl hlen hcomponents, hal⟩
      | @fieldTuple nInner _ targetTy _ targetTypes tupleIndex
          _ innerP _ innerPi _ hv hlookup hP hPi hinner =>
          injection hv
          subst_vars
          obtain ⟨hiTarget, hgetTarget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          have hiValue : tupleIndex < vs.length := by omega
          rw [← hgetTarget] at hinner
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hacyc hVempty hCardEmpty hinner hcap vs[tupleIndex]
              (hcomponents tupleIndex hiValue)
              _ rfl targetTypes[tupleIndex] rfl
              (pre ++ [PathElem.field tupleIndex]) _
              (Values.AllValidLifetimes.get hal tupleIndex hiValue)
              (bc_valid_get halσ tupleIndex hiTarget)
              (hread.append
                (Read.fieldTuple rfl
                  (List.getElem?_eq_getElem hiValue) rfl
                  (Read.base rfl rfl)))
              Env.ZeroReach.empty
          exact ⟨v_a, π',
            PlaceEval.fieldTuple rfl
              (List.getElem?_eq_getElem hiValue) rfl hpe,
            hrel, hal_a⟩
      | fieldCons hv hlookup hP hPi hinner =>
          simp only [reduceCtorEq] at *
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | @mutBorrow _ _ _ ℓ α₀ α β τ_p τ'_p τ'_c v_c
      hv hσ hge hc hcur _ =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            .mutBorrow rfl rfl hge hc hcur, hal⟩
      | derefMutBorrow hv hP hPi hallow hinner =>
          injection hv with e₁ e₂ e₃
          subst e₁; subst e₂; subst e₃; subst hP; subst hPi
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hacyc hVempty hCardEmpty hinner hcap v_c hcur _ rfl τ'_c rfl
              (pre ++ [PathElem.deref]) _
              hal.2.2.2 halσ.2.2
              (hread.append
                (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
              Env.ZeroReach.empty
          cases hcap with
          | immut hk hk' =>
              subst k; subst k'
              exact ⟨v_a, π', PlaceEval.derefMutBorrow rfl rfl
                (Or.inr (Or.inl rfl)) hpe, hrel, hal_a⟩
          | deref γ hk hk' =>
              subst k; subst k'
              rcases hallow with h | h | h | ⟨γ', hk, hleγ⟩
              · contradiction
              · contradiction
              · contradiction
              · injection hk with e
                subst e
                exact ⟨v_a, π',
                  PlaceEval.derefMutBorrowDerefCapa rfl rfl rfl
                    (BC.LftLe.trans hleγ hge) hpe,
                  hrel, hal_a⟩
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | @shrBorrow _ _ _ ℓ P_b α₀ τ₀ α β τ_b τ'
      hv hσ hge hshared =>
      subst hv
      subst hσ
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            .shrBorrow rfl rfl hge hshared, hal⟩
      | @derefSharedBorrow nInner source target innerTy lifetime
          ps P_inner psout Pi_inner cap
          hv hP hPi hallow hacc_inner =>
          injection hv with e₁ e₂
          subst e₁; subst e₂
          obtain ⟨π_l, π_prefix, vis_l, γ, v_l, v_prefix,
              hloan, hα₀γ, hpePrefix, hprefixRel⟩ :=
            hwf.sbToSl hread
          obtain ⟨ρ_a, hreal⟩ := hpePrefix.envRead_output
            (hloan.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          obtain ⟨_, hprefixWf⟩ := hwf.wellFormed_of_envRead hreal
          have hprefixRel' :=
            SharedSubtypeVT.trans hwf.declsWf hprefixWf hprefixRel hshared
          obtain ⟨v_a, π_out, hpe', hrel, hal_a⟩ :=
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hacyc hVempty hCardEmpty hacc_inner hcap v_prefix hprefixRel'
              P_inner rfl τ' rfl
              π_prefix ρ_a
              (hwf.allLive_read hreal) halσ.2 hreal Env.ZeroReach.empty
          obtain ⟨hallow', hpePrefix'⟩ :
              (k' = .immut ∨
                ∃ δ, k' = .deref δ ∧ BC.LftLe _ δ α₀) ∧
              PlaceEval _ Ω (π_l ++ [PathElem.loan])
                v_l P_b k' v_prefix π_prefix := by
            cases hcap with
            | immut hk hk' =>
                subst k; subst k'
                exact ⟨Or.inl rfl, hpePrefix.deref_to_immut⟩
            | deref δ hk hk' =>
                subst k; subst k'
                rcases hallow with h | ⟨δ', hk, hleδ⟩
                · contradiction
                · injection hk with e
                  subst e
                  exact ⟨Or.inr ⟨δ, rfl,
                    BC.LftLe.trans hleδ hge⟩,
                    hpePrefix.deref_mono
                      (BC.LftLe.trans hleδ hge)⟩
          rw [hP]
          exact ⟨v_a, π_out,
            PlaceEval.derefShrBorrow rfl hloan rfl hallow'
              (hpePrefix'.then hpe'),
            hrel, hal_a⟩
      | _ =>
          clear decr
          subst σ₀
          simp only [reduceCtorEq] at *
  | @shrLoan _ _ _ vis ℓ α β v_inner τ' hv hσ hinner _ =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            .shrLoan rfl rfl hinner, hal⟩
      | enterSharedLoan hv hk hP hPi hacc_inner =>
          injection hv with e₁ e₂
          subst e₁; subst e₂; subst hP; subst hPi
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hacyc hVempty hCardEmpty hacc_inner hcap v_inner hinner _ rfl τ' rfl
              (pre ++ [PathElem.loan]) _
              hal.2 halσ.2
              (hread.append
                (Read.shrLoan rfl rfl (Read.base rfl rfl)))
              Env.ZeroReach.empty
          have hk' : k' ≠ .mut := by
            intro hk
            cases hcap with
            | immut h₁ h₂ => simp [h₂] at hk
            | deref δ h₁ h₂ => simp [h₂] at hk
          exact ⟨v_a, π', PlaceEval.enterSharedLoan rfl hk' hpe,
            hrel, hal_a⟩
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | @box _ _ _ v_inner τ' hv hσ hinner _ =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, .box rfl rfl hinner, hal⟩
      | derefBox hv hP hPi hacc_inner =>
          injection hv with e
          subst e; subst hP; subst hPi
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hacyc hVempty hCardEmpty hacc_inner hcap v_inner hinner _ rfl τ' rfl
              (pre ++ [PathElem.deref]) _
              hal halσ
              (hread.append
                (Read.derefBox rfl rfl (Read.base rfl rfl)))
              Env.ZeroReach.empty
          exact ⟨v_a, π', PlaceEval.derefBox rfl rfl hpe, hrel, hal_a⟩
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | botEnter hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hwf _ hσ₀
          (pre ++ [PathElem.bot]) _ hal halσ
          (hread.append
            (Read.bot rfl rfl (Read.base rfl rfl)))
          (hzr.elem (Read.bot rfl rfl (Read.base rfl rfl)) rfl) hacc hinner
      exact ⟨v_a, π', PlaceEval.enterVirtualBottom rfl hpe, hrel, hal_a⟩
  | shrLoanLeft hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hwf _ hσ₀
          (pre ++ [PathElem.loan]) _ hal.2 halσ
          (hread.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          (hzr.elem (Read.shrLoan rfl rfl (Read.base rfl rfl)) rfl) hacc hinner
      have hk' : k' ≠ .mut := by
        intro hk
        cases hcap with
        | immut h₁ h₂ => simp [h₂] at hk
        | deref δ h₁ h₂ => simp [h₂] at hk
      exact ⟨v_a, π', PlaceEval.enterSharedLoan rfl hk' hpe,
        hrel, hal_a⟩
  | virtualMutLoanSkip hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hwf _ hσ₀
          (pre ++ [PathElem.loan]) _
          hal.2.2.1 halσ
          (hread.append
            (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
          (hzr.elem (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)) rfl)
          hacc hinner
      have hallow' : k' = .immut ∨ ∃ δ, k' = .deref δ := by
        cases hcap with
        | immut hk hk' => exact Or.inl hk'
        | deref δ hk hk' => exact Or.inr ⟨δ, hk'⟩
      exact ⟨v_a, π', PlaceEval.enterVirtualMutLoan rfl hallow' hpe,
        hrel, hal_a⟩
  | @shrLoanRight _ v_inner _ α τ' hσ hinner ih =>
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            .shrLoanRight rfl hinner, hal⟩
      | enterSharedLoan hv hk hP hPi hacc_inner =>
          injection hv with e₁ e₂
          subst e₁; subst e₂; subst hP; subst hPi
          exact decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
            hwf hacyc hVempty hCardEmpty hacc_inner hcap v_inner hinner P₀ rfl τ' rfl
            pre ρ hal halσ.2 hread Env.ZeroReach.empty
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | deadMutBorrow hv hσ hge hp hshared =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP
          subst hτ
          subst hPi
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | derefMutBorrow hv hP hPi hallow hinner =>
          injection hv with hα hτp hτc
          subst_vars
          obtain ⟨_, hsourceWf⟩ := hwf.wellFormed_of_envRead hread
          have hnone :=
            hsourceWf.deadMutBorrow_lifetime_eq_none
              hal
          subst hnone
          exact (hge.not_le_none halσ.1).elim
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | cyclicMutBorrow hv hσ hge hp hshared =>
      /- A cyclic mutable borrow is a *dead* mutable borrow that still holds
         its value, so this case mirrors `deadMutBorrow`: `Value.WellFormed`
         gives `LftDead Γ α`, `hge` pushes it down to the BC lifetime `β`, and
         the BC view is live, so BC cannot dereference it. -/
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP
          subst hτ
          subst hPi
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | derefMutBorrow hv hP hPi hallow hinner =>
          injection hv with hα hτp hτc
          subst_vars
          obtain ⟨_, hsourceWf⟩ := hwf.wellFormed_of_envRead hread
          exact (LftCtxWellFormed.not_live_of_dead
            (BC.LftDead.leDead hsourceWf.2.1 hge) halσ.1).elim
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | @cyclicMutLoan _ _ _ vis ℓ α β τ_f τ_view τ_seq hv hmem hshared =>
      /- A cyclic mutable loan stores no value: the value that belongs here is
         the content `v_c` of the matching cyclic mutable borrow, which
         `PlaceProj-CyclicMutableLoan` reaches. `Env.WellFormed.cmlToCmb` types
         `v_c` at the loan's *base* future type `τ_f`, and `subtypeSequence`
         raises that to the view `τ_view` the shared subtyping picked.

         Termination: the jump consumes no place projection and replaces the
         `SharedSubtypeVT` derivation by a fresh one, so the only measure that
         can pay for it is the BC access `hacc` — which is exactly why this proof
         inducts on `AccessFuel` rather than on `sizeOf σ`. -/
      subst hv
      subst σ₀
      obtain ⟨_, hcmlWf⟩ := hwf.wellFormed_of_envRead hread
      obtain ⟨π_b, β_b, τ_bp, τ_bc, v_c, hborrow, hty⟩ := hwf.cmlToCmb hread
      have hreadC := hborrow.append
        (Read.cyclicMutBorrow (v := Value.cyclicMutBorrow ℓ β_b τ_bp τ_bc v_c)
          rfl rfl (Read.base rfl rfl))
      have halC := hwf.allLive_read hreadC
      obtain ⟨_, hwfC⟩ := hwf.wellFormed_of_envRead hreadC
      have hviewC :=
        HasType.sharedView hwf.declsWf hwfC hcmlWf.2.2.1 hcmlWf.2.1 hmem hty
      rcases hshared.mutLoan_source_inv with
        ⟨β', σ', hσ, hcase⟩ | ⟨ρ', σ', hσ, hsub⟩ | ⟨τ_b, hσ⟩ |
        ⟨α_b, τ_p', τ_c', hσ, hdeadb⟩ | ⟨α_b, τ_b, hσ, hdeadb⟩ |
        ⟨hdeadβ, hsub⟩ | ⟨α_b, p_b, c_b, β_b, f_b, hσ, hdeadb⟩ |
        ⟨α_b, p_b, β_b, f_b, hσ, hdeadb⟩
      · -- BC sees a mutable loan: only `PlaceProj-Enter-MutableLoan` gets past it
        subst hσ
        cases hacc with
        | base hP hτ hPi =>
            subst hP
            subst hτ
            subst hPi
            exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
        | @enterMutableLoan nInner _ _ _ _ ps Pin ps' Piin capa
            hvσ hdead hP hPi hinner =>
            subst hP
            subst hPi
            injection hvσ with hβ' hσ'
            subst hβ'
            subst hσ'
            rcases hcase with hsub | hsub
            · obtain ⟨v_a, π', hpe, hrelA, halA⟩ :=
                decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅) hwf hacyc hVempty hCardEmpty hinner hcap v_c
                  (SharedSubtypeVT.trans hwf.declsWf hwfC hviewC hsub)
                  P₀ rfl _ rfl
                  (π_b ++ [PathElem.cycle]) (π_b ++ [PathElem.cycle])
                  halC halσ.2 hreadC Env.ZeroReach.empty
              exact ⟨v_a, π', .cyclicMutLoan rfl hborrow hpe, hrelA, halA⟩
            · exact decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅) hwf hacyc hVempty hCardEmpty hinner hcap _
                (.cyclicMutLoan rfl hmem
                  (hsub.mono (BC.Ctx.Le.kill_dead hdead)))
                P₀ rfl _ rfl pre ρ hal halσ.2 hread Env.ZeroReach.empty
        | _ =>
            clear decr
            simp only [reduceCtorEq] at *
      · -- BC sees a shared loan wrapped around the loan: step through it
        subst hσ
        cases hacc with
        | base hP hτ hPi =>
            subst hP
            subst hτ
            subst hPi
            exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
        | @enterSharedLoan nInner _ _ _ _ ps Pin ps' Piin capa
            hvσ hk hP hPi hinner =>
            subst hP
            subst hPi
            injection hvσ with hρ hσ'
            subst hρ
            subst hσ'
            exact decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅) hwf hacyc hVempty hCardEmpty hinner hcap _
              (.cyclicMutLoan rfl hmem hsub)
              P₀ rfl _ rfl pre ρ hal halσ.2 hread Env.ZeroReach.empty
        | _ =>
            clear decr
            simp only [reduceCtorEq] at *
      · -- a bottom type admits no projection
        subst hσ
        cases hacc with
        | base hP hτ hPi =>
            subst hP
            subst hτ
            subst hPi
            exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
        | _ =>
            clear decr
            simp only [reduceCtorEq] at *
      · -- `SharedSubtype-MutableBorrow-Dead-Right`: BC cannot dereference it
        subst hσ
        cases hacc with
        | base hP hτ hPi =>
            subst hP
            subst hτ
            subst hPi
            exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
        | derefMutBorrow hvσ hP hPi hallow hinner =>
            injection hvσ with hα' hτp hτc
            subst_vars
            exact (hdeadb.not_live halσ.1).elim
        | _ =>
            clear decr
            simp only [reduceCtorEq] at *
      · -- `SharedSubtype-SharedBorrow-Dead-Right`: likewise
        subst hσ
        cases hacc with
        | base hP hτ hPi =>
            subst hP
            subst hτ
            subst hPi
            exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
        | derefSharedBorrow hvσ hP hPi hallow hinner =>
            injection hvσ with hα' hτ'
            subst_vars
            exact (hdeadb.not_live halσ.1).elim
        | _ =>
            clear decr
            simp only [reduceCtorEq] at *
      · /- `SharedSubtype-MutableLoan-Dead-Left`: the shared view's lifetime `β`
           is dead, so the loan has already disappeared at the BC level and BC
           may project into `σ` without ever taking
           `PlaceProj-Enter-MutableLoan`. The jump is still forced on the
           LLBC^α side, and the BC access does *not* shrink — this is the step
           the *second* component of the measure pays for.

           `Env.ZeroReach` says every loan still reachable from the current value
           without crossing an indirection is at borrow-distance `0` from every
           identifier already jumped through, so `Env.BorrowDepAcyclic` forbids
           `ℓ` from being one of them (`Env.ZeroReach.not_mem`); adding it to `V`
           strictly shrinks `|Ω.loanSet| - |V|`. The hypothesis is
           re-established at the jump target by `Env.ZeroReach.jump`. -/
        have hrelC := SharedSubtypeVT.trans hwf.declsWf hwfC hviewC hsub
        have hloanId :
            (Value.cyclicMutLoan vis ℓ α τ_f τ_seq).toMutOrCyclicLoan = some ℓ :=
          rfl
        have hnotMem : ℓ ∉ V := Env.ZeroReach.not_mem hacyc hzr hloanId
        have hmemΩ : ℓ ∈ Ω.loanSet :=
          hread.loanSet_subset
            (by simpa [Value.loanSet] using
              Value.toMutOrCyclicLoan_mem_loans hloanId)
        obtain ⟨v_a, π', hpe, hrelA, halA⟩ :=
          decrV _ (lt_of_lt_of_le
              (Env.ZeroReach.card_lt hVsub hmemΩ hnotMem) hVcard)
            hwf hacyc (Env.ZeroReach.insert_subset hVsub hread hloanId)
            (le_refl _) hacc hcap v_c hrelC P₀ rfl _ rfl
            (π_b ++ [PathElem.cycle]) (π_b ++ [PathElem.cycle])
            halC halσ hreadC (Env.ZeroReach.jump hzr hborrow rfl hloanId)
        exact ⟨v_a, π', .cyclicMutLoan rfl hborrow hpe, hrelA, halA⟩
      · subst hσ
        cases hacc with
        | base hP hτ hPi =>
            subst P₀; subst τ
            exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
        | enterReservedLoan hv hl hk hp hPi hi =>
            cases hv
            exact (BC.LftDead.iff_not_liveNonempty.mp hdeadb hl).elim
        | _ => simp only [reduceCtorEq] at *
      · subst hσ
        cases hacc with
        | base hP hτ hPi =>
            subst P₀; subst τ
            exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
        | _ => simp only [reduceCtorEq] at *
  | deadShrBorrow hv hσ hge hshared =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP
          subst hτ
          subst hPi
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | derefSharedBorrow hv hP hPi hallow hinner =>
          injection hv with hα hτ
          subst_vars
          obtain ⟨_, hsourceWf⟩ := hwf.wellFormed_of_envRead hread
          have hnone :=
            hsourceWf.deadShrBorrow_lifetime_eq_none
              hal
          subst hnone
          exact (hge.not_le_none halσ.1).elim
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | mutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        (UsableSharedLifetime.not_dead
          ⟨_, hal.1, hle⟩)
      obtain ⟨hP, hfinal⟩ :=
        hshared.access_usableMutLoan_base
          hnotDead halσ hacc.toAccess
      subst P₀
      exact ⟨_, pre, .base rfl rfl,
        .mutLoan rfl hle hmem hfinal, hal⟩
  | virtualMutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        (UsableSharedLifetime.not_dead
          ⟨_, hal.1, hle⟩)
      obtain ⟨hP, hfinal⟩ :=
        hshared.access_usableMutLoan_base
          hnotDead halσ hacc.toAccess
      subst P₀
      exact ⟨_, pre, .base rfl rfl,
        .virtualMutLoan rfl hle hmem hfinal, hal⟩
  | fakeMutLoan hv hσ hle hinner ih =>
      rename_i α₀ β v_inner τ_inner
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP
          subst hτ
          subst hPi
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | @enterMutableLoan nInner source targetValue targetInner
          targetLifetime ps P ps' targetPi capa
          hv hdead hP hPi haccInner =>
          subst hP
          subst hPi
          injection hv
          subst_vars
          have hreadInner :
              EnvRead Ω (ρ ++ [PathElem.loan]) v_inner :=
            hread.append
              (Read.fakeMutLoan rfl rfl (Read.base rfl rfl))
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hacyc hVempty hCardEmpty haccInner hcap v_inner hinner
              P₀ rfl targetInner rfl
              (pre ++ [PathElem.loan])
              (ρ ++ [PathElem.loan])
              hal.2 halσ.2 hreadInner Env.ZeroReach.empty
          exact ⟨v_a, π',
            .enterFakeMutLoan rfl hpe,
            hrel, hal_a⟩
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | botBot hv hσ hcompat =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP
          subst hτ
          subst hPi
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | enterMutableLoan hv hdead hP hPi haccInner =>
          simp at hv
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | bot hσ hcompat =>
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP
          subst hτ
          subst hPi
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | mutLoanRight hσ hinner ih =>
      rename_i sourceValue α τ_inner
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP
          subst hτ
          subst hPi
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | @enterMutableLoan nInner source targetValue targetInner
          targetLifetime ps P ps' targetPi capa
          hv hdead hP hPi haccInner =>
          subst hP
          subst hPi
          injection hv
          subst_vars
          have hinnerΓ :=
            hinner.mono (BC.Ctx.Le.kill_dead hdead)
          exact decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
            hwf hacyc hVempty hCardEmpty haccInner hcap _ hinnerΓ
            P₀ rfl targetInner rfl pre ρ
            hal halσ.2 hread Env.ZeroReach.empty
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | mutBorrowDeadRight hσ hd hcompat =>
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP
          subst hτ
          subst hPi
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | derefMutBorrow hv hP hPi hallow hinner =>
          injection hv with hα hτp hτc
          subst_vars
          exact (hd.not_live halσ.1).elim
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | shrBorrowDeadRight hσ hd hcompat =>
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP
          subst hτ
          subst hPi
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | derefSharedBorrow hv hP hPi hallow hinner =>
          injection hv with hα hτ
          subst_vars
          exact (hd.not_live halσ.1).elim
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | deadMutBorrowSkip hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hwf _ hσ₀
          (pre ++ [PathElem.bot]) _
          hal.2.2.2 halσ
          (hread.append
            (Read.deadMutBorrow rfl rfl (Read.base rfl rfl)))
          (hzr.elem (Read.deadMutBorrow rfl rfl (Read.base rfl rfl)) rfl)
          hacc hinner
      have hallow : k' = .immut ∨ ∃ δ, k' = .deref δ := by
        cases hcap with
        | immut hk hk' => exact Or.inl hk'
        | deref δ hk hk' => exact Or.inr ⟨δ, hk'⟩
      exact ⟨v_a, π', .enterDeadMutBorrow rfl hallow hpe,
        hrel, hal_a⟩
  | deadShrBorrowSkip hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hwf _ hσ₀
          (pre ++ [PathElem.bot]) _
          hal.2.2 halσ
          (hread.append
            (Read.deadShrBorrow rfl rfl (Read.base rfl rfl)))
          (hzr.elem (Read.deadShrBorrow rfl rfl (Read.base rfl rfl)) rfl)
          hacc hinner
      have hallow : k' = .immut ∨ ∃ δ, k' = .deref δ := by
        cases hcap with
        | immut hk hk' => exact Or.inl hk'
        | deref δ hk hk' => exact Or.inr ⟨δ, hk'⟩
      exact ⟨v_a, π', .enterDeadShrBorrow rfl hallow hpe,
        hrel, hal_a⟩
  | fakeMutLoanSkip hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hwf _ hσ₀
          (pre ++ [PathElem.loan]) _
          hal.2 halσ
          (hread.append
            (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)))
          (hzr.elem (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)) rfl)
          hacc hinner
      exact ⟨v_a, π', .enterFakeMutLoan rfl hpe,
        hrel, hal_a⟩
  | adt hv hσ hview =>
      -- A folded ADT admits no projection in BC, so only `Access-Base` applies.
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, hwhole, hal⟩
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | @cons Γ₁ _ _ T n consFlag βs τs' τs'' vs μs
      hv hσ hlenτ hcompat hlen hcomponents ih =>
      subst hv
      subst hσ
      subst σ₀
      have hvals : Values.AllValidLifetimes Γ₁ vs := by
        cases βs with
        | none => exact hal
        | some βs => exact hal.2.2
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, hwhole, hal⟩
      | @fieldCons nInner _ _ _ _ _ _ fieldValues fieldIndex _ innerP _ innerPi _
          hv hlookup hP hPi hinner =>
          injection hv
          subst_vars
          obtain ⟨hiTarget, hgetTarget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          have hiValue : fieldIndex < vs.length := by omega
          rw [← hgetTarget] at hinner
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hacyc hVempty hCardEmpty hinner hcap vs[fieldIndex]
              (hcomponents fieldIndex hiValue)
              _ rfl fieldValues[fieldIndex] rfl
              (pre ++ [PathElem.field fieldIndex]) _
              (Values.AllValidLifetimes.get hvals fieldIndex hiValue)
              (bc_valid_get halσ fieldIndex hiTarget)
              (hread.append
                (Read.fieldAdt rfl
                  (List.getElem?_eq_getElem hiValue) rfl
                  (Read.base rfl rfl)))
              Env.ZeroReach.empty
          exact ⟨v_a, π',
            PlaceEval.fieldAdt rfl
              (List.getElem?_eq_getElem hiValue) rfl hpe,
            hrel, hal_a⟩
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | symbolicElim hv ht hs ih | symbolicSubtype hv ht hs ih =>
      subst_vars
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv
      | enterMutableLoan hv | enterSharedLoan hv | enterReservedLoan hv
      | fieldTuple hv | fieldCons hv => cases hv
  | ifThenElseTrue hv ht h₀ h₁ ih | ifThenElseFalse hv ht h₀ h₁ ih =>
      subst_vars
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv
      | enterMutableLoan hv | enterSharedLoan hv | enterReservedLoan hv
      | fieldTuple hv | fieldCons hv => cases hv
  | ifThenElseElim hv hs ht ih =>
      /- TODO(placeEval_shared_subtype_aux): SharedAccessCounterexample.kernel_counterexample
         satisfies all original premises with a physical conditional whose actual
         and alternative values have tuple[bool] shared views, and a nonempty
         field0 projection. Frozen PlaceEval cannot cross that conditional.
         full_invariant_counterexample independently exhibits a full source
         invariant and BC (*r).field0 access with no concrete Place result.
         This refutes this elimination arm, not multi-step Reorg simulation. -/
      sorry
  }
  }

theorem placeEval_shared_subtype {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {k' : Capa}
    {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P k τ Pi) (hcap : Capa.Sim k k') (v : Value)
    (hrel : SharedSubtypeVT D Δ Γ v σ)
    (P₀ : BC.Projs) (hP₀ : P = P₀)
    (σ₀ : BC.Value) (hσ₀ : σ = σ₀) :
    ∀ (pre ρ : Path),
      Value.AllValidLifetimes Γ v → BC.Value.AllValidLifetimes Γ σ → EnvRead Ω ρ v →
    ∃ v_a π',
      PlaceEval Γ Ω pre v P k' v_a π' ∧
      SharedSubtypeVT D Δ Γ v_a τ ∧ Value.AllValidLifetimes Γ v_a := by
  intro pre ρ hal halσ hread
  obtain ⟨n, hn⟩ := hacc.fuel
  exact placeEval_shared_subtype_aux n Ω.loanSet.card (V := ∅) hwf hacyc
    (Finset.empty_subset _) (by simp) hn hcap v hrel P₀ hP₀ σ₀ hσ₀
    pre ρ hal halσ hread Env.ZeroReach.empty

private theorem placeEval_shared {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P k τ Pi) (v : Value) :
    k = .immut → ∀ (pre ρ : Path), v.toBC = σ →
      Value.AllValidLifetimes Γ v → EnvRead Ω ρ v →
    ∃ v_a π',
      PlaceEval Γ Ω pre v P .immut v_a π' ∧
      SharedSubtypeVT D Δ Γ v_a τ ∧ Value.AllValidLifetimes Γ v_a := by
  intro hk pre ρ hto hal hread
  subst k
  obtain ⟨Α, hvalueWf⟩ := hwf.wellFormed_of_envRead hread
  exact placeEval_shared_subtype hwf hacyc hacc (.immut rfl rfl) v
    (hwf.sharedSubtype_refl hread hto)
    _ rfl _ rfl pre ρ hal
    (toBC_allLive (hvalueWf.weak hwf.declsWf) hal hto) hread

theorem access_shared {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {π : BC.Path}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π) :
    ∃ v π' ρ',
      Place Γ Ω p .immut v π' ∧ SharedSubtypeVT D Δ Γ v τ ∧
      EnvRead Ω ρ' v ∧ Value.AllValidLifetimes Γ v := by
  cases hacc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ := Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllValidLifetimes Γ v_bind :=
        hpr2 ▸ hwf.allLive pr (List.mem_of_getElem? hpr)
      have hto := hto_eq
      have hread : EnvRead Ω ⟨i_l, []⟩ v_bind :=
        EnvRead.base hl_l (Read.base rfl rfl)
      obtain ⟨v, π', hpe, hrel, hal_v⟩ :=
        placeEval_shared hwf hacyc hacc v_bind rfl
          ⟨i_l, []⟩ ⟨i_l, []⟩ hto hal hread
      obtain ⟨ρ', hread'⟩ := hpe.envRead_output hread
      exact ⟨v, π', ρ', Place.base hf_l hl_l hpe, hrel, hread', hal_v⟩

end BorrowCheck.LLBCA

end
