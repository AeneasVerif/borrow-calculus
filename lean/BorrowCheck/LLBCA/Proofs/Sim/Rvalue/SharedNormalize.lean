module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ZeroBorrowGraph

@[expose] public section

/-! # Normalizing a place to a shared borrow

`Place.normalize_sharedBorrow`: a place whose value shared-subtypes a shared
borrow can be re-evaluated to an actual shared borrow, by entering through the
loans, bottoms and dead borrows the value may be wrapped in. The
`Place.enter_output_*` lemmas are those entering steps. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem PlaceEval.then_empty {Ω : Env} {π π' π'' : Path}
    {v v' out : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π')
    (hnext : PlaceEval Γ Ω π' v' [] k out π'') :
    PlaceEval Γ Ω π v P k out π'' := by
  induction h with
  | enterReservedLoan hv hk hi ih => exact .enterReservedLoan hv hk (ih hnext)
  | enterActivatedResLoan hv hi ih => exact .enterActivatedResLoan hv (ih hnext)
  | enterActivatedResBorrow hv hi ih => exact .enterActivatedResBorrow hv (ih hnext)
  | cyclicResBorrow hv hp hc hr hi ih => exact .cyclicResBorrow hv hp hc hr (ih hnext)
  | base hP hv =>
      subst hP; subst hv
      exact hnext
  | derefBox hv hP _ ih =>
      exact PlaceEval.derefBox hv hP (ih hnext)
  | derefMutBorrow hv hP hallow _ ih =>
      exact PlaceEval.derefMutBorrow hv hP hallow (ih hnext)
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      exact PlaceEval.derefMutBorrowDerefCapa hv hP hk hle (ih hnext)
  | derefShrBorrow hv hread hPk hallow _ ih =>
      exact PlaceEval.derefShrBorrow hv hread hPk hallow (ih hnext)
  | enterDeadMutBorrow hv hallow _ ih =>
      exact PlaceEval.enterDeadMutBorrow hv hallow (ih hnext)
  | enterDeadShrBorrow hv hallow _ ih =>
      exact PlaceEval.enterDeadShrBorrow hv hallow (ih hnext)
  | enterSharedLoan hv hk _ ih =>
      exact PlaceEval.enterSharedLoan hv hk (ih hnext)
  | enterVirtualMutLoan hv hallow _ ih =>
      exact PlaceEval.enterVirtualMutLoan hv hallow (ih hnext)
  | enterFakeMutLoan hv _ ih =>
      exact PlaceEval.enterFakeMutLoan hv (ih hnext)
  | cyclicMutLoan hv hborrow _ ih =>
      exact PlaceEval.cyclicMutLoan hv hborrow (ih hnext)
  | enterVirtualBottom hv _ ih =>
      exact PlaceEval.enterVirtualBottom hv (ih hnext)
  | fieldTuple hv hlookup hP _ ih =>
      exact PlaceEval.fieldTuple hv hlookup hP (ih hnext)

  | fieldAdt hv hlookup hP _ ih =>
      exact PlaceEval.fieldAdt hv hlookup hP (ih hnext)

private theorem PlaceEval.enter_output_sharedLoan {Ω : Env} {π π' : Path}
    {v v_l : Value} {P : Projs} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (h : PlaceEval Γ Ω π v P .immut (.shrLoan vis ℓ α v_l) π') :
    PlaceEval Γ Ω π v P .immut v_l (π' ++ [PathElem.loan]) :=
  h.then_empty (PlaceEval.enterSharedLoan rfl (by decide) (PlaceEval.base rfl rfl))

theorem Place.enter_output_sharedLoan {Ω : Env} {p : BC.Place} {π : Path}
    {v_l : Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (h : Place Γ Ω p .immut (.shrLoan vis ℓ α v_l) π) :
    Place Γ Ω p .immut v_l (π ++ [PathElem.loan]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook hpe.enter_output_sharedLoan

theorem Place.enter_output_virtualBottom {Ω : Env} {p : BC.Place} {π : Path}
    {v : Value} {τ : BC.Value}
    (h : Place Γ Ω p .immut (.bot (some v) τ) π) :
    Place Γ Ω p .immut v (π ++ [PathElem.bot]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.enterVirtualBottom rfl (PlaceEval.base rfl rfl)))

theorem Place.enter_output_virtualMutLoan {Ω : Env} {p : BC.Place} {π : Path}
    {v : Value} {α_s α : Lifetime} {τ_f : BC.Value}
    {τ_s : List BC.Value}
    (h : Place Γ Ω p .immut (.virtualMutLoan α_s α v τ_f τ_s) π) :
    Place Γ Ω p .immut v (π ++ [PathElem.loan]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.enterVirtualMutLoan rfl
            (Or.inl rfl) (PlaceEval.base rfl rfl)))

theorem Place.enter_output_deadMutBorrow {Ω : Env} {p : BC.Place}
    {π : Path} {v : Value} {α : Option Lifetime}
    {τ_p τ_c : BC.Value}
    (h : Place Γ Ω p .immut
      (.deadMutBorrow α τ_p τ_c (some v)) π) :
    Place Γ Ω p .immut v (π ++ [PathElem.bot]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.enterDeadMutBorrow rfl
            (Or.inl rfl) (PlaceEval.base rfl rfl)))

theorem Place.enter_output_deadShrBorrow {Ω : Env} {p : BC.Place}
    {π : Path} {v : Value} {α : Option Lifetime} {τ : BC.Value}
    (h : Place Γ Ω p .immut
      (.deadShrBorrow α τ (some v)) π) :
    Place Γ Ω p .immut v (π ++ [PathElem.bot]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.enterDeadShrBorrow rfl
            (Or.inl rfl) (PlaceEval.base rfl rfl)))

theorem Place.enter_output_fakeMutLoan {Ω : Env} {p : BC.Place}
    {π : Path} {v : Value} {α : Option Lifetime}
    (h : Place Γ Ω p .immut (.fakeMutLoan α v) π) :
    Place Γ Ω p .immut v (π ++ [PathElem.loan]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.enterFakeMutLoan rfl
            (PlaceEval.base rfl rfl)))

theorem Place.enter_output_activatedResLoan {Ω : Env} {p : BC.Place} {π : Path}
    {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value} {v : Value}
    (h : Place Γ Ω p .immut (.activatedResLoan α τ_p τ_c β τ_f v) π) :
    Place Γ Ω p .immut v (π ++ [PathElem.loan]) := by
  cases h with
  | base hf hl hp =>
      exact .base hf hl (hp.then_empty (.enterActivatedResLoan rfl (.base rfl rfl)))

theorem Place.enter_output_activatedResBorrow {Ω : Env} {p : BC.Place} {π : Path}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {v : Value}
    (h : Place Γ Ω p .immut (.activatedResBorrow α τ_p β τ_f v) π) :
    Place Γ Ω p .immut v (π ++ [PathElem.loan]) := by
  cases h with
  | base hf hl hp =>
      exact .base hf hl (hp.then_empty (.enterActivatedResBorrow rfl (.base rfl rfl)))

/-- `PlaceProj-CyclicMutableLoan` as an output extension: place evaluation sees
    *through* a cyclic mutable loan and continues from the retained value of the
    matching cyclic mutable borrow, so the output path moves to
    `π_b ++ [cycle]`. -/
theorem Place.enter_output_cyclicMutLoan {Ω : Env} {p : BC.Place}
    {π π_b : Path} {v_c : Value} {vis : Bool} {ℓ : LoanId}
    {α β : Option Lifetime} {τ_f τ_p τ_bc : BC.Value}
    {τ_seq : List BC.Value}
    (h : Place Γ Ω p .immut (.cyclicMutLoan vis ℓ α τ_f τ_seq) π)
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ β τ_p τ_bc v_c)) :
    Place Γ Ω p .immut v_c (π_b ++ [PathElem.cycle]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.cyclicMutLoan rfl hborrow (PlaceEval.base rfl rfl)))

theorem Place.envRead {Ω : Env} {p : BC.Place} {k : Capa}
    {v : Value} {π : Path}
    (h : Place Γ Ω p k v π) :
    ∃ ρ, EnvRead Ω ρ v := by
  cases h with
  | @base i v₀ hfind hlook hpe =>
      exact hpe.envRead_output
        (EnvRead.base (π := ⟨i, []⟩) hlook (Read.base rfl rfl))

namespace SharedNormalizeCounterexample

private def context : LftCtx := ⟨{⟨"a"⟩}, ∅, ∅, by simp, by simp⟩

private def borrow : Value :=
  .shrBorrow ⟨0⟩ [] ⟨"a"⟩ (.lit .bool) (some ⟨"a"⟩) (.lit .bool)

private def conditional : Value :=
  .ifThenElse ⟨0⟩ true borrow (.shrBorrow (some ⟨"a"⟩) (.lit .bool))

private def loan : Value :=
  .shrLoan true ⟨0⟩ (some ⟨"a"⟩) (.lit ⟨false, .bool true⟩)

private def env : Env :=
  ⟨[.binding (.named "r") conditional, .binding (.named "l") loan]⟩

private theorem leaf_read {v w : Value} {P : PathElems}
    (hleaf : ∀ e, v.childAt e = none) (h : Read v P w) : P = [] ∧ w = v := by
  cases P with
  | nil => exact ⟨rfl, h.det (.base rfl rfl)⟩
  | cons e P =>
      obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp h
      rw [hleaf] at hc
      cases hc

private theorem reads {π : Path} {v : Value} (hr : EnvRead env π v) :
    (π = ⟨0, []⟩ ∧ v = conditional) ∨
      (π = ⟨0, [.ifThenElse]⟩ ∧ v = borrow) ∨
      (π = ⟨1, []⟩ ∧ v = loan) ∨
      (π = ⟨1, [.loan]⟩ ∧ v = .lit ⟨false, .bool true⟩) := by
  obtain ⟨i, P⟩ := π
  cases hr with
  | base hl hi =>
      cases i with
      | zero =>
          change some conditional = _ at hl
          cases hl
          cases P with
          | nil => exact Or.inl ⟨rfl, hi.det (.base rfl rfl)⟩
          | cons e P =>
              obtain ⟨c, hc, hread⟩ := Read.cons_iff.mp hi
              cases e with
              | ifThenElse =>
                  simp only [conditional, Value.childAt, Option.some.injEq] at hc
                  subst c
                  obtain ⟨rfl, hv⟩ := leaf_read (by intro e; simp [borrow, Value.childAt]) hread
                  exact Or.inr (Or.inl ⟨rfl, hv⟩)
              | deref | loan | bot | cycle | var | field i => simp [conditional, Value.childAt] at hc
      | succ i =>
          cases i with
          | succ i =>
              change ([] : List (Binder × Value))[i]?.map Prod.snd = _ at hl
              cases hl
          | zero =>
              change some loan = _ at hl
              cases hl
              cases P with
              | nil => exact Or.inr (Or.inr (Or.inl ⟨rfl, hi.det (.base rfl rfl)⟩))
              | cons e P =>
                  obtain ⟨c, hc, hread⟩ := Read.cons_iff.mp hi
                  cases e with
                  | loan =>
                      simp only [loan, Value.childAt, Option.some.injEq] at hc
                      subst c
                      obtain ⟨rfl, hv⟩ := leaf_read (by intro e; simp [Value.childAt]) hread
                      exact Or.inr (Or.inr (Or.inr ⟨rfl, hv⟩))
                  | deref | bot | cycle | var | field i | ifThenElse => simp [loan, Value.childAt] at hc

private theorem loan_origin {π : Path} {v : Value} {ℓ : LoanId}
    (hr : EnvRead env π v) (hid : v.loanId = some ℓ) :
    π = ⟨1, []⟩ ∧ v = loan := by
  rcases reads hr with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | h | ⟨hp, rfl⟩
  · cases hid
  · cases hid
  · exact h
  · cases hid

private theorem invariant : Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty context [] env := by
  have hborrow : borrow.WellFormed BC.DeclCtx.empty TyVarCtx.empty context ∅ := by
    refine ⟨.refl rfl, .refl rfl, ?_, ?_⟩
    · simp
    · simp
  have hconditional : conditional.WellFormed BC.DeclCtx.empty TyVarCtx.empty context ∅ := by
    refine ⟨hborrow, ?_, ?_⟩
    · simp
    · simp only [CompatType, borrow, Value.toBC]
      exact .refl rfl
  have hloan : loan.WellFormed BC.DeclCtx.empty TyVarCtx.empty context ∅ :=
    ⟨by simp, trivial⟩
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
      · exact hconditional
      · exact hloan
    · intro π vis ℓ a₀ a f fs hr
      have hh := reads hr
      simp [conditional, borrow, loan] at hh
    · intro π ℓ a₀ a p c hr
      have hh := reads hr
      simp [conditional, borrow, loan] at hh
    · intro π vis ℓ a f fs hr
      have hh := reads hr
      simp [conditional, borrow, loan] at hh
    · intro π ℓ b p c v hr
      have hh := reads hr
      simp [conditional, borrow, loan] at hh
    · intro π res vis ℓ a₀ b₀ b a p f fs c hr
      have hh := reads hr
      simp [conditional, borrow, loan] at hh
    · intro π res ℓ a₀ a b₀ b p f fs hr
      have hh := reads hr
      simp [conditional, borrow, loan] at hh
    · intro π vis ℓ b₀ b f fs c hr
      have hh := reads hr
      simp [conditional, borrow, loan] at hh
    · intro π ℓ b₀ b f p fs hr
      have hh := reads hr
      simp [conditional, borrow, loan] at hh
    · intro π π' ℓ v v' hr hr' hi hi'
      exact (loan_origin hr' hi').1.trans (loan_origin hr hi).1.symm
    · intro π π' ℓ v v' hr hr' hi hi'
      rcases reads hr with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
      · cases hi
      · cases hi
      · cases hi
      · cases hi
    · intro π ℓ P a₀ τ₀ a τ hr
      have hh := reads hr
      simp only [conditional, borrow, loan, reduceCtorEq, and_false, false_or, or_false] at hh
      obtain ⟨hp, he⟩ := hh
      cases he
      refine ⟨⟨1, []⟩, ⟨1, [.loan]⟩, true, some ⟨"a"⟩,
        .lit ⟨false, .bool true⟩, .lit ⟨false, .bool true⟩,
        .base rfl (.base rfl rfl), .refl rfl, .base rfl rfl, ?_⟩
      exact .lit rfl rfl (.refl rfl)
    · intro π π' s lv lv' hr hr'
      have hh := reads hr
      simp [conditional, borrow, loan] at hh
    · intro π π' s lv b v τ hr hr'
      have hh := reads hr
      simp [conditional, borrow, loan] at hh
    · simp [Env.AllValidLifetimes, env, Env.bindings, conditional, borrow, loan,
        Value.AllValidLifetimes, BC.Value.AllValidLifetimes, BC.LftLiveOpt, BC.LftLive, context]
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
    · exact .ifThenElse .shrBorrow
    · exact .shrLoan .lit
  · apply Env.BorrowBound.acyclic (R := fun _ _ => False)
    · intro i v hl
      obtain ⟨binder, hm⟩ := Env.mem_bindings_of_lookup hl
      change (binder, v) ∈ env.bindings at hm
      simp only [env, Env.bindings, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [conditional, borrow, Value.BorrowBound]
      · trivial
    · intro a b c h
      exact h.elim
    · intro ℓ h
      exact h

private theorem conditional_result {Γ : LftCtx} {Ω : Env} {π π' : Path}
    {s : SymbolId} {b : Bool} {v out : Value} {τ : BC.Value} {P : Projs} {k : Capa}
    (hp : PlaceEval Γ Ω π (.ifThenElse s b v τ) P k out π') :
    out = .ifThenElse s b v τ := by
  cases hp with
  | base hP hv => exact hv
  | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
  | enterDeadMutBorrow hv | enterDeadShrBorrow hv | enterSharedLoan hv
  | enterVirtualMutLoan hv | enterFakeMutLoan hv | cyclicMutLoan hv
  | enterVirtualBottom hv | enterActivatedResBorrow hv | cyclicResBorrow hv
  | enterReservedLoan hv | enterActivatedResLoan hv | fieldTuple hv | fieldAdt hv => cases hv

/-- The original normalization premises, strengthened to the full source
    invariant, hold while no actual shared borrow can be returned at the same
    place. This is independent of the nonempty-projection access counterexample. -/
theorem full_invariant_counterexample :
    ∃ (Γ : LftCtx) (Ω : Env) (v : Value),
      Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty Γ [] Ω ∧
      Place Γ Ω ⟨"r", []⟩ .immut v ⟨0, []⟩ ∧
      SharedSubtypeVT BC.DeclCtx.empty TyVarCtx.empty Γ v (.shrBorrow (some ⟨"a"⟩) (.lit .bool)) ∧
      v.AllValidLifetimes Γ ∧ BC.LftLive Γ ⟨"a"⟩ ∧ Env.ZeroReach Ω ∅ v ∧
      ¬ ∃ ℓ P α₀ τ₀ α τ_b π_b,
        Place Γ Ω ⟨"r", []⟩ .immut (.shrBorrow ℓ P α₀ τ₀ α τ_b) π_b := by
  refine ⟨context, env, conditional, invariant, .base rfl rfl (.base rfl rfl), ?_,
    ?_, ?_, Env.ZeroReach.empty, ?_⟩
  · apply SharedSubtypeVT.ifThenElseElim rfl
    · exact .shrBorrow rfl rfl (.refl rfl) (.refl rfl)
    · exact .refl rfl
  · simp [conditional, borrow, Value.AllValidLifetimes, BC.Value.AllValidLifetimes,
      BC.LftLiveOpt, BC.LftLive, context]
  · simp [BC.LftLive, context]
  · rintro ⟨ℓ, P, α₀, τ₀, α, τ_b, π_b, hp⟩
    cases hp with
    | base hf hl hi =>
        change some 0 = _ at hf
        cases hf
        change some conditional = _ at hl
        cases hl
        cases conditional_result hi

end SharedNormalizeCounterexample

/-- The measure is `|Ω.loanSet| - |V|`, as in the auxiliary induction behind
    `placeEval_shared_subtype` (see `Proofs/Sim/Rvalue/SharedAccess.lean`);
    this judgement has no BC access to shrink, so it is the *only* component.
    Each `PlaceProj-CyclicMutableLoan` jump adds the loan's identifier to `V`,
    and `Env.BorrowDepAcyclic` forbids revisiting one. -/
private theorem Place.normalize_sharedBorrow_aux {Δ : TyVarCtx} :
    ∀ (m : Nat) {Γ : LftCtx} {Ω : Env} {V : Finset LoanId} {p : BC.Place}
      {v : Value} {π : Path} {β : Lifetime} {τ : BC.Value},
    Env.WellFormedAndLive D Δ Γ Ω →
    Ω.BorrowDepAcyclic → V ⊆ Ω.loanSet → Ω.loanSet.card - V.card ≤ m →
    Place Γ Ω p .immut v π →
    SharedSubtypeVT D Δ Γ v (.shrBorrow β τ) →
    Value.AllValidLifetimes Γ v → BC.LftLive Γ β →
    Env.ZeroReach Ω V v →
    ∃ ℓ P α₀ τ₀ α τ_b π_b ρ_b π_l π_a vis γ v_l v_a,
      Place Γ Ω p .immut (.shrBorrow ℓ P α₀ τ₀ α τ_b) π_b ∧
      BC.SharedSubtype D Δ.toBC Γ τ₀ τ ∧
      BC.LftGe Γ (some α₀) (some β) ∧
      EnvRead Ω ρ_b (.shrBorrow ℓ P α₀ τ₀ α τ_b) ∧
      EnvRead Ω π_l (.shrLoan vis ℓ γ v_l) ∧
      BC.LftGe Γ γ β ∧
      PlaceEval Γ Ω (π_l ++ [PathElem.loan])
        v_l P (.deref β) v_a π_a ∧
      SharedSubtypeVT D Δ Γ v_a τ := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m decrV =>
  intro Γ Ω V p v π β τ hwf hacyc hVsub hVcard hpl hrel hal hβlive hzr
  generalize htarget : BC.Value.shrBorrow β τ = target at hrel
  induction hrel generalizing p π with
  | resLoan hv ha hb hp hc hm hs ih =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hal.2.2.1
      rw [← htarget] at hs
      exact (hs.resLoan_future_not_liveShrBorrow hnotDead hβlive).elim
  | resBorrow hv ha hb hm hf hs =>
      have he := hs.toShape
      rw [← htarget] at he
      simp only [BC.Value.shape] at he
      cases he
  | cyclicResLoan hv hb hm hs =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hal.1
      rw [← htarget] at hs
      exact (hs.usableMutLoan_not_liveShrBorrow hnotDead hβlive).elim
  | cyclicResBorrow hv ht hb hm hf hc | activatedResLoan hv ht hd hp hc hl ih
  | activatedResBorrow hv ht hb ih =>
      have he := htarget.trans ht
      cases he
  | activatedResLoanSkip hv hi ih =>
      subst hv
      exact ih hwf hpl.enter_output_activatedResLoan hal.2.2.1 hβlive
        (hzr.elem (.activatedResLoan rfl rfl (.base rfl rfl)) rfl) htarget
  | activatedResBorrowSkip hv hi ih =>
      subst hv
      exact ih hwf hpl.enter_output_activatedResBorrow hal.2.2.1 hβlive
        (hzr.elem (.activatedResBorrow rfl rfl (.base rfl rfl)) rfl) htarget
  | @shrBorrow _ _ _ ℓ P α₀ τ₀ α targetα τ_b τ'
      hv hτ hge hinner =>
      subst hv
      injection (htarget.trans hτ)
      subst_vars
      obtain ⟨ρ_b, hread_b⟩ := hpl.envRead
      obtain ⟨π_l, π_a, vis, γ, v_l, v_a, hEl,
          hα₀γ, hpe, hrel_a⟩ := hwf.sbToSl hread_b
      obtain ⟨ρ_a, hread_a⟩ := hpe.envRead_output
        (hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
      obtain ⟨_, hwf_a⟩ := hwf.wellFormed_of_envRead hread_a
      have hrel_a' :=
        SharedSubtypeVT.trans hwf.declsWf hwf_a
          hrel_a hinner
      exact ⟨ℓ, P, α₀, τ₀, α, τ_b, π, ρ_b, π_l, π_a,
        vis, γ, v_l, v_a, hpl, hinner, hge, hread_b, hEl,
        BC.LftLe.trans hge hα₀γ, hpe.deref_mono hge, hrel_a'⟩
  | botEnter hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_virtualBottom hal hβlive
        (hzr.elem (Read.bot rfl rfl (Read.base rfl rfl)) rfl) htarget
  | shrLoanLeft hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_sharedLoan hal.2 hβlive
        (hzr.elem (Read.shrLoan rfl rfl (Read.base rfl rfl)) rfl) htarget
  | deadMutBorrowSkip hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_deadMutBorrow
        hal.2.2.2 hβlive
        (hzr.elem (Read.deadMutBorrow rfl rfl (Read.base rfl rfl)) rfl) htarget
  | deadShrBorrowSkip hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_deadShrBorrow
        hal.2.2 hβlive
        (hzr.elem (Read.deadShrBorrow rfl rfl (Read.base rfl rfl)) rfl) htarget
  | virtualMutLoanSkip hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_virtualMutLoan
        hal.2.2.1 hβlive
        (hzr.elem (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)) rfl) htarget
  | fakeMutLoanSkip hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_fakeMutLoan hal.2 hβlive
        (hzr.elem (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)) rfl) htarget
  | deadShrBorrow hv hτ hge hshared =>
      subst hv
      injection (htarget.trans hτ)
      subst_vars
      obtain ⟨ρ_b, hread_b⟩ := hpl.envRead
      obtain ⟨_, hsourceWf⟩ := hwf.wellFormed_of_envRead hread_b
      have hnone :=
        hsourceWf.deadShrBorrow_lifetime_eq_none hal
      subst hnone
      exact (hge.not_le_none hβlive).elim
  | mutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        UsableSharedLifetime.not_dead
          ⟨_, hal.1, hle⟩
      rw [← htarget] at hshared
      exact (hshared.usableMutLoan_not_liveShrBorrow
        hnotDead hβlive).elim
  | virtualMutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        UsableSharedLifetime.not_dead
          ⟨_, hal.1, hle⟩
      rw [← htarget] at hshared
      exact (hshared.usableMutLoan_not_liveShrBorrow
        hnotDead hβlive).elim
  | shrBorrowDeadRight hτ hd hcompat =>
      injection (htarget.trans hτ)
      subst_vars
      exact absurd hβlive hd.not_live
  | @cyclicMutLoan _ _ _ vis ℓ α β_v τ_f τ_view τ_seq hv hmem hshared =>
      /- Five of the six `BC.SharedSubtype` shapes that can present a cyclic
         mutable loan as `shrBorrow (some β) τ` are impossible; the sixth,
         `SharedSubtype-MutableLoan-Dead-Left`, forces the
         `PlaceProj-CyclicMutableLoan` jump and there is no measure that pays
         for it here (this judgement has no BC access to shrink). -/
      subst hv
      rcases hshared.mutLoan_source_inv with
        ⟨_, _, hσ, _⟩ | ⟨_, _, hσ, _⟩ | ⟨_, hσ⟩ |
        ⟨_, _, _, hσ, _⟩ | ⟨_, _, hσ, hdeadb⟩ | ⟨hdeadβ, hsub⟩ |
        ⟨_, _, _, _, _, hσ, _⟩ | ⟨_, _, _, _, hσ, _⟩
      · exact absurd (htarget.trans hσ) (by simp)
      · exact absurd (htarget.trans hσ) (by simp)
      · exact absurd (htarget.trans hσ) (by simp)
      · exact absurd (htarget.trans hσ) (by simp)
      · injection (htarget.trans hσ) with hα hτ
        subst hα
        exact absurd hβlive hdeadb.not_live
      · /- `SharedSubtype-MutableLoan-Dead-Left`: the loan is transparent at the
           BC level, so the `PlaceProj-CyclicMutableLoan` jump is forced with
           nothing consumed on the BC side. `Env.ZeroReach` plus
           `Env.BorrowDepAcyclic` pay for it: `ℓ` cannot already be in `V`, so
           `|Ω.loanSet| - |V|` strictly decreases. -/
        have hloanId :
            (Value.cyclicMutLoan vis ℓ α τ_f τ_seq).toMutOrCyclicLoan = some ℓ :=
          rfl
        obtain ⟨ρ_l, hread_l⟩ := hpl.envRead
        obtain ⟨_, hcmlWf⟩ := hwf.wellFormed_of_envRead hread_l
        obtain ⟨π_b, β_b, τ_bp, τ_bc, v_c, hborrow, hty⟩ :=
          hwf.cmlToCmb hread_l
        have hreadC := hborrow.append
          (Read.cyclicMutBorrow (v := Value.cyclicMutBorrow ℓ β_b τ_bp τ_bc v_c)
            rfl rfl (Read.base rfl rfl))
        have halC := hwf.allLive_read hreadC
        obtain ⟨_, hwfC⟩ := hwf.wellFormed_of_envRead hreadC
        have hviewC :=
          HasType.sharedView hwf.declsWf hwfC hcmlWf.2.2.1 hcmlWf.2.1 hmem hty
        have hrelC := SharedSubtypeVT.trans hwf.declsWf hwfC hviewC hsub
        have hnotMem : ℓ ∉ V := Env.ZeroReach.not_mem hacyc hzr hloanId
        have hmemΩ : ℓ ∈ Ω.loanSet :=
          hread_l.loanSet_subset
            (by simpa [Value.loanSet] using
              Value.toMutOrCyclicLoan_mem_loans hloanId)
        exact decrV _ (lt_of_lt_of_le
            (Env.ZeroReach.card_lt hVsub hmemΩ hnotMem) hVcard)
          hwf hacyc (Env.ZeroReach.insert_subset hVsub hread_l hloanId)
          (le_refl _) (hpl.enter_output_cyclicMutLoan hborrow)
          (htarget ▸ hrelC) halC hβlive
          (Env.ZeroReach.jump hzr hborrow rfl hloanId)
      · exact absurd (htarget.trans hσ) (by simp)
      · exact absurd (htarget.trans hσ) (by simp)
  | symbolicElim hv ht hs ih | symbolicSubtype hv ht hs ih
  | ifThenElseTrue hv ht hs ht' ih | ifThenElseFalse hv ht hs ht' ih =>
      cases htarget.trans ht
  | ifThenElseElim hv hs ht ih =>
      /- TODO(Place.normalize_sharedBorrow_aux):
         SharedNormalizeCounterexample.full_invariant_counterexample satisfies
         every original premise, even the full source simulation invariant:
         an empty-projection place returns a conditional containing a live
         shared borrow, and both alternatives have the required shared view.
         Frozen PlaceEval cannot enter that conditional to return any actual
         shared borrow. This refutes direct normalization, not multistep Reorg. -/
      sorry
  | _ =>
      clear decrV
      grind [BC.Literal.Val.toType]

theorem Place.normalize_sharedBorrow {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {v : Value} {π : Path} {β : Lifetime} {τ : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hpl : Place Γ Ω p .immut v π)
    (hrel : SharedSubtypeVT D Δ Γ v (.shrBorrow β τ))
    (hal : Value.AllValidLifetimes Γ v) (hβlive : BC.LftLive Γ β) :
    ∃ ℓ P α₀ τ₀ α τ_b π_b ρ_b π_l π_a vis γ v_l v_a,
      Place Γ Ω p .immut (.shrBorrow ℓ P α₀ τ₀ α τ_b) π_b ∧
      BC.SharedSubtype D Δ.toBC Γ τ₀ τ ∧
      BC.LftGe Γ (some α₀) (some β) ∧
      EnvRead Ω ρ_b (.shrBorrow ℓ P α₀ τ₀ α τ_b) ∧
      EnvRead Ω π_l (.shrLoan vis ℓ γ v_l) ∧
      BC.LftGe Γ γ β ∧
      PlaceEval Γ Ω (π_l ++ [PathElem.loan])
        v_l P (.deref β) v_a π_a ∧
      SharedSubtypeVT D Δ Γ v_a τ :=
  Place.normalize_sharedBorrow_aux Ω.loanSet.card (V := ∅) hwf hacyc
    (Finset.empty_subset _) (by simp) hpl hrel hal hβlive Env.ZeroReach.empty

end BorrowCheck.LLBCA

end
