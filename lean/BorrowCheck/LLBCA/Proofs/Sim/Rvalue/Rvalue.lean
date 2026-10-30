module

public import BorrowCheck.LLBCA.Proofs.LftSubstId
public import BorrowCheck.LLBCA.Proofs.Sim.Core.RvalueNamespace
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessB
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.ShcClose
public import BorrowCheck.LLBCA.Proofs.Sim.Core.Monotonicity
public import BorrowCheck.LLBCA.Proofs.Sim.Operand
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedNormalize
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.MutBorrowReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.ReservedBorrowReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.HiddenWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.EnlargeWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.HiddenWrapWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWriteWalk
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.BorrowGraphCut
public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.LLBCA.Proofs.Sim.Core.NamespacePermutation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.BC.Proofs.SigWellFormed
public import BorrowCheck.BC.Proofs.FreshBelowExtend
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodySubst

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftGe)

/-- Proof-side literal type notation, including transparent singleton views. -/
abbrev Literal.toType (lv : Literal) : BC.Value := .lit lv.toBC

theorem Literal.toType_eq_toBC (lv : Literal) :
    lv.toType = (Value.lit none lv).toBC := by
  simp only [Literal.toType, Value.toBC]

/-- The value held at the head of a simulation environment is well formed at
    `Α = ∅` and `allowDead = false`, and all its lifetimes are live in the
    *same* `Γ`, so it can never be a mutable loan hidden from the BC view;
    WF-CYCLE — the head is read at the `cycle`-free path `⟨0, []⟩` — rules out a
    hidden *cyclic* mutable loan, whose optional lifetime escapes the dead/live
    clash; and a hidden **shared** loan is refuted outright, since at
    `allowDead = false` its justification needs an enclosing visible shared loan
    recorded in `Α`, and `Α = ∅` here. -/
theorem Env.SimInvariant.head_hiddenMutLoan_elim {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [v] Ω)
    (hhidden : v.HiddenMutLoan τ ∨ v.HiddenCyclicMutLoan τ ∨
      v.HiddenShrLoan τ) :
    False := by
  have hwf : v.WellFormed D Δ Γ ∅ :=
    hinv.core.wellFormedAndLive.bindingsWf (.anon, v)
      (by simp [Env.consAnonList, Env.consAnon])
  have hal : Value.AllValidLifetimes Γ v :=
    hinv.core.wellFormedAndLive.allLive (.anon, v)
      (by simp [Env.consAnonList, Env.consAnon])
  rcases hhidden with hmut | hcyc | hshr
  · exact hiddenLoan_absurd (Ω := Env.consAnonList [v] Ω) (π := ⟨0, []⟩)
      hinv.closedCycles (by simp)
      (EnvRead.base rfl (.base rfl rfl)) hwf hal (Or.inl hmut)
  · exact hiddenLoan_absurd (Ω := Env.consAnonList [v] Ω) (π := ⟨0, []⟩)
      hinv.closedCycles (by simp)
      (EnvRead.base rfl (.base rfl rfl)) hwf hal (Or.inr hcyc)
  · obtain ⟨ℓ, α, w, rfl, -⟩ := hshr
    simp only [Value.WellFormed] at hwf
    rcases hwf.1 trivial with ⟨hmode, -⟩ | ⟨γ, hγ, -⟩
    · exact Bool.false_ne_true hmode
    · simp at hγ

/-- A plain literal BC view retains an untagged or hidden-tagged runtime payload.
    §2.4: the hidden-shared-loan disjunct is forced — `toBC`'s hidden-SL case
    erases the wrapper, so a literal's LLBCα witness may be a stack of hidden
    shared loans around it. -/
theorem toBC_lit_inv {v : Value} {τ_lit : BC.Literal.Ty}
    (h : v.toBC = .lit τ_lit) :
    (∃ q, ∃ lv : Literal, v = .lit q lv ∧ lv.toType = .lit τ_lit) ∨
    v.HiddenMutLoan (.lit τ_lit) ∨
    v.HiddenCyclicMutLoan (.lit τ_lit) ∨
    v.HiddenShrLoan (.lit τ_lit) ∨ v.ReservedImage (.lit τ_lit) ∨
    (∃ f τs τ_fn_0, v = .fnPtr f τs (.lit τ_lit) τ_fn_0) ∨ v.GhostImage (.lit τ_lit) := by
  apply Value.toBC_cases h
  case ghost =>
      intro inner ηs hv hi
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨inner, ηs, hv, hi⟩)))))
  case fnPtr =>
      intro f τs τ_fn τ_fn_0 hv hτ
      subst hτ
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨f, τs, τ_fn_0, hv⟩)))))
  case litUntagged =>
      intro lv hv hτ
      exact Or.inl ⟨none, lv, hv, hτ.symm⟩
  case litHidden =>
      intro s lv hv hτ
      exact Or.inl ⟨some (s, false), lv, hv, hτ.symm⟩
  case mutLoanHidden =>
      intros
      rename_i hv hτ
      exact Or.inr (Or.inl ⟨_, _, _, _, _, hv, hτ.symm⟩)
  case cyclicMutLoanHidden =>
      intros
      rename_i hv hτ
      exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, hv, hτ.symm⟩))
  case shrLoanHidden =>
      intros
      rename_i hv hto hτ
      subst hτ
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, hv, hto⟩)))
  case cyclicResLoanHidden | resLoanHidden =>
      intros
      rename_i hv ht
      subst hv
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      exact ⟨by simpa only [Value.toBC] using ht.symm, trivial⟩
  case resLoanReserved | resLoanVisible | resBorrowReserved | resBorrowMutable | activatedResLoan
      | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
      intros
      simp only [reduceCtorEq] at *
  case var | tuple | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
      | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
      | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot
      | litVisible | ifThenElseTrue | ifThenElseFalse =>
      intros
      simp only [reduceCtorEq] at *

/-- A value read at a `cycle`-free path of a well-formed environment whose BC image is a literal
    type is, under its ghost holders, a literal: a hidden mutable or cyclic mutable loan, a
    hidden shared loan at the root of the read, a reserved image or a foreign function pointer
    is excluded exactly as for a held head, one `loan` projection deeper per ghost holder. -/
private theorem read_lit_unghost {Δ : TyVarCtx} {Γ : LftCtx} {E : Env} {τ : BC.Literal.Ty}
    (hclosed : E.ClosedCycles) :
    ∀ (x : Value) (pos : Nat) (Q : PathElems), EnvRead E ⟨pos, Q⟩ x → PathElem.cycle ∉ Q →
      x.WellFormed D Δ Γ ∅ → x.AllValidLifetimes Γ → x.toBC = .lit τ →
      ∃ q lv, x.unghost = .lit q lv ∧ lv.toType = .lit τ
  | x, pos, Q, hr, hnc, hw, hl, hto => by
      rcases toBC_lit_inv hto with ⟨q, lv, rfl, hty⟩ | hm | hc | hs | hres |
        ⟨f, τs, τ_fn_0, rfl⟩ | ⟨w, ηs, rfl, hi⟩
      · exact ⟨q, lv, rfl, hty⟩
      · exact (hiddenLoan_absurd hclosed hnc hr hw hl (Or.inl hm)).elim
      · exact (hiddenLoan_absurd hclosed hnc hr hw hl (Or.inr hc)).elim
      · obtain ⟨ℓ, α, w, rfl, -⟩ := hs
        simp only [Value.WellFormed] at hw
        rcases hw.1 trivial with ⟨hmode, -⟩ | ⟨γ, hγ, -⟩
        · exact (Bool.false_ne_true hmode).elim
        · simp at hγ
      · exact (hres.not_plain hw hl trivial).elim
      · exact (Value.WellFormed.visibleFnPtr_foreign_absurd hw rfl).elim
      · have hr' : EnvRead E ⟨pos, Q ++ [PathElem.loan]⟩ w :=
          hr.append (.ghost rfl rfl (.base rfl rfl))
        have hnc' : PathElem.cycle ∉ Q ++ [PathElem.loan] := by simp [hnc]
        obtain ⟨q, lv, hu, hty⟩ := read_lit_unghost hclosed w pos (Q ++ [PathElem.loan]) hr' hnc'
          (by simpa only [Value.WellFormed] using hw)
          (by simpa only [Value.AllValidLifetimes] using hl) hi
        refine ⟨q, lv, ?_, hty⟩
        rw [Value.unghost_ghost_of_scalar (by rw [hu]; exact trivial), hu]
termination_by x => sizeOf x
decreasing_by
  all_goals
    subst_vars
    simp only [Value.ghost.sizeOf_spec]
    omega

/-- The head of a held operand whose BC image is a literal type is, under its ghost holders, a
    literal (Op-Move and Op-Copy push `unghost(v)`, so an operand result is then that literal,
    `EvalOp.unghost`). -/
theorem Env.SimInvariant.head_lit_inv {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Literal.Ty}
    (h : Env.SimInvariant D Δ Γ [v] Ω) (hto : v.toBC = .lit τ) :
    ∃ q lv, v.unghost = .lit q lv ∧ lv.toType = .lit τ := by
  have hw := h.core.wellFormedAndLive.bindingsWf (.anon, v)
    (by simp [Env.consAnonList, Env.consAnon])
  have hl := h.core.wellFormedAndLive.allLive (.anon, v)
    (by simp [Env.consAnonList, Env.consAnon])
  exact read_lit_unghost h.closedCycles v 0 [] (EnvRead.base rfl (.base rfl rfl)) (by simp)
    hw hl hto

/-- A plain literal image under an injective namespace is already the same
plain literal before renaming. This recovers the runtime scalar-operation guard. -/
theorem Value.toBC_lit_of_toBCWithSymbols {v : Value}
    {ν : SymbolId → SymbolId} {τ : BC.Literal.Ty}
    (hinj : Function.Injective ν) (hto : v.toBCWithSymbols ν = .lit τ) :
    v.toBC = .lit τ := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have h := congrArg (BC.Value.substSymbols ρ) hto
  simpa only [Value.toBCWithSymbols, BC.Value.substSymbols_comp, hid,
    BC.Value.substSymbols_id, BC.Value.substSymbols] using h

theorem Env.SimInvariant.head_lit_inv_of_namespace {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Literal.Ty}
    {ν : SymbolId → SymbolId}
    (hinj : Function.Injective ν)
    (h : Env.SimInvariant D Δ Γ [v] Ω)
    (hto : v.toBCWithSymbols ν = .lit τ) :
    ∃ q lv, v.unghost = .lit q lv ∧ lv.toType = .lit τ := by
  exact h.head_lit_inv (Value.toBC_lit_of_toBCWithSymbols hinj hto)

theorem simInvariant_tail_lit {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {q : Option (SymbolId × Bool)} {lv : Literal}
    (h : Env.SimInvariant D Δ Γ [.lit q lv] Ω) :
    Env.SimInvariant D Δ Γ [] Ω := by
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc, hhwf, hhcv, hcsc, hshc⟩ := h
  refine ⟨⟨?_, hanon, hfrozen⟩, ?_, hacyc.tail_consAnonList, ?_, ?_, ?_, ?_⟩
  · simpa [Env.consAnonList] using
      wf_tail_loanFree hwf (by simp [Value.loans])
  · exact Env.ClosedCycles.tail_consAnonList (held := [Value.lit q lv]) hclosed
  · simpa [Env.consAnonList] using HiddenWf.of_consAnon (v := .lit q lv)
      (by simpa [Env.consAnonList] using hhwf)
  · simpa [Env.consAnonList] using HiddenConstraintsValid.of_consAnon (v := .lit q lv)
      (fun _ _ _ _ _ hr => by cases Read.lit_eq hr)
      (fun _ _ _ _ _ _ _ _ _ hr => by cases Read.lit_eq hr)
      (fun _ _ _ _ _ _ _ _ _ hr => by cases Read.lit_eq hr) Read.lit_not_hiddenRootHead
      (by simpa [Env.consAnonList] using hhcv)
  · simpa [Env.consAnonList] using CyclicSetsCovered.of_consAnon (v := .lit q lv)
      Read.lit_not_cyclic (by simpa [Env.consAnonList] using hcsc)
  · simpa [Env.consAnonList] using ShcClosed.of_consAnon (v := .lit q lv)
      (by simpa [Env.consAnonList] using hshc)

private theorem simInvariant_cons_opaque_lit {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (lv : BC.Literal.Val) (h : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ [.lit none ⟨false, lv⟩] Ω := by
  obtain ⟨Ω', v, he, hi, hΩ, ht⟩ := opLit_sim_held (lv := lv) h
  cases he with
  | lit ho hv henv =>
      cases ho
      subst hv
      simp only [Env.consAnonList_nil] at henv
      subst Ω'
      exact hi
  | literalValue ho hv henv =>
      cases ho
      subst hv
      simp only [Value.toBC, Literal.toBC, BC.Literal.Val.toType,
        BC.Value.lit.injEq] at ht
      cases lv with
      | bool | int => simp [BC.Literal.Val.ty] at ht
  | move ho | copy ho | tuple ho | cons ho => cases ho

private theorem literal_bool_of_type {lv : Literal}
    (h : lv.toType = BC.Value.lit .bool) :
    ∃ b, lv = ⟨false, .bool b⟩ := by
  cases lv with
  | mk transparent raw =>
      cases transparent with
      | true => simp [Literal.toType, Literal.toBC] at h
      | false =>
          cases raw with
          | bool b => exact ⟨b, rfl⟩
          | int => simp [Literal.toType, Literal.toBC, BC.Literal.Val.ty] at h

private theorem literal_int_of_type {lv : Literal} {τ_int : BC.IntTy}
    (h : lv.toType = BC.Value.lit (.int τ_int)) :
    ∃ n, lv = ⟨false, .int τ_int n⟩ := by
  cases lv with
  | mk transparent raw =>
      cases transparent with
      | true => simp [Literal.toType, Literal.toBC] at h
      | false =>
          cases raw with
          | int τ_int' n =>
              simp only [Literal.toType, Literal.toBC, BC.Literal.Val.ty, BC.Value.lit.injEq,
                BC.Literal.Ty.int.injEq] at h
              subst h
              exact ⟨n, rfl⟩
          | bool => simp [Literal.toType, Literal.toBC, BC.Literal.Val.ty] at h

/-- The result of an arithmetic operation is an opaque literal of the
    operands' integer type. -/
theorem Value.toBCWithSymbols_lit_arith {«⊙_arith» : BC.ArithOp} {τ_int : BC.IntTy}
    {n m : BitVec τ_int.width} (ν : SymbolId → SymbolId) :
    (Value.lit none ⟨false, BC.Literal.arith «⊙_arith» τ_int n m⟩).toBCWithSymbols ν =
      .lit (.int τ_int) := by
  cases «⊙_arith» with
  | add => simp [Value.toBCWithSymbols, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Literal.arith, BC.Value.substSymbols]
  | sub => simp [Value.toBCWithSymbols, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Literal.arith, BC.Value.substSymbols]
  | mul => simp [Value.toBCWithSymbols, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Literal.arith, BC.Value.substSymbols]
  | div => simp [Value.toBCWithSymbols, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Literal.arith, BC.Value.substSymbols]
  | rem => simp [Value.toBCWithSymbols, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Literal.arith, BC.Value.substSymbols]

theorem rvOp_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (h : OpSim D Δ Γ Ω o τ Ω_r') :
    RvSim D Δ Γ Ω (.op o) τ Ω_r' := by
  obtain ⟨Ω', v, he, hinv, hΩ, hto⟩ := h
  exact ⟨Γ, Ω', v, EvalRv.op rfl he, rfl, hinv, hΩ, hto⟩

theorem rvBoolNot_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω)
    (ho : BC.EvalOp D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) o (.lit .bool) Ω_r') :
    ∃ Γ' Ω' v, EvalRv D Δ Γ Ω (.unOp .neg o) v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
      Env.SimInvariant D Δ Γ' [v] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' ∧
      v.toBCWithSymbols ν = .lit .bool := by
  obtain ⟨Ω', v, he, hinv', hΩ, hto, -⟩ :=
    operand_sim_of_namespace hinj ho hinv hsat
  have hraw := Value.toBC_lit_of_toBCWithSymbols hinj hto
  obtain ⟨q, lv, hv, hty⟩ := hinv'.head_lit_inv hraw
  replace he := he.unghost
  replace hinv' := hinv'.unghost_head
  replace hraw := (Value.toBC_unghost _).trans hraw
  rw [hv] at he hinv' hraw
  obtain ⟨b, rfl⟩ := literal_bool_of_type hty
  exact ⟨Γ, Ω', .lit none ⟨false, .bool (!b)⟩, EvalRv.boolNot rfl he hraw rfl, rfl,
    simInvariant_cons_opaque_lit _ (simInvariant_tail_lit hinv'), hΩ,
    by simp [Value.toBCWithSymbols, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Value.substSymbols]⟩

theorem rvBoolNot_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω)
    (ho : BC.EvalOp D Δ.toBC Γ.toBC Ω.toBC o (.lit .bool) Ω_r') :
    RvSim D Δ Γ Ω (.unOp .neg o) (.lit .bool) Ω_r' := by
  simpa only [RvSim, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
    rvBoolNot_sim_of_namespace Function.injective_id hinv hsat
      (by simpa only [Env.toBCWithSymbols_id] using ho)

theorem rvBinOpArith_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_arith» : BC.ArithOp}
    {τ_int : BC.IntTy} {Ω_r₁ Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) o₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ.toBC Ω_r₁ o₂ (.lit (.int τ_int)) Ω_r') :
    (∃ Γ' Ω' v, EvalRv D Δ Γ Ω (.binOp (.arith «⊙_arith») o₁ o₂) v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
      Env.SimInvariant D Δ Γ' [v] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' ∧
      v.toBCWithSymbols ν = .lit (.int τ_int)) ∨
      EvalRvAbort D Δ Γ Ω (.binOp (.arith «⊙_arith») o₁ o₂) := by
  obtain ⟨Ω₁, v₁, he₁, hinv₁, hΩ₁, hto₁, hsat₁⟩ :=
    operand_sim_of_namespace hinj ho₁ hinv hsat
  have hsat₁' : HiddenSaturated Γ Ω₁ :=
    hsat₁.of_sharedLoansIn (Env.SharedLoansIn.of_consAnon v₁ Ω₁)
  have hraw₁ := Value.toBC_lit_of_toBCWithSymbols hinj hto₁
  obtain ⟨q₁, lv₁, hv₁, hty₁⟩ := hinv₁.head_lit_inv hraw₁
  replace he₁ := he₁.unghost
  replace hinv₁ := hinv₁.unghost_head
  replace hraw₁ := (Value.toBC_unghost _).trans hraw₁
  rw [hv₁] at he₁ hinv₁ hraw₁
  obtain ⟨n, rfl⟩ := literal_int_of_type hty₁
  have hinv₁' := simInvariant_tail_lit hinv₁
  rw [← hΩ₁] at ho₂
  obtain ⟨Ω₂, v₂, he₂, hinv₂, hΩ₂, hto₂, -⟩ :=
    operand_sim_of_namespace hinj ho₂ hinv₁' hsat₁'
  have hraw₂ := Value.toBC_lit_of_toBCWithSymbols hinj hto₂
  obtain ⟨q₂, lv₂, hv₂, hty₂⟩ := hinv₂.head_lit_inv hraw₂
  replace he₂ := he₂.unghost
  replace hinv₂ := hinv₂.unghost_head
  replace hraw₂ := (Value.toBC_unghost _).trans hraw₂
  rw [hv₂] at he₂ hinv₂ hraw₂
  obtain ⟨m, rfl⟩ := literal_int_of_type hty₂
  by_cases hab : BC.Literal.arithAbort «⊙_arith» τ_int n m
  · exact Or.inr (EvalRvAbort.binOpAbort rfl he₁ hraw₁ he₂ hraw₂ hab)
  · refine Or.inl ⟨Γ, Ω₂, .lit none ⟨false, BC.Literal.arith «⊙_arith» τ_int n m⟩,
      EvalRv.binOpArith rfl he₁ hraw₁ he₂ hraw₂ hab rfl, rfl,
      simInvariant_cons_opaque_lit _ (simInvariant_tail_lit hinv₂), hΩ₂, ?_⟩
    exact Value.toBCWithSymbols_lit_arith ν

theorem rvBinOpArith_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_arith» : BC.ArithOp}
    {τ_int : BC.IntTy} {Ω_r₁ Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ.toBC Ω.toBC o₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ.toBC Ω_r₁ o₂ (.lit (.int τ_int)) Ω_r') :
    RvSim D Δ Γ Ω (.binOp (.arith «⊙_arith») o₁ o₂) (.lit (.int τ_int)) Ω_r' ∨
      EvalRvAbort D Δ Γ Ω (.binOp (.arith «⊙_arith») o₁ o₂) := by
  simpa only [RvSim, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
    rvBinOpArith_sim_of_namespace Function.injective_id hinv hsat
      (by simpa only [Env.toBCWithSymbols_id] using ho₁) ho₂

theorem rvBinOpCmp_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_cmp» : BC.CmpOp}
    {τ_int : BC.IntTy} {Ω_r₁ Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) o₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ.toBC Ω_r₁ o₂ (.lit (.int τ_int)) Ω_r') :
    ∃ Γ' Ω' v, EvalRv D Δ Γ Ω (.binOp (.cmp «⊙_cmp») o₁ o₂) v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
      Env.SimInvariant D Δ Γ' [v] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' ∧
      v.toBCWithSymbols ν = .lit .bool := by
  obtain ⟨Ω₁, v₁, he₁, hinv₁, hΩ₁, hto₁, hsat₁⟩ :=
    operand_sim_of_namespace hinj ho₁ hinv hsat
  have hsat₁' : HiddenSaturated Γ Ω₁ :=
    hsat₁.of_sharedLoansIn (Env.SharedLoansIn.of_consAnon v₁ Ω₁)
  have hraw₁ := Value.toBC_lit_of_toBCWithSymbols hinj hto₁
  obtain ⟨q₁, lv₁, hv₁, hty₁⟩ := hinv₁.head_lit_inv hraw₁
  replace he₁ := he₁.unghost
  replace hinv₁ := hinv₁.unghost_head
  replace hraw₁ := (Value.toBC_unghost _).trans hraw₁
  rw [hv₁] at he₁ hinv₁ hraw₁
  obtain ⟨n, rfl⟩ := literal_int_of_type hty₁
  have hinv₁' := simInvariant_tail_lit hinv₁
  rw [← hΩ₁] at ho₂
  obtain ⟨Ω₂, v₂, he₂, hinv₂, hΩ₂, hto₂, -⟩ :=
    operand_sim_of_namespace hinj ho₂ hinv₁' hsat₁'
  have hraw₂ := Value.toBC_lit_of_toBCWithSymbols hinj hto₂
  obtain ⟨q₂, lv₂, hv₂, hty₂⟩ := hinv₂.head_lit_inv hraw₂
  replace he₂ := he₂.unghost
  replace hinv₂ := hinv₂.unghost_head
  replace hraw₂ := (Value.toBC_unghost _).trans hraw₂
  rw [hv₂] at he₂ hinv₂ hraw₂
  obtain ⟨m, rfl⟩ := literal_int_of_type hty₂
  exact ⟨Γ, Ω₂, .lit none ⟨false, BC.Literal.cmp «⊙_cmp» τ_int n m⟩,
    EvalRv.binOpCmp rfl he₁ hraw₁ he₂ hraw₂ rfl, rfl,
    simInvariant_cons_opaque_lit _ (simInvariant_tail_lit hinv₂), hΩ₂,
    by simp [Value.toBCWithSymbols, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Literal.cmp, BC.Value.substSymbols]⟩

theorem rvBinOpCmp_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_cmp» : BC.CmpOp}
    {τ_int : BC.IntTy} {Ω_r₁ Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ.toBC Ω.toBC o₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ.toBC Ω_r₁ o₂ (.lit (.int τ_int)) Ω_r') :
    RvSim D Δ Γ Ω (.binOp (.cmp «⊙_cmp») o₁ o₂) (.lit .bool) Ω_r' := by
  simpa only [RvSim, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
    rvBinOpCmp_sim_of_namespace Function.injective_id hinv hsat
      (by simpa only [Env.toBCWithSymbols_id] using ho₁) ho₂

theorem rvBinOpBoolCmp_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_cmp» : BC.CmpOp} {Ω_r₁ Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) o₁ (.lit .bool) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ.toBC Ω_r₁ o₂ (.lit .bool) Ω_r') :
    ∃ Γ' Ω' v, EvalRv D Δ Γ Ω (.binOp (.cmp «⊙_cmp») o₁ o₂) v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
      Env.SimInvariant D Δ Γ' [v] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' ∧
      v.toBCWithSymbols ν = .lit .bool := by
  obtain ⟨Ω₁, v₁, he₁, hinv₁, hΩ₁, hto₁, hsat₁⟩ :=
    operand_sim_of_namespace hinj ho₁ hinv hsat
  have hsat₁' : HiddenSaturated Γ Ω₁ :=
    hsat₁.of_sharedLoansIn (Env.SharedLoansIn.of_consAnon v₁ Ω₁)
  have hraw₁ := Value.toBC_lit_of_toBCWithSymbols hinj hto₁
  obtain ⟨q₁, lv₁, hv₁, hty₁⟩ := hinv₁.head_lit_inv hraw₁
  replace he₁ := he₁.unghost
  replace hinv₁ := hinv₁.unghost_head
  replace hraw₁ := (Value.toBC_unghost _).trans hraw₁
  rw [hv₁] at he₁ hinv₁ hraw₁
  obtain ⟨n, rfl⟩ := literal_bool_of_type hty₁
  have hinv₁' := simInvariant_tail_lit hinv₁
  rw [← hΩ₁] at ho₂
  obtain ⟨Ω₂, v₂, he₂, hinv₂, hΩ₂, hto₂, -⟩ :=
    operand_sim_of_namespace hinj ho₂ hinv₁' hsat₁'
  have hraw₂ := Value.toBC_lit_of_toBCWithSymbols hinj hto₂
  obtain ⟨q₂, lv₂, hv₂, hty₂⟩ := hinv₂.head_lit_inv hraw₂
  replace he₂ := he₂.unghost
  replace hinv₂ := hinv₂.unghost_head
  replace hraw₂ := (Value.toBC_unghost _).trans hraw₂
  rw [hv₂] at he₂ hinv₂ hraw₂
  obtain ⟨m, rfl⟩ := literal_bool_of_type hty₂
  exact ⟨Γ, Ω₂, .lit none ⟨false, BC.Literal.cmpBool «⊙_cmp» n m⟩,
    EvalRv.binOpBoolCmp rfl he₁ hraw₁ he₂ hraw₂ rfl, rfl,
    simInvariant_cons_opaque_lit _ (simInvariant_tail_lit hinv₂), hΩ₂,
    by simp [Value.toBCWithSymbols, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Literal.cmpBool, BC.Value.substSymbols]⟩

theorem rvBinOpBoolCmp_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_cmp» : BC.CmpOp} {Ω_r₁ Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ.toBC Ω.toBC o₁ (.lit .bool) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ.toBC Ω_r₁ o₂ (.lit .bool) Ω_r') :
    RvSim D Δ Γ Ω (.binOp (.cmp «⊙_cmp») o₁ o₂) (.lit .bool) Ω_r' := by
  simpa only [RvSim, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
    rvBinOpBoolCmp_sim_of_namespace Function.injective_id hinv hsat
      (by simpa only [Env.toBCWithSymbols_id] using ho₁) ho₂

theorem rvNew_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ : BC.Value} {Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω)
    (ho : BC.EvalOp D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) o τ Ω_r') :
    ∃ Γ' Ω' v, EvalRv D Δ Γ Ω (.new o) v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
      Env.SimInvariant D Δ Γ' [v] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' ∧
      v.toBCWithSymbols ν = .box τ := by
  obtain ⟨Ω', v, he, hinv', hΩ, hto, -⟩ :=
    operand_sim_of_namespace hinj ho hinv hsat
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed', -, hhwf', hhcv', hcsc', hshc'⟩ := hinv'
  have hwfResult := wf_consAnon_box hwf
  have hcscBox : CyclicSetsCovered Γ (Env.consAnonList [.box v] Ω') := by
    have h : CyclicSetsCovered Γ (Env.consAnon v Ω') := by
      simpa [Env.consAnonList] using hcsc'
    simpa [Env.consAnonList] using h.consAnon_box
  refine ⟨Γ, Ω', .box v, EvalRv.new rfl he rfl, rfl,
    ⟨⟨by simpa [Env.consAnonList] using hwfResult, hanon, hfrozen⟩, ?_,
      EvalRv.borrowDepAcyclic hinv.borrowDepAcyclic (.new rfl he rfl)
        hwfResult.toWellFormed, ?_, ?_, hcscBox, ?_⟩,
    hΩ, (by simpa only [Value.toBCWithSymbols, Value.toBC, BC.Value.substSymbols] using
      congrArg BC.Value.box hto)⟩
  · exact Env.ClosedCycles.consAnon (w := Value.box v)
      hclosed'.tail_consAnonList
      (Value.ClosedCycles.box hclosed'.head_consAnon)
  · have h : HiddenWf D Γ (Env.consAnon v Ω') := by
      simpa [Env.consAnonList] using hhwf'
    simpa [Env.consAnonList] using h.consAnon_box
  · have h : HiddenConstraintsValid Γ (Env.consAnon v Ω') := by
      simpa [Env.consAnonList] using hhcv'
    simpa [Env.consAnonList] using h.consAnon_box
  · have h : ShcClosed Γ (Env.consAnon v Ω') := by
      simpa [Env.consAnonList] using hshc'
    simpa [Env.consAnonList] using h.consAnon_box

theorem rvNew_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω)
    (ho : BC.EvalOp D Δ.toBC Γ.toBC Ω.toBC o τ Ω_r') :
    RvSim D Δ Γ Ω (.new o) (.box τ) Ω_r' := by
  simpa only [RvSim, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
    rvNew_sim_of_namespace Function.injective_id hinv hsat
      (by simpa only [Env.toBCWithSymbols_id] using ho)

/-- Pull mutable access back to the original runtime; forward determinism
recovers the original namespace image without renaming runtime payloads. -/
theorem access_toBC_mut_supported_of_namespace {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {ν : SymbolId → SymbolId}
    {τ : BC.Value} {i_r : Nat} {Pi : BC.PathElems}
    (hinj : Function.Injective ν)
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hclosed : Env.ClosedCycles Ω)
    (hbc : BC.EnvAccess Γ (Ω.toBCWithSymbols ν) p .mut τ ⟨i_r, Pi⟩) :
    ∃ v i_l Pi_l, Place Γ Ω p .mut v ⟨i_l, Pi_l⟩ ∧
      v.toBCWithSymbols ν = τ ∧ Value.AllValidLifetimes Γ v ∧
      Env.UnfoldedPath Ω ⟨i_l, Pi_l⟩ ∧
      Env.MutablePath Ω ⟨i_l, Pi_l⟩ v ∧
      ∀ root, Ω.lookup i_l = some root → root.RealizesPath Pi Pi_l := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have hacc : BC.EnvAccess Γ Ω.toBC p .mut (τ.substSymbols ρ) ⟨i_r, Pi⟩ := by
    simpa only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
      BC.Env.substSymbols_id] using hbc.substSymbols ρ
  have hback : (τ.substSymbols ρ).substSymbols ν = τ :=
    BC.EnvAccess.det (hacc.substSymbols ν) hbc
  obtain ⟨v, i_l, Pi_l, hp, ht, hl, hu, hm, hreal⟩ :=
    access_toBC_mut_supported hwf hclosed hacc
  exact ⟨v, i_l, Pi_l, hp, (congrArg (BC.Value.substSymbols ν) ht).trans hback,
    hl, hu, hm, hreal⟩

/-- Namespace-aware write transport on the actual runtime path. The inserted
value must realize the checker replacement; no support of arbitrary metadata
is inferred from compatibility. -/
theorem envWrite_toBC_of_namespace {Γ : LftCtx}
    {Ω Ω_l' : Env} {Ω_r' : BC.Env} {p : BC.Place}
    {i_l i_r : Nat} {Pi : BC.PathElems} {Pi_l : PathElems} {v nv : Value}
    {τ nt : BC.Value} {ν : SymbolId → SymbolId}
    (hinj : Function.Injective ν)
    (hpl : Place Γ Ω p .mut v ⟨i_l, Pi_l⟩)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols ν) p .mut τ ⟨i_r, Pi⟩)
    (hwl : EnvWrite Ω ⟨i_l, Pi_l⟩ nv Ω_l')
    (hwr : BC.EnvWrite (Ω.toBCWithSymbols ν) ⟨i_r, Pi⟩ nt Ω_r')
    (hto_new : nv.toBCWithSymbols ν = nt)
    (hclosed : Env.ClosedCycles Ω)
    (hmut : Env.MutablePath Ω ⟨i_l, Pi_l⟩ v)
    (hu : Env.UnfoldedPath Ω ⟨i_l, Pi_l⟩)
    (hreal : ∀ root, Ω.lookup i_l = some root → root.RealizesPath Pi Pi_l) :
    Ω_l'.toBCWithSymbols ν = Ω_r' := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have hacc₀ : BC.EnvAccess Γ Ω.toBC p .mut (τ.substSymbols ρ) ⟨i_r, Pi⟩ := by
    simpa only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
      BC.Env.substSymbols_id] using hacc.substSymbols ρ
  have hwr₀ : BC.EnvWrite Ω.toBC ⟨i_r, Pi⟩ (nt.substSymbols ρ)
      (Ω_r'.substSymbols ρ) := by
    simpa only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
      BC.Env.substSymbols_id] using hwr.substSymbols ρ
  have ht₀ : nv.toBC = nt.substSymbols ρ := by
    simpa only [Value.toBCWithSymbols, BC.Value.substSymbols_comp, hid,
      BC.Value.substSymbols_id] using congrArg (BC.Value.substSymbols ρ) hto_new
  have hb₀ := envWrite_toBC hpl hacc₀ hwl hwr₀ ht₀ hclosed hmut hu hreal
  have htarget : (nt.substSymbols ρ).substSymbols ν = nt :=
    (congrArg (BC.Value.substSymbols ν) ht₀).symm.trans hto_new
  have hforward : BC.EnvWrite (Ω.toBCWithSymbols ν) ⟨i_r, Pi⟩ nt
      ((Ω_r'.substSymbols ρ).substSymbols ν) := by
    simpa only [Env.toBCWithSymbols, htarget] using hwr₀.substSymbols ν
  exact (congrArg (BC.Env.substSymbols ν) hb₀).trans
    (BC.EnvWrite.det hforward hwr)

theorem access_toBC_wellFormed {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path}
    (hw : Env.WellFormedAndLive D Δ Γ Ω)
    (ha : BC.EnvAccess Γ Ω.toBC p k τ π) :
    τ.WellFormedL D Δ.toBC := by
  cases ha with
  | base hf hl ha hp =>
      obtain ⟨i, v, hfind, hlook, hto⟩ := Ω.toBC_resolve hf hl
      obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp hlook
      have hv := hw.bindingsWf b (List.mem_of_getElem? hb)
      rw [he] at hv
      have hD : D.WellFormed := hw.declsWf
      exact ha.wellFormed (hto ▸ hv.toBC)

theorem access_toBCWithSymbols_wellFormed {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path}
    (η : Equiv.Perm SymbolId)
    (hw : Env.WellFormedAndLive D Δ Γ Ω)
    (ha : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p k τ π) :
    τ.WellFormedL D Δ.toBC := by
  have ha₀ : BC.EnvAccess Γ Ω.toBC p k (τ.substSymbols η.symm) π := by
    simpa only [toBCWithSymbols_perm_pullback] using ha.substSymbols η.symm
  have ht := (access_toBC_wellFormed hw ha₀).substSymbols
    (access_toBC_allLive hw ha₀).toLCv η
  simpa only [substSymbols_perm_symm] using ht

/-- The type accessed in the BC image of a well-formed environment is closed. -/
theorem access_toBC_closed {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path}
    (hw : Env.WellFormedAndLive D Δ Γ Ω)
    (ha : BC.EnvAccess Γ Ω.toBC p k τ π) : τ.Closed := by
  cases ha with
  | base hf hl ha hp =>
      obtain ⟨i, v, hfind, hlook, hto⟩ := Ω.toBC_resolve hf hl
      obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp hlook
      have hv := hw.bindingsWf b (List.mem_of_getElem? hb)
      rw [he] at hv
      have hD : D.WellFormed := hw.declsWf
      exact ha.closed (hto ▸ hv.toBC_closed)

/-- The type accessed in the namespace-renamed image of a well-formed
    environment is closed. -/
theorem access_toBCWithSymbols_closed {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path}
    (η : Equiv.Perm SymbolId)
    (hw : Env.WellFormedAndLive D Δ Γ Ω)
    (ha : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p k τ π) : τ.Closed := by
  have ha₀ : BC.EnvAccess Γ Ω.toBC p k (τ.substSymbols η.symm) π := by
    simpa only [toBCWithSymbols_perm_pullback] using ha.substSymbols η.symm
  have ht := BC.Value.ClosedIn.substSymbols η (access_toBC_closed hw ha₀)
  rw [substSymbols_perm_symm] at ht
  exact ht

/-- The type accessed in the namespace-renamed image of an environment whose
    lifetimes are valid has valid lifetimes. -/
theorem access_toBCWithSymbols_valid {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path}
    (η : Equiv.Perm SymbolId)
    (hw : Env.WellFormedAndLive D Δ Γ Ω)
    (ha : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p k τ π) :
    τ.AllValidLifetimes Γ := by
  have ha₀ : BC.EnvAccess Γ Ω.toBC p k (τ.substSymbols η.symm) π := by
    simpa only [toBCWithSymbols_perm_pullback] using ha.substSymbols η.symm
  exact (allValidLifetimes_substSymbols η.symm Γ τ).mp (access_toBC_allLive hw ha₀)

theorem rvMutBorrow_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_p τ_c : BC.Value} {π : BC.Path} {α β : Lifetime}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ_c π)
    (hcompat : BC.Compat D τ_p τ_c)
    (hwfτ : BC.Value.AllValidLifetimes Γ τ_p)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hαh : α ∉ Γ.hidden) (hpbc : BC.Value.AllValidLifetimes Γ.toBC τ_p)
    (hwr : BC.EnvWrite Ω.toBC π (.mutLoan (some α) τ_p) Ω_r') :
    RvSim D Δ Γ Ω (.mutBorrow p)
      (.mutBorrow (some β) τ_p τ_c) Ω_r' := by
  have hhwfΩ := hinv.hiddenWf
  have hcvΩ := hinv.hiddenConstraintsValid
  have hccΩ := hinv.cyclicSetsCovered
  have hshcΩ := hinv.shcClosed
  obtain ⟨⟨hwfHeld, hanon, hfrozen⟩, hclosed, hacyc⟩ := hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  have hcp : τ_p.Closed := (hcompat.closed_iff hwf.declsWf).mpr (access_toBC_closed hwf hacc)
  have hwp : BC.Value.WellFormed D Δ.toBC τ_p :=
    ((BC.Compat.wellFormedL_iff hwf.declsWf hcompat hcp).mpr
      (access_toBC_wellFormed hwf hacc)).toWF hcp
  obtain ⟨i, Pi⟩ := π
  obtain ⟨v_c, i_l, Pi_l, hpl, hto, hal, hup, hmut, hreal⟩ :=
    access_toBC_mut_supported hwf hclosed hacc
  have hcv : v_c.WellFormed D Δ Γ ∅ :=
    hmut.wellFormed hwf.bindingsWf hpl.read_at_output
  have hα : LftLive Γ α :=
    hαβ.live hβ
  obtain ⟨ℓ, hfreshSet⟩ :=
    exists_freshLoanSet Ω.loanSet
  have hfresh : Ω.FreshLoan ℓ := by
    unfold Env.FreshLoan
    simpa [Env.loanSet] using hfreshSet
  obtain ⟨Ω', hwrite⟩ :=
    writeExists_of_place hpl
      (.mutLoan true ℓ α α τ_p [])
  let target :=
    Value.mutBorrow ℓ α (some β) τ_p τ_p v_c
  refine ⟨Γ, Ω', target,
    EvalRv.mutBorrow rfl hpl (by simpa only [hto] using hcompat) hwfτ
      hβ hαβ hfresh hwrite rfl, rfl,
    ?_,
    envWrite_toBC hpl hacc hwrite hwr
      (by simp only [Value.toBC, latestFuture]; rfl) hclosed hmut hup hreal,
    (by simp only [target, Value.toBC, hto]; rfl)⟩
  have hnc : PathElem.cycle ∉ Pi_l :=
    Value.RealizesPath.env_cycle_not_mem hreal hpl.read_at_output
  have hwfResult : Env.WellFormedAndLive D Δ Γ (Env.consAnon target Ω') := by
    simpa [target, WellFormedVal] using
      wf_mutBorrow_relocate
        hwf hto hwfτ hcompat hwp
        hα hβ hαβ hfresh hwrite hup hmut
        (Value.RealizesPath.env_bot_not_mem hreal hpl.read_at_output)
  refine ⟨⟨hwfResult, hanon.write_place hpl hclosed hwrite,
    hfrozen.write_place hpl hclosed hwrite⟩, ?_,
    hacyc.borrow_mutable hpl.read_at_output hfresh hwrite hwfResult.toWellFormed, ?_, ?_, ?_, ?_⟩
  · have hmove :
          Env.ClosedCycles (Env.consAnon v_c Ω') :=
        Env.ClosedCycles.movePlace hclosed hpl hwrite
          Value.ClosedCycles.mutLoan
    exact Env.ClosedCycles.consAnon (w := target)
      hmove.tail_consAnon
      (Value.ClosedCycles.mutBorrow hmove.head_consAnon)
  · have hhwf₀ : HiddenWf D Γ Ω := by simpa [Env.consAnonList] using hhwfΩ
    have hph : ∀ a ∈ τ_p.lifetimes, a ∉ Γ.hidden := fun a ha =>
      LftCtx.not_hidden_of_toBC_live (BC.Value.lifetimes_allLive hpbc a ha)
    have hloanLeaf : ∀ e, (Value.mutLoan true ℓ α α τ_p []).childAt e = none := by
      intro e
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
    have h₁ : HiddenWf D Γ (Env.consAnon v_c Ω') := by
      refine HiddenWf.swap (Q := []) hpl.read_at_output (.base rfl rfl) hwrite ?_
        (hhwf₀.consAnon (fun _ _ _ _ _ _ _ _ hr => by cases Read.leaf_eq hloanLeaf hr)
          (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]))
      apply Finset.eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨ha, hah⟩ := Finset.mem_inter.mp ha
      simp [Value.toBC, BC.Value.lifetimes] at ha
      rcases ha with rfl | ha
      · exact hαh hah
      · exact hph a ha hah
    have hch : ∀ e' c, target.childAt e' = some c → e' = .deref ∧ c = v_c := by
      intro e' c hc
      cases e' with
      | deref =>
          simp only [target, Value.childAt, Option.some.injEq] at hc
          exact ⟨rfl, hc.symm⟩
      | var | loan | cycle | bot | field | ifThenElse => simp [target, Value.childAt] at hc
    simpa [Env.consAnonList] using
      HiddenWf.wrapHead (e := .deref)
        (fun S r hr hadt => Read.adt_of_oneChild (by intros; simp [target]) hch hr hadt)
        (by simp [target, Value.hiddenAdt]) (by simp [target, Value.retained]) h₁
  · have hcv₀ : HiddenConstraintsValid Γ Ω := by simpa [Env.consAnonList] using hcvΩ
    cases hpl.read_at_output with
    | base hl hr =>
        simpa [Env.consAnonList, target] using
          (HiddenConstraintsValid.swap (Q := []) hl (hmut _ hl) (.base rfl rfl)
            (fun S _ _ _ _ _ => ⟨S, rfl⟩) (fun S _ _ _ _ _ _ _ _ _ => ⟨S, rfl⟩)
            (fun S _ _ _ _ _ _ _ _ _ => ⟨S, rfl⟩) hwrite
            (Env.binder_ne_anon_of_findVarPos (Place.findVarPos_of_closed hpl hclosed))
            (fun _ ⟨P, r, hr, hh⟩ => by
              rw [Read.leaf_eq (fun e => by cases e <;> rfl) hr] at hh
              exact hh.elim)
            (hcv₀.consAnon _)).consAnon_mutBorrow
  · have hcc₀ : CyclicSetsCovered Γ Ω := by simpa [Env.consAnonList] using hccΩ
    cases hpl.read_at_output with
    | base hl hr =>
        simpa [Env.consAnonList] using
          CyclicSetsCovered.moveOutEnv (D := []) (W' := [.deref]) (y := target) hl
            (by simpa using hmut _ hl) hr hwrite
            (fun _ _ _ => Or.inr (List.nil_prefix)) (.derefMutBorrow rfl rfl (.base rfl rfl))
            (fun S w hS hw => by
              cases S with
              | nil =>
                  rw [hS.det (.base rfl rfl)] at hw
                  exact hw.elim
              | cons e S =>
                  obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hS
                  cases e with
                  | deref => exact ⟨S, rfl⟩
                  | var | loan | cycle | bot | field | ifThenElse =>
                      simp [target, Value.childAt] at hc)
            (fun _ _ hr' => by
              rw [Read.leaf_eq (fun _ => rfl) hr']
              exact id)
            hcc₀
  · have hshc₀ : ShcClosed Γ Ω := by simpa [Env.consAnonList] using hshcΩ
    have hch : ∀ e' c, target.childAt e' = some c → e' = .deref ∧ c = v_c := by
      intro e' c hc
      cases e' with
      | deref =>
          simp only [target, Value.childAt, Option.some.injEq] at hc
          exact ⟨rfl, hc.symm⟩
      | var | loan | cycle | bot | field | ifThenElse => simp [target, Value.childAt] at hc
    have hin : ∀ {R : PathElems} {x : Value}, Read target R x → x ≠ target →
        ∃ Q, Read v_c Q x := by
      intro R x hr hne
      cases R with
      | nil => exact absurd (hr.det (.base rfl rfl)) hne
      | cons e R =>
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          obtain ⟨-, rfl⟩ := hch e c hc
          exact ⟨R, hr'⟩
    cases hpl.read_at_output with
    | base hl hr =>
        simpa [Env.consAnonList] using
          ShcClosed.swap hl (hmut _ hl)
            (fun _ _ _ _ _ _ hr' => hin hr' (fun he => by simp [target] at he))
            (fun _ _ _ _ _ hr' => hin hr' (fun he => by simp [target] at he)) hwrite
            (hshc₀.consAnon (fun _ _ _ _ _ _ hr' => by cases Read.leaf_eq (fun _ => rfl) hr')
              (fun _ _ _ _ _ hr' => by cases Read.leaf_eq (fun _ => rfl) hr'))

theorem rvResBorrow_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_p τ_c τ_f : BC.Value} {π : BC.Path} {α β : Lifetime} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ_c π)
    (hα : LftLive Γ α) (hβ : LftLive Γ β) (hab : BC.LftLe Γ (some α) (some β))
    (hpc : BC.Compat D τ_p τ_c) (hpf : BC.Compat D τ_p τ_f)
    (halp : τ_p.AllValidLifetimes Γ) (half : τ_f.AllValidLifetimes Γ)
    (hαh : α ∉ Γ.hidden) (hβh : β ∉ Γ.hidden) (hpbc : τ_p.AllValidLifetimes Γ.toBC)
    (hfbc : τ_f.AllValidLifetimes Γ.toBC)
    (hwr : BC.EnvWrite Ω.toBC π (.resLoan (some α) τ_p τ_c (some β) τ_f) Ω_r') :
    RvSim D Δ Γ Ω (.resBorrow p) (.resBorrow (some α) τ_p (some β) τ_f) Ω_r' := by
  have hhwfΩ := hinv.hiddenWf
  have hcvΩ := hinv.hiddenConstraintsValid
  have hccΩ := hinv.cyclicSetsCovered
  have hshcΩ := hinv.shcClosed
  obtain ⟨⟨hwfHeld, hanon, hfrozen⟩, hclosed, hacyc⟩ := hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hwfHeld
  have hcp : τ_p.Closed := (hpc.closed_iff hwf.declsWf).mpr (access_toBC_closed hwf hacc)
  have hwp : BC.Value.WellFormed D Δ.toBC τ_p :=
    ((BC.Compat.wellFormedL_iff hwf.declsWf hpc hcp).mpr
      (access_toBC_wellFormed hwf hacc)).toWF hcp
  have hwfF : BC.Value.WellFormed D Δ.toBC τ_f := hpf.wf_fwd hwf.declsWf hwp
  obtain ⟨i, Pi⟩ := π
  obtain ⟨current, i_l, Pi_l, hpl, hto, hal, hup, hmut, hreal⟩ :=
    access_toBC_mut_supported hwf hclosed hacc
  have hc : current.WellFormed D Δ Γ ∅ :=
    hmut.wellFormed hwf.bindingsWf hpl.read_at_output
  have hpc' : BC.Compat D τ_p current.toBC := by simpa only [hto] using hpc
  have hwpL := hwp.toL
  have hwfFL := (BC.Compat.wellFormedL_iff hwf.declsWf hpf hwp.closed).mp hwpL
  obtain ⟨ℓ, hfreshSet⟩ := exists_freshLoanSet Ω.loanSet
  have hfresh : Ω.FreshLoan ℓ := by
    simpa only [Env.FreshLoan, Env.loanSet, List.mem_toFinset] using hfreshSet
  let loan := Value.resLoan true ℓ α (some α) τ_p current true β β τ_f []
  let target := Value.resBorrow true ℓ α α τ_p [] β (some β) τ_f τ_f
  have hloanWf : loan.WellFormed D Δ Γ ∅ := by
    simp only [loan, Value.WellFormed]
    exact ⟨.refl rfl, .refl rfl, hab, (by simpa using hc), hpc'.symm, hpf,
      trivial, (by intro he; cases he), (by intro he; cases he), hwp, hwfF, by simp⟩
  have htargetWf : target.WellFormed D Δ Γ ∅ := by
    simp only [target, Value.WellFormed, latestFuture]
    exact ⟨.refl rfl, .refl rfl, hab, (by simp), trivial, hpf, BC.ExtSubtype.refl_ext _, hwp, hwfF, by simp⟩
  have hloanLive : loan.AllValidLifetimes Γ := by
    simp only [loan, Value.AllValidLifetimes]
    exact ⟨hα, hα, hβ, hβ, hal, halp, half, by simp⟩
  have htargetLive : target.AllValidLifetimes Γ := by
    simp only [target, Value.AllValidLifetimes]
    exact ⟨hα, hα, hβ, hβ, halp, half, half, by simp⟩
  obtain ⟨Ω', hwrite⟩ := writeExists_of_place hpl loan
  obtain ⟨root, hlook⟩ : ∃ root, Ω.lookup i_l = some root := by
    cases hpl.read_at_output with
    | base hl hr => exact ⟨_, hl⟩
  have hwfResult : Env.WellFormedAndLive D Δ Γ (Env.consAnon target Ω') :=
    wf_reservedBorrow_relocate hwf hlook (hmut root hlook) hwrite
      hloanWf htargetWf hloanLive htargetLive hfreshSet
      (Value.RealizesPath.env_bot_not_mem hreal hpl.read_at_output) (hup root hlook)
  have heval : EvalRv D Δ Γ Ω (.resBorrow p) target Γ Ω' :=
    .resBorrow rfl hpl hfresh hα hβ hab hpc' hpf halp half hwrite rfl
  have hloanClosed : loan.ClosedCycles :=
    Value.ClosedCycles.resLoan (hpl.closedCycles hclosed)
  have hclosed' := hclosed.envWrite hwrite hloanClosed (hpl.cycleFreePath hclosed)
  refine ⟨Γ, Ω', target, heval, rfl,
    ⟨⟨hwfResult, hanon.write_place hpl hclosed hwrite,
      hfrozen.write_place hpl hclosed hwrite⟩,
      hclosed'.consAnon Value.ClosedCycles.resBorrow,
      heval.borrowDepAcyclic hacyc hwfResult.toWellFormed, ?_, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · have hhwf₀ : HiddenWf D Γ Ω := by simpa [Env.consAnonList] using hhwfΩ
    have hph : ∀ a ∈ τ_p.lifetimes, a ∉ Γ.hidden := fun a ha =>
      LftCtx.not_hidden_of_toBC_live (BC.Value.lifetimes_allLive hpbc a ha)
    have hfh : ∀ a ∈ τ_f.lifetimes, a ∉ Γ.hidden := fun a ha =>
      LftCtx.not_hidden_of_toBC_live (BC.Value.lifetimes_allLive hfbc a ha)
    have htLeaf : ∀ e, target.childAt e = none := by
      intro e
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
    have hch : ∀ e' c, loan.childAt e' = some c → e' = .loan ∧ c = current := by
      intro e' c hc
      cases e' with
      | loan =>
          simp only [loan, Value.childAt, Option.some.injEq] at hc
          exact ⟨rfl, hc.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [loan, Value.childAt] at hc
    have hwl : loan.toBC.lifetimes ⊆
        current.toBC.lifetimes ∪ ({α, β} ∪ τ_p.lifetimes ∪ τ_f.lifetimes) := by
      intro a ha
      simp [loan, Value.toBC, BC.Value.lifetimes, latestFuture] at ha ⊢
      rcases ha with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    have h₁ : HiddenWf D Γ Ω' :=
      HiddenWf.wrapAt (e := .loan) hpl.read_at_output hwrite
        (fun S r hr hadt => Read.adt_of_oneChild (by intros; simp [loan]) hch hr hadt)
        (by simp [loan, Value.hiddenAdt]) (by simp [loan, Value.retained]) hwl
        (fun _ _ _ a ha => by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with ((rfl | rfl) | ha) | ha
          · exact hαh
          · exact hβh
          · exact hph a ha
          · exact hfh a ha)
        hhwf₀
    simpa [Env.consAnonList] using
      h₁.consAnon (fun _ _ _ _ _ _ _ _ hr => absurd (Read.leaf_eq htLeaf hr) (by simp [target]))
        (by simp [target, Value.hiddenOf, Value.hiddenAdt, Value.retained])
  · have hcv₀ : HiddenConstraintsValid Γ Ω := by simpa [Env.consAnonList] using hcvΩ
    cases hpl.read_at_output with
    | base hl hr =>
        simpa [Env.consAnonList] using
          (HiddenConstraintsValid.writeMut hl (hmut _ hl)
            (fun S _ _ _ _ hS => ⟨.loan :: S, Read.cons_iff.mpr ⟨current, rfl, hS⟩⟩)
            (fun S _ _ _ _ _ _ _ _ hS => ⟨.loan :: S, Read.cons_iff.mpr ⟨current, rfl, hS⟩⟩)
            (fun S _ _ _ _ _ _ _ _ hS => ⟨.loan :: S, Read.cons_iff.mpr ⟨current, rfl, hS⟩⟩)
            hwrite (Env.binder_ne_anon_of_findVarPos (Place.findVarPos_of_closed hpl hclosed))
            hcv₀).consAnon target
  · have hcc₀ : CyclicSetsCovered Γ Ω := by simpa [Env.consAnonList] using hccΩ
    have hsh : WwShape Γ current loan [.loan] := by
      refine .wrap (fun e c hc => ?_) rfl
        (fun h => .enterResLoan rfl (by rw [BC.LftSet.filterLe_empty]; exact h))
      cases e with
      | loan =>
          simp only [loan, Value.childAt, Option.some.injEq] at hc
          exact ⟨rfl, hc.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [loan, Value.childAt] at hc
    have hcc₁ : CyclicSetsCovered Γ Ω' := by
      cases hwrite with
      | base hl' hw he =>
          cases Option.some.inj (hl'.symm.trans hlook)
          subst he
          exact CyclicSetsCovered.wrapWrite hlook (hmut _ hlook) hw hsh rfl hcc₀
    have htLeaf : ∀ e, target.childAt e = none := by
      intro e
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
    simpa [Env.consAnonList] using
      hcc₁.consAnon (fun _ _ hr => by
        rw [Read.leaf_eq htLeaf hr]
        simp [target, Value.IsCyclic])
  · have hshc₀ : ShcClosed Γ Ω := by simpa [Env.consAnonList] using hshcΩ
    have hloanBack : ∀ {R : PathElems} {x : Value}, Read loan R x → x ≠ loan →
        ∃ Q, Read current Q x := by
      intro R x hr hne
      cases R with
      | nil => exact absurd (hr.det (.base rfl rfl)) hne
      | cons e R =>
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          cases e with
          | loan =>
              simp only [loan, Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ⟨R, hr'⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [loan, Value.childAt] at hc
    cases hpl.read_at_output with
    | base hl hr =>
        have hpre : ShcClosed Γ (Env.consAnon loan Ω) := by
          apply hshc₀.of_shared_read_imp
          · intro q ℓ' α₀ τ₀ α' τ hq
            obtain ⟨pos, R⟩ := q
            cases pos with
            | zero =>
                obtain ⟨Q, hQ⟩ := hloanBack (consAnon_envRead_zero.mp hq)
                  (fun he => by simp [loan] at he)
                exact ⟨⟨i_l, Pi_l ++ Q⟩, EnvRead.base hl (hr.append hQ)⟩
            | succ j => exact ⟨_, consAnon_envRead_succ.mp hq⟩
          · intro q vis ℓ' ρ v_l hq
            obtain ⟨pos, R⟩ := q
            cases pos with
            | zero =>
                obtain ⟨Q, hQ⟩ := hloanBack (consAnon_envRead_zero.mp hq)
                  (fun he => by simp [loan] at he)
                exact ⟨⟨i_l, Pi_l ++ Q⟩, EnvRead.base hl (hr.append hQ)⟩
            | succ j => exact ⟨_, consAnon_envRead_succ.mp hq⟩
        simpa [Env.consAnonList] using
          ShcClosed.swap hl (hmut _ hl)
            (fun _ _ _ _ _ _ hr' => by
              have he := Read.leaf_eq (fun _ => rfl) hr'
              simp [target] at he)
            (fun _ _ _ _ _ hr' => by
              have he := Read.leaf_eq (fun _ => rfl) hr'
              simp [target] at he) hwrite hpre
  · exact envWrite_toBC hpl hacc hwrite hwr
      (by simp only [loan, Value.toBC, latestFuture, hto]; rfl) hclosed hmut hup hreal
  · simp only [target, Value.toBC, latestFuture]
    rfl

/-- `hidden_constraints_valid` for `Γ' = Γ ∪ shared_hidden_constraints(Γ, shared-exists(μ), v_l)`
    once `v_l` is held by a shared loan `ρ` with `Γ ⊢ μ ≤ ρ`: each recorded `λ ≤ η` is justified by
    that loan (`λ ≤ μ ≤ ρ`), at the read path of the ADT holding `η`, `λ` being below the initial
    lifetime of every mutable borrow and reserved loan entered on the way
    (`Value.sharedHiddenConstraints_witness`); the other hidden constraints keep their witnesses. -/
theorem HiddenConstraintsValid.addSharedLoan {Γ Γ' : LftCtx} {Ω : Env} {π_l : Path} {vis : Bool}
    {ℓ : LoanId} {ρ : Option Lifetime} {v_l : Value} {μ : Lifetime}
    (h : HiddenConstraintsValid Γ Ω) (hle : BC.Ctx.Le Γ Γ') (hhidden : Γ'.hidden = Γ.hidden)
    (hcons : ∀ c ∈ Γ'.constraints,
      c ∈ Γ.constraints ∨ c ∈ Value.sharedHiddenConstraints Γ (.sharedExists (some μ)) v_l)
    (hread : EnvRead Ω π_l (.shrLoan vis ℓ ρ v_l)) (hμ : BC.LftLe Γ (some μ) ρ) :
    HiddenConstraintsValid Γ' Ω := by
  intro c hc
  simp only [LftCtx.hconstraints, Finset.mem_filter] at hc
  obtain ⟨hmem, hlonger⟩ := hc
  rcases hcons c hmem with hold | hnew
  · have hc₀ : c ∈ Γ.hconstraints := by
      simp only [LftCtx.hconstraints, Finset.mem_filter]
      exact ⟨hold, hhidden ▸ hlonger⟩
    obtain ⟨v', w, hadt, hroot, hlog⟩ := h c hc₀
    exact ⟨v', w, hadt, hroot.mono hle.lftLe, hlog.mono hle⟩
  · obtain ⟨μ', hm, hsh, P, T, n, cons, αs?, τs, vs, ηs, hr, hη, hP⟩ :=
      Value.sharedHiddenConstraints_witness v_l _ c hnew
    simp only [BC.ExtSubtypeMode.sharedExists.injEq, Option.some.injEq] at hm
    subst hm
    exact ⟨v_l, _, ⟨T, n, cons, αs?, τs, vs, ηs, rfl, hη⟩,
      .sharedLoan hread (hle.lftLe (hsh.trans hμ)), .read hr (hP.mono hle)⟩

/-- Pushing a new shared borrow of initial lifetime `β` keeps `shc_closed` when its loan is
    unique in `Ω` and its content's recorded constraints are entailed. -/
theorem ShcClosed.consAnon_shrBorrow {Γ : LftCtx} {Ω : Env} {π_w : Path} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} {β : Lifetime} {τ_c : BC.Value} {v_a : Value}
    (h : ShcClosed Γ Ω) (hread : EnvRead Ω π_w (.shrLoan vis ℓ α v_a))
    (huniq : ∀ {π π' : Path} {ℓ' : LoanId} {v v' : Value}, EnvRead Ω π v → EnvRead Ω π' v' →
      v.loanId = some ℓ' → v'.loanId = some ℓ' → π' = π)
    (hv : ∀ c ∈ Value.sharedHiddenConstraints Γ (.sharedExists (some β)) v_a,
      BC.LftLe Γ (some c.shorter) (some c.longer)) :
    ShcClosed Γ (Env.consAnon (.shrBorrow ℓ β τ_c (some β) τ_c) Ω) := by
  intro π_b ℓ' α₀ τ₀ α' τ π_l vis' ρ v_l hb hα hl c hc
  obtain ⟨pos_l, P_l⟩ := π_l
  cases pos_l with
  | zero => cases Read.shrBorrow_inv (consAnon_envRead_zero.mp hl)
  | succ j =>
      have hl' := consAnon_envRead_succ.mp hl
      obtain ⟨pos_b, P_b⟩ := π_b
      cases pos_b with
      | zero =>
          cases Read.shrBorrow_inv (consAnon_envRead_zero.mp hb)
          have hπ := huniq hread hl' rfl rfl
          obtain ⟨pos_w, P_w⟩ := π_w
          cases hπ
          cases EnvRead.det hread hl'
          exact hv c hc
      | succ k =>
          exact h ⟨k, P_b⟩ ℓ' α₀ τ₀ α' τ ⟨j, P_l⟩ vis' ρ v_l
            (consAnon_envRead_succ.mp hb) hα hl' c hc

theorem rvShrBorrowFresh_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_a τ_c : BC.Value} {π : BC.Path} {α β : Lifetime}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .noShrDeref τ_a π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β)) (hαh : α ∉ Γ.hidden)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : BC.Value.AllValidLifetimes Γ τ_c)
    (hwr : BC.EnvWrite Ω.toBC π (.shrLoan (some α) τ_a) Ω_r')
    (hD : D.WellFormed) :
    RvSim D Δ Γ Ω (.shrBorrow p) (.shrBorrow (some β) τ_c) Ω_r' := by
  have hhwfΩ := hinv.hiddenWf
  have hhcvΩ := hinv.hiddenConstraintsValid
  have hcscΩ := hinv.cyclicSetsCovered
  obtain ⟨⟨hwfHeld, hanon, hfrozen⟩, hclosed, hacyc⟩ := hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨i, Pi⟩ := π
  obtain ⟨v_a, i_l, Pi_l, hpl, hto_a, hal_a, hup, hreal, hnh⟩ :=
    BorrowCheck.LLBCA.access_toBC_noShrDeref
      hwf hclosed hacc
  obtain ⟨root, hlookRoot⟩ : ∃ root, Ω.lookup i_l = some root := by
    cases place_noShrDeref_envRead hclosed hpl with
    | base hlook _ => exact ⟨_, hlook⟩
  have hreal_root : root.RealizesPath Pi Pi_l := hreal root hlookRoot
  obtain ⟨ρ, hread_a⟩ := hpl.envRead
  obtain ⟨Α_a, hwf_a⟩ := hwf.wellTyped_of_envRead hread_a
  have hmut_a : v_a.MutBorrowLinked D Δ Γ Ω :=
    hwf.mutBorrowLinked_of_envRead hread_a
  have hshared_a : v_a.SharedBorrowLinked D Δ Γ Ω :=
    hwf.sharedBorrowLinked_of_envRead hread_a
  /- `Rv-SharedBorrow-Fresh` writes the *accessed* value into the fresh shared loan, and
     records `Γ' = shc_close(Γ, Ω', β, v_a)`: the recorded constraints `λ ≤ η` have hidden
     longer lifetimes (`hidden_wf`), so `toBC(Γ') = toBC(Γ)`. -/
  have hm := BC.ExtSubtypeMode.isShared_sharedExists (some β)
  have hhwf₀ : HiddenWf D Γ Ω := by simpa [Env.consAnonList] using hhwfΩ
  obtain ⟨ℓ, hfresh⟩ :=
    exists_freshLoanSet (Ω.loanSet ∪ v_a.loanSet)
  have hfreshΩ : Ω.FreshLoan ℓ := by
    intro hmem
    exact hfresh (Finset.mem_union.mpr
      (Or.inl (by simpa [Env.loanSet] using hmem)))
  have hfreshValue : ℓ ∉ v_a.loanSet := by
    intro hmem
    exact hfresh (Finset.mem_union.mpr (Or.inr hmem))
  obtain ⟨Ω', hwrite⟩ :=
    writeExists_of_place_shared hclosed hpl
      (.shrLoan true ℓ (some α) v_a)
  have hα : LftLive Γ α :=
    hαβ.live hβ
  have hsub_a : Subtype D Δ (.ext Γ) ∅ Ω.loanSet v_a v_a := Subtype.refl rfl
  have hwf' : Env.WellFormedAndLive D Δ Γ Ω' :=
    sharedLoan_write_preserves
      hwf hclosed hpl hsub_a (fun h => h) hal_a hmut_a hshared_a
      (Value.CyclicContentsKept.refl v_a) hα hfreshΩ hfreshValue hwrite hup
      (fun r hr => ⟨Pi, hreal r hr⟩)
      (hreal_root.bot_not_mem) (hreal_root.var_not_mem)
  have hhwf' : HiddenWf D Γ Ω' := by
    obtain ⟨r, hlk, hcur⟩ : ∃ r, Ω.lookup i_l = some r ∧ Read r Pi_l v_a := by
      cases place_noShrDeref_envRead hclosed hpl with
      | base hl hr => exact ⟨_, hl, hr⟩
    cases hwrite with
    | base hlk' hW hΩeq =>
        obtain rfl := Option.some.inj (hlk.symm.trans hlk')
        subst hΩeq
        exact HiddenWf.hwrap hlk hcur hW (.inr (fun a ha => by cases ha; exact hαh)) hhwf₀
  have hrw := hwrite.read_written
  have hread_a' : EnvRead Ω' ⟨i_l, Pi_l ++ [PathElem.loan]⟩ v_a :=
    hrw.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
  obtain ⟨Γ', hΓ'close, hle, htoBC, hext, hshc, hshcΩ', hprov⟩ :=
    LftCtx.exists_shcClose β (LftCtx.not_hidden_of_le hαβ hαh) hhwf' hread_a'
  have hhid' : Γ'.hidden = Γ.hidden := hext.2.2.1
  have hlive' : Γ'.live = Γ.live := hext.1
  have hfrozen' : Γ'.frozen = Γ.frozen := hext.2.1
  have hliveF : ∀ a, BC.LftLive Γ a → BC.LftLive Γ' a := fun a ha => by
    show a ∈ Γ'.live
    rw [hlive']
    exact ha
  have hDeadBack : ∀ γ : Option Lifetime, BC.LftDead Γ' γ → BC.LftDead Γ γ := by
    intro γ hdead
    cases γ with
    | none => exact BC.LftDead.empty
    | some x =>
        refine BC.LftDead.mem (fun hl => hdead.not_live ?_)
        show x ∈ Γ'.live
        rw [hlive']
        exact hl
  have hwfΓ'Ω : Env.WellFormedAndLive D Δ Γ' Ω := by
    simpa [Env.consAnonList] using
      (Env.CoreSimInvariant.addHiddenConstraints hext hhwfΩ
        ⟨hwfHeld, hanon, hfrozen⟩).wellFormedAndLive
  obtain ⟨Α_a', hwf_a'⟩ := hwfΓ'Ω.wellTyped_of_envRead hread_a
  have hstrict_a : SharedSubtypeVT D Δ Γ' .sharedStrict v_a τ_c := by
    have hst := BC.ExtSubtypeMode.isShared_sharedStrict
    have hrefl : SharedSubtypeVT D Δ Γ' .sharedStrict v_a τ_a := by
      rw [← hto_a]
      exact hwf_a'.shared_toBC hst hD Value.SatBelowMode.sharedStrict
    exact SharedSubtypeVT.trans_strict hD hwf_a' hrefl
      ((BC.SharedSubtype.toExt hst hss).mono_ext hD hle
        (hto_a ▸ (hwf_a.weak hD).toBCWF))
  have hrel_a : SharedSubtypeVT D Δ Γ' (.sharedExists (some β)) v_a τ_c :=
    hstrict_a.liftStrict Γ' hm hshc
  have hrel_aB : SharedSubtypeVTB D Δ [some α] Γ' (.sharedExists (some β)) v_a τ_c :=
    SharedSubtypeVTB.liftStrict Γ' hm hshc (hstrict_a.toVTB_strict rfl [])
  have hwfτcL : BC.Value.WellFormedL D Δ.toBC τ_c :=
    (hss.wellFormedL_iff hD).mp (hto_a ▸ hwf_a.toBC)
  have hwfτc : BC.Value.WellFormed D Δ.toBC τ_c :=
    hss.wf_fwd hD (hto_a ▸ (hwf_a.weak hD).toBCWF)
  let target :=
    Value.shrBorrow ℓ β τ_c (some β) τ_c
  have hwfTarget : target.WellFormed D Δ Γ' ∅ :=
    ⟨BC.ExtSubtype.refl_ext _, BC.LftLe.refl rfl, hwfτc, hwfτc⟩
  have halTarget : target.AllValidLifetimes Γ :=
    ⟨hβ, hal_c, by simpa [BC.LftLiveOpt] using hβ,
      hal_c⟩
  have hcoreΓ' := Env.CoreSimInvariant.addHiddenConstraints (held := []) hext
    (by simpa [Env.consAnonList] using hhwf')
    ⟨by simpa [Env.consAnonList] using hwf', hanon.write_place_shared hclosed hpl hwrite,
      Env.OuterFramesFrozen.write_place_shared hfrozen hclosed hpl hwrite⟩
  have hwfΓ' : Env.WellFormedAndLive D Δ Γ' Ω' := by
    simpa [Env.consAnonList] using hcoreΓ'.wellFormedAndLive
  have hwfResult :
      Env.WellFormedAndLive D Δ Γ'
        (Env.consAnon target Ω') := by
    apply wf_consAnon_shrBorrow_existing
      hwfΓ' hwfTarget (Value.AllValidLifetimes.monoLive hliveF halTarget)
    exact ⟨⟨i_l, Pi_l⟩, true, some α, v_a,
      hwrite.read_written, hle.lftLe hαβ, [some α],
      fun u hu => (List.mem_singleton.mp hu) ▸ hle.lftLe hαβ,
      Value.BoundAtLoan.loanSelf hwrite.read_written (List.mem_singleton_self _),
      SharedSubtypeVTB.UpToSat.of_view hD (BC.ExtSubtypeMode.isShared_sharedExists _) hrel_aB⟩
  have hhcv' : HiddenConstraintsValid Γ' Ω' := by
    have hhcv₀ : HiddenConstraintsValid Γ Ω := by simpa [Env.consAnonList] using hhcvΩ
    have hhcvΩ' : HiddenConstraintsValid Γ Ω' := by
      obtain ⟨r, hlk, hcur⟩ : ∃ r, Ω.lookup i_l = some r ∧ Read r Pi_l v_a := by
        cases place_noShrDeref_envRead hclosed hpl with
        | base hl hr => exact ⟨_, hl, hr⟩
      cases hwrite with
      | base hlk' hW hΩeq =>
          obtain rfl := Option.some.inj (hlk.symm.trans hlk')
          subst hΩeq
          exact HiddenConstraintsValid.hwrap hlk hcur hW hhcv₀
    exact HiddenConstraintsValid.shcClose hhcvΩ' hle hhid' hrw (hle.lftLe hαβ)
      (fun hb => by
        obtain ⟨π_l, vis, ρ, v_l, hr, hl, -⟩ := hwfΓ'.sbToSl hb
        exact ⟨π_l, vis, ρ, v_l, hr, hl⟩)
      (fun h₁ h₂ h₃ h₄ => hwfΓ'.loanUnique h₁ h₂ h₃ h₄) hprov
  have heval : EvalRv D Δ Γ Ω (.shrBorrow p) target Γ' Ω' :=
    .shrBorrowFresh rfl hpl hβ hαβ hΓ'close hhcv' hrel_a hal_c hfreshΩ hwrite rfl
  refine ⟨Γ', Ω', target, heval, htoBC,
    ?_,
    envWrite_toBC_noShrDeref
      hclosed hreal hpl hacc hwrite hwr
      (by simp only [Value.toBC, hto_a]; rfl),
    (by simp only [target, Value.toBC]; rfl)⟩
  refine ⟨⟨by
    simpa [Env.consAnonList, target] using hwfResult,
    hcoreΓ'.anonDroppable,
    Env.OuterFramesFrozen.mono (by rw [hfrozen']) (by rw [hhid'])
      (Env.OuterFramesFrozen.write_place_shared hfrozen hclosed hpl hwrite)⟩, ?_,
    heval.borrowDepAcyclic hacyc hwfResult.toWellFormed, ?_, ?_, ?_, ?_⟩
  · have hreadPl : EnvRead Ω ⟨i_l, Pi_l⟩ v_a :=
      place_noShrDeref_envRead hclosed hpl
    have hccA : Value.ClosedCycles v_a :=
      Env.ClosedCycles.envRead hclosed hreadPl
        (hpl.noShrDeref_cycleFreePath hclosed)
    have hclosed' : Env.ClosedCycles Ω' :=
      Env.ClosedCycles.envWrite hclosed hwrite
        (Value.ClosedCycles.shrLoan hccA)
        (hpl.noShrDeref_cycleFreePath hclosed)
    exact Env.ClosedCycles.consAnon (w := target) hclosed'
      Value.ClosedCycles.shrBorrow
  · obtain ⟨r, hlk, hcur⟩ : ∃ r, Ω.lookup i_l = some r ∧ Read r Pi_l v_a := by
      cases place_noShrDeref_envRead hclosed hpl with
      | base hl hr => exact ⟨_, hl, hr⟩
    cases hwrite with
    | base hlk' hW hΩeq =>
        obtain rfl := Option.some.inj (hlk.symm.trans hlk')
        subst hΩeq
        have hw := HiddenWf.consAnon (v := target)
            (fun _ _ _ _ _ _ _ _ hr => by cases Read.shrBorrow_inv hr)
            (by simp [target, Value.hiddenOf, Value.hiddenAdt, Value.retained])
            (HiddenWf.hwrap hlk hcur hW (.inr (fun a ha => by cases ha; exact hαh)) hhwf₀)
        simpa [Env.consAnonList] using HiddenWf.mono hhid' hw
  · simpa [Env.consAnonList] using HiddenConstraintsValid.consAnon target hhcv'
  · have hcsc₀ : CyclicSetsCovered Γ Ω := by simpa [Env.consAnonList] using hcscΩ
    obtain ⟨r, hlk, hcur⟩ : ∃ r, Ω.lookup i_l = some r ∧ Read r Pi_l v_a := by
      cases place_noShrDeref_envRead hclosed hpl with
      | base hl hr => exact ⟨_, hl, hr⟩
    cases hwrite with
    | base hlk' hW hΩeq =>
        obtain rfl := Option.some.inj (hlk.symm.trans hlk')
        subst hΩeq
        simpa [Env.consAnonList] using
          (CyclicSetsCovered.consAnon (v := target)
            (fun _ _ hr => by rw [Read.shrBorrow_inv hr]; simp [Value.IsCyclic])
            (CyclicSetsCovered.hwrap hlk hcur hW hcsc₀)).mono hle hhid' hDeadBack hliveF

  · simpa [Env.consAnonList, target] using
      ShcClosed.consAnon_shrBorrow hshcΩ' hrw
        (fun h₁ h₂ h₃ h₄ => hwfΓ'.loanUnique h₁ h₂ h₃ h₄) hshc

theorem rvShrBorrowBorrow_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {P : BC.Projs} {α β : Lifetime} {τ_l τ_a τ_c : BC.Value}
    {π_b : BC.Path} {Pi : BC.PathElems}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut
      (.shrBorrow (some α) τ_l) π_b)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hβh : β ∉ Γ.hidden)
    (hproj : BC.Access Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : BC.Value.AllValidLifetimes Γ τ_c) :
    RvSim D Δ Γ Ω (.shrBorrow (p ++ .deref :: P))
      (.shrBorrow (some β) τ_c) Ω.toBC := by
  have hinv₀ := hinv
  obtain ⟨⟨hwfHeld, hanon, hfrozen⟩, hclosed, hacyc, hhwfH, -⟩ := hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  have hsatL : Env.LoansHiddenSat Γ Ω :=
    hsat.loansHiddenSat (by simpa [Env.consAnonList] using hhwfH.2.1.2.2)
  have hfree : ∀ x w, (.named x, w) ∈ Ω.bindings → w.toBC.lifetimes ∩ Γ.hidden = ∅ := by
    simpa [Env.consAnonList] using hhwfH.2.2
  obtain ⟨v, π₀, ρ₀, hpl₀, ⟨m₀, U₀, hmd₀, hrel₀, hprov₀, hvis₀, hprovU₀, -⟩, hread₀, hal₀⟩ :=
    access_sharedB hwf hsatL hfree hacyc hacc
  have halAccess := access_toBC_allLive hwf hacc
  have halAccessB := access_toBC_allValid_toBC hwf hfree hacc
  have hαlive : LftLive Γ α := BC.LftLiveOptV_free.mp halAccess.unfoldStep.1
  obtain ⟨ℓ, α₀, τ₀, currentα, τ_b, π_b', ρ_b, π_l, vis, γ, v_l,
      hpl, hα₀α, -, hloan, hγα, U_l, hα₀U, hU_l, hrel_l⟩ :=
    hpl₀.normalize_sharedBorrow hwf hsatL hacyc hmd₀ hrel₀ hprov₀ hvis₀ hprovU₀ hal₀ hαlive
  have hα₀β : LftGe Γ (some α₀) (some β) :=
    BC.LftLe.trans hαβ hα₀α
  have hγβ : LftGe Γ γ (some β) :=
    BC.LftLe.trans hαβ hγα
  have hread_l :
      EnvRead Ω (π_l ++ [PathElem.loan]) v_l :=
    hloan.append
      (Read.shrLoan rfl rfl (Read.base rfl rfl))
  have hmdα : ExtModeLive Γ (.sharedExists (some α)) :=
    ⟨BC.ExtSubtypeMode.isShared_sharedExists _, fun ρ h hd => by
      injection h with h
      subst h
      exact BC.LftDead.some_iff.mp hd hαlive⟩
  have hprovα : Value.ShcProv Γ Ω (.sharedExists (some α)) v_l := by
    intro ρ' hρ'
    cases hρ'
    exact hsatL hloan hγα
      (LftCtx.not_hidden_of_toBC_live (BC.LftLiveOptV_free.mp halAccessB.unfoldStep.1))
  obtain ⟨v_out, π', hpe, hrel_outB, -⟩ :=
    placeEval_shared_subtypeB hwf (fun hb => hwf.sbToSl hb) hsatL hacyc hproj
      (.deref β rfl rfl) v_l
      ⟨_, U_l, hmdα, hrel_l, hprovα, hU_l.toBoundAt.boundsVisible,
        hU_l.toBoundAt.shcProvU hsatL,
        fun _ h u hu => by cases h; exact hα₀U u hu⟩
      (π_l ++ [PathElem.loan]) (π_l ++ [PathElem.loan])
      (hwf.allLive_read hread_l)
      halAccessB.unfoldStep.2 hread_l
  have hrel_out := hrel_outB.toVTSat
  obtain ⟨Α_out, hwf_out⟩ :=
    hwf.wellFormed_of_envRead
      (hpe.envRead_output hread_l).choose_spec
  obtain ⟨Ω₁, v_out₁, henl, hinv₁, hΩ₁, hres, herase⟩ :=
    hpe.enlargeWalk hβ rfl (Env.CyclicSetsEq.refl Ω) hinv₀ rfl
      (hiddenWrapSite_enterLoan_read hwf hβ hloan hγβ)
  have hwf₁ := hinv₁.wellFormedAndLive
  have hagree₁ := hwf₁.toWellFormed.cyclicSetsAgree
  obtain ⟨⟨-, hanon₁, hfrozen₁⟩, hclosed₁, -, hhwf₁, hhcv₁, hcsc₁⟩ := hinv₁
  obtain ⟨b₁, hpl₁, hb₁⟩ := hpl.cyclicSetsEq hΩ₁ hagree₁
  have hb₁' := Value.eq_shrBorrow_of_eraseCyclicSets hb₁.symm
  subst hb₁'
  obtain ⟨x, hx, hxe⟩ := hloan.cyclicSetsEq hΩ₁
  obtain ⟨u_l, rfl, hu_l⟩ := Value.eq_shrLoan_of_eraseCyclicSets hxe.symm
  obtain ⟨v_a, hpe₁, -⟩ := hpe.cyclicSetsEq hΩ₁ hagree₁
    (hx.append (Read.shrLoan rfl rfl (Read.base rfl rfl))) hu_l.symm
  obtain ⟨root, hlook, hpath, hjust⟩ := hres
  have hva : v_a = v_out₁ :=
    EnvRead.det (hpe₁.read_endpoint (hx.append (Read.shrLoan rfl rfl (Read.base rfl rfl))))
      (EnvRead.base hlook hpath.read)
  subst hva
  obtain ⟨ℓ', hfresh⟩ := exists_freshLoanSet Ω₁.loanSet
  have hfreshΩ : Ω₁.FreshLoan ℓ' := fun hmem =>
    hfresh (by simpa [Env.loanSet] using hmem)
  obtain ⟨out, hw⟩ := read_write_exists hpath.read (.shrLoan false ℓ' (some β) v_a)
  have hwrite : EnvWrite Ω₁ π' (.shrLoan false ℓ' (some β) v_a)
      (Ω₁.update π'.pos out) := .base hlook hw rfl
  have hclosed₁' : Env.ClosedCycles Ω₁ := by
    simpa [Env.consAnonList] using hclosed₁
  obtain ⟨hwf', hanon', hfrozen', hclosed', hto⟩ :=
    hiddenWrap_preserves hwf₁ hanon₁ hfrozen₁ hclosed₁' hlook hpath hjust hβ hfreshΩ hwrite
  have hD : D.WellFormed := hwf.declsWf
  have hhwf₁' : HiddenWf D Γ Ω₁ := by simpa [Env.consAnonList] using hhwf₁
  have hread_a : EnvRead Ω₁ π' v_a := EnvRead.base hlook hpath.read
  have hhwf'' : HiddenWf D Γ (Ω₁.update π'.pos out) :=
    HiddenWf.hwrap hlook hpath.read hw (.inl rfl) hhwf₁'
  have hread_a' : EnvRead (Ω₁.update π'.pos out) ⟨π'.pos, π'.projs ++ [PathElem.loan]⟩ v_a :=
    (show EnvRead (Ω₁.update π'.pos out) ⟨π'.pos, π'.projs⟩ _ from hwrite.read_written).append
      (Read.shrLoan rfl rfl (Read.base rfl rfl))
  obtain ⟨Γ', hΓ'close, hle, htoBC, hext, hshc, hshcΩ', hprov⟩ :=
    LftCtx.exists_shcClose β hβh hhwf'' hread_a'
  have hhid' : Γ'.hidden = Γ.hidden := hext.2.2.1
  have hlive' : Γ'.live = Γ.live := hext.1
  have hfrz' : Γ'.frozen = Γ.frozen := hext.2.1
  have hliveF : ∀ a, BC.LftLive Γ a → BC.LftLive Γ' a := fun a ha => by
    show a ∈ Γ'.live
    rw [hlive']
    exact ha
  have hDeadBack : ∀ γ : Option Lifetime, BC.LftDead Γ' γ → BC.LftDead Γ γ := by
    intro γ hdead
    cases γ with
    | none => exact BC.LftDead.empty
    | some x =>
        refine BC.LftDead.mem (fun hl => hdead.not_live ?_)
        show x ∈ Γ'.live
        rw [hlive']
        exact hl
  obtain ⟨Α_a, hwf_a⟩ := hwf₁.wellFormed_of_envRead hread_a
  have hm := BC.ExtSubtypeMode.isShared_sharedExists (some β)
  have hrel_c : SharedSubtypeVT D Δ Γ' (.sharedExists (some β)) v_a τ_c ∧
      ∃ U : List (Option Lifetime), (∀ u ∈ U, BC.LftLe Γ' (some β) u) ∧
        Value.BoundAtLoan (Ω₁.update π'.pos out) U (.shrLoan false ℓ' (some β) v_a) ∧
        SharedSubtypeVTB.UpToSat U D Δ Γ' (.sharedExists (some β)) v_a τ_c := by
    obtain ⟨m_out, hmd_out, hrel_out, -⟩ := hrel_out
    rcases hmd_out.1 with hm₀ | ⟨ρ, hm₀⟩
    · subst hm₀
      have hwfτa : BC.Value.WellFormed D Δ.toBC τ_a :=
        (hrel_out.wellFormed hD hwf_out).toWF (hrel_out.closed hD hwf_out)
      have hstr : SharedSubtypeVT D Δ Γ' .sharedStrict v_a τ_a :=
        (SharedSubtypeVT.of_eraseCyclicSets hrel_out herase.symm).mono_of_wf hD hwf_a hle
      have hst := BC.ExtSubtypeMode.isShared_sharedStrict
      have hstrict_c := SharedSubtypeVT.trans_strict hD hwf_a hstr
        ((BC.SharedSubtype.toExt hst hss).mono_ext hD hle hwfτa)
      exact ⟨hstrict_c.liftStrict Γ' hm hshc, [some β],
        fun u hu => (List.mem_singleton.mp hu) ▸ BC.LftLe.refl rfl,
        Value.BoundAtLoan.loanSelf hwrite.read_written (List.mem_singleton_self _),
        SharedSubtypeVTB.UpToSat.of_view hD (BC.ExtSubtypeMode.isShared_sharedExists _)
          (SharedSubtypeVTB.liftStrict Γ' hm hshc (hstrict_c.toVTB_strict rfl []))⟩
    · /- TODO(exadt-w3): mode lowering. The bounded shared access (`placeEval_shared_subtypeB`)
         only exposes some live shared mode `shared-exists(ρ)` for the place reached through
         `deref β`; it must also expose `Γ ⊢ β ≤ ρ` (the walk enters loans/borrows above `β`),
         after which `SharedSubtypeVTB.shrBorrow_deref` with `BC.SharedSubtype.toExt hss` (and
         the recorded constraints `hshc`) concludes in `Γ'`, for the view and for its bounded
         form. The bounded form is bounded by the bounds of the access (`hrel_outB`), with
         `Value.BoundAtLoan` for the new loan (the bounds of the outer loan and the initial
         lifetimes crossed by the access, `HiddenLogicalRead.trans`), not by `[β]`. -/
      sorry
  have hrel_c₁ := hrel_c.1
  let target := Value.shrBorrow ℓ' β τ_c (some β) τ_c
  have hwfτc : BC.Value.WellFormed D Δ.toBC τ_c :=
    hrel_c₁.wellFormedWF hD hwf_a
  have hwfTarget : target.WellFormed D Δ Γ' ∅ :=
    ⟨BC.ExtSubtype.refl_ext _, BC.LftLe.refl rfl, hwfτc, hwfτc⟩
  have halTarget : target.AllValidLifetimes Γ :=
    ⟨hβ, hal_c, by simpa [BC.LftLiveOpt] using hβ, hal_c⟩
  have hcoreΓ' := Env.CoreSimInvariant.addHiddenConstraints (held := []) hext
    (by simpa [Env.consAnonList] using HiddenWf.hwrap hlook hpath.read hw (.inl rfl) hhwf₁')
    ⟨by simpa [Env.consAnonList] using hwf', hanon', hfrozen'⟩
  have hwfΓ' : Env.WellFormedAndLive D Δ Γ' (Ω₁.update π'.pos out) := by
    simpa [Env.consAnonList] using hcoreΓ'.wellFormedAndLive
  have hwfResult :
      Env.WellFormedAndLive D Δ Γ' (Env.consAnon target (Ω₁.update π'.pos out)) :=
    wf_consAnon_shrBorrow_existing hwfΓ' hwfTarget
      (Value.AllValidLifetimes.monoLive hliveF halTarget)
      ⟨π', false, some β, v_a, hwrite.read_written, BC.LftLe.refl rfl, hrel_c.2⟩
  have hhcv' : HiddenConstraintsValid Γ' (Ω₁.update π'.pos out) := by
    have hhcv₁' : HiddenConstraintsValid Γ Ω₁ := by simpa [Env.consAnonList] using hhcv₁
    exact HiddenConstraintsValid.shcClose (HiddenConstraintsValid.hwrap hlook hpath.read hw hhcv₁')
      hle hhid' hwrite.read_written (BC.LftLe.refl rfl)
      (fun hb => by
        obtain ⟨π_l, vis, ρ, v_l, hr, hl, -⟩ := hwfΓ'.sbToSl hb
        exact ⟨π_l, vis, ρ, v_l, hr, hl⟩)
      (fun h₁ h₂ h₃ h₄ => hwfΓ'.loanUnique h₁ h₂ h₃ h₄) hprov
  have heval : EvalRv D Δ Γ Ω (.shrBorrow (p ++ .deref :: P)) target Γ' (Ω₁.update π'.pos out) :=
    .shrBorrowBorrow rfl henl hpl₁ hx hβ hα₀β hpe₁ hΓ'close hhcv' hrel_c₁ hal_c hfreshΩ hwrite rfl
  refine ⟨Γ', _, target, heval, htoBC, ?_, hto.trans hΩ₁.toBC.symm,
    (by simp only [target, Value.toBC]; rfl)⟩
  refine ⟨⟨by simpa [Env.consAnonList, target] using hwfResult,
      hcoreΓ'.anonDroppable,
      Env.OuterFramesFrozen.mono (by rw [hfrz']) (by rw [hhid']) hfrozen'⟩,
    Env.ClosedCycles.consAnon (w := target) hclosed' Value.ClosedCycles.shrBorrow,
    heval.borrowDepAcyclic hacyc hwfResult.toWellFormed, ?_, ?_, ?_, ?_⟩
  · have hw' := HiddenWf.consAnon (v := target)
        (fun _ _ _ _ _ _ _ _ hr => by cases Read.shrBorrow_inv hr)
        (by simp [target, Value.hiddenOf, Value.hiddenAdt, Value.retained])
        (HiddenWf.hwrap hlook hpath.read hw (.inl rfl) hhwf₁')
    simpa [Env.consAnonList] using HiddenWf.mono hhid' hw'
  · simpa [Env.consAnonList] using HiddenConstraintsValid.consAnon target hhcv'
  · have hcsc₁' : CyclicSetsCovered Γ Ω₁ := by simpa [Env.consAnonList] using hcsc₁
    simpa [Env.consAnonList] using
      (CyclicSetsCovered.consAnon (v := target)
        (fun _ _ hr => by rw [Read.shrBorrow_inv hr]; simp [Value.IsCyclic])
        (CyclicSetsCovered.hwrap hlook hpath.read hw hcsc₁')).mono hle hhid' hDeadBack hliveF
  · simpa [Env.consAnonList, target] using
      ShcClosed.consAnon_shrBorrow hshcΩ' hwrite.read_written
        (fun h₁ h₂ h₃ h₄ => hwfΓ'.loanUnique h₁ h₂ h₃ h₄) hshc

theorem rvShrBorrowLoan_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {P : BC.Projs} {α β : Lifetime} {τ_l τ_a τ_c : BC.Value}
    {π : BC.Path} {Pi : BC.PathElems}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .noShrDeref
      (.shrLoan (some α) τ_l) π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hβh : β ∉ Γ.hidden)
    (hproj : BC.Access Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : BC.Value.AllValidLifetimes Γ τ_c) :
    RvSim D Δ Γ Ω (.shrBorrow (p ++ P))
      (.shrBorrow (some β) τ_c) Ω.toBC := by
  have hinv₀ := hinv
  obtain ⟨⟨hwfHeld, hanon, hfrozen⟩, hclosed, hacyc, hhwfH, -⟩ := hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  have hsatL : Env.LoansHiddenSat Γ Ω :=
    hsat.loansHiddenSat (by simpa [Env.consAnonList] using hhwfH.2.1.2.2)
  obtain ⟨i, Pi_p⟩ := π
  obtain ⟨v, i_l, Pi_l, hpl, hto, hal, -, hreal, hnh⟩ :=
    BorrowCheck.LLBCA.access_toBC_noShrDeref hwf hclosed hacc
  have hEl : EnvRead Ω ⟨i_l, Pi_l⟩ v :=
    place_noShrDeref_envRead hclosed hpl
  have hncl :
      PathElem.cycle ∉ (⟨i_l, Pi_l⟩ : Path).projs := by
    cases hEl with
    | base hlook _ => exact (hreal _ hlook).cycle_not_mem
  obtain ⟨Α_v, hwf_v⟩ := hwf.wellFormed_of_envRead hEl
  obtain ⟨ℓ, v_l, rfl, hto_l⟩ :=
    (toBC_shrLoan_inv (α := some α) hwf_v.fnPtrShaped hto).resolve_right
      (fun hhidden => by
        rcases hhidden with hmut | hcyc | ⟨ℓ_h, α_h, w_h, hv_h, -⟩ | hr | ⟨u, ηs, hg, -⟩
        · exact hiddenLoan_absurd hclosed hncl hEl
            hwf_v (hwf.allLive_of_envRead hEl) (Or.inl hmut)
        · exact hiddenLoan_absurd hclosed hncl hEl
            hwf_v (hwf.allLive_of_envRead hEl) (Or.inr hcyc)
        · exact hnh.1 ℓ_h α_h w_h hv_h
        · exact hr.not_plain hwf_v (hwf.allLive_of_envRead hEl) trivial
        · exact hnh.2 u ηs hg)
  have halAccess : BC.Value.AllValidLifetimes Γ.toBC (.shrLoan (some α) τ_l) :=
    access_toBC_allValid_toBC hwf (by simpa [Env.consAnonList] using hhwfH.2.2) hacc
  have hread_l :
      EnvRead Ω ((⟨i_l, Pi_l⟩ : Path) ++ [PathElem.loan]) v_l :=
    hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
  obtain ⟨Α_l, hwf_vl⟩ := hwf.wellFormed_of_envRead hread_l
  have hrel_l : SharedSubtypeVTSatB D Δ Γ Ω v_l τ_l := by
    rw [← hto_l]
    exact .of_strict (hwf_vl.shared_toBC BC.ExtSubtypeMode.isShared_sharedStrict hwf.declsWf
      Value.SatBelowMode.sharedStrict)
  obtain ⟨v_out, π', hpe, hrel_outB, -⟩ :=
    placeEval_shared_subtypeB hwf (fun hb => hwf.sbToSl hb) hsatL hacyc hproj
      (.deref β rfl rfl) v_l hrel_l
      ((⟨i_l, Pi_l⟩ : Path) ++ [PathElem.loan])
      ((⟨i_l, Pi_l⟩ : Path) ++ [PathElem.loan])
      (hwf.allLive_read hread_l) halAccess.unfoldStep.2 hread_l
  have hrel_out := hrel_outB.toVTSat
  obtain ⟨Α_out, hwf_out⟩ :=
    hwf.wellFormed_of_envRead
      (hpe.envRead_output hread_l).choose_spec
  obtain ⟨Ω₁, v_out₁, henl, hinv₁, hΩ₁, hres, herase⟩ :=
    hpe.enlargeWalk hβ rfl (Env.CyclicSetsEq.refl Ω) hinv₀ rfl
      (hiddenWrapSite_enterLoan_read hwf hβ hEl hαβ)
  have hwf₁ := hinv₁.wellFormedAndLive
  have hagree₁ := hwf₁.toWellFormed.cyclicSetsAgree
  obtain ⟨⟨-, hanon₁, hfrozen₁⟩, hclosed₁, -, hhwf₁, hhcv₁, hcsc₁⟩ := hinv₁
  obtain ⟨x, hpl₁, hxe⟩ := hpl.cyclicSetsEq hΩ₁ hagree₁
  obtain ⟨u_l, rfl, hu_l⟩ := Value.eq_shrLoan_of_eraseCyclicSets hxe.symm
  have hclosed₁' : Env.ClosedCycles Ω₁ := by
    simpa [Env.consAnonList] using hclosed₁
  have hx : EnvRead Ω₁ ⟨i_l, Pi_l⟩ (.shrLoan true ℓ (some α) u_l) :=
    place_noShrDeref_envRead hclosed₁' hpl₁
  obtain ⟨v_a, hpe₁, -⟩ := hpe.cyclicSetsEq hΩ₁ hagree₁
    (hx.append (Read.shrLoan rfl rfl (Read.base rfl rfl))) hu_l.symm
  obtain ⟨root, hlook, hpath, hjust⟩ := hres
  have hva : v_a = v_out₁ :=
    EnvRead.det (hpe₁.read_endpoint (hx.append (Read.shrLoan rfl rfl (Read.base rfl rfl))))
      (EnvRead.base hlook hpath.read)
  subst hva
  obtain ⟨ℓ', hfresh⟩ := exists_freshLoanSet Ω₁.loanSet
  have hfreshΩ : Ω₁.FreshLoan ℓ' := fun hmem =>
    hfresh (by simpa [Env.loanSet] using hmem)
  obtain ⟨out, hw⟩ := read_write_exists hpath.read (.shrLoan false ℓ' (some β) v_a)
  have hwrite : EnvWrite Ω₁ π' (.shrLoan false ℓ' (some β) v_a)
      (Ω₁.update π'.pos out) := .base hlook hw rfl
  obtain ⟨hwf', hanon', hfrozen', hclosed', hto'⟩ :=
    hiddenWrap_preserves hwf₁ hanon₁ hfrozen₁ hclosed₁' hlook hpath hjust hβ hfreshΩ hwrite
  have hD : D.WellFormed := hwf.declsWf
  have hhwf₁' : HiddenWf D Γ Ω₁ := by simpa [Env.consAnonList] using hhwf₁
  have hread_a : EnvRead Ω₁ π' v_a := EnvRead.base hlook hpath.read
  have hhwf'' : HiddenWf D Γ (Ω₁.update π'.pos out) :=
    HiddenWf.hwrap hlook hpath.read hw (.inl rfl) hhwf₁'
  have hread_a' : EnvRead (Ω₁.update π'.pos out) ⟨π'.pos, π'.projs ++ [PathElem.loan]⟩ v_a :=
    (show EnvRead (Ω₁.update π'.pos out) ⟨π'.pos, π'.projs⟩ _ from hwrite.read_written).append
      (Read.shrLoan rfl rfl (Read.base rfl rfl))
  obtain ⟨Γ', hΓ'close, hle, htoBC, hext, hshc, hshcΩ', hprov⟩ :=
    LftCtx.exists_shcClose β hβh hhwf'' hread_a'
  have hhid' : Γ'.hidden = Γ.hidden := hext.2.2.1
  have hlive' : Γ'.live = Γ.live := hext.1
  have hfrz' : Γ'.frozen = Γ.frozen := hext.2.1
  have hliveF : ∀ a, BC.LftLive Γ a → BC.LftLive Γ' a := fun a ha => by
    show a ∈ Γ'.live
    rw [hlive']
    exact ha
  have hDeadBack : ∀ γ : Option Lifetime, BC.LftDead Γ' γ → BC.LftDead Γ γ := by
    intro γ hdead
    cases γ with
    | none => exact BC.LftDead.empty
    | some x =>
        refine BC.LftDead.mem (fun hl => hdead.not_live ?_)
        show x ∈ Γ'.live
        rw [hlive']
        exact hl
  obtain ⟨Α_a, hwf_a⟩ := hwf₁.wellFormed_of_envRead hread_a
  have hm := BC.ExtSubtypeMode.isShared_sharedExists (some β)
  have hrel_c : SharedSubtypeVT D Δ Γ' (.sharedExists (some β)) v_a τ_c ∧
      ∃ U : List (Option Lifetime), (∀ u ∈ U, BC.LftLe Γ' (some β) u) ∧
        Value.BoundAtLoan (Ω₁.update π'.pos out) U (.shrLoan false ℓ' (some β) v_a) ∧
        SharedSubtypeVTB.UpToSat U D Δ Γ' (.sharedExists (some β)) v_a τ_c := by
    obtain ⟨m_out, hmd_out, hrel_out, -⟩ := hrel_out
    rcases hmd_out.1 with hm₀ | ⟨ρ, hm₀⟩
    · subst hm₀
      have hwfτa : BC.Value.WellFormed D Δ.toBC τ_a :=
        (hrel_out.wellFormed hD hwf_out).toWF (hrel_out.closed hD hwf_out)
      have hstr : SharedSubtypeVT D Δ Γ' .sharedStrict v_a τ_a :=
        (SharedSubtypeVT.of_eraseCyclicSets hrel_out herase.symm).mono_of_wf hD hwf_a hle
      have hst := BC.ExtSubtypeMode.isShared_sharedStrict
      have hstrict_c := SharedSubtypeVT.trans_strict hD hwf_a hstr
        ((BC.SharedSubtype.toExt hst hss).mono_ext hD hle hwfτa)
      exact ⟨hstrict_c.liftStrict Γ' hm hshc, [some β],
        fun u hu => (List.mem_singleton.mp hu) ▸ BC.LftLe.refl rfl,
        Value.BoundAtLoan.loanSelf hwrite.read_written (List.mem_singleton_self _),
        SharedSubtypeVTB.UpToSat.of_view hD (BC.ExtSubtypeMode.isShared_sharedExists _)
          (SharedSubtypeVTB.liftStrict Γ' hm hshc (hstrict_c.toVTB_strict rfl []))⟩
    · /- TODO(exadt-w3): mode lowering. The bounded shared access (`placeEval_shared_subtypeB`)
         only exposes some live shared mode `shared-exists(ρ)` for the place reached through
         `deref β`; it must also expose `Γ ⊢ β ≤ ρ` (the walk enters loans/borrows above `β`),
         after which `SharedSubtypeVTB.shrBorrow_deref` with `BC.SharedSubtype.toExt hss` (and
         the recorded constraints `hshc`) concludes in `Γ'`, for the view and for its bounded
         form. The bounded form is bounded by the bounds of the access (`hrel_outB`), with
         `Value.BoundAtLoan` for the new loan (the bounds of the outer loan and the initial
         lifetimes crossed by the access, `HiddenLogicalRead.trans`), not by `[β]`. -/
      sorry
  have hrel_c₁ := hrel_c.1
  let target := Value.shrBorrow ℓ' β τ_c (some β) τ_c
  have hwfτc : BC.Value.WellFormed D Δ.toBC τ_c :=
    hrel_c₁.wellFormedWF hD hwf_a
  have hwfTarget : target.WellFormed D Δ Γ' ∅ :=
    ⟨BC.ExtSubtype.refl_ext _, BC.LftLe.refl rfl, hwfτc, hwfτc⟩
  have halTarget : target.AllValidLifetimes Γ :=
    ⟨hβ, hal_c, by simpa [BC.LftLiveOpt] using hβ, hal_c⟩
  have hcoreΓ' := Env.CoreSimInvariant.addHiddenConstraints (held := []) hext
    (by simpa [Env.consAnonList] using HiddenWf.hwrap hlook hpath.read hw (.inl rfl) hhwf₁')
    ⟨by simpa [Env.consAnonList] using hwf', hanon', hfrozen'⟩
  have hwfΓ' : Env.WellFormedAndLive D Δ Γ' (Ω₁.update π'.pos out) := by
    simpa [Env.consAnonList] using hcoreΓ'.wellFormedAndLive
  have hwfResult :
      Env.WellFormedAndLive D Δ Γ' (Env.consAnon target (Ω₁.update π'.pos out)) :=
    wf_consAnon_shrBorrow_existing hwfΓ' hwfTarget
      (Value.AllValidLifetimes.monoLive hliveF halTarget)
      ⟨π', false, some β, v_a, hwrite.read_written, BC.LftLe.refl rfl, hrel_c.2⟩
  have hhcv' : HiddenConstraintsValid Γ' (Ω₁.update π'.pos out) := by
    have hhcv₁' : HiddenConstraintsValid Γ Ω₁ := by simpa [Env.consAnonList] using hhcv₁
    exact HiddenConstraintsValid.shcClose (HiddenConstraintsValid.hwrap hlook hpath.read hw hhcv₁')
      hle hhid' hwrite.read_written (BC.LftLe.refl rfl)
      (fun hb => by
        obtain ⟨π_l, vis, ρ, v_l, hr, hl, -⟩ := hwfΓ'.sbToSl hb
        exact ⟨π_l, vis, ρ, v_l, hr, hl⟩)
      (fun h₁ h₂ h₃ h₄ => hwfΓ'.loanUnique h₁ h₂ h₃ h₄) hprov
  have heval : EvalRv D Δ Γ Ω (.shrBorrow (p ++ P)) target Γ' (Ω₁.update π'.pos out) :=
    .shrBorrowLoan rfl henl hpl₁ hβ hαβ hpe₁ hΓ'close hhcv' hrel_c₁ hal_c hfreshΩ hwrite rfl
  refine ⟨Γ', _, target, heval, htoBC, ?_, hto'.trans hΩ₁.toBC.symm,
    (by simp only [target, Value.toBC]; rfl)⟩
  refine ⟨⟨by simpa [Env.consAnonList, target] using hwfResult,
      hcoreΓ'.anonDroppable,
      Env.OuterFramesFrozen.mono (by rw [hfrz']) (by rw [hhid']) hfrozen'⟩,
    Env.ClosedCycles.consAnon (w := target) hclosed' Value.ClosedCycles.shrBorrow,
    heval.borrowDepAcyclic hacyc hwfResult.toWellFormed, ?_, ?_, ?_, ?_⟩
  · have hw' := HiddenWf.consAnon (v := target)
        (fun _ _ _ _ _ _ _ _ hr => by cases Read.shrBorrow_inv hr)
        (by simp [target, Value.hiddenOf, Value.hiddenAdt, Value.retained])
        (HiddenWf.hwrap hlook hpath.read hw (.inl rfl) hhwf₁')
    simpa [Env.consAnonList] using HiddenWf.mono hhid' hw'
  · simpa [Env.consAnonList] using HiddenConstraintsValid.consAnon target hhcv'
  · have hcsc₁' : CyclicSetsCovered Γ Ω₁ := by simpa [Env.consAnonList] using hcsc₁
    simpa [Env.consAnonList] using
      (CyclicSetsCovered.consAnon (v := target)
        (fun _ _ hr => by rw [Read.shrBorrow_inv hr]; simp [Value.IsCyclic])
        (CyclicSetsCovered.hwrap hlook hpath.read hw hcsc₁')).mono hle hhid' hDeadBack hliveF
  · simpa [Env.consAnonList, target] using
      ShcClosed.consAnon_shrBorrow hshcΩ' hwrite.read_written
        (fun h₁ h₂ h₃ h₄ => hwfΓ'.loanUnique h₁ h₂ h₃ h₄) hshc

theorem rvMutBorrow_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {τ_p τ_c : BC.Value} {π : BC.Path}
    {α β : Lifetime} {Ω_r' : BC.Env} (η : Equiv.Perm SymbolId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p .mut τ_c π)
    (hcompat : BC.Compat D τ_p τ_c)
    (hwfτ : BC.Value.AllValidLifetimes Γ τ_p)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hαh : α ∉ Γ.hidden) (hpbc : BC.Value.AllValidLifetimes Γ.toBC τ_p)
    (hwr : BC.EnvWrite (Ω.toBCWithSymbols η) π (.mutLoan (some α) τ_p) Ω_r') :
    ∃ Γ' Ω' v, EvalRv D Δ Γ Ω (.mutBorrow p) v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
      Env.SimInvariant D Δ Γ' [v] Ω' ∧ Ω'.toBCWithSymbols η = Ω_r' ∧
      v.toBCWithSymbols η = .mutBorrow (some β) τ_p τ_c := by
  have hw := hinv.core.wellFormedAndLive
  have hwc := access_toBCWithSymbols_wellFormed η hw hacc
  have hcp : τ_p.Closed :=
    (hcompat.closed_iff hw.declsWf).mpr (access_toBCWithSymbols_closed η hw hacc)
  have hwp := (BC.Compat.wellFormedL_iff hw.declsWf hcompat hcp).mpr hwc
  have ha₀ : BC.EnvAccess Γ Ω.toBC p .mut (τ_c.substSymbols η.symm) π := by
    simpa only [toBCWithSymbols_perm_pullback] using hacc.substSymbols η.symm
  have hwr₀ : BC.EnvWrite Ω.toBC π (.mutLoan (some α) (τ_p.substSymbols η.symm))
      (Ω_r'.substSymbols η.symm) := by
    simpa only [toBCWithSymbols_perm_pullback, BC.Value.substSymbols] using
      hwr.substSymbols η.symm
  have hl₀ := (allValidLifetimes_substSymbols η.symm Γ τ_p).mpr hwfτ
  obtain ⟨Γ', Ω', v, he, hΓ', hi, hb, ht⟩ := rvMutBorrow_sim hinv ha₀
    (hcompat.substSymbolsRec hwp hwc hwfτ.toLCv (access_toBCWithSymbols_valid η hw hacc).toLCv
      η.symm) hl₀ hβ hαβ hαh ((allValidLifetimes_substSymbols η.symm Γ.toBC τ_p).mpr hpbc)
    hwr₀
  refine ⟨Γ', Ω', v, he, hΓ', hi, ?_, ?_⟩
  · exact (congrArg (BC.Env.substSymbols η) hb).trans (env_substSymbols_perm_symm ..)
  · simpa only [Value.toBCWithSymbols, BC.Value.substSymbols, substSymbols_perm_symm] using
      congrArg (BC.Value.substSymbols η) ht

theorem rvResBorrow_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {τ_p τ_c τ_f : BC.Value} {π : BC.Path}
    {α β : Lifetime} {Ω_r' : BC.Env} (η : Equiv.Perm SymbolId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p .mut τ_c π)
    (hα : LftLive Γ α) (hβ : LftLive Γ β) (hab : BC.LftLe Γ (some α) (some β))
    (hpc : BC.Compat D τ_p τ_c) (hpf : BC.Compat D τ_p τ_f)
    (halp : τ_p.AllValidLifetimes Γ) (half : τ_f.AllValidLifetimes Γ)
    (hαh : α ∉ Γ.hidden) (hβh : β ∉ Γ.hidden) (hpbc : τ_p.AllValidLifetimes Γ.toBC)
    (hfbc : τ_f.AllValidLifetimes Γ.toBC)
    (hwr : BC.EnvWrite (Ω.toBCWithSymbols η) π
      (.resLoan (some α) τ_p τ_c (some β) τ_f) Ω_r') :
    ∃ Γ' Ω' v, EvalRv D Δ Γ Ω (.resBorrow p) v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
      Env.SimInvariant D Δ Γ' [v] Ω' ∧ Ω'.toBCWithSymbols η = Ω_r' ∧
      v.toBCWithSymbols η = .resBorrow (some α) τ_p (some β) τ_f := by
  have hw := hinv.core.wellFormedAndLive
  have hwc := access_toBCWithSymbols_wellFormed η hw hacc
  have hcp : τ_p.Closed :=
    (hpc.closed_iff hw.declsWf).mpr (access_toBCWithSymbols_closed η hw hacc)
  have hwp := (BC.Compat.wellFormedL_iff hw.declsWf hpc hcp).mpr hwc
  have hwf := (BC.Compat.wellFormedL_iff hw.declsWf hpf hcp).mp hwp
  have ha₀ : BC.EnvAccess Γ Ω.toBC p .mut (τ_c.substSymbols η.symm) π := by
    simpa only [toBCWithSymbols_perm_pullback] using hacc.substSymbols η.symm
  have hwr₀ : BC.EnvWrite Ω.toBC π
      (.resLoan (some α) (τ_p.substSymbols η.symm) (τ_c.substSymbols η.symm)
        (some β) (τ_f.substSymbols η.symm)) (Ω_r'.substSymbols η.symm) := by
    simpa only [toBCWithSymbols_perm_pullback, BC.Value.substSymbols] using
      hwr.substSymbols η.symm
  obtain ⟨Γ', Ω', v, he, hΓ', hi, hb, ht⟩ := rvResBorrow_sim hinv ha₀ hα hβ hab
    (hpc.substSymbolsRec hwp hwc halp.toLCv (access_toBCWithSymbols_valid η hw hacc).toLCv η.symm)
    (hpf.substSymbolsRec hwp hwf halp.toLCv half.toLCv η.symm)
    ((allValidLifetimes_substSymbols η.symm Γ τ_p).mpr halp)
    ((allValidLifetimes_substSymbols η.symm Γ τ_f).mpr half) hαh hβh
    ((allValidLifetimes_substSymbols η.symm Γ.toBC τ_p).mpr hpbc)
    ((allValidLifetimes_substSymbols η.symm Γ.toBC τ_f).mpr hfbc) hwr₀
  refine ⟨Γ', Ω', v, he, hΓ', hi, ?_, ?_⟩
  · exact (congrArg (BC.Env.substSymbols η) hb).trans (env_substSymbols_perm_symm ..)
  · simpa only [Value.toBCWithSymbols, BC.Value.substSymbols, substSymbols_perm_symm] using
      congrArg (BC.Value.substSymbols η) ht

theorem rvShrBorrowFresh_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {τ_a τ_c : BC.Value} {π : BC.Path}
    {α β : Lifetime} {Ω_r' : BC.Env} (η : Equiv.Perm SymbolId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p .noShrDeref τ_a π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β)) (hαh : α ∉ Γ.hidden)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : τ_c.AllValidLifetimes Γ)
    (hwr : BC.EnvWrite (Ω.toBCWithSymbols η) π (.shrLoan (some α) τ_a) Ω_r') :
    ∃ Γ' Ω' v, EvalRv D Δ Γ Ω (.shrBorrow p) v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
      Env.SimInvariant D Δ Γ' [v] Ω' ∧ Ω'.toBCWithSymbols η = Ω_r' ∧
      v.toBCWithSymbols η = .shrBorrow (some β) τ_c := by
  have hw := hinv.core.wellFormedAndLive
  have hwa := access_toBCWithSymbols_wellFormed η hw hacc
  have ha₀ : BC.EnvAccess Γ Ω.toBC p .noShrDeref (τ_a.substSymbols η.symm) π := by
    simpa only [toBCWithSymbols_perm_pullback] using hacc.substSymbols η.symm
  have hwr₀ : BC.EnvWrite Ω.toBC π (.shrLoan (some α) (τ_a.substSymbols η.symm))
      (Ω_r'.substSymbols η.symm) := by
    simpa only [toBCWithSymbols_perm_pullback, BC.Value.substSymbols] using
      hwr.substSymbols η.symm
  have hca := access_toBCWithSymbols_closed η hw hacc
  have hs₀ := (BC.SharedSubtype.substSymbols_of_compatRec (h := hss) (hw := hwa)
    (hcv := hca) (hcw := (hss.closed_iff hw.declsWf).mp hca))
    hw.declsWf (fun hw hl => compat_substSymbols_wellFormedL η.symm hw hl)
  obtain ⟨Γ', Ω', v, he, hΓ', hi, hb, ht⟩ := rvShrBorrowFresh_sim hinv ha₀ hβ hαβ hαh hs₀
    ((allValidLifetimes_substSymbols η.symm Γ τ_c).mpr hal_c) hwr₀ hw.declsWf
  refine ⟨Γ', Ω', v, he, hΓ', hi, ?_, ?_⟩
  · exact (congrArg (BC.Env.substSymbols η) hb).trans (env_substSymbols_perm_symm ..)
  · simpa only [Value.toBCWithSymbols, BC.Value.substSymbols, substSymbols_perm_symm] using
      congrArg (BC.Value.substSymbols η) ht

theorem rvShrBorrowBorrow_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {P : BC.Projs} {α β : Lifetime}
    {τ_l τ_a τ_c : BC.Value} {π_b : BC.Path} {Pi : BC.PathElems}
    (η : Equiv.Perm SymbolId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p .immut
      (.shrBorrow (some α) τ_l) π_b)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hβh : β ∉ Γ.hidden)
    (hproj : BC.Access Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : τ_c.AllValidLifetimes Γ) :
    ∃ Γ' Ω' v, EvalRv D Δ Γ Ω (.shrBorrow (p ++ .deref :: P)) v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
      Env.SimInvariant D Δ Γ' [v] Ω' ∧
      Ω'.toBCWithSymbols η = Ω.toBCWithSymbols η ∧
      v.toBCWithSymbols η = .shrBorrow (some β) τ_c := by
  have hw := hinv.core.wellFormedAndLive
  have hwl := BC.Value.WellFormedL.shrBorrow_iff.mp
    (access_toBCWithSymbols_wellFormed η hw hacc)
  have hwa := hproj.wellFormed hwl
  have ha₀ : BC.EnvAccess Γ Ω.toBC p .immut
      (.shrBorrow (some α) (τ_l.substSymbols η.symm)) π_b := by
    simpa only [toBCWithSymbols_perm_pullback, BC.Value.substSymbols] using
      hacc.substSymbols η.symm
  have hvl := access_toBCWithSymbols_valid η hw hacc
  replace hvl := BC.Value.AllValidLifetimes_shrBorrow.mp hvl
  have hca := hproj.closed (access_toBCWithSymbols_closed η hw hacc).2
  have hs₀ := (BC.SharedSubtype.substSymbols_of_compatRec (h := hss) (hw := hwa)
    (hcv := hca) (hcw := (hss.closed_iff hw.declsWf).mp hca))
    hw.declsWf (fun hw hl => compat_substSymbols_wellFormedL η.symm hw hl)
  obtain ⟨Γ', Ω', v, he, hΓ', hi, hb, ht⟩ := rvShrBorrowBorrow_sim hinv hsat ha₀ hβ hαβ hβh
    (hproj.substSymbols η.symm) hs₀
    ((allValidLifetimes_substSymbols η.symm Γ τ_c).mpr hal_c)
  refine ⟨Γ', Ω', v, he, hΓ', hi, congrArg (BC.Env.substSymbols η) hb, ?_⟩
  simpa only [Value.toBCWithSymbols, BC.Value.substSymbols, substSymbols_perm_symm] using
    congrArg (BC.Value.substSymbols η) ht

theorem rvShrBorrowLoan_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {P : BC.Projs} {α β : Lifetime}
    {τ_l τ_a τ_c : BC.Value} {π : BC.Path} {Pi : BC.PathElems}
    (η : Equiv.Perm SymbolId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p .noShrDeref
      (.shrLoan (some α) τ_l) π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hβh : β ∉ Γ.hidden)
    (hproj : BC.Access Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : τ_c.AllValidLifetimes Γ) :
    ∃ Γ' Ω' v, EvalRv D Δ Γ Ω (.shrBorrow (p ++ P)) v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
      Env.SimInvariant D Δ Γ' [v] Ω' ∧
      Ω'.toBCWithSymbols η = Ω.toBCWithSymbols η ∧
      v.toBCWithSymbols η = .shrBorrow (some β) τ_c := by
  have hw := hinv.core.wellFormedAndLive
  have hwl := BC.Value.WellFormedL.shrLoan_iff.mp
    (access_toBCWithSymbols_wellFormed η hw hacc)
  have hwa := hproj.wellFormed hwl
  have ha₀ : BC.EnvAccess Γ Ω.toBC p .noShrDeref
      (.shrLoan (some α) (τ_l.substSymbols η.symm)) π := by
    simpa only [toBCWithSymbols_perm_pullback, BC.Value.substSymbols] using
      hacc.substSymbols η.symm
  have hvl := access_toBCWithSymbols_valid η hw hacc
  replace hvl := BC.Value.AllValidLifetimes_shrLoan.mp hvl
  have hca := hproj.closed (access_toBCWithSymbols_closed η hw hacc).2
  have hs₀ := (BC.SharedSubtype.substSymbols_of_compatRec (h := hss) (hw := hwa)
    (hcv := hca) (hcw := (hss.closed_iff hw.declsWf).mp hca))
    hw.declsWf (fun hw hl => compat_substSymbols_wellFormedL η.symm hw hl)
  obtain ⟨Γ', Ω', v, he, hΓ', hi, hb, ht⟩ := rvShrBorrowLoan_sim hinv hsat ha₀ hβ hαβ hβh
    (hproj.substSymbols η.symm) hs₀
    ((allValidLifetimes_substSymbols η.symm Γ τ_c).mpr hal_c)
  refine ⟨Γ', Ω', v, he, hΓ', hi, congrArg (BC.Env.substSymbols η) hb, ?_⟩
  simpa only [Value.toBCWithSymbols, BC.Value.substSymbols, substSymbols_perm_symm] using
    congrArg (BC.Value.substSymbols η) ht

/-- Opening keeps nonempty lifetimes nonempty, and does not create `∅`. -/
private theorem lftsSat_ne_none_of_openLft :
    ∀ (τ : BC.Value) (k : Nat) (βs : List (Option Lifetime)),
      (τ.openLft k βs).LftsSat (· ≠ none) → τ.LftsSat (· ≠ none) := by
  have hv : ∀ {α : Option BC.LftVar} {k : Nat} {βs : List (Option Lifetime)},
      α.bind (BC.LftVar.openLft k βs) ≠ none → α ≠ none := by
    rintro α k βs h rfl
    exact h rfl
  have hl : ∀ {τs : List BC.Value} {k : Nat} {βs : List (Option Lifetime)},
      (∀ τ ∈ τs, ∀ (k : Nat) (βs : List (Option Lifetime)),
        (τ.openLft k βs).LftsSat (· ≠ none) → τ.LftsSat (· ≠ none)) →
      BC.Values.LftsSat (· ≠ none) (τs.map (BC.Value.openLft k βs)) →
        BC.Values.LftsSat (· ≠ none) τs := by
    intro τs k βs ih h
    rw [BC.Values.lftsSat_iff] at h ⊢
    exact fun τ hτ => ih τ hτ k βs (h _ (List.mem_map_of_mem hτ))
  intro τ
  induction τ using BC.Value.induct with
  | lit l => intro _ _ _; trivial
  | var a => intro _ _ _; trivial
  | symbolic s l => intro _ _ _; trivial
  | bot τ _ => intro _ _ _; trivial
  | tuple τs ih =>
      intro k βs h
      simp only [BC.Value.openLft, BC.Value.LftsSat] at h ⊢
      exact hl ih h
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro k βs h
      simp only [BC.Value.openLft, BC.Value.LftsSat] at h ⊢
      exact ⟨hv h.1, ihp k βs h.2.1, ihc k βs h.2.2⟩
  | shrBorrow α τ ih =>
      intro k βs h
      simp only [BC.Value.openLft, BC.Value.LftsSat] at h ⊢
      exact ⟨hv h.1, ih k βs h.2⟩
  | mutLoan α τ ih =>
      intro k βs h
      simp only [BC.Value.openLft, BC.Value.LftsSat] at h ⊢
      exact ⟨hv h.1, ih k βs h.2⟩
  | shrLoan α τ ih =>
      intro k βs h
      simp only [BC.Value.openLft, BC.Value.LftsSat] at h ⊢
      exact ⟨hv h.1, ih k βs h.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro k βs h
      simp only [BC.Value.openLft, BC.Value.LftsSat] at h ⊢
      exact ⟨hv h.1, hv h.2.1, ihp k βs h.2.2.1, ihf k βs h.2.2.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro k βs h
      simp only [BC.Value.openLft, BC.Value.LftsSat] at h ⊢
      exact ⟨hv h.1, hv h.2.1, ihp k βs h.2.2.1, ihc k βs h.2.2.2.1, ihf k βs h.2.2.2.2⟩
  | box τ ih =>
      intro k βs h
      simp only [BC.Value.openLft, BC.Value.LftsSat] at h ⊢
      exact ih k βs h
  | adt T αs τs ih =>
      intro k βs h
      simp only [BC.Value.openLft, BC.Value.LftsSat] at h ⊢
      refine ⟨fun α hα => hv (h.1 _ (List.mem_map_of_mem hα)), hl ih h.2⟩
  | cons T n τs υs _ ihυ =>
      intro k βs h
      simp only [BC.Value.openLft, BC.Value.LftsSat] at h ⊢
      exact hl ihυ h
  | fnPtr n C τs τ ihs ih =>
      intro k βs h
      simp only [BC.Value.openLft, BC.Value.LftsSat] at h ⊢
      exact ⟨fun _ _ => nofun, hl ihs h.2.1, ih (k + 1) βs h.2.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k βs h
      simp only [BC.Value.openLft, BC.Value.LftsSat] at h ⊢
      exact ⟨ih₀ k βs h.1, ih₁ k βs h.2⟩

/-- The lifetimes of a type whose lifetimes are live and nonempty are not `∅`. -/
private theorem allLive_lftsSat_ne_none {Γ : BC.LftCtx} {τ : BC.Value}
    (h : τ.AllLiveLifetimes Γ) : τ.LftsSat (· ≠ none) := by
  have hv : ∀ {Γ : BC.LftCtx} {α : Option BC.LftVar}, BC.LftLiveNonemptyV Γ α → α ≠ none := by
    rintro Γ α ⟨a, rfl, ha⟩
    rcases a with _ | a
    · exact ha.elim
    · exact nofun
  have hl : ∀ {Γ : BC.LftCtx} {τs : List BC.Value},
      (∀ τ ∈ τs, ∀ {Γ : BC.LftCtx}, τ.AllLiveLifetimes Γ → τ.LftsSat (· ≠ none)) →
      (∀ τ ∈ τs, τ.AllLiveLifetimes Γ) → BC.Values.LftsSat (· ≠ none) τs := by
    intro Γ τs ih h
    rw [BC.Values.lftsSat_iff]
    exact fun τ hτ => ih τ hτ (h τ hτ)
  revert Γ
  refine BC.Value.induct_open (motive := fun τ => ∀ {Γ : BC.LftCtx}, τ.AllLiveLifetimes Γ →
      τ.LftsSat (· ≠ none)) ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse τ
  case lit => intros; trivial
  case var => intros; trivial
  case bot => intros; trivial
  case symbolic => intros; trivial
  case tuple =>
    intro τs ih Γ h
    simp only [BC.Value.LftsSat]
    exact hl ih (BC.Value.AllLiveLifetimes_tuple.mp h)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ h
    obtain ⟨hα, hp, hc⟩ := BC.Value.AllLiveLifetimes_mutBorrow.mp h
    exact ⟨hv hα, ihp hp, ihc hc⟩
  case shrBorrow =>
    intro α τ ih Γ h
    obtain ⟨hα, hτ⟩ := BC.Value.AllLiveLifetimes_shrBorrow.mp h
    exact ⟨hv hα, ih hτ⟩
  case mutLoan =>
    intro α τ ih Γ h
    obtain ⟨hα, hτ⟩ := BC.Value.AllLiveLifetimes_mutLoan.mp h
    exact ⟨hv hα, ih hτ⟩
  case shrLoan =>
    intro α τ ih Γ h
    obtain ⟨hα, hτ⟩ := BC.Value.AllLiveLifetimes_shrLoan.mp h
    exact ⟨hv hα, ih hτ⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ h
    obtain ⟨hα, hβ, hp, hc, hf⟩ := BC.Value.AllLiveLifetimes_resLoan.mp h
    exact ⟨hv hα, hv hβ, ihp hp, ihc hc, ihf hf⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ h
    obtain ⟨hα, hβ, hp, hf⟩ := BC.Value.AllLiveLifetimes_resBorrow.mp h
    exact ⟨hv hα, hv hβ, ihp hp, ihf hf⟩
  case box =>
    intro τ ih Γ h
    exact ih (BC.Value.AllLiveLifetimes_box.mp h)
  case adt =>
    intro T αs τs ih Γ h
    obtain ⟨hαs, hτs⟩ := BC.Value.AllLiveLifetimes_adt.mp h
    simp only [BC.Value.LftsSat]
    exact ⟨fun α hα => hv (hαs α hα), hl ih hτs⟩
  case cons =>
    intro T n τs υs _ ihυ Γ h
    simp only [BC.Value.LftsSat]
    exact hl ihυ (BC.Value.AllLiveLifetimes_cons.mp h)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ h
    obtain ⟨h₀, h₁⟩ := BC.Value.AllLiveLifetimes_ifThenElse.mp h
    exact ⟨ih₀ h₀, ih₁ h₁⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ h
    obtain ⟨βs, -, -, hτs, hτ⟩ := BC.Value.AllLiveLifetimes_fnPtr.mp h
    simp only [BC.Value.LftsSat]
    refine ⟨fun _ _ => nofun, ?_, lftsSat_ne_none_of_openLft τ 0 (βs.map some)
      ((ihop 0 (βs.map some)).2 hτ)⟩
    rw [BC.Values.lftsSat_iff]
    exact fun τ' hτ' => lftsSat_ne_none_of_openLft τ' 0 (βs.map some)
      ((ihop 0 (βs.map some)).1 τ' hτ' (hτs τ' hτ'))

/-- **An extension by constraints with live longer endpoints kills nothing**: a
    lifetime of `Γ` or one of the opened `β⃗` stays live in `Γ ∪ {β⃗, C}` when the
    longer endpoint of every constraint of `C` is such a lifetime. -/
theorem mem_extend_live_of_longer_live {Γ : BC.LftCtx} {βs : List Lifetime}
    {C : List BC.LftOptConstraint}
    (hC : ∀ c ∈ C, ∃ y, c.longer = some y ∧ (y ∈ Γ.live ∨ y ∈ βs)) {x : Lifetime}
    (hx : x ∈ Γ.live ∨ x ∈ βs) : x ∈ (Γ.extend βs C).live := by
  rw [BC.LftCtx.extend_eq_killSet]
  simp only [BC.LftCtx.killSet, Finset.mem_filter]
  refine ⟨BC.LftCtx.mem_extendPre_live.mpr hx, ?_⟩
  rintro ⟨α, hα, -⟩
  obtain ⟨-, c, hc, -, hd⟩ := BC.LftCtx.mem_extendKilled.mp hα
  obtain ⟨y, hy, hyl⟩ := hC c hc
  rw [hy] at hd
  exact BC.LftDead.some_iff.mp hd (BC.LftCtx.mem_extendPre_live.mpr hyl)

/-- The longer endpoints of the opened constraints of an instantiated signature are
    lifetime arguments. -/
theorem sig_openFree_longer_mem {f_d : BC.FunDecl} (hwf : f_d.WellFormed D)
    {βs : List Lifetime} {κs : List (Option Lifetime)} (hlen : κs.length = f_d.lifetimes.length)
    {τs : List BC.Value} {n : Nat} {C : List BC.LftVarConstraint} {τs' : List BC.Value}
    {τ' : BC.Value} (hshape : f_d.sig βs κs τs = .fnPtr n C τs' τ') :
    ∀ c ∈ BC.LftVarConstraint.openFree (βs.map some) C, c.longer ∈ κs := by
  rw [BC.FunDecl.sig] at hshape
  injection hshape with hn hC
  subst hC
  rw [BC.LftOptConstraint.openFree_closeBody]
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact BC.TypeDecl.lftArg_mem
    (by simpa [BC.TypeDecl.boundLifetimes, BC.FunDecl.binders] using (hwf.validLftCtx c₀ hc₀).2)
    (by simp [BC.FunDecl.binders, hlen])

/-- The function pointer built by `Rv-FnPtr` is well formed and has valid
    lifetimes. -/
private theorem Value.WellFormed.of_rvFnPtr {Δ : TyVarCtx} {Γ : LftCtx} {Γ' : BC.LftCtx}
    {f : String} {f_d : BC.FunDecl} {n : Nat} {κs : List BC.LftVar} {τs : List BC.Value}
    {βs : List Lifetime} {τ_fn : BC.Value} {C : List BC.LftVarConstraint}
    {τs' : List BC.Value} {τ' : BC.Value}
    (hD : D.WellFormed) (hf : D.HasFunDecl f f_d)
    (hlκ : κs.length = f_d.lifetimes.length) (hlτ : τs.length = f_d.typeVars.length)
    (hfresh : BC.Fresh n βs (Γ.lifetimes ∪ BC.LftVar.lifetimesOf κs ∪ BC.Values.allLifetimes τs))
    (hsig : τ_fn = D.fnSig f βs (BC.LftVar.openFreeList (βs.map some) κs) τs)
    (hshape : τ_fn = .fnPtr n C τs' τ')
    (hκ : ∀ κ ∈ κs, BC.LftLiveNonempty (Γ.addLives βs) (BC.LftVar.openFree (βs.map some) κ))
    (hΓ' : Γ' = Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C))
    (hτl : ∀ τ_j ∈ τs, BC.Value.AllLiveLifetimes Γ τ_j)
    (hτw : ∀ τ_j ∈ τs, BC.Value.WellFormed D Δ.toBC τ_j)
    (hτsym : ∀ τ_j ∈ τs, τ_j.symbols = ∅)
    (hmove : ∀ j τ_j, τs[j]? = some τ_j → f_d.moveClause j = true →
      τ_j.isMoveable D Δ.toBC)
    (hforget : ∀ j τ_j, τs[j]? = some τ_j → f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC Γ' ∅ false τ_j) :
    (Value.fnPtr f τs τ_fn τ_fn).WellFormed D Δ Γ ∅ ∧
      Value.AllValidLifetimes Γ (.fnPtr f τs τ_fn τ_fn) := by
  have hfdecl := hD.2 f f_d hf
  have hsigeq : τ_fn = f_d.sig βs (BC.LftVar.openFreeList (βs.map some) κs) τs :=
    hsig.trans (hf.fnSig_eq _ _ _)
  have hlenβ : βs.length = n := hfresh.1
  have hβ : BC.Fresh βs.length βs Γ.lifetimes :=
    hlenβ ▸ hfresh.mono fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hτc : ∀ τ ∈ τs, τ.Closed := fun τ hτ => (hτw τ hτ).closed
  have hτv : ∀ τ ∈ τs, τ.AllValidLifetimes Γ := fun τ hτ => (hτl τ hτ).allValid
  have hκ' : ∀ κ ∈ BC.LftVar.openFreeList (βs.map some) κs,
      BC.LftLiveOpt (Γ.addLives βs) κ := by
    intro κ hκm
    obtain ⟨κ₀, hκ₀, rfl⟩ := List.mem_map.mp hκm
    exact (hκ κ₀ hκ₀).liveOpt
  have hwsig := BC.FunDecl.sig_wellFormed hD hf (Δ := Δ.toBC) βs
    (BC.LftVar.openFreeList (βs.map some) κs) hlτ hτw
  have hvsig := BC.FunDecl.sig_allValid hD hf hβ hκ' hτv hτc
  rw [← hsigeq] at hwsig hvsig
  have hβsig : ∀ β ∈ βs, β ∉ τ_fn.allLifetimes := fun β hb => by
    rw [hsigeq]
    exact BC.FunDecl.not_mem_allLifetimes_sig f_d βs _ τs (Or.inl hb)
  obtain ⟨hCv, -, -⟩ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs')
    (τ := τ')
  rw [← hshape] at hCv
  have hfrX : ∀ τ_j ∈ τs, BC.Fresh n βs (Γ.lifetimes ∪ (τ_fn.allLifetimes ∪ τ_j.allLifetimes)) := by
    intro τ_j hτj
    have h1 : BC.Fresh n βs (Γ.lifetimes ∪ τ_j.allLifetimes) := hfresh.mono fun x hx => by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      · exact Finset.mem_union_right _ (BC.Values.mem_foldl_allLifetimes hτj hx)
    exact (h1.union_of_not_mem hβsig).mono fun x hx => by
      simp only [Finset.mem_union] at hx ⊢
      tauto
  have hfrF : BC.Fresh n βs (Γ.lifetimes ∪ τ_fn.allLifetimes ∪ BC.Values.allLifetimes τs) := by
    have h1 : BC.Fresh n βs (Γ.lifetimes ∪ BC.Values.allLifetimes τs) := hfresh.mono fun x hx => by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      · exact Finset.mem_union_right _ hx
    exact (h1.union_of_not_mem hβsig).mono fun x hx => by
      simp only [Finset.mem_union] at hx ⊢
      tauto
  refine ⟨⟨f_d, hf, hlτ, n, C, τs', τ', hshape,
    ⟨βs, BC.LftVar.openFreeList (βs.map some) κs, hfresh.mono fun x hx => by
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
        · exact Finset.mem_union_right _ hx,
      by simp [BC.LftVar.openFreeList, hlκ], hsigeq ▸ .refl rfl,
      hsigeq ▸ hvsig⟩,
    hwsig, hτw, hτsym, hτv, hmove, fun j τ_j hj hc => ?_,
    fun γ hγ j τ_j hj => ?_, BC.ExtSubtype.refl_ext _, hwsig, ⟨n, C, τs', τ', hshape⟩⟩,
    ⟨hτv, hvsig, hvsig⟩⟩
  · -- the forget clause, at the opening lifetimes of `Rv-FnPtr`
    exact ⟨βs, hfrF, hΓ' ▸ hforget j τ_j hj hc⟩
  · -- the `γ`-instance is the type argument itself: the extension kills nothing, so
    -- ending the type argument in it changes nothing, and its lifetimes are nonempty
    have hτj : τ_j ∈ τs := List.mem_of_getElem? hj
    have hγΓ : γ ∉ Γ.live := hγ.1
    obtain ⟨βs₁, ρ, hfr₁, hmap, hfix, -, -⟩ :=
      BC.Fresh.exists_swap (Y := Γ.lifetimes ∪ {γ} ∪ (τ_fn.allLifetimes ∪ τ_j.allLifetimes))
        (hfrX τ_j hτj)
    have hfixΓ : ∀ x ∈ Γ.lifetimes, ρ x = x := fun x hx => hfix x (Finset.mem_union_left _ hx)
    have hfixX : ∀ x ∈ τ_fn.allLifetimes ∪ τ_j.allLifetimes, ρ x = x :=
      fun x hx => hfix x (Finset.mem_union_right _ hx)
    have hE : BC.LftCtx.substLifetimes ρ
        (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C)) =
        Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C) := by
      rw [BC.LftCtx.extend_substLifetimesR, BC.LftVarConstraint.substLifetimes_openFree, hmap,
        BC.LftVarConstraint.substLifetimes_eq_self
          (fun x hx => hfixX x (Finset.mem_union_left _ (hCv x hx))),
        show BC.LftCtx.substLifetimes ρ Γ = Γ from BC.LftCtx.substLifetimes_eq_self ρ hfixΓ]
    -- the extension at `β⃗` kills nothing
    have hlong : ∀ c ∈ BC.LftVarConstraint.openFree (βs.map some) C,
        ∃ y, c.longer = some y ∧ (y ∈ Γ.live ∨ y ∈ βs) := by
      intro c hc
      have hmem := sig_openFree_longer_mem hfdecl (by simp [BC.LftVar.openFreeList, hlκ])
        (hshape.symm.trans hsigeq).symm c hc
      obtain ⟨κ₀, hκ₀, hκeq⟩ := List.mem_map.mp hmem
      have hlive := hκ κ₀ hκ₀
      rw [hκeq] at hlive
      cases hcl : c.longer with
      | none => rw [hcl] at hlive; exact hlive.elim
      | some y =>
          rw [hcl] at hlive
          exact ⟨y, rfl, BC.LftLive.addLives_iff.mp hlive⟩
    have hliveE : ∀ x, BC.LftLive Γ x →
        BC.LftLive (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C)) x := by
      intro x hx
      have hxE := mem_extend_live_of_longer_live hlong (Or.inl hx)
      rw [← hfixΓ x ((BC.LftCtx.mem_lifetimes_iff_live Γ).mpr hx), ← hE]
      exact Finset.mem_image_of_mem ρ hxE
    have hend : τ_j.endDeadLifetimes
        (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C)) = τ_j :=
      endDead_self_of_valid ((hτv τ_j hτj).mono hliveE)
    have hγβ₁ : γ ∉ βs₁ := fun hm => hfr₁.not_mem hm (by simp)
    have hγτ : γ ∉ τ_j.lifetimes := fun hm =>
      hγΓ (BC.Value.lifetimes_allLive (hτv τ_j hτj) γ hm)
    have hγA : γ ∉ (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C)).live :=
      BC.LftCtx.not_mem_extend_live hγΓ hγβ₁
    refine ⟨βs₁, BC.Value.replaceDead
        (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C)) γ τ_j,
      hfr₁.mono fun x hx => ?_, rfl, BC.Value.wellFormed_mapOptLifetimes hD _ (hτw τ_j hτj),
      fun hm => isMoveable_mapOpt_of_allLive (hτl τ_j hτj) (hmove j τ_j hj hm) _,
      fun hc => ?_⟩
    · rcases Finset.mem_union.mp hx with hx | hx
      · simp only [Finset.mem_union, Finset.mem_singleton] at hx ⊢
        tauto
      · have hx' := BC.Value.allLifetimes_mapOpt_substDead_subset _ γ τ_j hx
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx' ⊢
        tauto
    have hF₁ := BC.Forgettable.substLifetimesR ρ (hΓ' ▸ hforget j τ_j hj hc)
    rw [hE, BC.Value.substLifetimes_eq_self
      (fun x hx => hfixX x (Finset.mem_union_right _ hx)), Finset.image_empty] at hF₁
    have hF₂ := BC.Forgettable.freshBelow hD hγA hγτ (hτw τ_j hτj).toL (hτc τ_j hτj) hF₁
    rw [← BC.Value.mapOptLifetimes_id τ_j] at hF₂
    -- the type argument is its own `replace_dead` instance outside the layout annotations
    refine forgettable_mapOpt_agree hD (hτw τ_j hτj) (fun x hx => ?_)
      (Or.inr ⟨Γ, hτl τ_j hτj⟩) hF₂
    have hnd : ¬ BC.LftDead (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C))
        (some x) := fun hd => BC.LftDead.some_iff.mp hd
          (hliveE x (BC.Value.lifetimes_allLive (hτv τ_j hτj) x hx))
    simp only [BC.LftCtx.substDead, if_neg hnd]

private theorem rvFnPtr_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Γ' : BC.LftCtx} {Ω : Env}
    {f : String} {f_d : BC.FunDecl} {n : Nat} {κs : List BC.LftVar} {τs : List BC.Value}
    {βs : List Lifetime} {τ_fn : BC.Value} {C : List BC.LftVarConstraint}
    {τs' : List BC.Value} {τ' : BC.Value}
    (ν : SymbolId → SymbolId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hf : D.HasFunDecl f f_d)
    (hlκ : κs.length = f_d.lifetimes.length) (hlτ : τs.length = f_d.typeVars.length)
    (hfresh : BC.Fresh n βs (Γ.lifetimes ∪ BC.LftVar.lifetimesOf κs ∪ BC.Values.allLifetimes τs))
    (hsig : τ_fn = D.fnSig f βs (BC.LftVar.openFreeList (βs.map some) κs) τs)
    (hshape : τ_fn = .fnPtr n C τs' τ')
    (hκ : ∀ κ ∈ κs, BC.LftLiveNonempty (Γ.addLives βs) (BC.LftVar.openFree (βs.map some) κ))
    (hΓ' : Γ' = Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C))
    (hτl : ∀ τ_j ∈ τs, BC.Value.AllLiveLifetimes Γ τ_j)
    (hτw : ∀ τ_j ∈ τs, BC.Value.WellFormed D Δ.toBC τ_j)
    (hτsym : ∀ τ_j ∈ τs, τ_j.symbols = ∅)
    (hmove : ∀ j τ_j, τs[j]? = some τ_j → f_d.moveClause j = true →
      τ_j.isMoveable D Δ.toBC)
    (hforget : ∀ j τ_j, τs[j]? = some τ_j → f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC Γ' ∅ false τ_j)
    (hsigSymb : τ_fn.substSymbols ν = τ_fn) :
    ∃ Γ' Ω' v, EvalRv D Δ Γ Ω (.fnPtr f n κs τs) v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
      Env.SimInvariant D Δ Γ' [v] Ω' ∧
      Ω'.toBCWithSymbols ν = Ω.toBCWithSymbols ν ∧
      v.toBCWithSymbols ν = τ_fn := by
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc, hhwf, hhcv, hcsc, hshc⟩ := hinv
  have hwf₀ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hwf
  obtain ⟨hwt, hal⟩ := Value.WellFormed.of_rvFnPtr hwf₀.declsWf hf hlκ hlτ hfresh hsig hshape
    hκ hΓ' hτl hτw hτsym hmove hforget
  have leaf : ∀ {Q r}, Read (Value.fnPtr f τs τ_fn τ_fn) Q r → r = .fnPtr f τs τ_fn τ_fn := by
    intro Q r hr
    cases Q with
    | nil => exact hr.det (.base rfl rfl)
    | cons e Q =>
        obtain ⟨c, hc, _⟩ := Read.cons_iff.mp hr
        simp [Value.childAt] at hc
  have hwf' := wf_consAnon_loanFree hwf₀ rfl hwt hal
    (fun hr' => absurd (leaf hr') (by simp))
    (fun hr' => absurd (leaf hr') (by simp))
  have hcc : (Value.fnPtr f τs τ_fn τ_fn).ClosedCycles := by
    refine .of_children trivial ?_
    intro e w hc
    cases e with
    | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  have hnb : (Value.fnPtr f τs τ_fn τ_fn).NoMutOrCyclicBorrow := by
    intro Q w w_c ℓ hread
    rw [leaf hread]
    simp [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow]
  refine ⟨Γ, Ω, _, EvalRv.fnPtr rfl hf hlκ hlτ Function.bijective_id (fun _ => .inr rfl)
    (fun _ _ => rfl) (LftCtx.isSubst_id Γ) hfresh hsig hshape hκ hΓ' hτl hτw hmove hforget
    hτsym rfl rfl, rfl,
    ⟨⟨by simpa [Env.consAnonList] using hwf', hanon, hfrozen⟩, hclosed.consAnon hcc,
      hacyc.consAnon_noMutOrCyclicBorrow hnb, ?_, ?_, ?_, ?_⟩, rfl, ?_⟩
  · simpa [Env.consAnonList] using
      HiddenWf.consAnon (fun _ _ _ _ _ _ _ _ hr => absurd (leaf hr) (by simp))
        (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained])
        (by simpa [Env.consAnonList] using hhwf)
  · simpa [Env.consAnonList] using
      HiddenConstraintsValid.consAnon (Value.fnPtr f τs τ_fn τ_fn)
        (by simpa [Env.consAnonList] using hhcv)
  · simpa [Env.consAnonList] using
      CyclicSetsCovered.consAnon (v := Value.fnPtr f τs τ_fn τ_fn)
        (fun _ _ hr hc => by rw [leaf hr] at hc; exact hc)
        (by simpa [Env.consAnonList] using hcsc)
  · simpa [Env.consAnonList] using
      ShcClosed.consAnon (v := Value.fnPtr f τs τ_fn τ_fn)
        (fun _ _ _ _ _ _ hr => absurd (leaf hr) (by simp))
        (fun _ _ _ _ _ hr => absurd (leaf hr) (by simp))
        (by simpa [Env.consAnonList] using hshc)
  · simpa only [Value.toBCWithSymbols, Value.toBC] using hsigSymb

/-- An outlives judgement of `toBC(Γ)` whose shorter lifetime is not dead there
    holds in `Γ`: it never uses the deadness of a hidden lifetime. -/
private theorem lftLe_of_toBC {Γ : LftCtx} {x z : Option BC.Lifetime}
    (h : BC.LftLe Γ.toBC x z) (hx : ¬ BC.LftDead Γ.toBC x) : BC.LftLe Γ x z := by
  induction h with
  | refl he => exact .refl he
  | assum hc => exact .assum (Finset.mem_filter.mp hc).1
  | trans h₁ _ ih₁ ih₂ =>
      exact .trans (ih₁ hx) (ih₂ (fun hd => hx (hd.leDead h₁)))
  | deadLe hd => exact absurd hd hx

private theorem lftGe_of_toBC {Γ : LftCtx} {α β : Lifetime}
    (h : LftGe Γ.toBC (some α) (some β)) (hβ : LftLive Γ.toBC β) :
    LftGe Γ (some α) (some β) :=
  lftLe_of_toBC h (fun hd => BC.LftDead.some_iff.mp hd hβ)

private theorem allValid_of_toBC {Γ : LftCtx} {τ : BC.Value}
    (h : BC.Value.AllValidLifetimes Γ.toBC τ) : BC.Value.AllValidLifetimes Γ τ :=
  BC.Value.AllValidLifetimes.mono (fun _ h => LftCtx.live_of_toBC_live h) h

private theorem liveNonempty_addLives_of_toBC {Γ : LftCtx} {βs : List Lifetime}
    {x : Option Lifetime} (h : BC.LftLiveNonempty (Γ.toBC.addLives βs) x) :
    BC.LftLiveNonempty (Γ.toLftCtx.addLives βs) x := by
  rcases x with _ | a
  · exact h
  · rcases BC.LftLive.addLives_iff.mp h with h | h
    · exact BC.LftLive.addLives_iff.mpr (Or.inl (LftCtx.live_of_toBC_live h))
    · exact BC.LftLive.addLives_iff.mpr (Or.inr h)

/-- Forgettability in `toBC(Γ) ∪ {β⃗, C}` of a type mentioning no hidden lifetime (outside
    its layout annotations) is forgettability in `Γ ∪ {β⃗, C}`, when the longer endpoint of
    every constraint of `C` is a lifetime of `toBC(Γ)` or one of `β⃗` (neither extension
    kills anything). -/
private theorem forgettable_extend_of_toBC {Δ : TyVarCtx} {Γ : LftCtx} {βs : List Lifetime}
    {C : List BC.LftOptConstraint} {inside : Bool} {τ : BC.Value} (hD : D.WellFormed)
    (hC : ∀ c ∈ C, ∃ y, c.longer = some y ∧ (y ∈ Γ.toBC.live ∨ y ∈ βs))
    (hτ : ∀ x ∈ τ.lifetimes, x ∉ Γ.hidden) (hw : τ.WellFormedL D Δ.toBC) (hc : τ.Closed)
    (h : BC.Forgettable D Δ.toBC (Γ.toBC.extend βs C) ∅ inside τ) :
    BC.Forgettable D Δ.toBC ((Γ : BC.LftCtx).extend βs C) ∅ inside τ := by
  classical
  have hpre : ∀ x, x ∈ (Γ.toBC.extendPre βs C).live →
      x ∈ ((Γ : BC.LftCtx).extendPre βs C).live := fun x hx =>
    BC.LftCtx.mem_extendPre_live.mpr
      ((BC.LftCtx.mem_extendPre_live.mp hx).imp_left LftCtx.live_of_toBC_live)
  have hK : ∀ γ, γ ∉ (Γ : BC.LftCtx).extendKilled βs C := by
    intro γ hγ
    obtain ⟨-, c, hc, -, hd⟩ := BC.LftCtx.mem_extendKilled.mp hγ
    obtain ⟨y, hy, hyl⟩ := hC c hc
    rw [hy] at hd
    exact BC.LftDead.some_iff.mp hd (hpre y (BC.LftCtx.mem_extendPre_live.mpr hyl))
  refine BC.Forgettable.keep (F := (Γ.toBC.extend βs C).live ∪ (τ.lifetimes \ Γ.hidden)) hD
    Finset.subset_union_left ?_ ?_ (fun _ hβ => absurd hβ (Finset.notMem_empty _)) ?_ hw hc h
  · intro c hc
    rw [BC.LftCtx.extend_eq_killSet] at hc ⊢
    have hc₀ := (Finset.mem_filter.mp hc).1
    refine Finset.mem_filter.mpr ⟨?_, fun ⟨γ, hγ, _⟩ => hK γ hγ⟩
    obtain ⟨u, v⟩ := c
    rcases BC.LftCtx.mem_extendPre_constraints hc₀ with h | ⟨⟨c', hc', hu, hv⟩, hul, hvl⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mp h).1
    · exact BC.LftCtx.mem_extendPre_constraints_of hc' hu hv (hpre u hul) (hpre v hvl)
  · intro x hx hn hl
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hn hx
    · obtain ⟨-, hxh⟩ := Finset.mem_sdiff.mp hx
      refine hn (mem_extend_live_of_longer_live hC ?_)
      rcases BC.LftCtx.mem_extend_live hl with hl | hl
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hl, hxh⟩)
      · exact Or.inr hl
  · intro x hx
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hτ x hx⟩)

/-- Opening a lifetime argument at renamed lifetimes renames the opened lifetime, when
    the renaming fixes its free lifetime. -/
private theorem openFree_map_rename (ρ : Lifetime → Lifetime) (βs : List Lifetime)
    (κ : BC.LftVar) (hκ : ∀ α, κ = .free α → ρ α = α) :
    BC.LftVar.openFree ((βs.map ρ).map some) κ =
      Option.map ρ (BC.LftVar.openFree (βs.map some) κ) := by
  cases κ with
  | free α =>
      simp [BC.LftVar.openFree, BC.LftVar.openBody, BC.LftVar.openLft, BC.LftVar.toFree?,
        hκ α rfl]
  | bound b =>
      obtain ⟨d, i⟩ := b
      by_cases hd : d = 0
      case pos =>
        subst hd
        cases hi : βs[i]? with
        | none =>
            simp [BC.LftVar.openFree, BC.LftVar.openBody, BC.LftVar.openLft, BC.LftVar.toFree?,
              hi]
        | some β =>
            simp [BC.LftVar.openFree, BC.LftVar.openBody, BC.LftVar.openLft, BC.LftVar.toFree?,
              BC.LftVar.ofOpt, hi]
      case neg =>
        simp [BC.LftVar.openFree, BC.LftVar.openBody, BC.LftVar.openLft, BC.LftVar.toFree?, hd]

/-- **`Rv-FnPtr` from its BC premises in `toBC(Γ)`.** BC may open the binder at lifetimes
    hidden in `Γ`; the opening lifetimes are chosen afresh for `Γ` (the instantiated
    signature does not depend on that choice, `BC.FunDecl.sig_rename_fresh`), so the
    rule applies with `σ = id`. -/
private theorem rvFnPtr_sim_of_toBC {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {f : String} {f_d : BC.FunDecl} {n : Nat} {κs : List BC.LftVar} {τs : List BC.Value}
    {βs : List Lifetime} {τ_fn : BC.Value} {C : List BC.LftVarConstraint}
    {τs' : List BC.Value} {τ' : BC.Value}
    (ν : SymbolId → SymbolId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hf : D.HasFunDecl f f_d)
    (hlκ : κs.length = f_d.lifetimes.length) (hlτ : τs.length = f_d.typeVars.length)
    (hfresh : BC.Fresh n βs
      (Γ.toBC.lifetimes ∪ BC.LftVar.lifetimesOf κs ∪ BC.Values.allLifetimes τs))
    (hsig : τ_fn = D.fnSig f βs (BC.LftVar.openFreeList (βs.map some) κs) τs)
    (hshape : τ_fn = .fnPtr n C τs' τ')
    (hκ : ∀ κ ∈ κs,
      BC.LftLiveNonempty (Γ.toBC.addLives βs) (BC.LftVar.openFree (βs.map some) κ))
    (hτl : ∀ τ_j ∈ τs, BC.Value.AllLiveLifetimes Γ.toBC τ_j)
    (hτw : ∀ τ_j ∈ τs, BC.Value.WellFormed D Δ.toBC τ_j)
    (hτsym : ∀ τ_j ∈ τs, τ_j.symbols = ∅)
    (hmove : ∀ j τ_j, τs[j]? = some τ_j → f_d.moveClause j = true →
      τ_j.isMoveable D Δ.toBC)
    (hforget : ∀ j τ_j, τs[j]? = some τ_j → f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC
        (Γ.toBC.extend βs (BC.LftVarConstraint.openFree (βs.map some) C)) ∅ false τ_j)
    (hsigSymb : τ_fn.substSymbols ν = τ_fn) :
    ∃ Γ' Ω' v, EvalRv D Δ Γ Ω (.fnPtr f n κs τs) v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
      Env.SimInvariant D Δ Γ' [v] Ω' ∧
      Ω'.toBCWithSymbols ν = Ω.toBCWithSymbols ν ∧
      v.toBCWithSymbols ν = τ_fn := by
  have hD := hinv.1.1.declsWf
  have hfdecl := hD.2 f f_d hf
  have hsigeq : τ_fn = f_d.sig βs (BC.LftVar.openFreeList (βs.map some) κs) τs :=
    hsig.trans (hf.fnSig_eq _ _ _)
  let K : Finset Lifetime := (BC.LftVar.openFreeList (βs.map some) κs).toFinset.biUnion
    (fun κ => κ.toList.toFinset)
  obtain ⟨βs', ρ, hfr', hmap, hfixX, -, hfix⟩ := BC.Fresh.exists_swap
    (Y := (Γ : BC.LftCtx).lifetimes ∪ BC.LftVar.lifetimesOf κs ∪ BC.Values.allLifetimes τs ∪
      (τ_fn.allLifetimes ∪ K)) hfresh
  have hfresh' : BC.Fresh n βs'
      ((Γ : BC.LftCtx).lifetimes ∪ BC.LftVar.lifetimesOf κs ∪ BC.Values.allLifetimes τs) :=
    hfr'.mono Finset.subset_union_left
  have hβ'fn : ∀ x ∈ βs', x ∉ τ_fn.allLifetimes := fun x hx hm =>
    hfr'.not_mem hx (Finset.mem_union_right _ (Finset.mem_union_left _ hm))
  have hβfn : ∀ x ∈ βs, x ∉ τ_fn.allLifetimes := fun x hx => by
    rw [hsigeq]
    exact BC.FunDecl.not_mem_allLifetimes_sig f_d βs _ τs (Or.inl hx)
  have hτβ : ∀ x ∈ βs, ∀ v ∈ τs, x ∉ v.allLifetimes := fun x hx v hv hxv =>
    hfresh.not_mem hx (Finset.mem_union_right _
      (BC.Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨v, hv, hxv⟩)))
  have hτβ' : ∀ x ∈ βs', ∀ v ∈ τs, x ∉ v.allLifetimes := fun x hx v hv hxv =>
    hfr'.not_mem hx (Finset.mem_union_left _ (Finset.mem_union_right _
      (BC.Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨v, hv, hxv⟩))))
  have hκβ' : ∀ x ∈ βs', some x ∉ BC.LftVar.openFreeList (βs.map some) κs := fun x hx hκ =>
    hfr'.not_mem hx (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨some x, List.mem_toFinset.mpr hκ, by simp⟩)))
  have hfree : ∀ κ ∈ κs, ∀ α, κ = .free α → ρ α = α := by
    intro κ hκm α hα
    subst hα
    refine hfixX α (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
    simp only [BC.LftVar.lifetimesOf, List.mem_toFinset, List.mem_filterMap]
    exact ⟨_, hκm, rfl⟩
  have hopen : BC.LftVar.openFreeList (βs'.map some) κs =
      (BC.LftVar.openFreeList (βs.map some) κs).map (Option.map ρ) := by
    simp only [BC.LftVar.openFreeList, List.map_map]
    refine List.map_congr_left (fun κ hκm => ?_)
    rw [← hmap]
    exact openFree_map_rename ρ βs κ (hfree κ hκm)
  have hsig'f : f_d.sig βs' (BC.LftVar.openFreeList (βs'.map some) κs) τs = τ_fn := by
    rw [hopen, BC.FunDecl.sig_rename_fresh f_d ρ hmap hfix hκβ' hτβ' hτβ, hsigeq]
  have hsig' : τ_fn = D.fnSig f βs' (BC.LftVar.openFreeList (βs'.map some) κs) τs := by
    rw [hf.fnSig_eq, hsig'f]
  have hκ' : ∀ κ ∈ κs, BC.LftLiveNonempty (Γ.toBC.addLives βs')
      (BC.LftVar.openFree (βs'.map some) κ) := by
    intro κ hκm
    have h := hκ κ hκm
    rw [← hmap, openFree_map_rename ρ βs κ (hfree κ hκm)]
    cases ho : BC.LftVar.openFree (βs.map some) κ with
    | none => rw [ho] at h; exact h.elim
    | some a =>
        rw [ho] at h
        rcases BC.LftLive.addLives_iff.mp h with h | h
        · refine BC.LftLive.addLives_iff.mpr (Or.inl ?_)
          rw [hfixX a (Finset.mem_union_left _ (Finset.mem_union_left _
            ((BC.LftCtx.mem_lifetimes_iff_live _).mpr h)))]
          exact h
        · exact BC.LftLive.addLives_iff.mpr (Or.inr (List.mem_map_of_mem h))
  obtain ⟨hCv, -, -⟩ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs')
    (τ := τ')
  rw [← hshape] at hCv
  have hlong : ∀ c ∈ BC.LftVarConstraint.openFree (βs'.map some) C,
      ∃ y, c.longer = some y ∧ (y ∈ Γ.toBC.live ∨ y ∈ βs') := by
    intro c hc
    have hmem := sig_openFree_longer_mem hfdecl (by simp [BC.LftVar.openFreeList, hlκ])
      (hsig'f.trans hshape) c hc
    obtain ⟨κ₀, hκ₀, hκeq⟩ := List.mem_map.mp hmem
    have hlive := hκ' κ₀ hκ₀
    rw [hκeq] at hlive
    cases hcl : c.longer with
    | none => rw [hcl] at hlive; exact hlive.elim
    | some y =>
        rw [hcl] at hlive
        exact ⟨y, rfl, BC.LftLive.addLives_iff.mp hlive⟩
  refine rvFnPtr_sim_of_namespace ν hinv hf hlκ hlτ hfresh' hsig' hshape
    (fun κ hκm => liveNonempty_addLives_of_toBC (hκ' κ hκm)) rfl
    (fun τ hτ => (hτl τ hτ).mono (fun _ h => LftCtx.live_of_toBC_live h)) hτw hτsym hmove
    (fun j τ_j hj hc => ?_) hsigSymb
  have hτj : τ_j ∈ τs := List.mem_of_getElem? hj
  have hF := BC.Forgettable.substLifetimesR ρ (hforget j τ_j hj hc)
  rw [BC.LftCtx.extend_substLifetimesR, BC.LftVarConstraint.substLifetimes_openFree, hmap,
    BC.LftVarConstraint.substLifetimes_eq_self (fun x hx => hfix x
      (fun h => hβfn x h (hCv x hx)) (fun h => hβ'fn x h (hCv x hx))),
    show BC.LftCtx.substLifetimes ρ Γ.toBC = Γ.toBC from BC.LftCtx.substLifetimes_eq_self ρ
      (fun x hx => hfixX x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))),
    BC.Value.substLifetimes_eq_self (fun x hx => hfixX x (Finset.mem_union_right _
      (BC.Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ_j, hτj, hx⟩)))),
    Finset.image_empty] at hF
  exact forgettable_extend_of_toBC hD hlong
    (fun x hx => LftCtx.not_hidden_of_toBC_live
      (BC.Value.lifetimes_allLive (hτl τ_j hτj).allValid x hx))
    (hτw τ_j hτj).toL (hτw τ_j hτj).closed hF

/-- **BC accesses of the borrow rvalues see no hidden lifetime**, for a capability whose
    lifetime is not hidden (`Env.SimInvariant.envAccess_of_toBC_of_cap`). -/
theorem Env.SimInvariant.envAccess_of_toBC_any {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ν : SymbolId → SymbolId} {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hk : ∀ β, k = .deref β → β ∉ Γ.hidden)
    (h : BC.EnvAccess Γ.toBC (Ω.toBCWithSymbols ν) p k τ π) :
    BC.EnvAccess Γ (Ω.toBCWithSymbols ν) p k τ π :=
  hinv.envAccess_of_toBC_of_cap hk h

/-- Shared subtyping in `toBC(Γ)` from a type projected out of a type accessed in the image
    of a simulated environment to a view valid in `toBC(Γ)` holds in `Γ`: neither mentions
    a hidden lifetime (`hidden_wf` for the accessed named binding). -/
private theorem sharedSubtype_access_of_toBC {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {η : Equiv.Perm SymbolId} {p : BC.Place} {k k' : BC.Capa} {τ_l τ_a τ_c : BC.Value}
    {π : BC.Path} {P : List BC.Proj} {Pi : BC.PathElems} {Γ' : BC.LftCtx}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p k τ_l π)
    (hproj : BC.Access Γ' τ_l P k' τ_a Pi)
    (hal_c : τ_c.AllValidLifetimes Γ.toBC)
    (hss : BC.SharedSubtype D Δ.toBC Γ.toBC τ_a τ_c) :
    BC.SharedSubtype D Δ.toBC Γ τ_a τ_c := by
  have hD := hinv.core.wellFormedAndLive.declsWf
  have hca := hproj.closed (access_toBCWithSymbols_closed η hinv.core.wellFormedAndLive hacc)
  exact LftCtx.sharedSubtype_of_toBC hD
    (fun x hx => hinv.envAccess_hiddenFree hacc x (BC.Access.lifetimes_subset hproj hx))
    (LftCtx.not_hidden_of_toBC_allValid hal_c)
    (hproj.wellFormed (access_toBCWithSymbols_wellFormed η hinv.core.wellFormedAndLive hacc))
    hca ((hss.closed_iff hD).mp hca) hss

theorem rvalue_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {rv : BC.Rvalue} {τ : BC.Value} {Ω_r' : BC.Env}
    (η : Equiv.Perm SymbolId)
    (hbc : BC.EvalRv D Δ.toBC Γ.toBC (Ω.toBCWithSymbols η) rv τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω) (hsym : RvalueFnArgsSymbolFree rv) :
    (∃ Γ' Ω' v, EvalRv D Δ Γ Ω rv v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧ Env.SimInvariant D Δ Γ' [v] Ω' ∧
      Ω'.toBCWithSymbols η = Ω_r' ∧ v.toBCWithSymbols η = τ) ∨
      EvalRvAbort D Δ Γ Ω rv := by
  have notDead : ∀ {x : Lifetime}, LftLive Γ.toBC x → ¬ BC.LftDead Γ.toBC (some x) :=
    fun hx hd => BC.LftDead.some_iff.mp hd hx
  cases hbc with
  | resBorrow hrv hτ hacc hα hβ hab hpc hpf halp half hwr =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvResBorrow_sim_of_permutation η hinv
        (hinv.envAccess_of_toBC_any (fun _ h => by cases h) hacc)
        (LftCtx.live_of_toBC_live hα) (LftCtx.live_of_toBC_live hβ)
        (lftLe_of_toBC hab (notDead hα)) hpc hpf (allValid_of_toBC halp)
        (allValid_of_toBC half) (LftCtx.not_hidden_of_toBC_live hα)
        (LftCtx.not_hidden_of_toBC_live hβ) halp half hwr
  | op hrv ho =>
      refine Or.inl ?_
      subst hrv
      obtain ⟨Ω', v, he, hi, hb, ht, -⟩ := operand_sim_of_namespace η.injective ho hinv hsat
      exact ⟨Γ, Ω', v, .op rfl he, rfl, hi, hb, ht⟩
  | mutBorrow hrv hacc hcompat hwfτ hβ hαβ hwr hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvMutBorrow_sim_of_permutation η hinv
        (hinv.envAccess_of_toBC_any (fun _ h => by cases h) hacc) hcompat
        (allValid_of_toBC hwfτ) (LftCtx.live_of_toBC_live hβ) (lftGe_of_toBC hαβ hβ)
        (LftCtx.not_hidden_of_toBC_live (hαβ.live hβ)) hwfτ hwr
  | shrBorrowFresh hrv hacc hβ hαβ hss hal_c hwr hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      refine rvShrBorrowFresh_sim_of_permutation η hinv
        (hinv.envAccess_of_toBC_any (fun _ h => by cases h) hacc)
        (LftCtx.live_of_toBC_live hβ) (lftGe_of_toBC hαβ hβ)
        (LftCtx.not_hidden_of_toBC_live (hαβ.live hβ)) ?_ (allValid_of_toBC hal_c) hwr
      exact sharedSubtype_access_of_toBC hinv
        (hinv.envAccess_of_toBC_any (fun _ h => by cases h) hacc)
        (.base (Γ := Γ.toBC) (k := .immut) rfl rfl rfl) hal_c hss
  | shrBorrowBorrow hrv hacc hβ hαβ hproj hss hal_c hτ hΩ =>
      refine Or.inl ?_
      subst hrv; subst hτ; subst hΩ
      rename_i τ_a _ _ Pi _ _ _
      refine rvShrBorrowBorrow_sim_of_permutation (τ_a := τ_a) (Pi := Pi) η hinv hsat
        (hinv.envAccess_of_toBC_any (fun _ h => by cases h) hacc)
        (LftCtx.live_of_toBC_live hβ) (lftGe_of_toBC hαβ hβ)
        (LftCtx.not_hidden_of_toBC_live hβ) ?_ ?_ (allValid_of_toBC hal_c)
      · exact BC.Access.of_toBC hproj
          (BC.Value.AllValidLifetimes_shrBorrow.mp (hinv.envAccess_allValid_toBC hacc)).2
          (fun _ h => by cases h; exact LftCtx.not_hidden_of_toBC_live hβ)
      · exact sharedSubtype_access_of_toBC hinv
          (hinv.envAccess_of_toBC_any (fun _ h => by cases h) hacc)
          (.derefSharedBorrow rfl rfl rfl (Or.inr ⟨_, rfl, hαβ⟩) hproj) hal_c hss
  | shrBorrowLoan hrv hacc hβ hαβ hproj hss hal_c hτ hΩ =>
      refine Or.inl ?_
      subst hrv; subst hτ; subst hΩ
      rename_i τ_a _ _ Pi _
      refine rvShrBorrowLoan_sim_of_permutation (τ_a := τ_a) (Pi := Pi) η hinv hsat
        (hinv.envAccess_of_toBC_any (fun _ h => by cases h) hacc)
        (LftCtx.live_of_toBC_live hβ) (lftGe_of_toBC hαβ hβ)
        (LftCtx.not_hidden_of_toBC_live hβ) ?_ ?_ (allValid_of_toBC hal_c)
      · exact BC.Access.of_toBC hproj
          (BC.Value.AllValidLifetimes_shrLoan.mp (hinv.envAccess_allValid_toBC hacc)).2
          (fun _ h => by cases h; exact LftCtx.not_hidden_of_toBC_live hβ)
      · exact sharedSubtype_access_of_toBC hinv
          (hinv.envAccess_of_toBC_any (fun _ h => by cases h) hacc)
          (.enterSharedLoan (ρ := some _) rfl (by simp) rfl rfl hproj) hal_c hss
  | boolNot hrv ho hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBoolNot_sim_of_namespace η.injective hinv hsat ho
  | binOpArith hrv ho₁ ho₂ hτ =>
      subst hrv; subst hτ
      exact rvBinOpArith_sim_of_namespace η.injective hinv hsat ho₁ ho₂
  | binOpCmp hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBinOpCmp_sim_of_namespace η.injective hinv hsat ho₁ ho₂
  | binOpBoolCmp hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBinOpBoolCmp_sim_of_namespace η.injective hinv hsat ho₁ ho₂
  | new hrv ho hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvNew_sim_of_namespace η.injective hinv hsat ho
  | fnPtr hrv hf hlκ hlτ hfresh hsig hshape hκ hΓ' hτl hτw hmove hforget _ hτ hΩ =>
      refine Or.inl ?_
      subst hrv; subst hτ; subst hΩ; subst hΓ'
      have hτsym : ∀ τ ∈ _, BC.Value.symbols τ = ∅ := hsym
      exact rvFnPtr_sim_of_toBC η hinv hf hlκ hlτ hfresh hsig hshape hκ hτl hτw hτsym hmove
        hforget (by
          rw [hsig, hf.fnSig_eq]
          exact BC.Value.substSymbols_eq_self_of_symbols _
            (BC.FunDecl.sig_symbols_empty (hinv.1.1.declsWf.2 _ _ hf) hτsym))

theorem rvalue_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : BC.Rvalue}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalRv D Δ.toBC Γ.toBC Ω.toBC rv τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω) (hsym : RvalueFnArgsSymbolFree rv) :
    RvSim D Δ Γ Ω rv τ Ω_r' ∨ EvalRvAbort D Δ Γ Ω rv := by
  have h := rvalue_sim_of_permutation (Equiv.refl SymbolId)
    (by simpa only [Equiv.coe_refl, Env.toBCWithSymbols_id] using hbc) hinv hsat hsym
  simpa only [RvSim, Equiv.coe_refl, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using h

end BorrowCheck.LLBCA

end
