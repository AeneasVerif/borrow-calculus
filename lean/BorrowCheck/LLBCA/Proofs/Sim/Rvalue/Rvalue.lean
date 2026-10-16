module

public import BorrowCheck.LLBCA.Proofs.Sim.Core.RvalueNamespace
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Operand
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedNormalize
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.MutBorrowReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.ReservedBorrowReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.HiddenWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.EnlargeWalk
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.BorrowGraphCut
public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.LLBCA.Proofs.Sim.Core.NamespacePermutation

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
    ∃ f τs τ_fn_0, v = .fnPtr f τs (.lit τ_lit) τ_fn_0 := by
  apply Value.toBC_cases h
  case fnPtr =>
      intro f τs τ_fn τ_fn_0 hv hτ
      subst hτ
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨f, τs, τ_fn_0, hv⟩))))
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

theorem Env.SimInvariant.head_lit_inv {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Literal.Ty}
    (h : Env.SimInvariant D Δ Γ [v] Ω) (hto : v.toBC = .lit τ) :
    ∃ q lv, v = .lit q lv ∧ lv.toType = .lit τ := by
  apply (toBC_lit_inv hto).resolve_right
  intro hh
  have hw := h.core.wellFormedAndLive.bindingsWf (.anon, v)
    (by simp [Env.consAnonList, Env.consAnon])
  rcases hh with hm | hc | hs | hr | ⟨f, τs, τ_fn_0, hf⟩
  · exact h.head_hiddenMutLoan_elim (Or.inl hm)
  · exact h.head_hiddenMutLoan_elim (Or.inr (Or.inl hc))
  · exact h.head_hiddenMutLoan_elim (Or.inr (Or.inr hs))
  · have hl := h.core.wellFormedAndLive.allLive (.anon, v)
      (by simp [Env.consAnonList, Env.consAnon])
    exact hr.not_plain hw hl trivial
  · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry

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
    ∃ q lv, v = .lit q lv ∧ lv.toType = .lit τ := by
  exact h.head_lit_inv (Value.toBC_lit_of_toBCWithSymbols hinj hto)

theorem simInvariant_tail_lit {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {q : Option (SymbolId × Bool)} {lv : Literal}
    (h : Env.SimInvariant D Δ Γ [.lit q lv] Ω) :
    Env.SimInvariant D Δ Γ [] Ω := by
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc⟩ := h
  refine ⟨⟨?_, hanon, hfrozen⟩, ?_, hacyc.tail_consAnonList⟩
  · simpa [Env.consAnonList] using
      wf_tail_loanFree hwf (by simp [Value.loans])
  · exact Env.ClosedCycles.tail_consAnonList (held := [Value.lit q lv]) hclosed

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
      | bool | u32 | i32 => simp [BC.Literal.Val.ty] at ht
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
          | u32 | i32 => simp [Literal.toType, Literal.toBC, BC.Literal.Val.ty] at h

private theorem literal_u32_of_type {lv : Literal}
    (h : lv.toType = BC.Value.lit .u32) :
    ∃ n, lv = ⟨false, .u32 n⟩ := by
  cases lv with
  | mk transparent raw =>
      cases transparent with
      | true => simp [Literal.toType, Literal.toBC] at h
      | false =>
          cases raw with
          | u32 n => exact ⟨n, rfl⟩
          | bool | i32 => simp [Literal.toType, Literal.toBC, BC.Literal.Val.ty] at h

theorem rvOp_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (h : OpSim D Δ Γ Ω o τ Ω_r') :
    RvSim D Δ Γ Ω (.op o) τ Ω_r' := by
  obtain ⟨Ω', v, he, hinv, hΩ, hto⟩ := h
  exact ⟨Ω', v, EvalRv.op rfl he, hinv, hΩ, hto⟩

theorem rvBoolNeg_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbols ν) o (.lit .bool) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.unOp .neg o) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' ∧
      v.toBCWithSymbols ν = .lit .bool := by
  obtain ⟨Ω', v, he, hinv', hΩ, hto⟩ :=
    operand_sim_of_namespace hinj ho hinv
  have hraw := Value.toBC_lit_of_toBCWithSymbols hinj hto
  obtain ⟨q, lv, hv, hty⟩ :=
    hinv'.head_lit_inv hraw
  subst hv
  obtain ⟨b, rfl⟩ := literal_bool_of_type hty
  exact ⟨Ω', .lit none ⟨false, .bool (!b)⟩, EvalRv.boolNeg rfl he hraw rfl,
    simInvariant_cons_opaque_lit _ (simInvariant_tail_lit hinv'), hΩ,
    by simp [Value.toBCWithSymbols, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Value.substSymbols]⟩

theorem rvBoolNeg_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ Ω.toBC o (.lit .bool) Ω_r') :
    RvSim D Δ Γ Ω (.unOp .neg o) (.lit .bool) Ω_r' := by
  simpa only [RvSim, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
    rvBoolNeg_sim_of_namespace Function.injective_id hinv
      (by simpa only [Env.toBCWithSymbols_id] using ho)

theorem rvU32Add_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {Ω_r₁ Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbols ν) o₁ (.lit .u32) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit .u32) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.binOp .add o₁ o₂) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' ∧
      v.toBCWithSymbols ν = .lit .u32 := by
  obtain ⟨Ω₁, v₁, he₁, hinv₁, hΩ₁, hto₁⟩ :=
    operand_sim_of_namespace hinj ho₁ hinv
  have hraw₁ := Value.toBC_lit_of_toBCWithSymbols hinj hto₁
  obtain ⟨q₁, lv₁, hv₁, hty₁⟩ :=
    hinv₁.head_lit_inv hraw₁
  subst hv₁
  obtain ⟨n, rfl⟩ := literal_u32_of_type hty₁
  have hinv₁' := simInvariant_tail_lit hinv₁
  rw [← hΩ₁] at ho₂
  obtain ⟨Ω₂, v₂, he₂, hinv₂, hΩ₂, hto₂⟩ :=
    operand_sim_of_namespace hinj ho₂ hinv₁'
  have hraw₂ := Value.toBC_lit_of_toBCWithSymbols hinj hto₂
  obtain ⟨q₂, lv₂, hv₂, hty₂⟩ :=
    hinv₂.head_lit_inv hraw₂
  subst hv₂
  obtain ⟨m, rfl⟩ := literal_u32_of_type hty₂
  exact ⟨Ω₂, .lit none ⟨false, .u32 (n + m)⟩,
    EvalRv.u32Add rfl he₁ hraw₁ he₂ hraw₂ rfl,
    simInvariant_cons_opaque_lit _ (simInvariant_tail_lit hinv₂), hΩ₂,
    by simp [Value.toBCWithSymbols, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Value.substSymbols]⟩

theorem rvU32Add_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {Ω_r₁ Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ Ω.toBC o₁ (.lit .u32) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit .u32) Ω_r') :
    RvSim D Δ Γ Ω (.binOp .add o₁ o₂) (.lit .u32) Ω_r' := by
  simpa only [RvSim, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
    rvU32Add_sim_of_namespace Function.injective_id hinv
      (by simpa only [Env.toBCWithSymbols_id] using ho₁) ho₂

theorem rvNew_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ : BC.Value} {Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbols ν) o τ Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.new o) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' ∧
      v.toBCWithSymbols ν = .box τ := by
  obtain ⟨Ω', v, he, hinv', hΩ, hto⟩ :=
    operand_sim_of_namespace hinj ho hinv
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed', -⟩ := hinv'
  have hwfResult := wf_consAnon_box hwf
  refine ⟨Ω', .box v, EvalRv.new rfl he rfl,
    ⟨⟨by simpa [Env.consAnonList] using hwfResult, hanon, hfrozen⟩, ?_,
      EvalRv.borrowDepAcyclic hinv.borrowDepAcyclic (.new rfl he rfl)
        hwfResult.toWellFormed⟩,
    hΩ, (by simpa only [Value.toBCWithSymbols, Value.toBC, BC.Value.substSymbols] using
      congrArg BC.Value.box hto)⟩
  exact Env.ClosedCycles.consAnon (w := Value.box v)
    hclosed'.tail_consAnonList
    (Value.ClosedCycles.box hclosed'.head_consAnon)

theorem rvNew_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ Ω.toBC o τ Ω_r') :
    RvSim D Δ Γ Ω (.new o) (.box τ) Ω_r' := by
  simpa only [RvSim, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
    rvNew_sim_of_namespace Function.injective_id hinv
      (by simpa only [Env.toBCWithSymbols_id] using ho)

/-- Pull mutable access back to the original runtime; forward determinism
recovers the original namespace image without renaming runtime payloads. -/
theorem access_toBC_mut_supported_of_namespace {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {ν : SymbolId → SymbolId}
    {τ : BC.Value} {i_r : Nat} {Pi : BC.PathElems}
    (hinj : Function.Injective ν)
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hclosed : Env.ClosedCycles Ω)
    (hbc : BC.EnvAccess Γ (Ω.toBCWithSymbols ν) p .mut τ ⟨i_r, Pi⟩) :
    ∃ v i_l, Place Γ Ω p .mut v ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      v.toBCWithSymbols ν = τ ∧ Value.AllValidLifetimes Γ v ∧
      Env.UnfoldedPath Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      Env.MutablePath Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ v := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have hacc : BC.EnvAccess Γ Ω.toBC p .mut (τ.substSymbols ρ) ⟨i_r, Pi⟩ := by
    simpa only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
      BC.Env.substSymbols_id] using hbc.substSymbols ρ
  have hback : (τ.substSymbols ρ).substSymbols ν = τ :=
    BC.EnvAccess.det (hacc.substSymbols ν) hbc
  obtain ⟨v, i_l, hp, ht, hl, hu, hm⟩ :=
    access_toBC_mut_supported hwf hclosed hacc
  exact ⟨v, i_l, hp, (congrArg (BC.Value.substSymbols ν) ht).trans hback,
    hl, hu, hm⟩

/-- Namespace-aware write transport on the actual runtime path. The inserted
value must realize the checker replacement; no support of arbitrary metadata
is inferred from compatibility. -/
theorem envWrite_toBC_of_namespace {Γ : LftCtx}
    {Ω Ω_l' : Env} {Ω_r' : BC.Env} {p : BC.Place}
    {i_l i_r : Nat} {Pi : BC.PathElems} {v nv : Value}
    {τ nt : BC.Value} {ν : SymbolId → SymbolId}
    (hinj : Function.Injective ν)
    (hpl : Place Γ Ω p .mut v ⟨i_l, BC.PathElems.toLLBCA Pi⟩)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols ν) p .mut τ ⟨i_r, Pi⟩)
    (hwl : EnvWrite Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ nv Ω_l')
    (hwr : BC.EnvWrite (Ω.toBCWithSymbols ν) ⟨i_r, Pi⟩ nt Ω_r')
    (hto_new : nv.toBCWithSymbols ν = nt)
    (hclosed : Env.ClosedCycles Ω)
    (hmut : Env.MutablePath Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ v)
    (hu : Env.UnfoldedPath Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩) :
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
  have hb₀ := envWrite_toBC hpl hacc₀ hwl hwr₀ ht₀ hclosed hmut hu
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
      exact ha.wellFormed (hto ▸ hv.toBC)

theorem access_toBCWithSymbols_wellFormed {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path}
    (η : Equiv.Perm SymbolId)
    (hw : Env.WellFormedAndLive D Δ Γ Ω)
    (ha : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p k τ π) :
    τ.WellFormedL D Δ.toBC := by
  have ha₀ : BC.EnvAccess Γ Ω.toBC p k (τ.substSymbols η.symm) π := by
    simpa only [toBCWithSymbols_perm_pullback] using ha.substSymbols η.symm
  have ht := (access_toBC_wellFormed hw ha₀).substSymbols η
  simpa only [substSymbols_perm_symm] using ht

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
    (hwr : BC.EnvWrite Ω.toBC π (.mutLoan (some α) τ_p) Ω_r') :
    RvSim D Δ Γ Ω (.mutBorrow p)
      (.mutBorrow (some β) τ_p τ_c) Ω_r' := by
  obtain ⟨⟨hwfHeld, hanon, hfrozen⟩, hclosed, hacyc⟩ := hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨i, Pi⟩ := π
  obtain ⟨v_c, i_l, hpl, hto, hal, hup, hmut⟩ :=
    access_toBC_mut_supported hwf hclosed hacc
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
  refine ⟨Ω', target,
    EvalRv.mutBorrow rfl hpl (by simpa only [hto] using hcompat) hwfτ
      hβ hαβ hfresh hwrite rfl,
    ?_,
    envWrite_toBC hpl hacc hwrite hwr
      (by simp only [Value.toBC, latestFuture]; rfl) hclosed hmut hup,
    (by simp only [target, Value.toBC, hto]; rfl)⟩
  have hnc : PathElem.cycle ∉ BC.PathElems.toLLBCA Pi :=
    BC.PathElems.cycle_not_mem_toLLBCA Pi
  have hwfResult : Env.WellFormedAndLive D Δ Γ (Env.consAnon target Ω') := by
    simpa [target, WellFormedVal] using
      wf_mutBorrow_relocate
        hwf hto hwfτ hcompat
        hα hβ hαβ hfresh hwrite hup hmut
        (BC.PathElems.bot_not_mem_toLLBCA Pi)
  refine ⟨⟨hwfResult, hanon.write_place hpl hclosed hwrite,
    hfrozen.write_place hpl hclosed hwrite⟩, ?_,
    hacyc.borrow_mutable hpl.read_at_output hfresh hwrite hwfResult.toWellFormed⟩
  have hmove :
        Env.ClosedCycles (Env.consAnon v_c Ω') :=
      Env.ClosedCycles.movePlace hclosed hpl hwrite
        Value.ClosedCycles.mutLoan
  exact Env.ClosedCycles.consAnon (w := target)
    hmove.tail_consAnon
    (Value.ClosedCycles.mutBorrow hmove.head_consAnon)

theorem rvResBorrow_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_p τ_c τ_f : BC.Value} {π : BC.Path} {α β : Lifetime} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ_c π)
    (hα : LftLive Γ α) (hβ : LftLive Γ β) (hab : BC.LftLe Γ (some α) (some β))
    (hpc : BC.Compat D τ_p τ_c) (hpf : BC.Compat D τ_p τ_f)
    (halp : τ_p.AllValidLifetimes Γ) (half : τ_f.AllValidLifetimes Γ)
    (hwr : BC.EnvWrite Ω.toBC π (.resLoan (some α) τ_p τ_c (some β) τ_f) Ω_r') :
    RvSim D Δ Γ Ω (.resBorrow p) (.resBorrow (some α) τ_p (some β) τ_f) Ω_r' := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem rvShrBorrowFresh_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_a τ_c : BC.Value} {π : BC.Path} {α β : Lifetime}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .noShrDeref τ_a π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : BC.Value.AllValidLifetimes Γ τ_c)
    (hwr : BC.EnvWrite Ω.toBC π (.shrLoan (some α) τ_a) Ω_r')
    (hD : D.WellFormed) :
    RvSim D Δ Γ Ω (.shrBorrow p) (.shrBorrow (some β) τ_c) Ω_r' := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem rvShrBorrowBorrow_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {P : BC.Projs} {α β : Lifetime} {τ_l τ_a τ_c : BC.Value}
    {π_b : BC.Path} {Pi : BC.PathElems}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut
      (.shrBorrow (some α) τ_l) π_b)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hproj : BC.Access Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : BC.Value.AllValidLifetimes Γ τ_c) :
    RvSim D Δ Γ Ω (.shrBorrow (p ++ .deref :: P))
      (.shrBorrow (some β) τ_c) Ω.toBC := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem rvShrBorrowLoan_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {P : BC.Projs} {α β : Lifetime} {τ_l τ_a τ_c : BC.Value}
    {π : BC.Path} {Pi : BC.PathElems}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .noShrDeref
      (.shrLoan (some α) τ_l) π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hproj : BC.Access Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : BC.Value.AllValidLifetimes Γ τ_c) :
    RvSim D Δ Γ Ω (.shrBorrow (p ++ P))
      (.shrBorrow (some β) τ_c) Ω.toBC := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem rvMutBorrow_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {τ_p τ_c : BC.Value} {π : BC.Path}
    {α β : Lifetime} {Ω_r' : BC.Env} (η : Equiv.Perm SymbolId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p .mut τ_c π)
    (hcompat : BC.Compat D τ_p τ_c)
    (hwfτ : BC.Value.AllValidLifetimes Γ τ_p)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hwr : BC.EnvWrite (Ω.toBCWithSymbols η) π (.mutLoan (some α) τ_p) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.mutBorrow p) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbols η = Ω_r' ∧
      v.toBCWithSymbols η = .mutBorrow (some β) τ_p τ_c := by
  have hw := hinv.core.wellFormedAndLive
  have hwc := access_toBCWithSymbols_wellFormed η hw hacc
  have hwp := (BC.Compat.wellFormedL_iff hw.declsWf hcompat).mpr hwc
  have ha₀ : BC.EnvAccess Γ Ω.toBC p .mut (τ_c.substSymbols η.symm) π := by
    simpa only [toBCWithSymbols_perm_pullback] using hacc.substSymbols η.symm
  have hwr₀ : BC.EnvWrite Ω.toBC π (.mutLoan (some α) (τ_p.substSymbols η.symm))
      (Ω_r'.substSymbols η.symm) := by
    simpa only [toBCWithSymbols_perm_pullback, BC.Value.substSymbols] using
      hwr.substSymbols η.symm
  have hl₀ := (allValidLifetimes_substSymbols η.symm Γ τ_p).mpr hwfτ
  obtain ⟨Ω', v, he, hi, hb, ht⟩ := rvMutBorrow_sim hinv ha₀
    (hcompat.substSymbolsRec hwp hwc η.symm) hl₀ hβ hαβ hwr₀
  refine ⟨Ω', v, he, hi, ?_, ?_⟩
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
    (hwr : BC.EnvWrite (Ω.toBCWithSymbols η) π
      (.resLoan (some α) τ_p τ_c (some β) τ_f) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.resBorrow p) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbols η = Ω_r' ∧
      v.toBCWithSymbols η = .resBorrow (some α) τ_p (some β) τ_f := by
  have hw := hinv.core.wellFormedAndLive
  have hwc := access_toBCWithSymbols_wellFormed η hw hacc
  have hwp := (BC.Compat.wellFormedL_iff hw.declsWf hpc).mpr hwc
  have hwf := (BC.Compat.wellFormedL_iff hw.declsWf hpf).mp hwp
  have ha₀ : BC.EnvAccess Γ Ω.toBC p .mut (τ_c.substSymbols η.symm) π := by
    simpa only [toBCWithSymbols_perm_pullback] using hacc.substSymbols η.symm
  have hwr₀ : BC.EnvWrite Ω.toBC π
      (.resLoan (some α) (τ_p.substSymbols η.symm) (τ_c.substSymbols η.symm)
        (some β) (τ_f.substSymbols η.symm)) (Ω_r'.substSymbols η.symm) := by
    simpa only [toBCWithSymbols_perm_pullback, BC.Value.substSymbols] using
      hwr.substSymbols η.symm
  obtain ⟨Ω', v, he, hi, hb, ht⟩ := rvResBorrow_sim hinv ha₀ hα hβ hab
    (hpc.substSymbolsRec hwp hwc η.symm) (hpf.substSymbolsRec hwp hwf η.symm)
    ((allValidLifetimes_substSymbols η.symm Γ τ_p).mpr halp)
    ((allValidLifetimes_substSymbols η.symm Γ τ_f).mpr half) hwr₀
  refine ⟨Ω', v, he, hi, ?_, ?_⟩
  · exact (congrArg (BC.Env.substSymbols η) hb).trans (env_substSymbols_perm_symm ..)
  · simpa only [Value.toBCWithSymbols, BC.Value.substSymbols, substSymbols_perm_symm] using
      congrArg (BC.Value.substSymbols η) ht

theorem rvShrBorrowFresh_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {τ_a τ_c : BC.Value} {π : BC.Path}
    {α β : Lifetime} {Ω_r' : BC.Env} (η : Equiv.Perm SymbolId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p .noShrDeref τ_a π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : τ_c.AllValidLifetimes Γ)
    (hwr : BC.EnvWrite (Ω.toBCWithSymbols η) π (.shrLoan (some α) τ_a) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.shrBorrow p) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbols η = Ω_r' ∧
      v.toBCWithSymbols η = .shrBorrow (some β) τ_c := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem rvShrBorrowBorrow_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {P : BC.Projs} {α β : Lifetime}
    {τ_l τ_a τ_c : BC.Value} {π_b : BC.Path} {Pi : BC.PathElems}
    (η : Equiv.Perm SymbolId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p .immut
      (.shrBorrow (some α) τ_l) π_b)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hproj : BC.Access Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : τ_c.AllValidLifetimes Γ) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.shrBorrow (p ++ .deref :: P)) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbols η = Ω.toBCWithSymbols η ∧
      v.toBCWithSymbols η = .shrBorrow (some β) τ_c := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem rvShrBorrowLoan_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {P : BC.Projs} {α β : Lifetime}
    {τ_l τ_a τ_c : BC.Value} {π : BC.Path} {Pi : BC.PathElems}
    (η : Equiv.Perm SymbolId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p .noShrDeref
      (.shrLoan (some α) τ_l) π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hproj : BC.Access Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : τ_c.AllValidLifetimes Γ) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.shrBorrow (p ++ P)) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbols η = Ω.toBCWithSymbols η ∧
      v.toBCWithSymbols η = .shrBorrow (some β) τ_c := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

/-- The lifetime arguments of `Rv-FnPtr`, read as optional lifetimes, have the
    shape required by the function-pointer well-formedness. -/
private theorem fnPtrLftArgs_of_rvFnPtr {Γ : LftCtx} {n : Nat} {ℓs : List BC.LftVar}
    (hℓ : ∀ ℓ ∈ ℓs, (∃ α, ℓ = .free α ∧ BC.LftLive Γ α) ∨ (∃ m < n, ℓ = .bound ⟨0, m⟩)) :
    ∀ κ ∈ ℓs.map some, κ = none ∨ (∃ α, κ = some (.free α)) ∨
      ∃ m < n, κ = some (.bound ⟨0, m⟩) := by
  intro κ hκ
  obtain ⟨ℓ, hmem, rfl⟩ := List.mem_map.mp hκ
  rcases hℓ ℓ hmem with ⟨α, rfl, -⟩ | ⟨m, hm, rfl⟩
  · exact Or.inr (Or.inl ⟨α, rfl⟩)
  · exact Or.inr (Or.inr ⟨m, hm, rfl⟩)





theorem rvalue_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {rv : BC.Rvalue} {τ : BC.Value} {Ω_r' : BC.Env}
    (η : Equiv.Perm SymbolId)
    (hbc : BC.EvalRv D Δ.toBC Γ (Ω.toBCWithSymbols η) rv τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsym : RvalueFnArgsSymbolFree rv) :
    ∃ Ω' v, EvalRv D Δ Γ Ω rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbols η = Ω_r' ∧ v.toBCWithSymbols η = τ := by
  cases hbc with
  | resBorrow hrv hτ hacc hα hβ hab hpc hpf halp half hwr =>
      subst hrv; subst hτ
      exact rvResBorrow_sim_of_permutation η hinv hacc hα hβ hab hpc hpf halp half hwr
  | op hrv ho =>
      subst hrv
      obtain ⟨Ω', v, he, hi, hb, ht⟩ := operand_sim_of_namespace η.injective ho hinv
      exact ⟨Ω', v, .op rfl he, hi, hb, ht⟩
  | mutBorrow hrv hacc hcompat hwfτ hβ hαβ hwr hτ =>
      subst hrv; subst hτ
      obtain ⟨a, rfl⟩ := BC.LftGe.free_of_live hβ hαβ
      exact rvMutBorrow_sim_of_permutation η hinv hacc hcompat hwfτ hβ hαβ hwr
  | shrBorrowFresh hrv hacc hβ hαβ hss hal_c hwr hτ =>
      subst hrv; subst hτ
      obtain ⟨a, rfl⟩ := BC.LftGe.free_of_live hβ hαβ
      exact rvShrBorrowFresh_sim_of_permutation η hinv hacc hβ hαβ hss hal_c hwr
  | shrBorrowBorrow hrv hacc hβ hαβ hproj hss hal_c hτ hΩ =>
      subst hrv; subst hτ; subst hΩ
      obtain ⟨a, rfl⟩ := BC.LftGe.free_of_live hβ hαβ
      exact rvShrBorrowBorrow_sim_of_permutation η hinv hacc hβ hαβ hproj hss hal_c
  | shrBorrowLoan hrv hacc hβ hαβ hproj hss hal_c hτ hΩ =>
      subst hrv; subst hτ; subst hΩ
      exact rvShrBorrowLoan_sim_of_permutation η hinv hacc hβ hαβ hproj hss hal_c
  | boolNeg hrv ho hτ =>
      subst hrv; subst hτ
      exact rvBoolNeg_sim_of_namespace η.injective hinv ho
  | u32Add hrv ho₁ ho₂ hτ =>
      subst hrv; subst hτ
      exact rvU32Add_sim_of_namespace η.injective hinv ho₁ ho₂
  | new hrv ho hτ =>
      subst hrv; subst hτ
      exact rvNew_sim_of_namespace η.injective hinv ho
  | fnPtr hrv hf hlα hlτ hs hsig hαs hτv hτw hsat hmove hforget hcall hcallsig hτ hΩ =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry


theorem rvalue_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : BC.Rvalue}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalRv D Δ.toBC Γ Ω.toBC rv τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hD : D.WellFormed) (hsym : RvalueFnArgsSymbolFree rv) :
    RvSim D Δ Γ Ω rv τ Ω_r' := by
  cases hbc with
  | resBorrow hrv hτ hacc hα hβ hab hpc hpf halp half hwr =>
      subst hrv
      subst hτ
      exact rvResBorrow_sim hinv hacc hα hβ hab hpc hpf halp half hwr
  | op hrv ho =>
      subst hrv
      exact rvOp_sim (operand_sim ho hinv)
  | mutBorrow hrv hacc hcompat hwfτ hβ hαβ hwr hτ =>
      subst hrv
      subst hτ
      obtain ⟨a, rfl⟩ := BC.LftGe.free_of_live hβ hαβ
      exact rvMutBorrow_sim hinv hacc hcompat hwfτ hβ hαβ hwr
  | shrBorrowFresh hrv hacc hβ hαβ hss hal_c hwr hτ =>
      subst hrv
      subst hτ
      obtain ⟨a, rfl⟩ := BC.LftGe.free_of_live hβ hαβ
      exact rvShrBorrowFresh_sim hinv hacc hβ hαβ
        hss hal_c hwr hD
  | shrBorrowBorrow hrv hacc hβ hαβ hproj hss hal_c hτ hΩ =>
      subst hrv
      subst hτ
      subst hΩ
      obtain ⟨a, rfl⟩ := BC.LftGe.free_of_live hβ hαβ
      exact rvShrBorrowBorrow_sim hinv hacc hβ hαβ hproj hss hal_c
  | shrBorrowLoan hrv hacc hβ hαβ hproj hss hal_c hτ hΩ =>
      subst hrv
      subst hτ
      subst hΩ
      exact rvShrBorrowLoan_sim hinv hacc hβ hαβ hproj hss hal_c
  | boolNeg hrv ho hτ =>
      subst hrv
      subst hτ
      exact rvBoolNeg_sim hinv ho
  | u32Add hrv ho₁ ho₂ hτ =>
      subst hrv
      subst hτ
      exact rvU32Add_sim hinv ho₁ ho₂
  | new hrv ho hτ =>
      subst hrv
      subst hτ
      exact rvNew_sim hinv ho
  | fnPtr hrv hf hlα hlτ hs hsig hαs hτv hτw hsat hmove hforget hcall hcallsig hτ hΩ =>
    -- TODO(fnptr): function-pointer case not yet ported to the open-binders rules.
    sorry

end BorrowCheck.LLBCA

end
