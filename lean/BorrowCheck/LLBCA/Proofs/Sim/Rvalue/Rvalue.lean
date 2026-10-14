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
  · subst hf
    exact Value.WellFormed.fnPtr_visible_absurd hw rfl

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
    τ.WellFormedRec D Δ.toBC := by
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
    τ.WellFormedRec D Δ.toBC := by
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
  obtain ⟨⟨hwfHeld, hanon, hfrozen⟩, hclosed, hacyc⟩ := hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hwfHeld
  obtain ⟨i, Pi⟩ := π
  obtain ⟨current, i_l, hpl, hto, hal, hup, hmut⟩ :=
    access_toBC_mut_supported hwf hclosed hacc
  have hc : current.WellFormed D Δ Γ ∅ :=
    hmut.wellFormed hwf.bindingsWf hpl.read_at_output
  have hpc' : BC.Compat D τ_p current.toBC := by simpa only [hto] using hpc
  have hwp := (BC.Compat.wellFormedRec_iff hwf.declsWf hpc').mpr hc.toBC
  have hwfF := (BC.Compat.wellFormedRec_iff hwf.declsWf hpf).mp hwp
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
    exact ⟨.refl rfl, .refl rfl, hab, (by simp), trivial, hpf, .refl rfl, hwp, hwfF, by simp⟩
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
      (BC.PathElems.bot_not_mem_toLLBCA Pi) (hup root hlook)
  have heval : EvalRv D Δ Γ Ω (.resBorrow p) target Ω' :=
    .resBorrow rfl hpl hfresh hα hβ hab hpc' hpf halp half hwrite rfl
  have hloanClosed : loan.ClosedCycles :=
    Value.ClosedCycles.resLoan (hpl.closedCycles hclosed)
  have hclosed' := hclosed.envWrite hwrite hloanClosed (hpl.cycleFreePath hclosed)
  refine ⟨Ω', target, heval,
    ⟨⟨hwfResult, hanon.write_place hpl hclosed hwrite,
      hfrozen.write_place hpl hclosed hwrite⟩,
      hclosed'.consAnon Value.ClosedCycles.resBorrow,
      heval.borrowDepAcyclic hacyc hwfResult.toWellFormed⟩,
    ?_, ?_⟩
  · exact envWrite_toBC hpl hacc hwrite hwr
      (by simp only [loan, Value.toBC, latestFuture, hto]; rfl) hclosed hmut hup
  · simp only [target, Value.toBC, latestFuture]
    rfl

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
  /- **The rule change of `CAMPAIGN-STATE` §2.5.** `Rv-SharedBorrow-Fresh` now
     writes the *accessed* value into the fresh shared loan, so there is no
     intermediate `v_l`, no plain-subtyping premise and no
     `BC.Subtype.retargetValue` call. The two obligations wave z9 reported —
     the `Α = ∅` well-formedness demand and the `allowDead` mismatch — both
     disappear with it: `hwf_a` is used at its own accumulated index `Α_a` and
     at the default mode. -/
  have hrel_a : SharedSubtypeVT D Δ Γ v_a τ_c := by
    have hrefl : SharedSubtypeVT D Δ Γ v_a τ_a := by
      rw [← hto_a]
      exact hwf_a.shared_toBC hD
    exact SharedSubtypeVT.trans hD hwf_a hrefl hss
  have hwfτc : BC.Value.WellFormedRec D Δ.toBC τ_c :=
    (hss.wellFormedRec_iff hD).mp (hto_a ▸ hwf_a.toBC)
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
  have hsub_a : Subtype D Δ Γ ∅ Ω.loanSet v_a v_a := Subtype.refl rfl
  have hwf' : Env.WellFormedAndLive D Δ Γ Ω' :=
    sharedLoan_write_preserves
      hwf hclosed hpl hsub_a (fun h => h) hal_a hmut_a hshared_a
      hα hfreshΩ hfreshValue hwrite hup
      (fun r hr => ⟨Pi, hreal r hr⟩)
      (hreal_root.bot_not_mem) (hreal_root.var_not_mem)
  let target :=
    Value.shrBorrow ℓ β τ_c (some β) τ_c
  have hwfTarget : target.WellFormed D Δ Γ ∅ :=
    ⟨BC.LftLe.refl rfl, BC.SharedSubtype.refl rfl, hwfτc, hwfτc⟩
  have halTarget : target.AllValidLifetimes Γ :=
    ⟨hβ, hal_c, by simpa [BC.LftLiveOpt] using hβ,
      hal_c⟩
  have hwfResult :
      Env.WellFormedAndLive D Δ Γ
        (Env.consAnon target Ω') := by
    apply wf_consAnon_shrBorrow_existing
      hwf' hwfTarget halTarget
    exact ⟨⟨i_l, Pi_l⟩, true, some α, v_a,
      hwrite.read_written, hαβ, hrel_a⟩
  have heval : EvalRv D Δ Γ Ω (.shrBorrow p) target Ω' :=
    .shrBorrowFresh rfl hpl hβ hαβ hrel_a hal_c hfreshΩ hwrite rfl
  refine ⟨Ω', target, heval,
    ?_,
    envWrite_toBC_noShrDeref
      hclosed hreal hpl hacc hwrite hwr
      (by simp only [Value.toBC, hto_a]; rfl),
    (by simp only [target, Value.toBC]; rfl)⟩
  refine ⟨⟨by
    simpa [Env.consAnonList, target] using hwfResult,
    hanon.write_place_shared hclosed hpl hwrite,
    Env.OuterFramesFrozen.write_place_shared hfrozen hclosed hpl hwrite⟩, ?_,
    heval.borrowDepAcyclic hacyc hwfResult.toWellFormed⟩
  have hreadPl : EnvRead Ω ⟨i_l, Pi_l⟩ v_a :=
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
  have hinv₀ := hinv
  obtain ⟨⟨hwfHeld, hanon, hfrozen⟩, hclosed, hacyc⟩ := hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨v, π₀, ρ₀, hpl₀, hrel₀, hread₀, hal₀⟩ :=
    access_shared hwf hacyc hacc
  have halAccess := access_toBC_allLive hwf hacc
  have hαlive : LftLive Γ α := by
    have h := halAccess.1
    change LftLive Γ α at h
    exact h
  obtain ⟨ℓ, α₀, τ₀, currentα, τ_b, π_b', ρ_b, π_l, vis, γ, v_l,
      hpl, -, hα₀α, -, hloan, hγα, hrel_l⟩ :=
    hpl₀.normalize_sharedBorrow hwf hacyc hrel₀ hal₀ hαlive
  have hα₀β : LftGe Γ (some α₀) (some β) :=
    BC.LftLe.trans hαβ hα₀α
  have hγβ : LftGe Γ γ (some β) :=
    BC.LftLe.trans hαβ hγα
  have hread_l :
      EnvRead Ω (π_l ++ [PathElem.loan]) v_l :=
    hloan.append
      (Read.shrLoan rfl rfl (Read.base rfl rfl))
  obtain ⟨v_out, π', hpe, hrel_out, -⟩ :=
    placeEval_shared_subtype hwf hacyc hproj
      (.deref β rfl rfl) v_l hrel_l
      P rfl τ_l rfl (π_l ++ [PathElem.loan]) (π_l ++ [PathElem.loan])
      (hwf.allLive_read hread_l)
      halAccess.2 hread_l
  obtain ⟨Α_out, hwf_out⟩ :=
    hwf.wellFormed_of_envRead
      (hpe.envRead_output hread_l).choose_spec
  have hrel_c :=
    SharedSubtypeVT.trans hwf.declsWf hwf_out hrel_out hss
  obtain ⟨Ω₁, v_out₁, henl, hinv₁, hΩ₁, hres, herase⟩ :=
    hpe.enlargeWalk hβ rfl (Env.CyclicSetsEq.refl Ω) hinv₀ rfl
      (hiddenWrapSite_enterLoan_read hwf hβ hloan hγβ)
  have hwf₁ := hinv₁.wellFormedAndLive
  have hagree₁ := hwf₁.toWellFormed.cyclicSetsAgree
  obtain ⟨⟨-, hanon₁, hfrozen₁⟩, hclosed₁, -⟩ := hinv₁
  obtain ⟨b₁, hpl₁, hb₁⟩ := hpl.cyclicSetsEq hΩ₁ hagree₁
  have hb₁' := Value.eq_shrBorrow_of_eraseCyclicSets hb₁.symm
  subst hb₁'
  obtain ⟨x, hx, hxe⟩ := hloan.cyclicSetsEq hΩ₁
  obtain ⟨u_l, rfl, hu_l⟩ := Value.eq_shrLoan_of_eraseCyclicSets hxe.symm
  obtain ⟨v_a, hpe₁, -⟩ := hpe.cyclicSetsEq hΩ₁ hagree₁
    (hx.append (Read.shrLoan rfl rfl (Read.base rfl rfl))) hu_l.symm
  have hrel_c₁ : SharedSubtypeVT D Δ Γ v_out₁ τ_c :=
    SharedSubtypeVT.of_eraseCyclicSets hrel_c herase.symm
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
  let target := Value.shrBorrow ℓ' β τ_c (some β) τ_c
  have hwfτc : BC.Value.WellFormedRec D Δ.toBC τ_c :=
    hrel_c.wellFormed hwf.declsWf hwf_out
  have hwfTarget : target.WellFormed D Δ Γ ∅ :=
    ⟨BC.LftLe.refl rfl, BC.SharedSubtype.refl rfl, hwfτc, hwfτc⟩
  have halTarget : target.AllValidLifetimes Γ :=
    ⟨hβ, hal_c, by simpa [BC.LftLiveOpt] using hβ, hal_c⟩
  have hwfResult :
      Env.WellFormedAndLive D Δ Γ (Env.consAnon target (Ω₁.update π'.pos out)) :=
    wf_consAnon_shrBorrow_existing hwf' hwfTarget halTarget
      ⟨π', false, some β, v_a, hwrite.read_written, BC.LftLe.refl rfl, hrel_c₁⟩
  have heval : EvalRv D Δ Γ Ω (.shrBorrow (p ++ .deref :: P)) target
      (Ω₁.update π'.pos out) :=
    .shrBorrowBorrow rfl henl hpl₁ hx hβ hα₀β hpe₁ hrel_c₁ hal_c hfreshΩ hwrite rfl
  refine ⟨_, target, heval, ?_, hto.trans hΩ₁.toBC.symm,
    (by simp only [target, Value.toBC]; rfl)⟩
  exact ⟨⟨by simpa [Env.consAnonList, target] using hwfResult, hanon', hfrozen'⟩,
    Env.ClosedCycles.consAnon (w := target) hclosed' Value.ClosedCycles.shrBorrow,
    heval.borrowDepAcyclic hacyc hwfResult.toWellFormed⟩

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
  have hinv₀ := hinv
  obtain ⟨⟨hwfHeld, hanon, hfrozen⟩, hclosed, hacyc⟩ := hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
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
        rcases hhidden with hmut | hcyc | ⟨ℓ_h, α_h, w_h, hv_h, -⟩ | hr
        · exact hiddenLoan_absurd hclosed hncl hEl
            hwf_v (hwf.allLive_of_envRead hEl) (Or.inl hmut)
        · exact hiddenLoan_absurd hclosed hncl hEl
            hwf_v (hwf.allLive_of_envRead hEl) (Or.inr hcyc)
        · exact hnh ℓ_h α_h w_h hv_h
        · exact hr.not_plain hwf_v (hwf.allLive_of_envRead hEl) trivial)
  have halAccess : BC.Value.AllValidLifetimes Γ (.shrLoan (some α) τ_l) :=
    toBC_allLive (hwf_v.weak hwf.declsWf) hal hto
  have hread_l :
      EnvRead Ω ((⟨i_l, Pi_l⟩ : Path) ++ [PathElem.loan]) v_l :=
    hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
  obtain ⟨Α_l, hwf_vl⟩ := hwf.wellFormed_of_envRead hread_l
  have hrel_l : SharedSubtypeVT D Δ Γ v_l τ_l := by
    rw [← hto_l]
    exact hwf_vl.shared_toBC hwf.declsWf
  obtain ⟨v_out, π', hpe, hrel_out, -⟩ :=
    placeEval_shared_subtype hwf hacyc hproj
      (.deref β rfl rfl) v_l hrel_l
      P rfl τ_l rfl
      ((⟨i_l, Pi_l⟩ : Path) ++ [PathElem.loan])
      ((⟨i_l, Pi_l⟩ : Path) ++ [PathElem.loan])
      (hwf.allLive_read hread_l) halAccess.2 hread_l
  obtain ⟨Α_out, hwf_out⟩ :=
    hwf.wellFormed_of_envRead
      (hpe.envRead_output hread_l).choose_spec
  have hrel_c :=
    SharedSubtypeVT.trans hwf.declsWf hwf_out hrel_out hss
  obtain ⟨Ω₁, v_out₁, henl, hinv₁, hΩ₁, hres, herase⟩ :=
    hpe.enlargeWalk hβ rfl (Env.CyclicSetsEq.refl Ω) hinv₀ rfl
      (hiddenWrapSite_enterLoan_read hwf hβ hEl hαβ)
  have hwf₁ := hinv₁.wellFormedAndLive
  have hagree₁ := hwf₁.toWellFormed.cyclicSetsAgree
  obtain ⟨⟨-, hanon₁, hfrozen₁⟩, hclosed₁, -⟩ := hinv₁
  obtain ⟨x, hpl₁, hxe⟩ := hpl.cyclicSetsEq hΩ₁ hagree₁
  obtain ⟨u_l, rfl, hu_l⟩ := Value.eq_shrLoan_of_eraseCyclicSets hxe.symm
  have hclosed₁' : Env.ClosedCycles Ω₁ := by
    simpa [Env.consAnonList] using hclosed₁
  have hx : EnvRead Ω₁ ⟨i_l, Pi_l⟩ (.shrLoan true ℓ (some α) u_l) :=
    place_noShrDeref_envRead hclosed₁' hpl₁
  obtain ⟨v_a, hpe₁, -⟩ := hpe.cyclicSetsEq hΩ₁ hagree₁
    (hx.append (Read.shrLoan rfl rfl (Read.base rfl rfl))) hu_l.symm
  have hrel_c₁ : SharedSubtypeVT D Δ Γ v_out₁ τ_c :=
    SharedSubtypeVT.of_eraseCyclicSets hrel_c herase.symm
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
  let target := Value.shrBorrow ℓ' β τ_c (some β) τ_c
  have hwfτc : BC.Value.WellFormedRec D Δ.toBC τ_c :=
    hrel_c.wellFormed hwf.declsWf hwf_out
  have hwtTarget : target.WellFormed D Δ Γ ∅ :=
    ⟨.refl rfl, .refl rfl, hwfτc, hwfτc⟩
  have halTarget : target.AllValidLifetimes Γ :=
    ⟨hβ, hal_c, by simpa [BC.LftLiveOpt] using hβ, hal_c⟩
  have hwfResult :
      Env.WellFormedAndLive D Δ Γ (Env.consAnon target (Ω₁.update π'.pos out)) :=
    wf_consAnon_shrBorrow_existing hwf' hwtTarget halTarget
      ⟨π', false, some β, v_a, hwrite.read_written, BC.LftLe.refl rfl, hrel_c₁⟩
  have heval : EvalRv D Δ Γ Ω (.shrBorrow (p ++ P)) target (Ω₁.update π'.pos out) :=
    .shrBorrowLoan rfl henl hpl₁ hβ hαβ hpe₁ hrel_c₁ hal_c hfreshΩ hwrite rfl
  refine ⟨_, target, heval, ?_, hto'.trans hΩ₁.toBC.symm,
    (by simp only [target, Value.toBC]; rfl)⟩
  exact ⟨⟨by simpa [Env.consAnonList, target] using hwfResult, hanon', hfrozen'⟩,
    Env.ClosedCycles.consAnon (w := target) hclosed' Value.ClosedCycles.shrBorrow,
    heval.borrowDepAcyclic hacyc hwfResult.toWellFormed⟩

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
  have hwp := (BC.Compat.wellFormedRec_iff hw.declsWf hcompat).mpr hwc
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
  have hwp := (BC.Compat.wellFormedRec_iff hw.declsWf hpc).mpr hwc
  have hwf := (BC.Compat.wellFormedRec_iff hw.declsWf hpf).mp hwp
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
  have hw := hinv.core.wellFormedAndLive
  have hwa := access_toBCWithSymbols_wellFormed η hw hacc
  have ha₀ : BC.EnvAccess Γ Ω.toBC p .noShrDeref (τ_a.substSymbols η.symm) π := by
    simpa only [toBCWithSymbols_perm_pullback] using hacc.substSymbols η.symm
  have hwr₀ : BC.EnvWrite Ω.toBC π (.shrLoan (some α) (τ_a.substSymbols η.symm))
      (Ω_r'.substSymbols η.symm) := by
    simpa only [toBCWithSymbols_perm_pullback, BC.Value.substSymbols] using
      hwr.substSymbols η.symm
  have hs₀ := hss.substSymbols_of_compatRec hw.declsWf
    (fun hw => hw.compat_substSymbols η.symm) hwa
    (access_toBCWithSymbols_valid η hw hacc).toLCv hal_c.toLCv
  obtain ⟨Ω', v, he, hi, hb, ht⟩ := rvShrBorrowFresh_sim hinv ha₀ hβ hαβ hs₀
    ((allValidLifetimes_substSymbols η.symm Γ τ_c).mpr hal_c) hwr₀ hw.declsWf
  refine ⟨Ω', v, he, hi, ?_, ?_⟩
  · exact (congrArg (BC.Env.substSymbols η) hb).trans (env_substSymbols_perm_symm ..)
  · simpa only [Value.toBCWithSymbols, BC.Value.substSymbols, substSymbols_perm_symm] using
      congrArg (BC.Value.substSymbols η) ht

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
  have hw := hinv.core.wellFormedAndLive
  have hwl := BC.Value.WellFormedRec.shrBorrow_iff.mp
    (access_toBCWithSymbols_wellFormed η hw hacc)
  have hwa := hproj.wellFormed hwl
  have ha₀ : BC.EnvAccess Γ Ω.toBC p .immut
      (.shrBorrow (some α) (τ_l.substSymbols η.symm)) π_b := by
    simpa only [toBCWithSymbols_perm_pullback, BC.Value.substSymbols] using
      hacc.substSymbols η.symm
  have hvl := access_toBCWithSymbols_valid η hw hacc
  simp only [BC.Value.AllValidLifetimes] at hvl
  have hs₀ := hss.substSymbols_of_compatRec hw.declsWf
    (fun hw => hw.compat_substSymbols η.symm) hwa (bcAccess_allLive hproj hvl.2).toLCv
    hal_c.toLCv
  obtain ⟨Ω', v, he, hi, hb, ht⟩ := rvShrBorrowBorrow_sim hinv ha₀ hβ hαβ
    (hproj.substSymbols η.symm) hs₀
    ((allValidLifetimes_substSymbols η.symm Γ τ_c).mpr hal_c)
  refine ⟨Ω', v, he, hi, congrArg (BC.Env.substSymbols η) hb, ?_⟩
  simpa only [Value.toBCWithSymbols, BC.Value.substSymbols, substSymbols_perm_symm] using
    congrArg (BC.Value.substSymbols η) ht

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
  have hw := hinv.core.wellFormedAndLive
  have hwl := BC.Value.WellFormedRec.shrLoan_iff.mp
    (access_toBCWithSymbols_wellFormed η hw hacc)
  have hwa := hproj.wellFormed hwl
  have ha₀ : BC.EnvAccess Γ Ω.toBC p .noShrDeref
      (.shrLoan (some α) (τ_l.substSymbols η.symm)) π := by
    simpa only [toBCWithSymbols_perm_pullback, BC.Value.substSymbols] using
      hacc.substSymbols η.symm
  have hvl := access_toBCWithSymbols_valid η hw hacc
  simp only [BC.Value.AllValidLifetimes] at hvl
  have hs₀ := hss.substSymbols_of_compatRec hw.declsWf
    (fun hw => hw.compat_substSymbols η.symm) hwa (bcAccess_allLive hproj hvl.2).toLCv
    hal_c.toLCv
  obtain ⟨Ω', v, he, hi, hb, ht⟩ := rvShrBorrowLoan_sim hinv ha₀ hβ hαβ
    (hproj.substSymbols η.symm) hs₀
    ((allValidLifetimes_substSymbols η.symm Γ τ_c).mpr hal_c)
  refine ⟨Ω', v, he, hi, congrArg (BC.Env.substSymbols η) hb, ?_⟩
  simpa only [Value.toBCWithSymbols, BC.Value.substSymbols, substSymbols_perm_symm] using
    congrArg (BC.Value.substSymbols η) ht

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

/-- The lifetime arguments of `Rv-FnPtr` are valid or bound. -/
private theorem validOrBound_of_rvFnPtr {Γ : LftCtx} {n : Nat} {ℓs : List BC.LftVar}
    (hℓ : ∀ ℓ ∈ ℓs, (∃ α, ℓ = .free α ∧ BC.LftLive Γ α) ∨ (∃ m < n, ℓ = .bound ⟨0, m⟩)) :
    ∀ κ ∈ ℓs.map some, BC.LftValidOrBound Γ κ [n] := by
  intro κ hκ
  obtain ⟨ℓ, hmem, rfl⟩ := List.mem_map.mp hκ
  rcases hℓ ℓ hmem with ⟨α, rfl, hα⟩ | ⟨m, hm, rfl⟩
  · exact hα
  · exact BC.LftVar.LC_of_fnPtrArg (Γ := Γ) (Or.inr ⟨m, hm, rfl⟩)

/-- The function pointer built by `Rv-FnPtr` is well formed: the witness of the
    signature condition is the lifetime arguments of the rule. -/
private theorem Value.WellFormed.of_rvFnPtr {Δ : TyVarCtx} {Γ : LftCtx}
    {f : String} {f_d : BC.FunDecl} {n : Nat} {ℓs : List BC.LftVar} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hf : D.HasFunDecl f f_d)
    (hlτ : τs.length = f_d.typeVars.length)
    (hℓ : ∀ ℓ ∈ ℓs, (∃ α, ℓ = .free α ∧ BC.LftLive Γ α) ∨ (∃ m < n, ℓ = .bound ⟨0, m⟩))
    (hτl : ∀ τ_j ∈ τs, BC.Value.AllLiveLifetimes Γ τ_j)
    (hτw : ∀ τ_j ∈ τs, BC.Value.WellFormed D Δ.toBC τ_j)
    (hτsym : ∀ τ_j ∈ τs, τ_j.symbols = ∅)
    (hmove : ∀ j τ_j, τs[j]? = some τ_j → f_d.moveClause j = true →
      τ_j.isMoveable D Δ.toBC)
    (hforget : ∀ j τ_j, τs[j]? = some τ_j → f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC Γ ∅ false τ_j)
    (hcall : ∀ j τ_j, τs[j]? = some τ_j → f_d.callableClause j = true →
      τ_j.Callable D Δ.toBC Γ)
    (hsig : (D.fnSig f n (ℓs.map some) τs).type.Callable D Δ.toBC Γ)
    (hsat : Γ.Satisfies (D.fnSig f n (ℓs.map some) τs).constraints) :
    (Value.fnPtr f τs (D.fnSig f n (ℓs.map some) τs).type (D.fnSig f n (ℓs.map some) τs).type).WellFormed D Δ Γ ∅ := by
  rw [hf.fnSig_eq] at hsig hsat ⊢
  have hlc : ∀ κ ∈ ℓs.map some, BC.LftVar.LC [n] κ := by
    intro κ hκ
    obtain ⟨ℓ, hmem, rfl⟩ := List.mem_map.mp hκ
    exact BC.LftVar.LC_of_fnPtrArg (hℓ ℓ hmem)
  exact ⟨f_d, hf, hlτ,
    ⟨_, _, _, _, rfl, ℓs.map some, fnPtrLftArgs_of_rvFnPtr hℓ, .refl rfl,
      hsig.callableAtValid, hsat⟩,
    (BC.FunDecl.sig_wellFormed hD hf hlc hlτ hτw).toRec, hτw, hτsym,
    fun τ hτ => (hτl τ hτ).allValid, hmove, hforget,
    fun j τ_j hj hc => (hcall j τ_j hj hc).callableAtValid,
    FnPtrFresh.of_live hD hτw hτl hmove hforget, .refl rfl,
    (BC.FunDecl.sig_wellFormed hD hf hlc hlτ hτw).toRec, _, _, _, _, rfl⟩

private theorem rvFnPtr_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {f : String} {f_d : BC.FunDecl} {n : Nat} {ℓs : List BC.LftVar} {τs : List BC.Value}
    (ν : SymbolId → SymbolId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hf : D.HasFunDecl f f_d) (hlℓ : ℓs.length = f_d.lifetimes.length)
    (hlτ : τs.length = f_d.typeVars.length)
    (hℓ : ∀ ℓ ∈ ℓs, (∃ α, ℓ = .free α ∧ BC.LftLive Γ α) ∨ (∃ m < n, ℓ = .bound ⟨0, m⟩))
    (hτl : ∀ τ_j ∈ τs, BC.Value.AllLiveLifetimes Γ τ_j)
    (hτw : ∀ τ_j ∈ τs, BC.Value.WellFormed D Δ.toBC τ_j)
    (hτsym : ∀ τ_j ∈ τs, τ_j.symbols = ∅)
    (hmove : ∀ j τ_j, τs[j]? = some τ_j → f_d.moveClause j = true →
      τ_j.isMoveable D Δ.toBC)
    (hforget : ∀ j τ_j, τs[j]? = some τ_j → f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC Γ ∅ false τ_j)
    (hcall : ∀ j τ_j, τs[j]? = some τ_j → f_d.callableClause j = true →
      τ_j.Callable D Δ.toBC Γ)
    (hsig : (D.fnSig f n (ℓs.map some) τs).type.Callable D Δ.toBC Γ)
    (hsat : Γ.Satisfies (D.fnSig f n (ℓs.map some) τs).constraints)
    (hsigSymb : (D.fnSig f n (ℓs.map some) τs).type.substSymbols ν =
      (D.fnSig f n (ℓs.map some) τs).type) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.fnPtr f n ℓs τs) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbols ν = Ω.toBCWithSymbols ν ∧
      v.toBCWithSymbols ν = (D.fnSig f n (ℓs.map some) τs).type := by
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc⟩ := hinv
  have hτv : ∀ τ_j ∈ τs, BC.Value.AllValidLifetimes Γ τ_j := fun τ hτ => (hτl τ hτ).allValid
  have hwt := Value.WellFormed.of_rvFnPtr hwf.declsWf hf hlτ hℓ hτl hτw hτsym hmove hforget
    hcall hsig hsat
  have hal : Value.AllValidLifetimes Γ
      (Value.fnPtr f τs (D.fnSig f n (ℓs.map some) τs).type (D.fnSig f n (ℓs.map some) τs).type) := by
    have hsv := BC.DeclCtx.fnSig_allValidLifetimes (f := f) hwf.declsWf (validOrBound_of_rvFnPtr hℓ) hτv
    exact ⟨hτv, hsv, hsv⟩
  have leaf : ∀ {Q r},
      Read (Value.fnPtr f τs (D.fnSig f n (ℓs.map some) τs).type (D.fnSig f n (ℓs.map some) τs).type) Q r →
      r = .fnPtr f τs (D.fnSig f n (ℓs.map some) τs).type (D.fnSig f n (ℓs.map some) τs).type := by
    intro Q r hr
    cases Q with
    | nil => exact hr.det (.base rfl rfl)
    | cons e Q =>
        obtain ⟨c, hc, _⟩ := Read.cons_iff.mp hr
        simp [Value.childAt] at hc
  have hwf' := wf_consAnon_loanFree hwf rfl hwt hal
    (fun hr' => absurd (leaf hr') (by simp))
    (fun hr' => absurd (leaf hr') (by simp))
  have hcc : (Value.fnPtr f τs (D.fnSig f n (ℓs.map some) τs).type
        (D.fnSig f n (ℓs.map some) τs).type).ClosedCycles := by
    refine .of_children trivial ?_
    intro e w hc
    cases e with
    | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  have hnb :
      (Value.fnPtr f τs (D.fnSig f n (ℓs.map some) τs).type
        (D.fnSig f n (ℓs.map some) τs).type).NoMutOrCyclicBorrow := by
    intro Q w w_c ℓ hread
    rw [leaf hread]
    simp [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow]
  refine ⟨Ω, _, EvalRv.fnPtr rfl hf hlℓ hlτ hτw rfl rfl rfl,
    ⟨⟨by simpa [Env.consAnonList] using hwf', hanon, hfrozen⟩, hclosed.consAnon hcc,
      hacyc.consAnon_noMutOrCyclicBorrow hnb⟩, rfl, ?_⟩
  simpa only [Value.toBCWithSymbols, Value.toBC] using hsigSymb

/-- The instantiated signature of a function pointer at symbol-free type
    arguments is fixed by every symbol renaming (declared signatures are symbol
    free). -/
private theorem fnPtr_sig_substSymbols_perm (η : SymbolId → SymbolId)
    {f : String} {f_d : BC.FunDecl} (hf : D.HasFunDecl f f_d) (hwf : f_d.WellFormed D)
    {n : Nat} {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (hτsym : ∀ τ ∈ τs, τ.symbols = ∅) :
    (D.fnSig f n αs τs).type.substSymbols η = (D.fnSig f n αs τs).type := by
  rw [hf.fnSig_eq]
  exact BC.Value.substSymbols_eq_self_of_symbols _ (BC.FunDecl.sig_symbols hwf hτsym)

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
      subst hrv; subst hs; subst hsig; subst hτ; subst hΩ
      have hτsym : ∀ τ ∈ _, BC.Value.symbols τ = ∅ := hsym
      exact rvFnPtr_sim_of_namespace η hinv hf hlα hlτ hαs hτv hτw
        hτsym hmove hforget hcall hcallsig hsat
        (fnPtr_sig_substSymbols_perm η hf (hinv.1.1.declsWf.2 _ _ hf) hτsym)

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
      subst hrv
      subst hs
      subst hsig
      subst hτ
      subst hΩ
      simpa only [RvSim, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
        rvFnPtr_sim_of_namespace id hinv hf hlα hlτ hαs hτv hτw
          hsym hmove hforget hcall hcallsig hsat (BC.Value.substSymbols_id _)

end BorrowCheck.LLBCA

end
