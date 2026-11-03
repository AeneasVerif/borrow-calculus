module

public import BorrowCheck.LLBCA.Proofs.Sim.Core.RvalueNamespace
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Operand
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedNormalize
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.MutBorrowReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.ReservedBorrowReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.HiddenWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Core.HiddenWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.EnlargeWalk
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.BorrowGraphCut
public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.LLBCA.Proofs.Sim.Core.NamespacePermutation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.BC.Proofs.SigWellFormed
public import BorrowCheck.BC.Proofs.FreshBelowExtend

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
    exact Value.WellFormed.visibleFnPtr_foreign_absurd hw rfl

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

/-- `hidden_wf` survives dropping the held values on top of the environment. -/
theorem Env.HiddenWf.tail_consAnonList {Γ : LftCtx} {Ω : Env} {held : List Value}
    (h : Env.HiddenWf Γ (Env.consAnonList held Ω)) : Env.HiddenWf Γ Ω := by
  refine h.transfer (fun π => ⟨held.length + π.pos, π.projs⟩) ?_ ?_ ?_
  · intro π π' he
    simp only [Path.mk.injEq, Nat.add_left_cancel_iff] at he
    cases π
    cases π'
    simp_all
  · intro π v hr
    exact consAnonList_envRead_shift.mpr hr
  · intro x v hm
    exact Env.consAnonList_named_mem.mpr hm

theorem simInvariant_tail_lit {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {q : Option (SymbolId × Bool)} {lv : Literal}
    (h : Env.SimInvariant D Δ Γ [.lit q lv] Ω) :
    Env.SimInvariant D Δ Γ [] Ω := by
  obtain ⟨⟨hwf, hanon, hview, hkept, hhid⟩, hclosed, hacyc⟩ := h
  refine ⟨⟨?_, hanon, by simpa only [Env.consAnonList_nil] using hview.dropHeld,
    by simpa only [Env.consAnonList_nil] using hkept.dropHeld, hhid.tail_consAnonList⟩, ?_,
    hacyc.tail_consAnonList⟩
  · simpa [Env.consAnonList] using
      wf_tail_loanFree hwf (by simp [Value.loans])
  · exact Env.ClosedCycles.tail_consAnonList (held := [Value.lit q lv]) hclosed

/-- The framing rule across a write in the current frame followed by holding a value, both
    listing only lists of the original environment. -/
private theorem framing_writeHold {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {nv v : Value}
    (hview : Env.OuterFramesViewFrozen Γ (Env.consAnonList [] Ω))
    (hkept : Env.OuterFramesInitsKept Γ (Env.consAnonList [] Ω))
    (hwr : EnvWrite Ω π nv Ω') (hlt : π.pos < Ω.curFrame.bindings.length)
    (hnv : nv.hiddenLists ⊆ Ω.hiddenLists) (hv : v.hiddenLists ⊆ Ω.hiddenLists) :
    Env.OuterFramesViewFrozen Γ (Env.consAnonList [v] Ω') ∧
      Env.OuterFramesInitsKept Γ (Env.consAnonList [v] Ω') := by
  rw [Env.consAnonList_nil] at hview hkept
  exact ⟨hview.writeHold hwr hlt hnv hv, hkept.writeHold hwr hlt hnv hv⟩

/-- A value without children which is not an ADT lists no hidden lifetime. -/
private theorem leaf_hiddenLists_subset {v : Value} (hc : ∀ e, v.childAt e = none)
    (hnadt : ∀ (T : String) (n : Nat) (cons : Bool) (αs? : Option (List (Option Lifetime)))
      (τs : List BC.Value) (υs : List Value) (ηs : List Lifetime) (τ_h_0? : Option BC.Value),
      v ≠ .adt T n cons αs? τs υs ηs τ_h_0?) (S : Finset Lifetime) :
    v.hiddenLists ⊆ S := by
  rw [Value.hiddenLists_eq_empty_of_leaf hc hnadt]
  exact Finset.empty_subset _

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
  exact ⟨Ω', v, EvalRv.op rfl he, hinv, hΩ, hto⟩

theorem rvBoolNot_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbols ν) o (.lit .bool) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.unOp .not o) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' ∧
      v.toBCWithSymbols ν = .lit .bool := by
  obtain ⟨Ω', v, he, hinv', hΩ, hto⟩ :=
    operand_sim_of_namespace hinj ho hinv
  have hraw := Value.toBC_lit_of_toBCWithSymbols hinj hto
  obtain ⟨q, lv, hv, hty⟩ :=
    hinv'.head_lit_inv hraw
  subst hv
  obtain ⟨b, rfl⟩ := literal_bool_of_type hty
  exact ⟨Ω', .lit none ⟨false, .bool (!b)⟩, EvalRv.boolNot rfl he hraw rfl,
    simInvariant_cons_opaque_lit _ (simInvariant_tail_lit hinv'), hΩ,
    by simp [Value.toBCWithSymbols, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Value.substSymbols]⟩

theorem rvBoolNot_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ Ω.toBC o (.lit .bool) Ω_r') :
    RvSim D Δ Γ Ω (.unOp .not o) (.lit .bool) Ω_r' := by
  simpa only [RvSim, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
    rvBoolNot_sim_of_namespace Function.injective_id hinv
      (by simpa only [Env.toBCWithSymbols_id] using ho)

theorem rvBinOpArith_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_arith» : BC.ArithOp}
    {τ_int : BC.IntTy} {Ω_r₁ Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbols ν) o₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit (.int τ_int)) Ω_r') :
    (∃ Ω' v, EvalRv D Δ Γ Ω (.binOp (.arith «⊙_arith») o₁ o₂) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' ∧
      v.toBCWithSymbols ν = .lit (.int τ_int)) ∨
      EvalRvAbort D Δ Γ Ω (.binOp (.arith «⊙_arith») o₁ o₂) := by
  obtain ⟨Ω₁, v₁, he₁, hinv₁, hΩ₁, hto₁⟩ :=
    operand_sim_of_namespace hinj ho₁ hinv
  have hraw₁ := Value.toBC_lit_of_toBCWithSymbols hinj hto₁
  obtain ⟨q₁, lv₁, hv₁, hty₁⟩ :=
    hinv₁.head_lit_inv hraw₁
  subst hv₁
  obtain ⟨n, rfl⟩ := literal_int_of_type hty₁
  have hinv₁' := simInvariant_tail_lit hinv₁
  rw [← hΩ₁] at ho₂
  obtain ⟨Ω₂, v₂, he₂, hinv₂, hΩ₂, hto₂⟩ :=
    operand_sim_of_namespace hinj ho₂ hinv₁'
  have hraw₂ := Value.toBC_lit_of_toBCWithSymbols hinj hto₂
  obtain ⟨q₂, lv₂, hv₂, hty₂⟩ :=
    hinv₂.head_lit_inv hraw₂
  subst hv₂
  obtain ⟨m, rfl⟩ := literal_int_of_type hty₂
  by_cases hab : BC.Literal.arithAbort «⊙_arith» τ_int n m
  · exact Or.inr (EvalRvAbort.binOpAbort rfl he₁ hraw₁ he₂ hraw₂ hab)
  · refine Or.inl ⟨Ω₂, .lit none ⟨false, BC.Literal.arith «⊙_arith» τ_int n m⟩,
      EvalRv.binOpArith rfl he₁ hraw₁ he₂ hraw₂ hab rfl,
      simInvariant_cons_opaque_lit _ (simInvariant_tail_lit hinv₂), hΩ₂, ?_⟩
    exact Value.toBCWithSymbols_lit_arith ν

theorem rvBinOpArith_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_arith» : BC.ArithOp}
    {τ_int : BC.IntTy} {Ω_r₁ Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ Ω.toBC o₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit (.int τ_int)) Ω_r') :
    RvSim D Δ Γ Ω (.binOp (.arith «⊙_arith») o₁ o₂) (.lit (.int τ_int)) Ω_r' ∨
      EvalRvAbort D Δ Γ Ω (.binOp (.arith «⊙_arith») o₁ o₂) := by
  simpa only [RvSim, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
    rvBinOpArith_sim_of_namespace Function.injective_id hinv
      (by simpa only [Env.toBCWithSymbols_id] using ho₁) ho₂

theorem rvBinOpCmp_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_cmp» : BC.CmpOp}
    {τ_int : BC.IntTy} {Ω_r₁ Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbols ν) o₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit (.int τ_int)) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.binOp (.cmp «⊙_cmp») o₁ o₂) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' ∧
      v.toBCWithSymbols ν = .lit .bool := by
  obtain ⟨Ω₁, v₁, he₁, hinv₁, hΩ₁, hto₁⟩ :=
    operand_sim_of_namespace hinj ho₁ hinv
  have hraw₁ := Value.toBC_lit_of_toBCWithSymbols hinj hto₁
  obtain ⟨q₁, lv₁, hv₁, hty₁⟩ :=
    hinv₁.head_lit_inv hraw₁
  subst hv₁
  obtain ⟨n, rfl⟩ := literal_int_of_type hty₁
  have hinv₁' := simInvariant_tail_lit hinv₁
  rw [← hΩ₁] at ho₂
  obtain ⟨Ω₂, v₂, he₂, hinv₂, hΩ₂, hto₂⟩ :=
    operand_sim_of_namespace hinj ho₂ hinv₁'
  have hraw₂ := Value.toBC_lit_of_toBCWithSymbols hinj hto₂
  obtain ⟨q₂, lv₂, hv₂, hty₂⟩ :=
    hinv₂.head_lit_inv hraw₂
  subst hv₂
  obtain ⟨m, rfl⟩ := literal_int_of_type hty₂
  exact ⟨Ω₂, .lit none ⟨false, BC.Literal.cmp «⊙_cmp» τ_int n m⟩,
    EvalRv.binOpCmp rfl he₁ hraw₁ he₂ hraw₂ rfl,
    simInvariant_cons_opaque_lit _ (simInvariant_tail_lit hinv₂), hΩ₂,
    by simp [Value.toBCWithSymbols, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Literal.cmp, BC.Value.substSymbols]⟩

theorem rvBinOpCmp_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_cmp» : BC.CmpOp}
    {τ_int : BC.IntTy} {Ω_r₁ Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ Ω.toBC o₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit (.int τ_int)) Ω_r') :
    RvSim D Δ Γ Ω (.binOp (.cmp «⊙_cmp») o₁ o₂) (.lit .bool) Ω_r' := by
  simpa only [RvSim, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
    rvBinOpCmp_sim_of_namespace Function.injective_id hinv
      (by simpa only [Env.toBCWithSymbols_id] using ho₁) ho₂

theorem rvBinOpBoolCmp_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_cmp» : BC.CmpOp} {Ω_r₁ Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbols ν) o₁ (.lit .bool) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit .bool) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.binOp (.cmp «⊙_cmp») o₁ o₂) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' ∧
      v.toBCWithSymbols ν = .lit .bool := by
  obtain ⟨Ω₁, v₁, he₁, hinv₁, hΩ₁, hto₁⟩ :=
    operand_sim_of_namespace hinj ho₁ hinv
  have hraw₁ := Value.toBC_lit_of_toBCWithSymbols hinj hto₁
  obtain ⟨q₁, lv₁, hv₁, hty₁⟩ :=
    hinv₁.head_lit_inv hraw₁
  subst hv₁
  obtain ⟨n, rfl⟩ := literal_bool_of_type hty₁
  have hinv₁' := simInvariant_tail_lit hinv₁
  rw [← hΩ₁] at ho₂
  obtain ⟨Ω₂, v₂, he₂, hinv₂, hΩ₂, hto₂⟩ :=
    operand_sim_of_namespace hinj ho₂ hinv₁'
  have hraw₂ := Value.toBC_lit_of_toBCWithSymbols hinj hto₂
  obtain ⟨q₂, lv₂, hv₂, hty₂⟩ :=
    hinv₂.head_lit_inv hraw₂
  subst hv₂
  obtain ⟨m, rfl⟩ := literal_bool_of_type hty₂
  exact ⟨Ω₂, .lit none ⟨false, BC.Literal.cmpBool «⊙_cmp» n m⟩,
    EvalRv.binOpBoolCmp rfl he₁ hraw₁ he₂ hraw₂ rfl,
    simInvariant_cons_opaque_lit _ (simInvariant_tail_lit hinv₂), hΩ₂,
    by simp [Value.toBCWithSymbols, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Literal.cmpBool, BC.Value.substSymbols]⟩

theorem rvBinOpBoolCmp_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_cmp» : BC.CmpOp} {Ω_r₁ Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ Ω.toBC o₁ (.lit .bool) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit .bool) Ω_r') :
    RvSim D Δ Γ Ω (.binOp (.cmp «⊙_cmp») o₁ o₂) (.lit .bool) Ω_r' := by
  simpa only [RvSim, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
    rvBinOpBoolCmp_sim_of_namespace Function.injective_id hinv
      (by simpa only [Env.toBCWithSymbols_id] using ho₁) ho₂

/-- The operand of a unary operation on literals: its concrete value is a
    literal of the operand type, consumed from the held list. -/
private theorem unary_lit_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {ty : BC.Literal.Ty} {Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbols ν) o (.lit ty) Ω_r') :
    ∃ Ω' q lv, EvalOp D Δ Γ Ω o (.lit q lv) Ω' ∧
      (Value.lit q lv).toBC = .lit ty ∧ lv.toType = .lit ty ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' := by
  obtain ⟨Ω', v, he, hinv', hΩ, hto⟩ :=
    operand_sim_of_namespace hinj ho hinv
  have hraw := Value.toBC_lit_of_toBCWithSymbols hinj hto
  obtain ⟨q, lv, hv, hty⟩ :=
    hinv'.head_lit_inv hraw
  subst hv
  exact ⟨Ω', q, lv, he, hraw, hty, simInvariant_tail_lit hinv', hΩ⟩

/-- The operands of a binary operation on literals, evaluated in sequence. -/
private theorem binary_lit_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {ty₁ ty₂ : BC.Literal.Ty} {Ω_r₁ Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbols ν) o₁ (.lit ty₁) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit ty₂) Ω_r') :
    ∃ Ω₁ Ω₂ q₁ lv₁ q₂ lv₂, EvalOp D Δ Γ Ω o₁ (.lit q₁ lv₁) Ω₁ ∧
      (Value.lit q₁ lv₁).toBC = .lit ty₁ ∧ lv₁.toType = .lit ty₁ ∧
      EvalOp D Δ Γ Ω₁ o₂ (.lit q₂ lv₂) Ω₂ ∧
      (Value.lit q₂ lv₂).toBC = .lit ty₂ ∧ lv₂.toType = .lit ty₂ ∧
      Env.SimInvariant D Δ Γ [] Ω₂ ∧ Ω₂.toBCWithSymbols ν = Ω_r' := by
  obtain ⟨Ω₁, q₁, lv₁, he₁, hraw₁, hty₁, hinv₁, hΩ₁⟩ := unary_lit_sim hinj hinv ho₁
  rw [← hΩ₁] at ho₂
  obtain ⟨Ω₂, q₂, lv₂, he₂, hraw₂, hty₂, hinv₂, hΩ₂⟩ := unary_lit_sim hinj hinv₁ ho₂
  exact ⟨Ω₁, Ω₂, q₁, lv₁, q₂, lv₂, he₁, hraw₁, hty₁, he₂, hraw₂, hty₂, hinv₂, hΩ₂⟩

/-- An opaque literal result is seen in BC as its literal type. -/
private theorem toBCWithSymbols_opaque_lit (lv : BC.Literal.Val) (ν : SymbolId → SymbolId) :
    (Value.lit none ⟨false, lv⟩).toBCWithSymbols ν = .lit lv.ty := by
  simp [Value.toBCWithSymbols, Value.toBC, Literal.toBC, BC.Value.substSymbols]

private theorem bit_ty («⊙_bit» : BC.BitOp) (τ_int : BC.IntTy) (n m : BitVec τ_int.width) :
    (BC.Literal.bit «⊙_bit» τ_int n m).ty = .int τ_int := by
  cases «⊙_bit» with
  | and => rfl
  | or => rfl
  | xor => rfl

private theorem shift_ty («⊙_shift» : BC.ShiftOp) (τ_int : BC.IntTy) (n : BitVec τ_int.width)
    (τ'_int : BC.IntTy) (m : BitVec τ'_int.width) :
    (BC.Literal.shift «⊙_shift» τ_int n τ'_int m).ty = .int τ_int := by
  cases «⊙_shift» with
  | shl => rfl
  | shr => rfl

private theorem castBool_ty (τ_int : BC.IntTy) (b : Bool) :
    (BC.Literal.castBool τ_int b).ty = .int τ_int := by
  cases b with
  | false => rfl
  | true => rfl

theorem rvIntNot_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ_int : BC.IntTy} {Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbols ν) o (.lit (.int τ_int)) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.unOp .not o) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' ∧
      v.toBCWithSymbols ν = .lit (.int τ_int) := by
  obtain ⟨Ω', q, lv, he, hraw, hty, hinv', hΩ⟩ := unary_lit_sim hinj hinv ho
  obtain ⟨n, rfl⟩ := literal_int_of_type hty
  exact ⟨Ω', .lit none ⟨false, BC.Literal.intNot τ_int n⟩, EvalRv.intNot rfl he hraw rfl,
    simInvariant_cons_opaque_lit _ hinv', hΩ, toBCWithSymbols_opaque_lit _ ν⟩

theorem rvIntNeg_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ_int : BC.IntTy} {Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbols ν) o (.lit (.int τ_int)) Ω_r')
    (hsigned : τ_int.signed) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.unOp .neg o) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' ∧
      v.toBCWithSymbols ν = .lit (.int τ_int) := by
  obtain ⟨Ω', q, lv, he, hraw, hty, hinv', hΩ⟩ := unary_lit_sim hinj hinv ho
  obtain ⟨n, rfl⟩ := literal_int_of_type hty
  exact ⟨Ω', .lit none ⟨false, BC.Literal.neg τ_int n⟩,
    EvalRv.intNeg rfl he hraw hsigned rfl,
    simInvariant_cons_opaque_lit _ hinv', hΩ, toBCWithSymbols_opaque_lit _ ν⟩

theorem rvIntCast_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ_int τ'_int : BC.IntTy} {Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbols ν) o (.lit (.int τ'_int)) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.cast o τ_int) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' ∧
      v.toBCWithSymbols ν = .lit (.int τ_int) := by
  obtain ⟨Ω', q, lv, he, hraw, hty, hinv', hΩ⟩ := unary_lit_sim hinj hinv ho
  obtain ⟨n, rfl⟩ := literal_int_of_type hty
  exact ⟨Ω', .lit none ⟨false, BC.Literal.cast τ_int τ'_int n⟩,
    EvalRv.intCast rfl he hraw rfl,
    simInvariant_cons_opaque_lit _ hinv', hΩ, toBCWithSymbols_opaque_lit _ ν⟩

theorem rvBoolCast_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ_int : BC.IntTy} {Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbols ν) o (.lit .bool) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.cast o τ_int) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' ∧
      v.toBCWithSymbols ν = .lit (.int τ_int) := by
  obtain ⟨Ω', q, lv, he, hraw, hty, hinv', hΩ⟩ := unary_lit_sim hinj hinv ho
  obtain ⟨b, rfl⟩ := literal_bool_of_type hty
  refine ⟨Ω', .lit none ⟨false, BC.Literal.castBool τ_int b⟩,
    EvalRv.boolCast rfl he hraw rfl,
    simInvariant_cons_opaque_lit _ hinv', hΩ, ?_⟩
  rw [toBCWithSymbols_opaque_lit, castBool_ty]

theorem rvBinOpBit_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_bit» : BC.BitOp}
    {τ_int : BC.IntTy} {Ω_r₁ Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbols ν) o₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit (.int τ_int)) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.binOp (.bit «⊙_bit») o₁ o₂) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' ∧
      v.toBCWithSymbols ν = .lit (.int τ_int) := by
  obtain ⟨Ω₁, Ω₂, q₁, lv₁, q₂, lv₂, he₁, hraw₁, hty₁, he₂, hraw₂, hty₂, hinv₂, hΩ₂⟩ :=
    binary_lit_sim hinj hinv ho₁ ho₂
  obtain ⟨n, rfl⟩ := literal_int_of_type hty₁
  obtain ⟨m, rfl⟩ := literal_int_of_type hty₂
  refine ⟨Ω₂, .lit none ⟨false, BC.Literal.bit «⊙_bit» τ_int n m⟩,
    EvalRv.binOpBit rfl he₁ hraw₁ he₂ hraw₂ rfl,
    simInvariant_cons_opaque_lit _ hinv₂, hΩ₂, ?_⟩
  rw [toBCWithSymbols_opaque_lit, bit_ty]

theorem rvBinOpBoolBit_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_bit» : BC.BitOp} {Ω_r₁ Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbols ν) o₁ (.lit .bool) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit .bool) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.binOp (.bit «⊙_bit») o₁ o₂) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' ∧
      v.toBCWithSymbols ν = .lit .bool := by
  obtain ⟨Ω₁, Ω₂, q₁, lv₁, q₂, lv₂, he₁, hraw₁, hty₁, he₂, hraw₂, hty₂, hinv₂, hΩ₂⟩ :=
    binary_lit_sim hinj hinv ho₁ ho₂
  obtain ⟨b, rfl⟩ := literal_bool_of_type hty₁
  obtain ⟨b', rfl⟩ := literal_bool_of_type hty₂
  exact ⟨Ω₂, .lit none ⟨false, BC.Literal.bitBool «⊙_bit» b b'⟩,
    EvalRv.binOpBoolBit rfl he₁ hraw₁ he₂ hraw₂ rfl,
    simInvariant_cons_opaque_lit _ hinv₂, hΩ₂, toBCWithSymbols_opaque_lit _ ν⟩

theorem rvBinOpShift_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_shift» : BC.ShiftOp}
    {τ_int τ'_int : BC.IntTy} {Ω_r₁ Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbols ν) o₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit (.int τ'_int)) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.binOp (.shift «⊙_shift») o₁ o₂) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' ∧
      v.toBCWithSymbols ν = .lit (.int τ_int) := by
  obtain ⟨Ω₁, Ω₂, q₁, lv₁, q₂, lv₂, he₁, hraw₁, hty₁, he₂, hraw₂, hty₂, hinv₂, hΩ₂⟩ :=
    binary_lit_sim hinj hinv ho₁ ho₂
  obtain ⟨n, rfl⟩ := literal_int_of_type hty₁
  obtain ⟨m, rfl⟩ := literal_int_of_type hty₂
  refine ⟨Ω₂, .lit none ⟨false, BC.Literal.shift «⊙_shift» τ_int n τ'_int m⟩,
    EvalRv.binOpShift rfl he₁ hraw₁ he₂ hraw₂ rfl,
    simInvariant_cons_opaque_lit _ hinv₂, hΩ₂, ?_⟩
  rw [toBCWithSymbols_opaque_lit, shift_ty]

/-- An ADT read at the anonymous head `box v` of `Env.consAnon (box v) Ω` lies below the
    box. -/
private theorem consAnon_box_adt_read {Ω : Env} {v : Value} {P : PathElems}
    {T : String} {n : Nat} {c : Bool} {a : Option (List (Option Lifetime))}
    {t : List BC.Value} {u : List Value} {η : List Lifetime} {p : Option BC.Value}
    (hr : EnvRead (Env.consAnon (.box v) Ω) ⟨0, P⟩ (.adt T n c a t u η p)) :
    ∃ Q, P = .deref :: Q ∧ Read v Q (.adt T n c a t u η p) := by
  have hr₀ := consAnon_envRead_zero.mp hr
  cases P with
  | nil =>
      have he := hr₀.det (.base rfl rfl)
      cases he
  | cons e Q =>
      obtain ⟨child, hc, hrest⟩ := Read.cons_iff.mp hr₀
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨Q, rfl, hrest⟩
      | var | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc

/-- Boxing the anonymous head preserves `hidden_wf`: the ADTs read below the box are the
    ADTs of the boxed value, one level deeper. -/
theorem Env.HiddenWf.consAnon_box {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Env.HiddenWf Γ (Env.consAnon v Ω)) :
    Env.HiddenWf Γ (Env.consAnon (.box v) Ω) := by
  refine h.transferLists (fun π => if π.pos = 0 then ⟨0, π.projs.tail⟩ else π) ?_ ?_ ?_
  · intro π T n cons αs? τs υs ηs τ_h_0? hr
    rcases π with ⟨j, P⟩
    cases j with
    | zero =>
        obtain ⟨Q, rfl, hQ⟩ := consAnon_box_adt_read hr
        exact ⟨T, n, cons, αs?, τs, υs, τ_h_0?, by simpa using consAnon_envRead_zero.mpr hQ⟩
    | succ j =>
        exact ⟨T, n, cons, αs?, τs, υs, τ_h_0?, by
          simpa using consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr)⟩
  · intro π π' T T' n n' c c' a a' t t' u u' η η' p p' hr hr' he
    rcases π with ⟨j, P⟩
    rcases π' with ⟨j', P'⟩
    cases j with
    | zero =>
        cases j' with
        | zero =>
            obtain ⟨Q, rfl, -⟩ := consAnon_box_adt_read hr
            obtain ⟨Q', rfl, -⟩ := consAnon_box_adt_read hr'
            simp only [↓reduceIte, List.tail_cons, Path.mk.injEq, true_and] at he
            rw [he]
        | succ j' => simp at he
    | succ j =>
        cases j' with
        | zero => simp at he
        | succ j' => simpa using he
  · intro x w hm
    apply h.2.2 x w
    simp only [Env.bindings_consAnon, List.mem_cons, Prod.mk.injEq, reduceCtorEq,
      false_and, false_or] at hm ⊢
    exact hm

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
  obtain ⟨⟨hwf, hanon, hview, hkept, hhid⟩, hclosed', -⟩ := hinv'
  have hboxLists : (Env.consAnonList [Value.box v] Ω').hiddenLists ⊆
      (Env.consAnonList [v] Ω').hiddenLists := by
    refine Env.hiddenLists_consAnonList_mono fun w hw => ?_
    rcases List.mem_singleton.mp hw with rfl
    rw [Value.hiddenLists_box]
    exact Env.hiddenLists_held_subset (List.mem_singleton_self v)
  have hwfResult := wf_consAnon_box hwf
  have hhid₁ : Env.HiddenWf Γ (Env.consAnon v Ω') := by
    simpa [Env.consAnonList] using hhid
  refine ⟨Ω', .box v, EvalRv.new rfl he rfl,
    ⟨⟨by simpa [Env.consAnonList] using hwfResult, hanon, hview.consAnonList rfl hboxLists,
      hkept.consAnonList rfl hboxLists,
      by simpa [Env.consAnonList] using Env.HiddenWf.consAnon_box hhid₁⟩, ?_,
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

/-- A place evaluated without a shared dereference stays in the binding of its variable. -/
theorem Place.findVarPos_of_closed_capa {Γ : LftCtx} {Ω : Env} {p : BC.Place} {k : Capa}
    {v : Value} {π : Path} (h : Place Γ Ω p k v π) (hclosed : Env.ClosedCycles Ω)
    (hk : k ≠ .immut ∧ ∀ α, k ≠ .deref α) : Ω.findVarPos p.var = some π.pos := by
  cases h with
  | base hf hl hp =>
      obtain ⟨Q, hπ, -, -, -⟩ := hp.local_cycles (hclosed.root hl) hk
      simpa [hπ] using hf

theorem rvMutBorrow_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_p τ_c : BC.Value} {π : BC.Path} {α β : Lifetime}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ_c π)
    (hcompat : BC.Compat D τ_p τ_c)
    (hwfτ : BC.Value.AllValidLifetimes Γ τ_p)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hwr : BC.EnvWrite Ω.toBC π (.mutLoan (some α) τ_p) Ω_r')
    (hΩH : BCEnvAvoids Γ.hidden Ω_r') :
    RvSim D Δ Γ Ω (.mutBorrow p)
      (.mutBorrow (some β) τ_p τ_c) Ω_r' := by
  obtain ⟨⟨hwfHeld, hanon, hview, hkept, hhid⟩, hclosed, hacyc⟩ := hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  have hcp : τ_p.Closed := (hcompat.closed_iff hwf.declsWf).mpr (access_toBC_closed hwf hacc)
  have hwp : BC.Value.WellFormed D Δ.toBC τ_p :=
    ((BC.Compat.wellFormedL_iff hwf.declsWf hcompat hcp).mpr
      (access_toBC_wellFormed hwf hacc)).toWF hcp
  obtain ⟨i, Pi⟩ := π
  obtain ⟨v_c, i_l, hpl, hto, hal, hup, hmut⟩ :=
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
        hwf hto hwfτ hcompat hwp
        hα hβ hαβ hfresh hwrite hup hmut
        (BC.PathElems.bot_not_mem_toLLBCA Pi)
  have hlt := Env.lt_curFrame_length_of_findVarPos (hpl.findVarPos_of_closed hclosed)
  obtain ⟨hview', hkept'⟩ := framing_writeHold (v := target) hview hkept hwrite hlt
    (leaf_hiddenLists_subset (fun e => by simp [Value.childAt])
      (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h) _)
    (by rw [Value.hiddenLists_mutBorrow]; exact hpl.read_at_output.hiddenLists_subset)
  refine ⟨⟨hwfResult, hanon.write_place hpl hclosed hwrite, hview', hkept',
      by
        have hhid₀ : Env.HiddenWf Γ Ω := by simpa only [Env.consAnonList_nil] using hhid
        have hout := hwrite.outFrames_eq_of_curFrame
          (Env.lt_curFrame_length_of_findVarPos (hpl.findVarPos_of_closed hclosed))
        have hbcΩ' : BCEnvAvoids Γ.hidden Ω'.toBC := by
          rw [envWrite_toBC hpl hacc hwrite hwr
            (by simp only [Value.toBC, latestFuture]; rfl) hclosed hmut hup]
          exact hΩH
        exact hhid₀.moveWrap [.deref] hpl.read_at_output hwrite
          (Read.not_adt_of_leaf (fun e => by simp [Value.childAt])
            (fun _ _ _ _ _ _ _ _ he => by cases he))
          (fun hS => Read.adt_of_single_child (fun _ _ _ _ _ _ _ _ he => by cases he)
            (fun _ _ hc => Value.childAt_mutBorrow hc) hS)
          (Env.namedAvoid_of_toBC hout hhid₀.2.2 hbcΩ')⟩, ?_,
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
    (hwr : BC.EnvWrite Ω.toBC π (.resLoan (some α) τ_p τ_c (some β) τ_f) Ω_r')
    (hΩH : BCEnvAvoids Γ.hidden Ω_r') :
    RvSim D Δ Γ Ω (.resBorrow p) (.resBorrow (some α) τ_p (some β) τ_f) Ω_r' := by
  obtain ⟨⟨hwfHeld, hanon, hview, hkept, hhid⟩, hclosed, hacyc⟩ := hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hwfHeld
  have hcp : τ_p.Closed := (hpc.closed_iff hwf.declsWf).mpr (access_toBC_closed hwf hacc)
  have hwp : BC.Value.WellFormed D Δ.toBC τ_p :=
    ((BC.Compat.wellFormedL_iff hwf.declsWf hpc hcp).mpr
      (access_toBC_wellFormed hwf hacc)).toWF hcp
  have hwfF : BC.Value.WellFormed D Δ.toBC τ_f := hpf.wf_fwd hwf.declsWf hwp
  obtain ⟨i, Pi⟩ := π
  obtain ⟨current, i_l, hpl, hto, hal, hup, hmut⟩ :=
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
      (framing_writeHold (v := target) hview hkept hwrite
        (Env.lt_curFrame_length_of_findVarPos (hpl.findVarPos_of_closed hclosed))
        (by rw [Value.hiddenLists_resLoan]; exact hpl.read_at_output.hiddenLists_subset)
        (leaf_hiddenLists_subset (fun e => by simp [Value.childAt])
          (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h) _)).1,
      (framing_writeHold (v := target) hview hkept hwrite
        (Env.lt_curFrame_length_of_findVarPos (hpl.findVarPos_of_closed hclosed))
        (by rw [Value.hiddenLists_resLoan]; exact hpl.read_at_output.hiddenLists_subset)
        (leaf_hiddenLists_subset (fun e => by simp [Value.childAt])
          (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h) _)).2,
      by
        have hhid₀ : Env.HiddenWf Γ Ω := by simpa only [Env.consAnonList_nil] using hhid
        have hout := hwrite.outFrames_eq_of_curFrame
          (Env.lt_curFrame_length_of_findVarPos (hpl.findVarPos_of_closed hclosed))
        have hbcΩ' : BCEnvAvoids Γ.hidden Ω'.toBC := by
          rw [envWrite_toBC hpl hacc hwrite hwr
            (by simp only [loan, Value.toBC, latestFuture, hto]; rfl) hclosed hmut hup]
          exact hΩH
        exact (hhid₀.wrapInPlace [.loan] hpl.read_at_output hwrite
          (fun hS => Read.adt_of_single_child (fun _ _ _ _ _ _ _ _ he => by cases he)
            (fun _ _ hc => Value.childAt_resLoan hc) hS)
          (Env.namedAvoid_of_toBC hout hhid₀.2.2 hbcΩ')).consAnon_leaf
          (fun e => by simp [target, Value.childAt])
          (fun _ _ _ _ _ _ _ _ he => by simp only [target, reduceCtorEq] at he)⟩,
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
    (hD : D.WellFormed) (hΩH : BCEnvAvoids Γ.hidden Ω_r') :
    RvSim D Δ Γ Ω (.shrBorrow p) (.shrBorrow (some β) τ_c) Ω_r' := by
  obtain ⟨⟨hwfHeld, hanon, hview, hkept, hhid⟩, hclosed, hacyc⟩ := hinv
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
  have hwfτcL : BC.Value.WellFormedL D Δ.toBC τ_c :=
    (hss.wellFormedL_iff hD).mp (hto_a ▸ hwf_a.toBC)
  have hwfτc : BC.Value.WellFormed D Δ.toBC τ_c :=
    hss.wf_fwd hD (hto_a ▸ (hwf_a.weak hD).toBCWF)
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
  have hsub_a : Subtype D Δ Γ.seal ∅ Ω.loanSet v_a v_a := Subtype.refl rfl
  have hwf' : Env.WellFormedAndLive D Δ Γ Ω' :=
    sharedLoan_write_preserves
      hwf hclosed hpl hsub_a (fun h => h) hal_a hmut_a hshared_a
      hα hfreshΩ hfreshValue hwrite hup
      (fun r hr => ⟨Pi, hreal r hr⟩)
      (hreal_root.bot_not_mem) (hreal_root.var_not_mem)
  let target :=
    Value.shrBorrow ℓ β τ_c (some β) τ_c
  have hwfTarget : target.WellFormed D Δ Γ ∅ :=
    ⟨BC.LftLe.refl rfl, BC.SubtypeM.refl rfl, hwfτc, hwfτc⟩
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
    (framing_writeHold (v := target) hview hkept hwrite
      (Env.lt_curFrame_length_of_findVarPos
        (hpl.findVarPos_of_closed_capa hclosed ⟨by simp, fun _ => by simp⟩))
      (by rw [Value.hiddenLists_shrLoan]; exact hread_a.hiddenLists_subset)
      (leaf_hiddenLists_subset (fun e => by simp [Value.childAt])
        (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h) _)).1,
    (framing_writeHold (v := target) hview hkept hwrite
      (Env.lt_curFrame_length_of_findVarPos
        (hpl.findVarPos_of_closed_capa hclosed ⟨by simp, fun _ => by simp⟩))
      (by rw [Value.hiddenLists_shrLoan]; exact hread_a.hiddenLists_subset)
      (leaf_hiddenLists_subset (fun e => by simp [Value.childAt])
        (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h) _)).2,
      by
        have hhid₀ : Env.HiddenWf Γ Ω := by simpa only [Env.consAnonList_nil] using hhid
        have hout := hwrite.outFrames_eq_of_curFrame
          (Env.lt_curFrame_length_of_findVarPos
            (hpl.findVarPos_of_closed_capa hclosed ⟨by simp, fun _ => by simp⟩))
        have hbcΩ' : BCEnvAvoids Γ.hidden Ω'.toBC := by
          rw [envWrite_toBC_noShrDeref hclosed hreal hpl hacc hwrite hwr
            (by simp only [Value.toBC, hto_a]; rfl)]
          exact hΩH
        exact (hhid₀.wrapInPlace [.loan] (place_noShrDeref_envRead hclosed hpl) hwrite
          (fun hS => Read.adt_of_single_child (fun _ _ _ _ _ _ _ _ he => by cases he)
            (fun _ _ hc => Value.childAt_shrLoan hc) hS)
          (Env.namedAvoid_of_toBC hout hhid₀.2.2 hbcΩ')).consAnon_leaf
          (fun e => by simp [target, Value.childAt])
          (fun _ _ _ _ _ _ _ _ he => by simp only [target, reduceCtorEq] at he)⟩, ?_,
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
  obtain ⟨⟨hwfHeld, hanon, -, -, -⟩, hclosed, hacyc⟩ := hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨v, π₀, ρ₀, hpl₀, hrel₀, hread₀, hal₀⟩ :=
    access_shared hwf hacyc hacc
  have halAccess := access_toBC_allLive hwf hacc
  have hαlive : LftLive Γ α := BC.LftLiveOptV_free.mp halAccess.unfoldStep.1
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
      halAccess.unfoldStep.2 hread_l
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
  obtain ⟨⟨-, hanon₁, hview₁, hkept₁, hhid₁⟩, hclosed₁, -⟩ := hinv₁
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
  obtain ⟨hwf', hanon', hview', hkept', hclosed', hto⟩ :=
    hiddenWrap_preserves hwf₁ hanon₁ (by simpa only [Env.consAnonList_nil] using hview₁)
      (by simpa only [Env.consAnonList_nil] using hkept₁) hclosed₁' hlook hpath
      (hhid₁.listsUnconstrained (π := ⟨π'.pos, []⟩) (.base hlook (.base rfl rfl)))
      hjust hβ hfreshΩ hwrite
  let target := Value.shrBorrow ℓ' β τ_c (some β) τ_c
  have hwfτc : BC.Value.WellFormed D Δ.toBC τ_c :=
    hrel_c.wellFormedWF hwf.declsWf hwf_out
  have hwfTarget : target.WellFormed D Δ Γ ∅ :=
    ⟨BC.LftLe.refl rfl, BC.SubtypeM.refl rfl, hwfτc, hwfτc⟩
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
  exact ⟨⟨by simpa [Env.consAnonList, target] using hwfResult, hanon',
      hview'.pushAnon target (leaf_hiddenLists_subset (fun e => by simp [target, Value.childAt])
        (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h) _),
      hkept'.pushAnon target (leaf_hiddenLists_subset (fun e => by simp [target, Value.childAt])
        (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h) _),
      hiddenWf_hiddenWrap_consAnon hhid₁ hlook hpath.read hw⟩,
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
  obtain ⟨⟨hwfHeld, hanon, -, -, -⟩, hclosed, hacyc⟩ := hinv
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
      (hwf.allLive_read hread_l) halAccess.unfoldStep.2 hread_l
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
  obtain ⟨⟨-, hanon₁, hview₁, hkept₁, hhid₁⟩, hclosed₁, -⟩ := hinv₁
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
  obtain ⟨hwf', hanon', hview', hkept', hclosed', hto'⟩ :=
    hiddenWrap_preserves hwf₁ hanon₁ (by simpa only [Env.consAnonList_nil] using hview₁)
      (by simpa only [Env.consAnonList_nil] using hkept₁) hclosed₁' hlook hpath
      (hhid₁.listsUnconstrained (π := ⟨π'.pos, []⟩) (.base hlook (.base rfl rfl)))
      hjust hβ hfreshΩ hwrite
  let target := Value.shrBorrow ℓ' β τ_c (some β) τ_c
  have hwfτc : BC.Value.WellFormed D Δ.toBC τ_c :=
    hrel_c.wellFormedWF hwf.declsWf hwf_out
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
  exact ⟨⟨by simpa [Env.consAnonList, target] using hwfResult, hanon',
      hview'.pushAnon target (leaf_hiddenLists_subset (fun e => by simp [target, Value.childAt])
        (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h) _),
      hkept'.pushAnon target (leaf_hiddenLists_subset (fun e => by simp [target, Value.childAt])
        (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h) _),
      hiddenWf_hiddenWrap_consAnon hhid₁ hlook hpath.read hw⟩,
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
    (hwr : BC.EnvWrite (Ω.toBCWithSymbols η) π (.mutLoan (some α) τ_p) Ω_r')
    (hΩH : BCEnvAvoids Γ.hidden Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.mutBorrow p) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbols η = Ω_r' ∧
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
  obtain ⟨Ω', v, he, hi, hb, ht⟩ := rvMutBorrow_sim hinv ha₀
    (hcompat.substSymbolsRec hwp hwc hwfτ.toLCv (access_toBCWithSymbols_valid η hw hacc).toLCv
      η.symm) hl₀ hβ hαβ hwr₀ (hΩH.substSymbols η.symm)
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
      (.resLoan (some α) τ_p τ_c (some β) τ_f) Ω_r')
    (hΩH : BCEnvAvoids Γ.hidden Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.resBorrow p) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbols η = Ω_r' ∧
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
  obtain ⟨Ω', v, he, hi, hb, ht⟩ := rvResBorrow_sim hinv ha₀ hα hβ hab
    (hpc.substSymbolsRec hwp hwc halp.toLCv (access_toBCWithSymbols_valid η hw hacc).toLCv η.symm)
    (hpf.substSymbolsRec hwp hwf halp.toLCv half.toLCv η.symm)
    ((allValidLifetimes_substSymbols η.symm Γ τ_p).mpr halp)
    ((allValidLifetimes_substSymbols η.symm Γ τ_f).mpr half) hwr₀ (hΩH.substSymbols η.symm)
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
    (hwr : BC.EnvWrite (Ω.toBCWithSymbols η) π (.shrLoan (some α) τ_a) Ω_r')
    (hΩH : BCEnvAvoids Γ.hidden Ω_r') :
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
  have hca := access_toBCWithSymbols_closed η hw hacc
  have hs₀ := (BC.SharedSubtype.substSymbols_of_compatRec (h := hss) (hw := hwa)
    (hcv := hca) (hcw := (hss.closed_iff hw.declsWf).mp hca))
    hw.declsWf (fun hw hl => compat_substSymbols_wellFormedL η.symm hw hl)
  obtain ⟨Ω', v, he, hi, hb, ht⟩ := rvShrBorrowFresh_sim hinv ha₀ hβ hαβ hs₀
    ((allValidLifetimes_substSymbols η.symm Γ τ_c).mpr hal_c) hwr₀ hw.declsWf
    (hΩH.substSymbols η.symm)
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
  obtain ⟨Ω', v, he, hi, hb, ht⟩ := rvShrBorrowLoan_sim hinv ha₀ hβ hαβ
    (hproj.substSymbols η.symm) hs₀
    ((allValidLifetimes_substSymbols η.symm Γ τ_c).mpr hal_c)
  refine ⟨Ω', v, he, hi, congrArg (BC.Env.substSymbols η) hb, ?_⟩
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
      τ.LftsSat (· ≠ none)) ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse τ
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
private theorem Value.WellFormed.of_rvFnPtr {Δ : TyVarCtx} {Γ Γ' : LftCtx}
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
    (hcopy : ∀ j τ_j, τs[j]? = some τ_j → f_d.copyClause j = true →
      BC.Copyable D Δ.toBC τ_j)
    (hforget : ∀ j τ_j, τs[j]? = some τ_j → f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC Γ' ∅ false τ_j) :
    (Value.fnPtr f τs τ_fn τ_fn).WellFormed D Δ Γ ∅ ∧
      Value.AllValidLifetimes Γ (.fnPtr f τs τ_fn τ_fn) := by
  have hfdecl := hD.funDecl hf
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
    fun γ hγ j τ_j hj => ?_, .refl rfl, hwsig, ⟨n, C, τs', τ', hshape⟩⟩,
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
        (Γ.toLftCtx.extend βs (BC.LftVarConstraint.openFree (βs.map some) C)) =
        Γ.toLftCtx.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C) := by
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
        BC.LftLive (Γ.toLftCtx.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C)) x := by
      intro x hx
      have hxE := mem_extend_live_of_longer_live hlong (Or.inl hx)
      rw [← hfixΓ x ((BC.LftCtx.mem_lifetimes_iff_live Γ).mpr hx), ← hE]
      exact Finset.mem_image_of_mem ρ hxE
    have hend : τ_j.endDeadLifetimes
        (Γ.toLftCtx.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C)) = τ_j :=
      endDead_self_of_valid ((hτv τ_j hτj).mono hliveE)
    have hγβ₁ : γ ∉ βs₁ := fun hm => hfr₁.not_mem hm (by simp)
    have hγτ : γ ∉ τ_j.lifetimes := fun hm =>
      hγΓ (BC.Value.lifetimes_allLive (hτv τ_j hτj) γ hm)
    have hγA : γ ∉ (Γ.toLftCtx.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C)).live :=
      BC.LftCtx.not_mem_extend_live hγΓ hγβ₁
    refine ⟨βs₁, BC.Value.replaceDead
        (Γ.toLftCtx.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C)) γ τ_j,
      hfr₁.mono fun x hx => ?_, rfl, BC.Value.wellFormed_mapOptLifetimes hD _ (hτw τ_j hτj),
      fun hm => isMoveable_mapOpt_of_allLive (hτl τ_j hτj) (hmove j τ_j hj hm) _,
      fun hc => ?_, fun hc => ?_⟩
    · rcases Finset.mem_union.mp hx with hx | hx
      · simp only [Finset.mem_union, Finset.mem_singleton] at hx ⊢
        tauto
      · have hx' := BC.Value.allLifetimes_mapOpt_substDead_subset _ γ τ_j hx
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx' ⊢
        tauto
    · simp only [BC.Value.replaceDead]
      refine copyable_mapOpt_of_nonEmpty (g₁ := fun α => α) (substDead_ne_none _ γ) τ_j ?_
      rw [BC.Value.mapOptLifetimes_id]
      exact hcopy j τ_j hj hc
    have hF₁ := BC.Forgettable.substLifetimesR ρ (hΓ' ▸ hforget j τ_j hj hc)
    rw [LftCtx.toLftCtx_extend, hE, BC.Value.substLifetimes_eq_self
      (fun x hx => hfixX x (Finset.mem_union_right _ hx)), Finset.image_empty] at hF₁
    have hF₂ := BC.Forgettable.freshBelow hD hγA hγτ (hτw τ_j hτj).toL (hτc τ_j hτj) hF₁
    rw [← BC.Value.mapOptLifetimes_id τ_j] at hF₂
    -- the type argument is its own `replace_dead` instance outside the layout annotations
    refine forgettable_mapOpt_agree hD (hτw τ_j hτj) (fun x hx => ?_)
      (Or.inr ⟨Γ, hτl τ_j hτj⟩) hF₂
    have hnd : ¬ BC.LftDead (Γ.toLftCtx.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C))
        (some x) := fun hd => BC.LftDead.some_iff.mp hd
          (hliveE x (BC.Value.lifetimes_allLive (hτv τ_j hτj) x hx))
    simp only [BC.LftCtx.substDead, if_neg hnd]

private theorem rvFnPtr_sim_of_namespace {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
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
    (hcopy : ∀ j τ_j, τs[j]? = some τ_j → f_d.copyClause j = true →
      BC.Copyable D Δ.toBC τ_j)
    (hforget : ∀ j τ_j, τs[j]? = some τ_j → f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC Γ' ∅ false τ_j)
    (hsigSymb : τ_fn.substSymbols ν = τ_fn) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.fnPtr f n κs τs) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbols ν = Ω.toBCWithSymbols ν ∧
      v.toBCWithSymbols ν = τ_fn := by
  obtain ⟨⟨hwf, hanon, hview, hkept, hhid⟩, hclosed, hacyc⟩ := hinv
  have hwf₀ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hwf
  obtain ⟨hwt, hal⟩ := Value.WellFormed.of_rvFnPtr hwf₀.declsWf hf hlκ hlτ hfresh hsig hshape
    hκ hΓ' hτl hτw hτsym hmove hcopy hforget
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
  refine ⟨Ω, _, EvalRv.fnPtr rfl hf hlκ hlτ hfresh hsig hshape hκ hΓ' hτl hτw hmove hcopy
    hforget hτsym rfl rfl,
    ⟨⟨by simpa [Env.consAnonList] using hwf', hanon,
      hview.consHeld _ (leaf_hiddenLists_subset (fun e => by simp [Value.childAt])
        (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h) _),
      hkept.consHeld _ (leaf_hiddenLists_subset (fun e => by simp [Value.childAt])
        (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h) _),
      hhid.consAnon_leaf (fun e => by simp [Value.childAt]) (fun _ _ _ _ _ _ _ _ h => by cases h)⟩,
      hclosed.consAnon hcc,
      hacyc.consAnon_noMutOrCyclicBorrow hnb⟩, rfl, ?_⟩
  simpa only [Value.toBCWithSymbols, Value.toBC] using hsigSymb

theorem rvalue_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {rv : BC.Rvalue} {τ : BC.Value} {Ω_r' : BC.Env}
    (η : Equiv.Perm SymbolId)
    (hbc : BC.EvalRv D Δ.toBC Γ (Ω.toBCWithSymbols η) rv τ Ω_r')
    (hΩH : BCEnvAvoids Γ.hidden Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsym : RvalueFnArgsSymbolFree rv) :
    (∃ Ω' v, EvalRv D Δ Γ Ω rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbols η = Ω_r' ∧ v.toBCWithSymbols η = τ) ∨
      EvalRvAbort D Δ Γ Ω rv := by
  cases hbc with
  | resBorrow hrv hτ hacc hα hβ hab hpc hpf halp half hwr =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvResBorrow_sim_of_permutation η hinv hacc hα hβ hab hpc hpf halp half hwr hΩH
  | op hrv ho =>
      refine Or.inl ?_
      subst hrv
      obtain ⟨Ω', v, he, hi, hb, ht⟩ := operand_sim_of_namespace η.injective ho hinv
      exact ⟨Ω', v, .op rfl he, hi, hb, ht⟩
  | mutBorrow hrv hacc hcompat hwfτ hβ hαβ hwr hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvMutBorrow_sim_of_permutation η hinv hacc hcompat hwfτ hβ hαβ hwr hΩH
  | shrBorrowFresh hrv hacc hβ hαβ hss hal_c hwr hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvShrBorrowFresh_sim_of_permutation η hinv hacc hβ hαβ hss hal_c hwr hΩH
  | shrBorrowBorrow hrv hacc hβ hαβ hproj hss hal_c hτ hΩ =>
      refine Or.inl ?_
      subst hrv; subst hτ; subst hΩ
      exact rvShrBorrowBorrow_sim_of_permutation η hinv hacc hβ hαβ hproj hss hal_c
  | shrBorrowLoan hrv hacc hβ hαβ hproj hss hal_c hτ hΩ =>
      refine Or.inl ?_
      subst hrv; subst hτ; subst hΩ
      exact rvShrBorrowLoan_sim_of_permutation η hinv hacc hβ hαβ hproj hss hal_c
  | boolNot hrv ho hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBoolNot_sim_of_namespace η.injective hinv ho
  | binOpArith hrv ho₁ ho₂ hτ =>
      subst hrv; subst hτ
      exact rvBinOpArith_sim_of_namespace η.injective hinv ho₁ ho₂
  | binOpCmp hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBinOpCmp_sim_of_namespace η.injective hinv ho₁ ho₂
  | binOpBoolCmp hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBinOpBoolCmp_sim_of_namespace η.injective hinv ho₁ ho₂
  | intNot hrv ho hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvIntNot_sim_of_namespace η.injective hinv ho
  | intNeg hrv ho hsigned hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvIntNeg_sim_of_namespace η.injective hinv ho hsigned
  | binOpBit hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBinOpBit_sim_of_namespace η.injective hinv ho₁ ho₂
  | binOpBoolBit hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBinOpBoolBit_sim_of_namespace η.injective hinv ho₁ ho₂
  | binOpShift hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBinOpShift_sim_of_namespace η.injective hinv ho₁ ho₂
  | intCast hrv ho hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvIntCast_sim_of_namespace η.injective hinv ho
  | boolCast hrv ho hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBoolCast_sim_of_namespace η.injective hinv ho
  | new hrv ho hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvNew_sim_of_namespace η.injective hinv ho
  | fnPtr hrv hf hlκ hlτ hfresh hsig hshape hκ hΓ' hτl hτw hmove hcopy hforget _ hτ hΩ =>
      refine Or.inl ?_
      subst hrv; subst hτ; subst hΩ
      have hτsym : ∀ τ ∈ _, BC.Value.symbols τ = ∅ := hsym
      exact rvFnPtr_sim_of_namespace η hinv hf hlκ hlτ hfresh hsig hshape hκ rfl hτl hτw
        hτsym hmove hcopy (by subst hΓ'; exact hforget) (by
          rw [hsig, hf.fnSig_eq]
          exact BC.Value.substSymbols_eq_self_of_symbols _
            (BC.FunDecl.sig_symbols_empty (hinv.1.1.declsWf.funDecl hf) hτsym))

theorem rvalue_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : BC.Rvalue}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalRv D Δ.toBC Γ Ω.toBC rv τ Ω_r')
    (hΩH : BCEnvAvoids Γ.hidden Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hD : D.WellFormed) (hsym : RvalueFnArgsSymbolFree rv) :
    RvSim D Δ Γ Ω rv τ Ω_r' ∨ EvalRvAbort D Δ Γ Ω rv := by
  cases hbc with
  | resBorrow hrv hτ hacc hα hβ hab hpc hpf halp half hwr =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvResBorrow_sim hinv hacc hα hβ hab hpc hpf halp half hwr hΩH
  | op hrv ho =>
      refine Or.inl ?_
      subst hrv
      exact rvOp_sim (operand_sim ho hinv)
  | mutBorrow hrv hacc hcompat hwfτ hβ hαβ hwr hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvMutBorrow_sim hinv hacc hcompat hwfτ hβ hαβ hwr hΩH
  | shrBorrowFresh hrv hacc hβ hαβ hss hal_c hwr hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvShrBorrowFresh_sim hinv hacc hβ hαβ
        hss hal_c hwr hD hΩH
  | shrBorrowBorrow hrv hacc hβ hαβ hproj hss hal_c hτ hΩ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      subst hΩ
      exact rvShrBorrowBorrow_sim hinv hacc hβ hαβ hproj hss hal_c
  | shrBorrowLoan hrv hacc hβ hαβ hproj hss hal_c hτ hΩ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      subst hΩ
      exact rvShrBorrowLoan_sim hinv hacc hβ hαβ hproj hss hal_c
  | boolNot hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvBoolNot_sim hinv ho
  | binOpArith hrv ho₁ ho₂ hτ =>
      subst hrv
      subst hτ
      exact rvBinOpArith_sim hinv ho₁ ho₂
  | binOpCmp hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvBinOpCmp_sim hinv ho₁ ho₂
  | binOpBoolCmp hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvBinOpBoolCmp_sim hinv ho₁ ho₂
  | intNot hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      simpa only [RvSim, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
        rvIntNot_sim_of_namespace Function.injective_id hinv
          (by simpa only [Env.toBCWithSymbols_id] using ho)
  | intNeg hrv ho hsigned hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      simpa only [RvSim, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
        rvIntNeg_sim_of_namespace Function.injective_id hinv
          (by simpa only [Env.toBCWithSymbols_id] using ho) hsigned
  | binOpBit hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      simpa only [RvSim, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
        rvBinOpBit_sim_of_namespace Function.injective_id hinv
          (by simpa only [Env.toBCWithSymbols_id] using ho₁) ho₂
  | binOpBoolBit hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      simpa only [RvSim, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
        rvBinOpBoolBit_sim_of_namespace Function.injective_id hinv
          (by simpa only [Env.toBCWithSymbols_id] using ho₁) ho₂
  | binOpShift hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      simpa only [RvSim, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
        rvBinOpShift_sim_of_namespace Function.injective_id hinv
          (by simpa only [Env.toBCWithSymbols_id] using ho₁) ho₂
  | intCast hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      simpa only [RvSim, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
        rvIntCast_sim_of_namespace Function.injective_id hinv
          (by simpa only [Env.toBCWithSymbols_id] using ho)
  | boolCast hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      simpa only [RvSim, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
        rvBoolCast_sim_of_namespace Function.injective_id hinv
          (by simpa only [Env.toBCWithSymbols_id] using ho)
  | new hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvNew_sim hinv ho
  | fnPtr hrv hf hlκ hlτ hfresh hsig hshape hκ hΓ' hτl hτw hmove hcopy hforget _ hτ hΩ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      subst hΩ
      simpa only [RvSim, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
        rvFnPtr_sim_of_namespace id hinv hf hlκ hlτ hfresh hsig hshape hκ rfl hτl hτw
          hsym hmove hcopy (by subst hΓ'; exact hforget) (BC.Value.substSymbols_id _)

end BorrowCheck.LLBCA

end
