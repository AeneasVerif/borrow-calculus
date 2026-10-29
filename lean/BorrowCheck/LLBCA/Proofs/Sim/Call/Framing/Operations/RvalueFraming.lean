module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.Rvalue
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.BorrowFraming
import all BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand
import all BorrowCheck.LLBCA.Proofs.Sim.Rvalue.Rvalue

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open private wf_consAnon_scalar from BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand
open private literal_bool_of_type literal_int_of_type
  from BorrowCheck.LLBCA.Proofs.Sim.Rvalue.Rvalue

theorem tail_var_frozen {Γ₀ : BC.LftCtx} {Ω : Env} {v : Value}
    (h : ∀ b ∈ (Env.consAnon v Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀ :=
  fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem replace_literal_invariant {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {q : Option (SymbolId × Bool)} {lv lv' : Literal}
    (h : Env.SimInvariant D Δ Γ [.lit q lv] Ω) :
    Env.SimInvariant D Δ Γ [.lit none lv'] Ω := by
  obtain ⟨⟨hw, hanon, houter⟩, hc, ha, hhwf, hhcv, hcsc, hshc⟩ := h
  have hwBase : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using wf_tail_loanFree hw (by simp [Value.loans])
  refine ⟨⟨?_, hanon, houter⟩, ?_,
    Env.BorrowDepAcyclic.consAnon_noMutOrCyclicBorrow
      ha.tail_consAnonList Value.NoMutOrCyclicBorrow.lit, ?_, ?_, ?_, ?_⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_scalar (head := Value.lit none lv') hwBase (Or.inl ⟨lv', rfl⟩)
  · exact Env.ClosedCycles.consAnon hc.tail_consAnonList Value.ClosedCycles.lit
  · simpa [Env.consAnonList] using
      HiddenWf.consAnon (v := .lit none lv')
        (fun _ _ _ _ _ _ _ _ hr => by cases Read.lit_eq hr)
        (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained])
        (Value.HiddenRBs.of_not_read fun _ _ _ _ _ _ _ _ _ _ _ hr => by cases Read.lit_eq hr)
        (fun _ _ hr => by rw [Read.lit_eq hr]; exact id)
        (HiddenWf.of_consAnon (v := .lit q lv) (by simpa [Env.consAnonList] using hhwf))
  · simpa [Env.consAnonList] using
      HiddenConstraintsValid.consAnon (.lit none lv')
        (HiddenConstraintsValid.of_consAnon (v := .lit q lv)
          (fun _ _ _ _ _ hr => by cases Read.lit_eq hr)
          (fun _ _ _ _ _ _ _ _ _ hr => by cases Read.lit_eq hr)
          (fun _ _ _ _ _ _ _ _ _ hr => by cases Read.lit_eq hr)
          (by simpa [Env.consAnonList] using hhcv))
  · simpa [Env.consAnonList] using
      CyclicSetsCovered.consAnon (v := .lit none lv') Read.lit_not_cyclic
        (CyclicSetsCovered.of_consAnon (v := .lit q lv) Read.lit_not_cyclic
          (by simpa [Env.consAnonList] using hcsc))
  · simpa [Env.consAnonList] using
      (ShcClosed.of_consAnon (v := .lit q lv)
        (by simpa [Env.consAnonList] using hshc)).consAnon_lit (q := none) (lv := lv')

theorem rvOp_sim_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω : Env} {ν : SymbolId → SymbolId}
    {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (ho : BC.EvalOp D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) op τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hsat : HiddenSaturated Γ Ω) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.op op) v Γ Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbols ν = Ω_r' ∧ v.toBCWithSymbols ν = τ ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) := by
  have ho' : BC.EvalOp D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν)
      (operandWithSymbols ν op) τ Ω_r' := by
    simpa only [operandWithSymbols_eq_self] using ho
  obtain ⟨Ω', v, he, hi, hb, ht, hout, hv, -⟩ :=
    operand_sim_held_framed_of_namespace hinj hf hcs hty ho' hinv hvars hsat
  exact ⟨Ω', v, .op rfl he, hi, hb, ht, hout, hv⟩

theorem rvBoolNot_sim_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω : Env} {ν : SymbolId → SymbolId}
    {op : BC.Operand} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (ho : BC.EvalOp D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) op (.lit .bool) Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hsat : HiddenSaturated Γ Ω) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.unOp .neg op) v Γ Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbols ν = Ω_r' ∧ v.toBCWithSymbols ν = .lit .bool ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) := by
  have ho' : BC.EvalOp D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν)
      (operandWithSymbols ν op) (.lit .bool) Ω_r' := by
    simpa only [operandWithSymbols_eq_self] using ho
  obtain ⟨Ω', v, he, hi, hb, ht, hout, hv, -⟩ :=
    operand_sim_held_framed_of_namespace hinj hf hcs hty ho' hinv hvars hsat
  have hraw := Value.toBC_lit_of_toBCWithSymbols hinj ht
  obtain ⟨q, lv, heq, htype⟩ := hi.head_lit_inv hraw
  replace he := he.unghost
  replace hi := hi.unghost_head
  replace hraw := (Value.toBC_unghost _).trans hraw
  rw [heq] at he hi hraw
  obtain ⟨b, rfl⟩ := literal_bool_of_type htype
  exact ⟨Ω', .lit none ⟨false, .bool (!b)⟩, .boolNot rfl he hraw rfl,
    replace_literal_invariant hi, hb,
    by simp [Value.toBCWithSymbols, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Value.substSymbols], hout,
    consAnon_var_frozen (empty_payloads_var_frozen (by simp [varPayloads]))
      (tail_var_frozen hv)⟩

theorem rvBinOpArith_sim_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω : Env} {ν : SymbolId → SymbolId}
    {op₁ op₂ : BC.Operand} {«⊙_arith» : BC.ArithOp}
    {τ_int : BC.IntTy} {Ω_r₁ Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (ho₁ : BC.EvalOp D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) op₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ.toBC Ω_r₁ op₂ (.lit (.int τ_int)) Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hsat : HiddenSaturated Γ Ω) :
    (∃ Ω' v, EvalRv D Δ Γ Ω (.binOp (.arith «⊙_arith») op₁ op₂) v Γ Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbols ν = Ω_r' ∧ v.toBCWithSymbols ν = .lit (.int τ_int) ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))) ∨
      EvalRvAbort D Δ Γ Ω (.binOp (.arith «⊙_arith») op₁ op₂) := by
  have ho₁' : BC.EvalOp D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν)
      (operandWithSymbols ν op₁) (.lit (.int τ_int)) Ω_r₁ := by
    simpa only [operandWithSymbols_eq_self] using ho₁
  obtain ⟨Ω₁, v₁, he₁, hi₁, hb₁, ht₁, hout₁, hv₁, hs₁⟩ :=
    operand_sim_held_framed_of_namespace hinj hf hcs hty ho₁' hinv hvars hsat
  have hraw₁ := Value.toBC_lit_of_toBCWithSymbols hinj ht₁
  obtain ⟨q₁, lv₁, heq₁, htype₁⟩ := hi₁.head_lit_inv hraw₁
  replace he₁ := he₁.unghost
  replace hi₁ := hi₁.unghost_head
  replace hraw₁ := (Value.toBC_unghost _).trans hraw₁
  rw [heq₁] at he₁ hi₁ hraw₁
  obtain ⟨n, rfl⟩ := literal_int_of_type htype₁
  have hi₁' := simInvariant_tail_lit hi₁
  have ho₂' : BC.EvalOp D Δ.toBC Γ.toBC (Ω₁.toBCWithSymbols ν)
      (operandWithSymbols ν op₂) (.lit (.int τ_int)) Ω_r' := by
    simpa only [operandWithSymbols_eq_self, hb₁] using ho₂
  obtain ⟨Ω₂, v₂, he₂, hi₂, hb₂, ht₂, hout₂, hv₂, -⟩ :=
    operand_sim_held_framed_of_namespace hinj hf hcs hty ho₂' hi₁'
      (tail_var_frozen hv₁) (hs₁.of_sharedLoansIn (Env.SharedLoansIn.of_consAnon v₁ Ω₁))
  have hraw₂ := Value.toBC_lit_of_toBCWithSymbols hinj ht₂
  obtain ⟨q₂, lv₂, heq₂, htype₂⟩ := hi₂.head_lit_inv hraw₂
  replace he₂ := he₂.unghost
  replace hi₂ := hi₂.unghost_head
  replace hraw₂ := (Value.toBC_unghost _).trans hraw₂
  rw [heq₂] at he₂ hi₂ hraw₂
  obtain ⟨m, rfl⟩ := literal_int_of_type htype₂
  by_cases hab : BC.Literal.arithAbort «⊙_arith» τ_int n m
  · exact Or.inr (.binOpAbort rfl he₁ hraw₁ he₂ hraw₂ hab)
  · exact Or.inl ⟨Ω₂, .lit none ⟨false, BC.Literal.arith «⊙_arith» τ_int n m⟩,
      .binOpArith rfl he₁ hraw₁ he₂ hraw₂ hab rfl,
      replace_literal_invariant hi₂, hb₂, Value.toBCWithSymbols_lit_arith ν,
      hout₂.trans hout₁,
      consAnon_var_frozen (empty_payloads_var_frozen (by simp [varPayloads]))
        (tail_var_frozen hv₂)⟩

theorem rvBinOpCmp_sim_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω : Env} {ν : SymbolId → SymbolId}
    {op₁ op₂ : BC.Operand} {«⊙_cmp» : BC.CmpOp}
    {τ_int : BC.IntTy} {Ω_r₁ Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (ho₁ : BC.EvalOp D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) op₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ.toBC Ω_r₁ op₂ (.lit (.int τ_int)) Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hsat : HiddenSaturated Γ Ω) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.binOp (.cmp «⊙_cmp») op₁ op₂) v Γ Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbols ν = Ω_r' ∧ v.toBCWithSymbols ν = .lit .bool ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) := by
  have ho₁' : BC.EvalOp D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν)
      (operandWithSymbols ν op₁) (.lit (.int τ_int)) Ω_r₁ := by
    simpa only [operandWithSymbols_eq_self] using ho₁
  obtain ⟨Ω₁, v₁, he₁, hi₁, hb₁, ht₁, hout₁, hv₁, hs₁⟩ :=
    operand_sim_held_framed_of_namespace hinj hf hcs hty ho₁' hinv hvars hsat
  have hraw₁ := Value.toBC_lit_of_toBCWithSymbols hinj ht₁
  obtain ⟨q₁, lv₁, heq₁, htype₁⟩ := hi₁.head_lit_inv hraw₁
  replace he₁ := he₁.unghost
  replace hi₁ := hi₁.unghost_head
  replace hraw₁ := (Value.toBC_unghost _).trans hraw₁
  rw [heq₁] at he₁ hi₁ hraw₁
  obtain ⟨n, rfl⟩ := literal_int_of_type htype₁
  have hi₁' := simInvariant_tail_lit hi₁
  have ho₂' : BC.EvalOp D Δ.toBC Γ.toBC (Ω₁.toBCWithSymbols ν)
      (operandWithSymbols ν op₂) (.lit (.int τ_int)) Ω_r' := by
    simpa only [operandWithSymbols_eq_self, hb₁] using ho₂
  obtain ⟨Ω₂, v₂, he₂, hi₂, hb₂, ht₂, hout₂, hv₂, -⟩ :=
    operand_sim_held_framed_of_namespace hinj hf hcs hty ho₂' hi₁'
      (tail_var_frozen hv₁) (hs₁.of_sharedLoansIn (Env.SharedLoansIn.of_consAnon v₁ Ω₁))
  have hraw₂ := Value.toBC_lit_of_toBCWithSymbols hinj ht₂
  obtain ⟨q₂, lv₂, heq₂, htype₂⟩ := hi₂.head_lit_inv hraw₂
  replace he₂ := he₂.unghost
  replace hi₂ := hi₂.unghost_head
  replace hraw₂ := (Value.toBC_unghost _).trans hraw₂
  rw [heq₂] at he₂ hi₂ hraw₂
  obtain ⟨m, rfl⟩ := literal_int_of_type htype₂
  exact ⟨Ω₂, .lit none ⟨false, BC.Literal.cmp «⊙_cmp» τ_int n m⟩,
    .binOpCmp rfl he₁ hraw₁ he₂ hraw₂ rfl,
    replace_literal_invariant hi₂, hb₂,
    by simp [Value.toBCWithSymbols, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Literal.cmp, BC.Value.substSymbols], hout₂.trans hout₁,
    consAnon_var_frozen (empty_payloads_var_frozen (by simp [varPayloads]))
      (tail_var_frozen hv₂)⟩

theorem rvBinOpBoolCmp_sim_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω : Env} {ν : SymbolId → SymbolId}
    {op₁ op₂ : BC.Operand} {«⊙_cmp» : BC.CmpOp} {Ω_r₁ Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (ho₁ : BC.EvalOp D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) op₁ (.lit .bool) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ.toBC Ω_r₁ op₂ (.lit .bool) Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hsat : HiddenSaturated Γ Ω) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.binOp (.cmp «⊙_cmp») op₁ op₂) v Γ Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbols ν = Ω_r' ∧ v.toBCWithSymbols ν = .lit .bool ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) := by
  have ho₁' : BC.EvalOp D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν)
      (operandWithSymbols ν op₁) (.lit .bool) Ω_r₁ := by
    simpa only [operandWithSymbols_eq_self] using ho₁
  obtain ⟨Ω₁, v₁, he₁, hi₁, hb₁, ht₁, hout₁, hv₁, hs₁⟩ :=
    operand_sim_held_framed_of_namespace hinj hf hcs hty ho₁' hinv hvars hsat
  have hraw₁ := Value.toBC_lit_of_toBCWithSymbols hinj ht₁
  obtain ⟨q₁, lv₁, heq₁, htype₁⟩ := hi₁.head_lit_inv hraw₁
  replace he₁ := he₁.unghost
  replace hi₁ := hi₁.unghost_head
  replace hraw₁ := (Value.toBC_unghost _).trans hraw₁
  rw [heq₁] at he₁ hi₁ hraw₁
  obtain ⟨n, rfl⟩ := literal_bool_of_type htype₁
  have hi₁' := simInvariant_tail_lit hi₁
  have ho₂' : BC.EvalOp D Δ.toBC Γ.toBC (Ω₁.toBCWithSymbols ν)
      (operandWithSymbols ν op₂) (.lit .bool) Ω_r' := by
    simpa only [operandWithSymbols_eq_self, hb₁] using ho₂
  obtain ⟨Ω₂, v₂, he₂, hi₂, hb₂, ht₂, hout₂, hv₂, -⟩ :=
    operand_sim_held_framed_of_namespace hinj hf hcs hty ho₂' hi₁'
      (tail_var_frozen hv₁) (hs₁.of_sharedLoansIn (Env.SharedLoansIn.of_consAnon v₁ Ω₁))
  have hraw₂ := Value.toBC_lit_of_toBCWithSymbols hinj ht₂
  obtain ⟨q₂, lv₂, heq₂, htype₂⟩ := hi₂.head_lit_inv hraw₂
  replace he₂ := he₂.unghost
  replace hi₂ := hi₂.unghost_head
  replace hraw₂ := (Value.toBC_unghost _).trans hraw₂
  rw [heq₂] at he₂ hi₂ hraw₂
  obtain ⟨m, rfl⟩ := literal_bool_of_type htype₂
  exact ⟨Ω₂, .lit none ⟨false, BC.Literal.cmpBool «⊙_cmp» n m⟩,
    .binOpBoolCmp rfl he₁ hraw₁ he₂ hraw₂ rfl,
    replace_literal_invariant hi₂, hb₂,
    by simp [Value.toBCWithSymbols, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Literal.cmpBool, BC.Value.substSymbols], hout₂.trans hout₁,
    consAnon_var_frozen (empty_payloads_var_frozen (by simp [varPayloads]))
      (tail_var_frozen hv₂)⟩

theorem rvNew_sim_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω : Env} {ν : SymbolId → SymbolId}
    {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (ho : BC.EvalOp D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) op τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hsat : HiddenSaturated Γ Ω) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.new op) v Γ Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbols ν = Ω_r' ∧ v.toBCWithSymbols ν = .box τ ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) := by
  have ho' : BC.EvalOp D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν)
      (operandWithSymbols ν op) τ Ω_r' := by
    simpa only [operandWithSymbols_eq_self] using ho
  obtain ⟨Ω', v, he, hi, hb, ht, hout, hv, -⟩ :=
    operand_sim_held_framed_of_namespace hinj hf hcs hty ho' hinv hvars hsat
  obtain ⟨⟨hw, hanon, houter⟩, hc, -, hhwf, hhcv, hcsc, hshc⟩ := hi
  have hcscBox : CyclicSetsCovered Γ (Env.consAnonList [.box v] Ω') := by
    have h : CyclicSetsCovered Γ (Env.consAnon v Ω') := by
      simpa [Env.consAnonList] using hcsc
    simpa [Env.consAnonList] using h.consAnon_box
  refine ⟨Ω', .box v, .new rfl he rfl,
    ⟨⟨?_, hanon, houter⟩, ?_,
      EvalRv.borrowDepAcyclic hinv.borrowDepAcyclic (.new rfl he rfl)
        (wf_consAnon_box hw).toWellFormed, ?_, ?_, hcscBox, ?_⟩,
    hb, ?_, hout, ?_⟩
  · simpa [Env.consAnonList] using wf_consAnon_box hw
  · exact Env.ClosedCycles.consAnon hc.tail_consAnonList
      (Value.ClosedCycles.box hc.head_consAnon)
  · have h : HiddenWf D Γ (Env.consAnon v Ω') := by
      simpa [Env.consAnonList] using hhwf
    simpa [Env.consAnonList] using h.consAnon_box
  · have h : HiddenConstraintsValid Γ (Env.consAnon v Ω') := by
      simpa [Env.consAnonList] using hhcv
    simpa [Env.consAnonList] using h.consAnon_box
  · have h : ShcClosed Γ (Env.consAnon v Ω') := by
      simpa [Env.consAnonList] using hshc
    simpa [Env.consAnonList] using h.consAnon_box
  · simpa only [Value.toBCWithSymbols, Value.toBC, BC.Value.substSymbols] using
      congrArg BC.Value.box ht
  · exact stack_pack_var_frozen (vals := [v]) (by simp [varPayloads]) hv

/-- Arbitrary rvalues select the original-provenance operand witnesses.
Borrowing uses actual no-var writes; arithmetic discards only literal heads;
allocation retains the selected value inside its actual box. -/
theorem rvalue_sim_framed_of_permutation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω : Env} {rv : BC.Rvalue} {τ : BC.Value} {Ω_r' : BC.Env}
    (η : Equiv.Perm SymbolId)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hbc : BC.EvalRv D Δ.toBC Γ.toBC (Ω.toBCWithSymbols η) rv τ Ω_r')
    (hsym : RvalueFnArgsSymbolFree rv)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hsat : HiddenSaturated Γ Ω) :
    (∃ Γ' Ω' v, EvalRv D Δ Γ Ω rv v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
      Env.SimInvariant D Δ Γ' [v] Ω' ∧
      Ω'.toBCWithSymbols η = Ω_r' ∧ v.toBCWithSymbols η = τ ∧
      FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))) ∨
      EvalRvAbort D Δ Γ Ω rv := by
  have hw : Env.WellFormed D Δ Γ Ω :=
    hinv.core.wellFormedAndLive.toWellFormed
  have hc : Ω.ClosedCycles := hinv.closedCycles
  have hbc₀ := hbc
  cases hbc with
  | resBorrow hrv hτ hacc hα hβ hab hpc hpf halp half hwr =>
      subst hrv
      subst hτ
      rcases rvalue_sim_of_permutation η hbc₀ hinv hsat hsym with
        ⟨Γ', Ω', v, he, hΓ', hi, hb, ht⟩ | habort
      · obtain ⟨hout, hv⟩ := reserved_borrow_framed hw hc hvars he
        exact Or.inl ⟨Γ', Ω', v, he, hΓ', hi, hb, ht, .of_outFrames_eq hout, hv⟩
      · cases habort with
        | binOpAbort he' => cases he'
  | op hrv ho =>
      refine Or.inl ?_
      subst hrv
      obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
        rvOp_sim_framed_of_namespace η.injective hf hcs hty ho hinv hvars hsat
      exact ⟨Γ, Ω', v, he, rfl, hi, hb, ht, .of_outFrames_eq hout, hv⟩
  | mutBorrow hrv hacc hcompat hwfτ hβ hαβ hwr hτ =>
      subst hrv
      subst hτ
      rcases rvalue_sim_of_permutation η hbc₀ hinv hsat hsym with
        ⟨Γ', Ω', v, he, hΓ', hi, hb, ht⟩ | habort
      · obtain ⟨hout, hv⟩ := mut_borrow_framed hw hc hvars he
        exact Or.inl ⟨Γ', Ω', v, he, hΓ', hi, hb, ht, .of_outFrames_eq hout, hv⟩
      · cases habort with
        | binOpAbort he' => cases he'
  | shrBorrowFresh hrv hacc hβ hαβ hss hal_c hwr hτ =>
      subst hrv
      subst hτ
      rcases rvalue_sim_of_permutation η hbc₀ hinv hsat hsym with
        ⟨Γ', Ω', v, he, hΓ', hi, hb, ht⟩ | habort
      · obtain ⟨hout, hv⟩ := shared_borrow_framed hw hc hvars he
        exact Or.inl ⟨Γ', Ω', v, he, hΓ', hi, hb, ht, hout, hv⟩
      · cases habort with
        | binOpAbort he' => cases he'
  | shrBorrowBorrow hrv hacc hβ hαβ hproj hss hal_c hτ hΩ =>
      subst hrv
      subst hτ
      subst hΩ
      rcases rvalue_sim_of_permutation η hbc₀ hinv hsat hsym with
        ⟨Γ', Ω', v, he, hΓ', hi, hb, ht⟩ | habort
      · obtain ⟨hout, hv⟩ := shared_borrow_framed hw hc hvars he
        exact Or.inl ⟨Γ', Ω', v, he, hΓ', hi, hb, ht, hout, hv⟩
      · cases habort with
        | binOpAbort he' => cases he'
  | shrBorrowLoan hrv hacc hβ hαβ hproj hss hal_c hτ hΩ =>
      subst hrv
      subst hτ
      subst hΩ
      rcases rvalue_sim_of_permutation η hbc₀ hinv hsat hsym with
        ⟨Γ', Ω', v, he, hΓ', hi, hb, ht⟩ | habort
      · obtain ⟨hout, hv⟩ := shared_borrow_framed hw hc hvars he
        exact Or.inl ⟨Γ', Ω', v, he, hΓ', hi, hb, ht, hout, hv⟩
      · cases habort with
        | binOpAbort he' => cases he'
  | boolNot hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
        rvBoolNot_sim_framed_of_namespace η.injective hf hcs hty ho hinv hvars hsat
      exact ⟨Γ, Ω', v, he, rfl, hi, hb, ht, .of_outFrames_eq hout, hv⟩
  | binOpArith hrv ho₁ ho₂ hτ =>
      subst hrv
      subst hτ
      rcases rvBinOpArith_sim_framed_of_namespace η.injective hf hcs hty ho₁ ho₂ hinv hvars hsat
        with ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ | habort
      · exact Or.inl ⟨Γ, Ω', v, he, rfl, hi, hb, ht, .of_outFrames_eq hout, hv⟩
      · exact Or.inr habort
  | binOpCmp hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
        rvBinOpCmp_sim_framed_of_namespace η.injective hf hcs hty ho₁ ho₂ hinv hvars hsat
      exact ⟨Γ, Ω', v, he, rfl, hi, hb, ht, .of_outFrames_eq hout, hv⟩
  | binOpBoolCmp hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
        rvBinOpBoolCmp_sim_framed_of_namespace η.injective hf hcs hty ho₁ ho₂ hinv hvars hsat
      exact ⟨Γ, Ω', v, he, rfl, hi, hb, ht, .of_outFrames_eq hout, hv⟩
  | new hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
        rvNew_sim_framed_of_namespace η.injective hf hcs hty ho hinv hvars hsat
      exact ⟨Γ, Ω', v, he, rfl, hi, hb, ht, .of_outFrames_eq hout, hv⟩
  | fnPtr hrv =>
      rcases rvalue_sim_of_permutation η hbc₀ hinv hsat hsym with
        ⟨Γ', Ω', v, he, hΓ', hi, hb, ht⟩ | habort
      · refine Or.inl ?_
        have he₀ := he
        subst hrv
        cases he with
        | fnPtr =>
            rename_i hv' hΩ'
            subst hv'; subst hΩ'
            exact ⟨_, _, _, he₀, hΓ', hi, hb, ht, .of_outFrames_eq rfl,
              consAnon_var_frozen (empty_payloads_var_frozen (by simp [varPayloads])) hvars⟩
        | op he' | mutBorrow he' | resBorrow he' | shrBorrowFresh he' | shrBorrowBorrow he'
        | shrBorrowLoan he' | boolNot he' | binOpArith he' | binOpCmp he' | binOpBoolCmp he'
        | new he' => cases he'
      · subst hrv
        cases habort with
        | binOpAbort he' => cases he'

theorem rvalue_sim_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω : Env} {rv : BC.Rvalue} {τ : BC.Value} {Ω_r' : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hbc : BC.EvalRv D Δ.toBC Γ.toBC Ω.toBC rv τ Ω_r')
    (hsym : RvalueFnArgsSymbolFree rv)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hsat : HiddenSaturated Γ Ω) :
    (∃ Γ' Ω' v, EvalRv D Δ Γ Ω rv v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
      Env.SimInvariant D Δ Γ' [v] Ω' ∧
      Ω'.toBC = Ω_r' ∧ v.toBC = τ ∧ FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))) ∨
      EvalRvAbort D Δ Γ Ω rv := by
  simpa only [Equiv.coe_refl, Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
    rvalue_sim_framed_of_permutation (Equiv.refl SymbolId) hf hcs hty
      (by simpa only [Equiv.coe_refl, Env.toBCWithSymbols_id] using hbc) hsym hinv hvars hsat

end BorrowCheck.LLBCA.Call
