module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.CopyFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.WriteProvenance
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MutableFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.MatchFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Core.RvalueNamespace
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem outFrames_consAnonList (held : List Value) (Ω : Env) :
    (Env.consAnonList held Ω).outFrames = Ω.outFrames := by
  induction held with
  | nil => rfl
  | cons v vs ih => exact ih

theorem move_operand_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place} {v : Value}
    (hw : Env.WellFormed D Δ Γ Ω) (hc : Ω.ClosedCycles)
    (h : EvalOp D Δ Γ Ω (.move p) v Ω') :
    Ω'.outFrames = Ω.outFrames := by
  cases h with
  | move hop hp hm hcompat he =>
      exact write_outFrames_current (mutable_place_current hw hc hp) he
  | copy hop hp hc hshc he => cases hop
  | lit hop hv he => cases hop
  | literalValue hop hv he => cases hop
  | tuple hop hv hl hs ht hlen hsteps => cases hop
  | cons hop => cases hop

theorem opMove_sim_held_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {held : List Value} {Ω : Env}
    {p : BC.Place} {τ : BC.Value} {π : BC.Path} {Ω_r' : BC.Env}
    {ν : SymbolId → SymbolId}
    (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols ν) p .mut τ π)
    (hmv : τ.isMoveable D Δ.toBC)
    (hwr : BC.EnvWrite (Ω.toBCWithSymbols ν) π (.bot τ) Ω_r') :
    ∃ Ω' v,
      EvalOp D Δ Γ (Env.consAnonList held Ω) (.move p) v
        (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBCWithSymbols ν = Ω_r' ∧ v.toBCWithSymbols ν = τ ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnonList (v :: held) Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) ∧
      Env.SharedLoansIn (Env.consAnonList (v :: held) Ω') (Env.consAnonList held Ω) := by
  obtain ⟨Ω', v, he, hi, hb, ht, hin⟩ :=
    opMove_sim_held_of_namespace hinj hinv hacc hmv hwr
  have hout := move_operand_outFrames hinv.core.wellFormedAndLive.toWellFormed
    hinv.closedCycles he
  exact ⟨Ω', v, he, hi, hb, ht,
    by simpa only [outFrames_consAnonList] using hout,
    move_operand_var_frozen hvars he, hin⟩

theorem literal_operand_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω Ω' : Env} {lv : BC.Literal.Val} {v : Value}
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))
    (he : EvalOp D Δ Γ Ω (.lit lv) v Ω') :
    Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) := by
  cases he with
  | lit hop hv henv | literalValue hop hv henv =>
      subst v
      subst Ω'
      refine ⟨rfl, consAnon_var_frozen ?_ hvars⟩
      intro P name w hr
      have hm := read_var_mem_payloads hr
      simp only [varPayloads, List.not_mem_nil] at hm
  | move hop | copy hop | tuple hop | cons hop => cases hop

theorem opLit_sim_held_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {held : List Value} {Ω : Env} {lv : BC.Literal.Val}
    (ν : SymbolId → SymbolId)
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) :
    ∃ Ω' v,
      EvalOp D Δ Γ (Env.consAnonList held Ω) (.lit lv) v
        (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBCWithSymbols ν = Ω.toBCWithSymbols ν ∧
      v.toBCWithSymbols ν = lv.toType ∧ Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnonList (v :: held) Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) := by
  obtain ⟨Ω', v, he, hi, hb, ht⟩ := opLit_sim_held_of_namespace (lv := lv) ν hinv
  obtain ⟨hout, hv⟩ := literal_operand_framed hvars he
  exact ⟨Ω', v, he, hi, hb, ht,
    by simpa only [outFrames_consAnonList] using hout, hv⟩

theorem opLiteralValue_sim_held_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {held : List Value} {Ω : Env} {lv : BC.Literal.Val}
    (ν : SymbolId → SymbolId)
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) :
    ∃ Ω' v,
      EvalOp D Δ Γ (Env.consAnonList held Ω) (.lit lv) v
        (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBCWithSymbols ν = Ω.toBCWithSymbols ν ∧
      v.toBCWithSymbols ν = .lit (.val lv) ∧ Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnonList (v :: held) Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) := by
  obtain ⟨Ω', v, he, hi, hb, ht⟩ :=
    opLiteralValue_sim_held_of_namespace (lv := lv) ν hinv
  obtain ⟨hout, hv⟩ := literal_operand_framed hvars he
  exact ⟨Ω', v, he, hi, hb, ht,
    by simpa only [outFrames_consAnonList] using hout, hv⟩

theorem stack_pack_var_frozen {Γ₀ : BC.LftCtx} {Ω : Env} {vals : List Value}
    {out : Value} (hp : varPayloads out = vals.flatMap varPayloads)
    (hvars : ∀ b ∈ (Env.consAnonList vals.reverse Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∀ b ∈ (Env.consAnon out Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀ := by
  apply consAnon_var_frozen
  · intro P name w hr
    have hm := read_var_mem_payloads hr
    rw [hp] at hm
    obtain ⟨v, hv, hw⟩ := List.mem_flatMap.mp hm
    obtain ⟨name', Q, hr'⟩ := mem_payloads_read v hw
    have hb : (.anon, v) ∈ (Env.consAnonList vals.reverse Ω).bindings := by
      simp only [Env.bindings_consAnonList, List.mem_append, List.mem_map]
      exact Or.inl ⟨v, List.mem_reverse.mpr hv, rfl⟩
    exact hvars _ hb hr'
  · intro b hb P name w hr
    exact hvars b (mem_consAnonList_of_mem hb) hr

/-- The original-provenance COPY chooser transported through one namespace.
The exact copy itself still inherits `Value.sharedCopy`'s existing admission. -/
theorem opCopy_sim_held_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {held : List Value} {Ω : Env}
    {p : BC.Place} {τ τ' : BC.Value} {π : BC.Path} {ν : SymbolId → SymbolId}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hsat : HiddenSaturated Γ (Env.consAnonList held Ω))
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols ν) p .immut τ π)
    (hcopy : BC.Copy Δ.toBC τ τ') :
    ∃ out,
      EvalOp D Δ Γ (Env.consAnonList held Ω) (.copy p) out (Env.consAnonList held Ω) ∧
      Env.SimInvariant D Δ Γ (out :: held) Ω ∧
      out.toBCWithSymbols ν = τ' ∧
      (∀ b ∈ (Env.consAnonList (out :: held) Ω).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have hacc₀ : BC.EnvAccess Γ Ω.toBC p .immut (τ.substSymbols ρ) π := by
    simpa only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
      BC.Env.substSymbols_id] using hacc.substSymbols ρ
  have hback : (τ.substSymbols ρ).substSymbols ν = τ :=
    BC.EnvAccess.det (hacc₀.substSymbols ν) hacc
  have htarget : (τ'.substSymbols ρ).substSymbols ν = τ' := by
    rw [BC.Value.substSymbols_comp] at hback ⊢
    exact copy_substSymbols_eq_of_source_eq hcopy (ν ∘ ρ) hback
  obtain ⟨out, he, hi, ht, hv⟩ :=
    opCopy_sim_held_framed hf hcs hty hinv hvars hsat hacc₀ (hcopy.substSymbols ρ)
  exact ⟨out, he, hi, (congrArg (BC.Value.substSymbols ν) ht).trans htarget, hv⟩

/-- Framed primitive choices in a fixed injective namespace. MOVE and literals
are independently proved; COPY explicitly inherits the existing exact-copy gap. -/
theorem operand_choices_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {ν : SymbolId → SymbolId} (saved : Env)
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀) :
    OperandRealizationWithNamespace D Δ Γ ν (fun Ω =>
      Ω.outFrames = saved ∧
      (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
        w.Frozen (payloadBase Γ₀ Γ.hidden)) ∧
      HiddenSaturated Γ Ω) := by
  constructor
  · intro held Ω p τ π Ω_r' hinv hP hacc hm hw
    obtain ⟨Ω', v, he, hi, hb, ht, hout, hv, hin⟩ :=
      opMove_sim_held_framed_of_namespace hinj hinv hP.2.1
        (hinv.envAccess_of_toBC (Or.inl rfl) hacc) hm hw
    have hframes := (outFrames_consAnonList (v :: held) Ω').trans
      (hout.trans ((outFrames_consAnonList held Ω).symm.trans hP.1))
    exact ⟨Ω', v, he, hi, hb, ht, hframes, hv, hP.2.2.of_sharedLoansIn hin⟩
  · intro held Ω p τ τ' π hinv hP hacc hc
    obtain ⟨v, he, hi, ht, hv⟩ :=
      opCopy_sim_held_framed_of_namespace hinj hf hcs hty hinv hP.2.1 hP.2.2
        (hinv.envAccess_of_toBC (Or.inr rfl) hacc) hc
    exact ⟨Ω, v, he, hi, rfl, ht, hP.1, hv,
      hP.2.2.of_sharedLoansIn (he.sharedLoansIn_of_copy_or_lit (Or.inl ⟨p, rfl⟩))⟩
  · intro held Ω lv hinv hP
    obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
      opLit_sim_held_framed_of_namespace (lv := lv) ν hinv hP.2.1
    have hframes := (outFrames_consAnonList (v :: held) Ω').trans
      (hout.trans ((outFrames_consAnonList held Ω).symm.trans hP.1))
    exact ⟨Ω', v, he, hi, hb, ht, hframes, hv,
      hP.2.2.of_sharedLoansIn (he.sharedLoansIn_of_copy_or_lit (Or.inr ⟨lv, rfl⟩))⟩
  · intro held Ω lv hinv hP
    obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
      opLiteralValue_sim_held_framed_of_namespace (lv := lv) ν hinv hP.2.1
    have hframes := (outFrames_consAnonList (v :: held) Ω').trans
      (hout.trans ((outFrames_consAnonList held Ω).symm.trans hP.1))
    exact ⟨Ω', v, he, hi, hb, ht, hframes, hv,
      hP.2.2.of_sharedLoansIn (he.sharedLoansIn_of_copy_or_lit (Or.inr ⟨lv, rfl⟩))⟩
  · intro Ω vals hP
    exact ⟨(outFrames_consAnonList vals.reverse Ω).symm.trans hP.1,
      stack_pack_var_frozen (by simp [varPayloads]) hP.2.1,
      hP.2.2.of_sharedLoansIn (Env.SharedLoansIn.regroup (W := .tuple vals)
        (fun _ _ h => Value.childAt_tuple_inv h) (fun _ _ _ _ h => Value.noConfusion h)
        (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h)
        (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h))⟩
  · intro Ω vals T n αs τargs hP
    exact ⟨(outFrames_consAnonList vals.reverse Ω).symm.trans hP.1,
      stack_pack_var_frozen (by simp [varPayloads]) hP.2.1,
      hP.2.2.of_sharedLoansIn (Env.SharedLoansIn.regroup
        (W := .adt T n true αs τargs vals [])
        (fun _ _ h => Value.childAt_adt_inv h) (fun _ _ _ _ h => Value.noConfusion h)
        (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h)
        (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h))⟩

theorem operand_sim_held_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {held : List Value} {Ω : Env} {ν : SymbolId → SymbolId}
    {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hbc : BC.EvalOp D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν)
      (operandWithSymbols ν op) τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hsat : HiddenSaturated Γ (Env.consAnonList held Ω)) :
    ∃ Ω' v,
      EvalOp D Δ Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBCWithSymbols ν = Ω_r' ∧ v.toBCWithSymbols ν = τ ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnonList (v :: held) Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) ∧
      HiddenSaturated Γ (Env.consAnonList (v :: held) Ω') := by
  rw [operandWithSymbols_eq_self] at hbc
  obtain ⟨Ω', v, he, hi, hb, ht, hout, hv, hs⟩ :=
    operand_sim_held_realization_of_namespace
      (operand_choices_framed_of_namespace Ω.outFrames hinj hf hcs hty)
      hbc hinv rfl ⟨outFrames_consAnonList held Ω, hvars, hsat⟩
  exact ⟨Ω', v, he, hi, hb, ht,
    (outFrames_consAnonList (v :: held) Ω').symm.trans hout, hv, hs⟩

/-- Select all primitive witnesses needed by the actual arbitrary-operand
recursion. Its additional predicate records the literal complete caller tail,
not merely a marker shape, and original opaque-payload provenance. -/
theorem operand_choices_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} (saved : Env)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀) :
    OperandRealization D Δ Γ (fun Ω =>
      Ω.outFrames = saved ∧
      (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
        w.Frozen (payloadBase Γ₀ Γ.hidden)) ∧
      HiddenSaturated Γ Ω) := by
  constructor
  · intro held Ω p τ π Ω_r' hinv hP hacc hm hw
    have haccν : BC.EnvAccess Γ (Ω.toBCWithSymbols id) p .mut τ π := by
      apply hinv.envAccess_of_toBC (Or.inl rfl)
      simpa only [Env.toBCWithSymbols, BC.Env.substSymbols_id] using hacc
    have hwν : BC.EnvWrite (Ω.toBCWithSymbols id) π (.bot τ) Ω_r' := by
      simpa only [Env.toBCWithSymbols, BC.Env.substSymbols_id] using hw
    obtain ⟨Ω', v, he, hi, hb, ht, hout, hv, hin⟩ :=
      opMove_sim_held_framed_of_namespace Function.injective_id hinv hP.2.1 haccν hm hwν
    have hframes := (outFrames_consAnonList (v :: held) Ω').trans
      (hout.trans ((outFrames_consAnonList held Ω).symm.trans hP.1))
    simp only [Env.toBCWithSymbols, Value.toBCWithSymbols,
      BC.Env.substSymbols_id, BC.Value.substSymbols_id] at hb ht
    exact ⟨Ω', v, he, hi, hb, ht, hframes, hv, hP.2.2.of_sharedLoansIn hin⟩
  · intro held Ω p τ τ' π hinv hP hacc hc
    have hacc' : BC.EnvAccess Γ Ω.toBC p .immut τ π := by
      have h := hinv.envAccess_of_toBC (ν := id) (Or.inr rfl)
        (by simpa only [Env.toBCWithSymbols, BC.Env.substSymbols_id] using hacc)
      simpa only [Env.toBCWithSymbols, BC.Env.substSymbols_id] using h
    obtain ⟨v, he, hi, ht, hv⟩ :=
      opCopy_sim_held_framed hf hcs hty hinv hP.2.1 hP.2.2 hacc' hc
    exact ⟨Ω, v, he, hi, rfl, ht, hP.1, hv,
      hP.2.2.of_sharedLoansIn (he.sharedLoansIn_of_copy_or_lit (Or.inl ⟨p, rfl⟩))⟩
  · intro held Ω lv hinv hP
    obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
      opLit_sim_held_framed_of_namespace (lv := lv) id hinv hP.2.1
    have hframes := (outFrames_consAnonList (v :: held) Ω').trans
      (hout.trans ((outFrames_consAnonList held Ω).symm.trans hP.1))
    simp only [Env.toBCWithSymbols, Value.toBCWithSymbols,
      BC.Env.substSymbols_id, BC.Value.substSymbols_id] at hb ht
    exact ⟨Ω', v, he, hi, hb, ht, hframes, hv,
      hP.2.2.of_sharedLoansIn (he.sharedLoansIn_of_copy_or_lit (Or.inr ⟨lv, rfl⟩))⟩
  · intro held Ω lv hinv hP
    obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
      opLiteralValue_sim_held_framed_of_namespace (lv := lv) id hinv hP.2.1
    have hframes := (outFrames_consAnonList (v :: held) Ω').trans
      (hout.trans ((outFrames_consAnonList held Ω).symm.trans hP.1))
    simp only [Env.toBCWithSymbols, Value.toBCWithSymbols,
      BC.Env.substSymbols_id, BC.Value.substSymbols_id] at hb ht
    exact ⟨Ω', v, he, hi, hb, ht, hframes, hv,
      hP.2.2.of_sharedLoansIn (he.sharedLoansIn_of_copy_or_lit (Or.inr ⟨lv, rfl⟩))⟩
  · intro Ω vals hP
    exact ⟨(outFrames_consAnonList vals.reverse Ω).symm.trans hP.1,
      stack_pack_var_frozen (by simp [varPayloads]) hP.2.1,
      hP.2.2.of_sharedLoansIn (Env.SharedLoansIn.regroup (W := .tuple vals)
        (fun _ _ h => Value.childAt_tuple_inv h) (fun _ _ _ _ h => Value.noConfusion h)
        (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h)
        (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h))⟩
  · intro Ω vals T n αs τargs hP
    exact ⟨(outFrames_consAnonList vals.reverse Ω).symm.trans hP.1,
      stack_pack_var_frozen (by simp [varPayloads]) hP.2.1,
      hP.2.2.of_sharedLoansIn (Env.SharedLoansIn.regroup
        (W := .adt T n true αs τargs vals [])
        (fun _ _ h => Value.childAt_adt_inv h) (fun _ _ _ _ h => Value.noConfusion h)
        (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h)
        (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h))⟩

theorem operand_sim_held_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {held : List Value} {Ω : Env}
    {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hbc : BC.EvalOp D Δ.toBC Γ.toBC Ω.toBC op τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hsat : HiddenSaturated Γ (Env.consAnonList held Ω)) :
    ∃ Ω' v,
      EvalOp D Δ Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBC = Ω_r' ∧ v.toBC = τ ∧ Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnonList (v :: held) Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) ∧
      HiddenSaturated Γ (Env.consAnonList (v :: held) Ω') := by
  obtain ⟨Ω', v, he, hi, hb, ht, hout, hv, hs⟩ :=
    operand_sim_held_realization (operand_choices_framed Ω.outFrames hf hcs hty)
      hbc hinv rfl ⟨outFrames_consAnonList held Ω, hvars, hsat⟩
  exact ⟨Ω', v, he, hi, hb, ht,
    (outFrames_consAnonList (v :: held) Ω').symm.trans hout, hv, hs⟩

end BorrowCheck.LLBCA.Call
