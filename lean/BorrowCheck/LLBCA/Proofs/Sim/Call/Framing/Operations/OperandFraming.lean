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
    {Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place} {v : Value}
    (hw : Env.WellFormed D Δ Γ Ω) (hc : Ω.ClosedCycles)
    (h : EvalOp D Δ Γ Ω (.move p) v Ω') :
    Ω'.outFrames = Ω.outFrames := by
  cases h with
  | move hop hp hm hcompat he =>
      exact write_outFrames_current (mutable_place_current hw hc hp) he
  | copy hop hp hc he => cases hop
  | lit hop hv he => cases hop
  | literalValue hop hv he => cases hop
  | tuple hop hv hl hs ht hlen hsteps => cases hop
  | cons hop => cases hop

theorem opMove_sim_held_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    {p : BC.Place} {τ : BC.Ty} {π : BC.Path} {Ω_r' : BC.Env}
    {ν : SymbolicId → SymbolicId}
    (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds ν) p .mut τ π)
    (hmv : τ.Moveable D Δ.toBC)
    (hwr : BC.Env.Write (Ω.toBCWithSymbolicIds ν) π (.bot τ) Ω_r') :
    ∃ Ω' v,
      EvalOp D Δ Γ (Env.consAnonList held Ω) (.move p) v
        (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = τ ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnonList (v :: held) Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      Env.AnonPinnedStep Γ (Env.consAnonList held Ω) (Env.consAnonList (v :: held) Ω') ∧
      Env.AnonPinned2Step Γ (Env.consAnonList held Ω) (Env.consAnonList (v :: held) Ω') := by
  obtain ⟨Ω', v, he, hi, hb, ht, hstep, hstep2, -⟩ :=
    opMove_sim_held2_of_namespace hinj hinv hacc hmv hwr
  have hout := move_operand_outFrames hinv.core.wellFormedAndLive.toWellFormed
    hinv.closedCycles he
  exact ⟨Ω', v, he, hi, hb, ht,
    by simpa only [outFrames_consAnonList] using hout,
    move_operand_var_frozen hvars he, hstep, hstep2⟩

theorem literal_operand_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω Ω' : Env} {lv : BC.Literal.Val} {v : Value}
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (he : EvalOp D Δ Γ Ω (.lit lv) v Ω') :
    Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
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
    {Γ₀ Γ : BC.LftCtx} {held : List Value} {Ω : Env} {lv : BC.Literal.Val}
    (ν : SymbolicId → SymbolicId)
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω' v,
      EvalOp D Δ Γ (Env.consAnonList held Ω) (.lit lv) v
        (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω.toBCWithSymbolicIds ν ∧
      v.toBCWithSymbolicIds ν = lv.toType ∧ Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnonList (v :: held) Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨Ω', v, he, hi, hb, ht⟩ := opLit_sim_held_of_namespace (lv := lv) ν hinv
  obtain ⟨hout, hv⟩ := literal_operand_framed hvars he
  exact ⟨Ω', v, he, hi, hb, ht,
    by simpa only [outFrames_consAnonList] using hout, hv⟩

theorem opLiteralValue_sim_held_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {held : List Value} {Ω : Env} {lv : BC.Literal.Val}
    (ν : SymbolicId → SymbolicId)
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω' v,
      EvalOp D Δ Γ (Env.consAnonList held Ω) (.lit lv) v
        (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω.toBCWithSymbolicIds ν ∧
      v.toBCWithSymbolicIds ν = .lit (.val lv) ∧ Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnonList (v :: held) Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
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
    {Γ₀ Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    {p : BC.Place} {τ τ' : BC.Ty} {π : BC.Path} {ν : SymbolicId → SymbolicId}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds ν) p .immut τ π)
    (hcopy : BC.Copy D Δ.toBC τ τ') :
    ∃ out,
      EvalOp D Δ Γ (Env.consAnonList held Ω) (.copy p) out (Env.consAnonList held Ω) ∧
      Env.SimInvariant D Δ Γ (out :: held) Ω ∧
      out.toBCWithSymbolicIds ν = τ' ∧
      (∀ b ∈ (Env.consAnonList (out :: held) Ω).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have hacc₀ : BC.Env.PlaceProj Γ Ω.toBC p .immut (τ.substSymbolicIds ρ) π := by
    simpa only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_comp, hid,
      BC.Env.substSymbolicIds_id] using hacc.substSymbolicIds ρ
  have hback : (τ.substSymbolicIds ρ).substSymbolicIds ν = τ :=
    BC.Env.PlaceProj.det (hacc₀.substSymbolicIds ν) hacc
  have htarget : (τ'.substSymbolicIds ρ).substSymbolicIds ν = τ' := by
    rw [BC.Ty.substSymbolicIds_comp] at hback ⊢
    exact copy_substSymbolicIds_eq_of_source_eq hcopy (ν ∘ ρ) hback
  obtain ⟨out, he, hi, ht, hv⟩ :=
    opCopy_sim_held_framed hf hcs hty hinv hvars hacc₀ (hcopy.substSymbolicIds ρ)
  exact ⟨out, he, hi, (congrArg (BC.Ty.substSymbolicIds ν) ht).trans htarget, hv⟩

/-- Framed primitive choices in a fixed injective namespace. MOVE and literals
are independently proved; COPY explicitly inherits the existing exact-copy gap. -/
theorem operand_choices_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {ν : SymbolicId → SymbolicId} (saved : Env)
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀) :
    OperandRealizationWithNamespace D Δ Γ ν (fun Ω =>
      Ω.outFrames = saved ∧
      ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  constructor
  · intro held Ω p τ π Ω_r' hinv hP hacc hm hw
    obtain ⟨Ω', v, he, hi, hb, ht, hout, hv, -⟩ :=
      opMove_sim_held_framed_of_namespace hinj hinv hP.2 hacc hm hw
    have hframes := (outFrames_consAnonList (v :: held) Ω').trans
      (hout.trans ((outFrames_consAnonList held Ω).symm.trans hP.1))
    exact ⟨Ω', v, he, hi, hb, ht, hframes, hv⟩
  · intro held Ω p τ τ' π hinv hP hacc hc
    obtain ⟨v, he, hi, ht, hv⟩ :=
      opCopy_sim_held_framed_of_namespace hinj hf hcs hty hinv hP.2 hacc hc
    exact ⟨Ω, v, he, hi, rfl, ht, hP.1, hv⟩
  · intro held Ω lv hinv hP
    obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
      opLit_sim_held_framed_of_namespace (lv := lv) ν hinv hP.2
    have hframes := (outFrames_consAnonList (v :: held) Ω').trans
      (hout.trans ((outFrames_consAnonList held Ω).symm.trans hP.1))
    exact ⟨Ω', v, he, hi, hb, ht, hframes, hv⟩
  · intro held Ω lv hinv hP
    obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
      opLiteralValue_sim_held_framed_of_namespace (lv := lv) ν hinv hP.2
    have hframes := (outFrames_consAnonList (v :: held) Ω').trans
      (hout.trans ((outFrames_consAnonList held Ω).symm.trans hP.1))
    exact ⟨Ω', v, he, hi, hb, ht, hframes, hv⟩
  · intro Ω vals hP
    exact ⟨(outFrames_consAnonList vals.reverse Ω).symm.trans hP.1,
      stack_pack_var_frozen (by simp [varPayloads]) hP.2⟩
  · intro Ω vals T n αs τargs hP
    exact ⟨(outFrames_consAnonList vals.reverse Ω).symm.trans hP.1,
      stack_pack_var_frozen (by simp [varPayloads]) hP.2⟩

theorem operand_sim_held_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {held : List Value} {Ω : Env} {ν : SymbolicId → SymbolicId}
    {op : BC.Operand} {τ : BC.Ty} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hbc : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν)
      (operandWithSymbolicIds ν op) τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω' v,
      EvalOp D Δ Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = τ ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnonList (v :: held) Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  rw [operandWithSymbolicIds_eq_self] at hbc
  obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
    operand_sim_held_realization_of_namespace
      (operand_choices_framed_of_namespace Ω.outFrames hinj hf hcs hty)
      hbc hinv rfl ⟨outFrames_consAnonList held Ω, hvars⟩
  exact ⟨Ω', v, he, hi, hb, ht,
    (outFrames_consAnonList (v :: held) Ω').symm.trans hout, hv⟩

/-- `operand_choices_framed_of_namespace`, also keeping `hidden_pinned` of the held values above
    the base depth `N`. -/
theorem operand_choices_framed_pinned_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {ν : SymbolicId → SymbolicId} (saved : Env) (N : Nat)
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀) :
    OperandRealizationWithNamespace D Δ Γ ν (fun Ω =>
      (Ω.outFrames = saved ∧
        ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      Env.AnonPinnedAbove Γ N Ω ∧ Env.AnonPinned2Above Γ N Ω) := by
  constructor
  · intro held Ω p τ π Ω_r' hinv hP hacc hm hw
    obtain ⟨Ω', v, he, hi, hb, ht, hout, hv, hstep, hstep2⟩ :=
      opMove_sim_held_framed_of_namespace hinj hinv hP.1.2 hacc hm hw
    have hframes := (outFrames_consAnonList (v :: held) Ω').trans
      (hout.trans ((outFrames_consAnonList held Ω).symm.trans hP.1.1))
    exact ⟨Ω', v, he, hi, hb, ht, ⟨hframes, hv⟩, hstep _ hP.2.1, hstep2 _ hP.2.2⟩
  · intro held Ω p τ τ' π hinv hP hacc hc
    obtain ⟨v, he, hi, ht, hv⟩ :=
      opCopy_sim_held_framed_of_namespace hinj hf hcs hty hinv hP.1.2 hacc hc
    exact ⟨Ω, v, he, hi, rfl, ht, ⟨hP.1.1, hv⟩,
      opCopy_anonPinnedStep_of_namespace hinj he hinv.hiddenWf hacc hc ht _ hP.2.1,
      EvalOp.copy_anonPinned2Step he _ hP.2.2⟩
  · intro held Ω lv hinv hP
    obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
      opLit_sim_held_framed_of_namespace (lv := lv) ν hinv hP.1.2
    have hframes := (outFrames_consAnonList (v :: held) Ω').trans
      (hout.trans ((outFrames_consAnonList held Ω).symm.trans hP.1.1))
    exact ⟨Ω', v, he, hi, hb, ht, ⟨hframes, hv⟩, EvalOp.lit_anonPinnedStep he _ hP.2.1,
      EvalOp.lit_anonPinned2Step he _ hP.2.2⟩
  · intro held Ω lv hinv hP
    obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
      opLiteralValue_sim_held_framed_of_namespace (lv := lv) ν hinv hP.1.2
    have hframes := (outFrames_consAnonList (v :: held) Ω').trans
      (hout.trans ((outFrames_consAnonList held Ω).symm.trans hP.1.1))
    exact ⟨Ω', v, he, hi, hb, ht, ⟨hframes, hv⟩, EvalOp.lit_anonPinnedStep he _ hP.2.1,
      EvalOp.lit_anonPinned2Step he _ hP.2.2⟩
  · intro Ω vals hP
    exact ⟨⟨(outFrames_consAnonList vals.reverse Ω).symm.trans hP.1.1,
      stack_pack_var_frozen (by simp [varPayloads]) hP.1.2⟩, ⟨hP.2.1.pack_tuple, hP.2.2.pack_tuple⟩⟩
  · intro Ω vals T n αs τargs hP
    exact ⟨⟨(outFrames_consAnonList vals.reverse Ω).symm.trans hP.1.1,
      stack_pack_var_frozen (by simp [varPayloads]) hP.1.2⟩, ⟨hP.2.1.pack_cons, hP.2.2.pack_cons⟩⟩

/-- `operand_sim_held_framed_of_namespace`, also giving the held-value fact of the result. -/
theorem operand_sim_held_framed_pinned_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {held : List Value} {Ω : Env} {ν : SymbolicId → SymbolicId}
    {op : BC.Operand} {τ : BC.Ty} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hbc : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν)
      (operandWithSymbolicIds ν op) τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hp : Env.HeldPinned Γ held Ω) (hp2 : Env.HeldPinned2 Γ held Ω) :
    ∃ Ω' v,
      EvalOp D Δ Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = τ ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnonList (v :: held) Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      Env.HeldPinned Γ (v :: held) Ω' ∧ Env.HeldPinned2 Γ (v :: held) Ω' := by
  rw [operandWithSymbolicIds_eq_self] at hbc
  obtain ⟨Ω', v, he, hi, hb, ht, ⟨hout, hv⟩, hP⟩ :=
    operand_sim_held_realization_of_namespace
      (operand_choices_framed_pinned_of_namespace Ω.outFrames Ω.bindings.length hinj hf hcs hty)
      hbc hinv rfl ⟨⟨outFrames_consAnonList held Ω, hvars⟩,
        Env.AnonPinnedAbove.of_heldPinned hp, Env.AnonPinned2Above.of_heldPinned2 hp2⟩
  have hlen : Ω'.bindings.length = Ω.bindings.length := by
    have h := EvalOp.bindings_length he
    simp only [Env.bindings_consAnonList, List.length_append] at h
    omega
  rw [← hlen] at hP
  exact ⟨Ω', v, he, hi, hb, ht,
    (outFrames_consAnonList (v :: held) Ω').symm.trans hout, hv, hP.1.heldPinned,
    hP.2.heldPinned2⟩

/-- Select all primitive witnesses needed by the actual arbitrary-operand
recursion. Its additional predicate records the literal complete caller tail,
not merely a marker shape, and original opaque-payload provenance. -/
theorem operand_choices_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} (saved : Env)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀) :
    OperandRealization D Δ Γ (fun Ω =>
      Ω.outFrames = saved ∧
      ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  constructor
  · intro held Ω p τ π Ω_r' hinv hP hacc hm hw
    have haccν : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds id) p .mut τ π := by
      simpa only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_id] using hacc
    have hwν : BC.Env.Write (Ω.toBCWithSymbolicIds id) π (.bot τ) Ω_r' := by
      simpa only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_id] using hw
    obtain ⟨Ω', v, he, hi, hb, ht, hout, hv, -⟩ :=
      opMove_sim_held_framed_of_namespace Function.injective_id hinv hP.2 haccν hm hwν
    have hframes := (outFrames_consAnonList (v :: held) Ω').trans
      (hout.trans ((outFrames_consAnonList held Ω).symm.trans hP.1))
    simp only [Env.toBCWithSymbolicIds, Value.toBCWithSymbolicIds,
      BC.Env.substSymbolicIds_id, BC.Ty.substSymbolicIds_id] at hb ht
    exact ⟨Ω', v, he, hi, hb, ht, hframes, hv⟩
  · intro held Ω p τ τ' π hinv hP hacc hc
    obtain ⟨v, he, hi, ht, hv⟩ :=
      opCopy_sim_held_framed hf hcs hty hinv hP.2 hacc hc
    exact ⟨Ω, v, he, hi, rfl, ht, hP.1, hv⟩
  · intro held Ω lv hinv hP
    obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
      opLit_sim_held_framed_of_namespace (lv := lv) id hinv hP.2
    have hframes := (outFrames_consAnonList (v :: held) Ω').trans
      (hout.trans ((outFrames_consAnonList held Ω).symm.trans hP.1))
    simp only [Env.toBCWithSymbolicIds, Value.toBCWithSymbolicIds,
      BC.Env.substSymbolicIds_id, BC.Ty.substSymbolicIds_id] at hb ht
    exact ⟨Ω', v, he, hi, hb, ht, hframes, hv⟩
  · intro held Ω lv hinv hP
    obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
      opLiteralValue_sim_held_framed_of_namespace (lv := lv) id hinv hP.2
    have hframes := (outFrames_consAnonList (v :: held) Ω').trans
      (hout.trans ((outFrames_consAnonList held Ω).symm.trans hP.1))
    simp only [Env.toBCWithSymbolicIds, Value.toBCWithSymbolicIds,
      BC.Env.substSymbolicIds_id, BC.Ty.substSymbolicIds_id] at hb ht
    exact ⟨Ω', v, he, hi, hb, ht, hframes, hv⟩
  · intro Ω vals hP
    exact ⟨(outFrames_consAnonList vals.reverse Ω).symm.trans hP.1,
      stack_pack_var_frozen (by simp [varPayloads]) hP.2⟩
  · intro Ω vals T n αs τargs hP
    exact ⟨(outFrames_consAnonList vals.reverse Ω).symm.trans hP.1,
      stack_pack_var_frozen (by simp [varPayloads]) hP.2⟩

theorem operand_sim_held_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    {op : BC.Operand} {τ : BC.Ty} {Ω_r' : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hbc : BC.EvalOp D Δ.toBC Γ Ω.toBC op τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω' v,
      EvalOp D Δ Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBC = Ω_r' ∧ v.toBC = τ ∧ Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnonList (v :: held) Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
    operand_sim_held_realization (operand_choices_framed Ω.outFrames hf hcs hty)
      hbc hinv rfl ⟨outFrames_consAnonList held Ω, hvars⟩
  exact ⟨Ω', v, he, hi, hb, ht,
    (outFrames_consAnonList (v :: held) Ω').symm.trans hout, hv⟩

end BorrowCheck.LLBCA.Call
