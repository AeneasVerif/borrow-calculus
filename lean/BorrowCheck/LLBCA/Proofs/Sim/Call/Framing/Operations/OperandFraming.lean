module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.CopyFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.WriteProvenance
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MutableFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.MatchFraming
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
    obtain ⟨Ω', v, he, hi, hb, ht⟩ := opMove_sim_held hinv hacc hm hw
    have hout := move_operand_outFrames hinv.core.wellFormedAndLive.toWellFormed
      hinv.closedCycles he
    have hv := move_operand_var_frozen hP.2 he
    exact ⟨Ω', v, he, hi, hb, ht, hout.trans hP.1, hv⟩
  · intro held Ω p τ τ' π hinv hP hacc hc
    obtain ⟨v, he, hi, ht, hv⟩ :=
      opCopy_sim_held_framed hf hcs hty hinv hP.2 hacc hc
    exact ⟨Ω, v, he, hi, rfl, ht, hP.1, hv⟩
  · intro held Ω lv hinv hP
    obtain ⟨Ω', v, he, hi, hb, ht⟩ := opLit_sim_held (lv := lv) hinv
    have hv : ∀ b ∈ (Env.consAnonList (v :: held) Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀ := by
      cases he with
      | lit hop hv heq | literalValue hop hv heq =>
          subst v
          rw [Env.consAnonList_cons, heq]
          apply consAnon_var_frozen
          · intro P name w hr
            have hm := read_var_mem_payloads hr
            simp only [varPayloads, List.not_mem_nil] at hm
          · exact hP.2
      | move hop => cases hop
      | copy hop => cases hop
      | tuple hop => cases hop
      | cons hop => cases hop
    have hout : (Env.consAnonList (v :: held) Ω').outFrames = saved := by
      cases he with
      | lit hop hv heq | literalValue hop hv heq =>
          change (Env.consAnonList held Ω').outFrames = saved
          rw [heq]
          exact hP.1
      | move hop => cases hop
      | copy hop => cases hop
      | tuple hop => cases hop
      | cons hop => cases hop
    exact ⟨Ω', v, he, hi, hb, ht, hout, hv⟩
  · intro held Ω lv hinv hP
    obtain ⟨Ω', v, he, hi, hb, ht⟩ := opLiteralValue_sim_held (lv := lv) hinv
    refine ⟨Ω', v, he, hi, hb, ht, ?_⟩
    cases he with
    | literalValue hop hv henv | lit hop hv henv =>
        subst v
        rw [Env.consAnonList_cons, henv]
        refine ⟨hP.1, consAnon_var_frozen ?_ hP.2⟩
        intro P name w hr
        have hm := read_var_mem_payloads hr
        simp only [varPayloads, List.not_mem_nil] at hm
    | move hop | copy hop | tuple hop | cons hop => cases hop
  · intro Ω vals hP
    exact ⟨(outFrames_consAnonList vals.reverse Ω).symm.trans hP.1,
      stack_pack_var_frozen (by simp [varPayloads]) hP.2⟩
  · intro Ω vals T n αs τargs hP
    exact ⟨(outFrames_consAnonList vals.reverse Ω).symm.trans hP.1,
      stack_pack_var_frozen (by simp [varPayloads]) hP.2⟩

theorem operand_sim_held_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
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
