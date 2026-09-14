module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.RvalueFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Assign.Assign

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Keep the actual destination value anonymously and install the held result.
Locality is checked in the full held environment, not the potentially
ill-linked base environment obtained by dropping the selected result. -/
theorem assign_write_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place} {v old : Value} {π : Path}
    (hinv : Env.SimInvariant D Δ Γ [v] Ω)
    (hvars : ∀ b ∈ (Env.consAnon v Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hp : Place Γ Ω p .mut old π) (hwrite : EnvWrite Ω π v Ω') :
    (Ω'.pushAnon old).outFrames = Ω.outFrames ∧
      (∀ b ∈ (Ω'.pushAnon old).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨i, Q⟩ := π
  have hpHeld := place_mut_lift (held := [v]) hp
  have hwHeld := hwrite.consAnonList (held := [v])
  have hw := hinv.core.wellFormedAndLive.toWellFormed
  have hc : (Env.consAnonList [v] Ω).ClosedCycles := hinv.closedCycles
  have hpath : PathElem.var ∉ Q := place_no_var hw hpHeld (by simp) (by simp)
  have hout := write_outFrames_current (mutable_place_current hw hc hpHeld) hwHeld
  have hbase := tail_var_frozen hvars
  have hvalue : ∀ {P name w}, Read v P (.var name w) → w.Frozen Γ₀ := by
    intro P name w hr
    exact hvars (.anon, v) (by simp [Env.consAnon]) hr
  exact ⟨hout, consAnon_var_frozen
    (read_payloads_var_frozen hbase (place_envRead hp) rfl)
    (write_var_frozen_no_var hbase hwrite hpath hvalue)⟩

theorem assign_sim_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {n : Nat} {p : BC.Place} {rv : BC.Rvalue}
    {Out : Set BC.Outcome}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (ha : Ω.BorrowDepAcyclic)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hbc : BC.EvalStmt D Δ.toBC Γ Ω.toBC (.assign p rv) Out) :
    ∃ Ω', EvalStmt D Δ Γ Ω n (.assign p rv) (.state .unit Γ Ω') ∧
      Outcome.Sim D Δ Out (.state .unit Γ Ω') ∧ Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  let P := fun E : Env => E.outFrames = Ω.outFrames ∧
    ∀ b ∈ E.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀
  have hchoose : ∀ {Ω_i rv τ Ω_r'},
      BC.EvalRv D Δ.toBC Γ Ω_i.toBC rv τ Ω_r' →
      Env.SimInvariant D Δ Γ [] Ω_i → Ω_i.BorrowDepAcyclic → P Ω_i →
      ∃ Ω' v, EvalRv D Δ Γ Ω_i rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
        Ω'.toBC = Ω_r' ∧ v.toBC = τ ∧ P (Env.consAnon v Ω') := by
    intro Ω_i rv τ Ω_r' hbc hi ha hP
    obtain ⟨Ω', v, he, hi', hb, ht, hout, hv⟩ :=
      rvalue_sim_framed hf hcs hty hbc hi ha hP.2
    exact ⟨Ω', v, he, hi', hb, ht, hout.trans hP.1, hv⟩
  have hfinish : ∀ {Ω_i Ω' p v old π},
      Env.SimInvariant D Δ Γ [v] Ω_i → P (Env.consAnon v Ω_i) →
      Place Γ Ω_i p .mut old π → EnvWrite Ω_i π v Ω' → P (Ω'.pushAnon old) := by
    intro Ω_i Ω' p v old π hi hP hp hw
    obtain ⟨hout, hv⟩ := assign_write_framed hi hP.2 hp hw
    exact ⟨hout.trans hP.1, hv⟩
  obtain ⟨Ω', he, hi, hout, hv⟩ :=
    assign_sim_realization hchoose hfinish rfl hinv.core.wellFormedAndLive.declsWf
      hinv ha Out hbc ⟨rfl, hvars⟩
  exact ⟨Ω', he, hi, hout, hv⟩

end BorrowCheck.LLBCA.Call
