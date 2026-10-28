module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.RvalueFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Assign.Assign

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Keep the actual destination value anonymously and install the held result.
Locality is checked in the full held environment, not the potentially
ill-linked base environment obtained by dropping the selected result. -/
theorem assign_write_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place} {v old : Value} {π : Path}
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
  have hpath : PathElem.var ∉ Q := place_no_var hw hc hpHeld (by simp) (by simp)
  have hout := write_outFrames_current (mutable_place_current hw hc hpHeld) hwHeld
  have hbase := tail_var_frozen hvars
  have hvalue : ∀ {P name w}, Read v P (.var name w) → w.Frozen Γ₀ := by
    intro P name w hr
    exact hvars (.anon, v) (by simp [Env.consAnon]) hr
  exact ⟨hout, consAnon_var_frozen
    (read_payloads_var_frozen hbase (place_envRead hp) rfl)
    (write_var_frozen_no_var hbase hwrite hpath hvalue)⟩

/-- Namespaced assignment retains the chosen rvalue's actual caller frames.
The rvalue chooser must itself execute the original runtime and preserve ν. -/
theorem assign_sim_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω : Env} {n : Nat} {p : BC.Place} {rv : BC.Rvalue}
    {Out : Set BC.Outcome} {ν : SymbolId → SymbolId}
    (hinj : Function.Injective ν)
    (hchooseRv : ∀ {Ω_i rv τ Ω_r'},
      BC.EvalRv D Δ.toBC Γ.toBC (Ω_i.toBCWithSymbols ν) (rvalueWithSymbols ν rv) τ Ω_r' →
      RvalueFnArgsSymbolFree rv →
      Env.SimInvariant D Δ Γ [] Ω_i → HiddenSaturated Γ Ω_i →
      (∀ b ∈ Ω_i.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) →
      (∃ Γ' Ω' v, EvalRv D Δ Γ Ω_i rv v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
        Env.SimInvariant D Δ Γ' [v] Ω' ∧
        Ω'.toBCWithSymbols ν = Ω_r' ∧ v.toBCWithSymbols ν = τ ∧
        FrameTransport Ω_i.outFrames Ω'.outFrames ∧
        (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
          Read b.2 P (.var name w) →
            w.Frozen (payloadBase Γ₀ Γ.hidden))) ∨ EvalRvAbort D Δ Γ Ω_i rv)
    (hsym : RvalueFnArgsSymbolFree rv)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hsat : HiddenSaturated Γ Ω)
    (hbc : BC.EvalStmt D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν)
      (statementWithSymbols ν (.assign p rv)) Out) :
    (∃ Γ' Ω', EvalStmt D Δ Γ Ω n (.assign p rv) (.state .unit Γ' Ω') ∧ Γ'.toBC = Γ.toBC ∧
      Outcome.Sim D Δ Out (.state .unit Γ' Ω') ∧
      BC.Outcome.state .unit Γ.toBC (Ω'.toBCWithSymbols ν) ∈ Out ∧
      FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))) ∨
      EvalStmt D Δ Γ Ω n (.assign p rv) .abort := by
  let P := fun E : Env => FrameTransport Ω.outFrames E.outFrames ∧
    ∀ b ∈ E.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden)
  have hchoose : ∀ {Ω_i rv τ Ω_r'},
      BC.EvalRv D Δ.toBC Γ.toBC (Ω_i.toBCWithSymbols ν) (rvalueWithSymbols ν rv) τ Ω_r' →
      RvalueFnArgsSymbolFree rv →
      Env.SimInvariant D Δ Γ [] Ω_i → HiddenSaturated Γ Ω_i → P Ω_i →
      (∃ Γ' Ω' v, EvalRv D Δ Γ Ω_i rv v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
        Env.SimInvariant D Δ Γ' [v] Ω' ∧
        Ω'.toBCWithSymbols ν = Ω_r' ∧ v.toBCWithSymbols ν = τ ∧
        P (Env.consAnon v Ω')) ∨ EvalRvAbort D Δ Γ Ω_i rv := by
    intro Ω_i rv τ Ω_r' hbc hsymrv hi hsi hP
    rcases hchooseRv hbc hsymrv hi hsi hP.2 with
      ⟨Γ', Ω', v, he, hΓ', hi', hb, ht, hout, hv⟩ | habort
    · exact Or.inl ⟨Γ', Ω', v, he, hΓ', hi', hb, ht, hP.1.trans hout, hv⟩
    · exact Or.inr habort
  have hfinish : ∀ {Γ' Ω_i Ω' p v old π},
      Env.SimInvariant D Δ Γ' [v] Ω_i → P (Env.consAnon v Ω_i) →
      Place Γ' Ω_i p .mut old π → EnvWrite Ω_i π v Ω' → P (Ω'.pushAnon old) := by
    intro Γ' Ω_i Ω' p v old π hi hP hp hw
    obtain ⟨hout, hv⟩ := assign_write_framed hi hP.2 hp hw
    exact ⟨hP.1.trans (.of_outFrames_eq hout), hv⟩
  rcases assign_sim_realization_of_namespace hinj hchoose hfinish rfl hsym
      hinv.core.wellFormedAndLive.declsWf
      hinv hsat Out hbc ⟨FrameTransport.refl _, hvars⟩ with
      ⟨Γ', Ω', he, hΓ', hi, hm, hout, hv⟩ | habort
  · exact Or.inl ⟨Γ', Ω', he, hΓ', hi, hm, hout, hv⟩
  · exact Or.inr habort

/-- Extend the input namespace only on finite required support, then realize
all rvalue metadata using a permutation. The runtime remains unchanged. -/
theorem assign_sim_framed_extending_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω : Env} {n : Nat} {p : BC.Place} {rv : BC.Rvalue}
    {Out : Set BC.Outcome} {ν : SymbolId → SymbolId}
    (hinj : Function.Injective ν) (S : Finset SymbolId)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hsym : RvalueFnArgsSymbolFree rv)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hsat : HiddenSaturated Γ Ω)
    (hbc : BC.EvalStmt D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν)
      (statementWithSymbols ν (.assign p rv)) Out) :
    (∃ (η : Equiv.Perm SymbolId) (Γ' : LftCtx) (Ω' : Env),
      (∀ s ∈ S, η s = ν s) ∧
      EvalStmt D Δ Γ Ω n (.assign p rv) (.state .unit Γ' Ω') ∧ Γ'.toBC = Γ.toBC ∧
      Outcome.Sim D Δ Out (.state .unit Γ' Ω') ∧
      BC.Outcome.state .unit Γ.toBC (Ω'.toBCWithSymbols η) ∈ Out ∧
      FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))) ∨
      EvalStmt D Δ Γ Ω n (.assign p rv) .abort := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinj (Ω.symbols ∪ S)
  have hinput : Ω.toBCWithSymbols η = Ω.toBCWithSymbols ν :=
    Ω.toBCWithSymbols_congr_of_symbols (fun s hs => hη s (Finset.mem_union_left _ hs))
  have hbcη : BC.EvalStmt D Δ.toBC Γ.toBC (Ω.toBCWithSymbols η)
      (statementWithSymbols η (.assign p rv)) Out := by
    simpa only [hinput, statementWithSymbols, rvalueWithSymbols_eq_self] using hbc
  have hchoose : ∀ {Ω_i rv τ Ω_r'},
      BC.EvalRv D Δ.toBC Γ.toBC (Ω_i.toBCWithSymbols η) (rvalueWithSymbols η rv) τ Ω_r' →
      RvalueFnArgsSymbolFree rv →
      Env.SimInvariant D Δ Γ [] Ω_i → HiddenSaturated Γ Ω_i →
      (∀ b ∈ Ω_i.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) →
      (∃ Γ' Ω' v, EvalRv D Δ Γ Ω_i rv v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
        Env.SimInvariant D Δ Γ' [v] Ω' ∧
        Ω'.toBCWithSymbols η = Ω_r' ∧ v.toBCWithSymbols η = τ ∧
        FrameTransport Ω_i.outFrames Ω'.outFrames ∧
        (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
          Read b.2 P (.var name w) →
            w.Frozen (payloadBase Γ₀ Γ.hidden))) ∨ EvalRvAbort D Δ Γ Ω_i rv := by
    intro Ω_i rv τ Ω_r' hbc hsymrv hi hsi hv
    rw [rvalueWithSymbols_eq_self] at hbc
    exact rvalue_sim_framed_of_permutation η hf hcs hty hbc hsymrv hi hv hsi
  rcases assign_sim_framed_of_namespace η.injective hchoose hsym hinv hvars hsat hbcη with
    ⟨Γ', Ω', he, hΓ', hi, hm, hout, hv⟩ | habort
  · exact Or.inl
      ⟨η, Γ', Ω', fun s hs => hη s (Finset.mem_union_right _ hs), he, hΓ', hi, hm, hout, hv⟩
  · exact Or.inr habort

theorem assign_sim_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω : Env} {n : Nat} {p : BC.Place} {rv : BC.Rvalue}
    {Out : Set BC.Outcome}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hsym : RvalueFnArgsSymbolFree rv)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hsat : HiddenSaturated Γ Ω)
    (hbc : BC.EvalStmt D Δ.toBC Γ.toBC Ω.toBC (.assign p rv) Out) :
    (∃ Γ' Ω', EvalStmt D Δ Γ Ω n (.assign p rv) (.state .unit Γ' Ω') ∧ Γ'.toBC = Γ.toBC ∧
      Outcome.Sim D Δ Out (.state .unit Γ' Ω') ∧ FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))) ∨
      EvalStmt D Δ Γ Ω n (.assign p rv) .abort := by
  have hchoose : ∀ {Ω_i rv τ Ω_r'},
      BC.EvalRv D Δ.toBC Γ.toBC (Ω_i.toBCWithSymbols id) (rvalueWithSymbols id rv) τ Ω_r' →
      RvalueFnArgsSymbolFree rv →
      Env.SimInvariant D Δ Γ [] Ω_i → HiddenSaturated Γ Ω_i →
      (∀ b ∈ Ω_i.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) →
      (∃ Γ' Ω' v, EvalRv D Δ Γ Ω_i rv v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
        Env.SimInvariant D Δ Γ' [v] Ω' ∧
        Ω'.toBCWithSymbols id = Ω_r' ∧ v.toBCWithSymbols id = τ ∧
        FrameTransport Ω_i.outFrames Ω'.outFrames ∧
        (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
          Read b.2 P (.var name w) →
            w.Frozen (payloadBase Γ₀ Γ.hidden))) ∨ EvalRvAbort D Δ Γ Ω_i rv := by
    intro Ω_i rv τ Ω_r' he hsymrv hi hsi hv
    simp only [Env.toBCWithSymbols_id, rvalueWithSymbols_eq_self] at he
    simpa only [Env.toBCWithSymbols_id, Value.toBCWithSymbols_id] using
      rvalue_sim_framed hf hcs hty he hsymrv hi hv hsi
  have hbc₀ : BC.EvalStmt D Δ.toBC Γ.toBC (Ω.toBCWithSymbols id)
      (statementWithSymbols id (.assign p rv)) Out := by
    simpa only [Env.toBCWithSymbols_id, statementWithSymbols,
      rvalueWithSymbols_eq_self] using hbc
  rcases assign_sim_framed_of_namespace Function.injective_id hchoose hsym hinv hvars hsat hbc₀
    with ⟨Γ', Ω', he, hΓ', hi, hm, hout, hv⟩ | habort
  · exact Or.inl ⟨Γ', Ω', he, hΓ', hi, hout, hv⟩
  · exact Or.inr habort

end BorrowCheck.LLBCA.Call
