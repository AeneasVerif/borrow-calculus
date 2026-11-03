module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContextRestoration
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A proof-local context for selecting copies. Runtime liveness and ordering
are unchanged; opaque payloads are checked against the original frozen set. -/
def copyContext (Γ₀ Γ : BC.LftCtx) (hf : Γ₀.frozen ⊆ Γ.frozen) : BC.LftCtx where
  live := Γ.live
  frozen := Γ₀.frozen
  constraints := Γ.constraints
  frozenLive := fun _ ha => Γ.frozenLive (hf ha)
  liveValid := Γ.liveValid

theorem copyContext_to_ambient {Γ₀ Γ : BC.LftCtx} (hf : Γ₀.frozen ⊆ Γ.frozen) :
    BC.Ctx.Le (copyContext Γ₀ Γ hf) Γ :=
  ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩

theorem ambient_to_copyContext {Γ₀ Γ : BC.LftCtx} (hf : Γ₀.frozen ⊆ Γ.frozen) :
    BC.Ctx.Le Γ (copyContext Γ₀ Γ hf) :=
  ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩

private theorem live_order_transport {Γ₀ Γ : BC.LftCtx}
    (hcs : ∀ c ∈ Γ₀.constraints,
      BC.LftLe Γ (some c.shorter) (some c.longer))
    {a b : Option BC.Lifetime} (h : BC.LftLe Γ₀ a b) :
    ∀ α, a = some α → BC.LftLive Γ₀ α → BC.LftLe Γ a b := by
  induction h with
  | refl he => exact fun _ _ _ => .refl he
  | assum hc => exact fun _ _ _ => hcs _ hc
  | trans h₁ h₂ ih₁ ih₂ =>
      intro α he hl
      obtain ⟨β, he', hl'⟩ := h₁.live_right α he hl
      exact .trans (ih₁ α he hl) (ih₂ β he' hl')
  | deadLe hd =>
      intro α he hl
      subst_vars
      exact (hd.not_live hl).elim

theorem tyVars_copyContext {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (h : TyVarCtx.WellFormed D Δ Γ₀) :
    TyVarCtx.WellFormed D Δ (copyContext Γ₀ Γ hf) := by
  have hfr : BC.Ctx.Le Γ₀.frozenOnly (copyContext Γ₀ Γ hf).frozenOnly := by
    constructor
    · intro c hc
      obtain ⟨hs, hl, ho⟩ := BC.LftCtx.mem_constraints_frozenOnly.mp hc
      exact .assum (BC.LftCtx.mem_constraints_frozenOnly.mpr
        ⟨hs, hl, (ambient_to_copyContext hf).lftLe
          (live_order_transport hcs ho _ rfl (Γ₀.frozenLive hs))⟩)
    · intro α hn
      exact .mem hn
  exact h.withLifetimes
    (fun ht => BC.Value.AllFrozen.mono (Γ := Γ₀) (fun _ ha => ha) (h.frozen ht))
    (fun hc => by
      obtain ⟨τ, ht, hf⟩ := h.forget hc
      exact ⟨τ, ht, hf.mono hfr⟩)

/-- Copy depends on semantic lifetime order, not on the frozen-set field. -/
theorem copy_mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {v v' : Value} (hΓ : BC.Ctx.Le Γ Γ') (hlive : Γ.live ⊆ Γ'.live)
    (h : Copy D Δ Γ v v') :
    Copy D Δ Γ' v v' := by
  induction h with
  | lit hs ht => exact .lit hs ht
  | literalValue hs ht htags => exact .literalValue hs ht htags
  | symbolicElim hs ht hc ih => exact .symbolicElim hs ht ih
  | ifThenElseSkip hs hc ih => exact .ifThenElseSkip hs ih
  | ifThenElse hs ht hc hcompat hvalid ih =>
      exact .ifThenElse hs ht ih hcompat
        (BC.Value.AllValidLifetimes.monoLive hlive hvalid)
  | var hs ht hc h ih => exact .var hs ht hc ih
  | shrBorrow hs ht hsub hle => exact .shrBorrow hs ht (hsub.mono hΓ) (hΓ.lftLe hle)
  | tuple hs ht hl h ih => exact .tuple hs ht hl ih
  | adt hs ht hl h hnil hd hshape hlenτ hcompat hfold ih =>
      refine .adt hs ht hl ih hnil hd hshape hlenτ hcompat fun hc => ?_
      obtain ⟨αs', hαs', hlenα, hn, hex, hvalid, hfields⟩ := hfold hc
      exact ⟨αs', hαs', hlenα, hn, hex, BC.Value.AllValidLifetimes.monoLive hlive hvalid,
        fun τf hτf k hk hk' => HasType.mono hΓ (hfields τf hτf k hk hk')⟩
  | shrLoan hs h ih => exact .shrLoan hs ih
  | virtualMutLoanSkip hs h ih => exact .virtualMutLoanSkip hs ih
  | fakeMutLoanSkip hs h ih => exact .fakeMutLoanSkip hs ih
  | botSkip hs h ih => exact .botSkip hs ih
  | activatedResBorrowSkip hs h ih => exact .activatedResBorrowSkip hs ih
  | activatedResLoanSkip hs h ih => exact .activatedResLoanSkip hs ih
  | fnPtr hs ht hshape hsub hvalid =>
      exact .fnPtr hs ht hshape (hsub.mono hΓ) (BC.Value.AllValidLifetimes.monoLive hlive hvalid)

/-- Select the actual shared-access copy with original opaque-payload
provenance. The existing copy construction runs in `copyContext`, then its
operational derivation and full counted environment return to ambient Γ.
No caller-frame frozen condition is required in the auxiliary context. -/
theorem shared_copy_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : LftCtx} {Ω : Env} {ρ : Path} {v : Value} {τ τ' : BC.Value}
    (hf : Γ₀.frozen ⊆ Γ.frozen) (hfh : Γ₀.hiddenFrozen.frozen ⊆ Γ.hiddenFrozen.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hw : Env.WellFormedAndLive D Δ Γ Ω)
    (hc : Ω.ClosedCycles) (ha : Ω.BorrowDepAcyclic)
    (hvars : ∀ p ∈ Ω.bindings, ∀ {P name w},
      Read p.2 P (.var name w) → w.Frozen Γ₀)
    (hU : ∀ {b : Binder} {v : Value}, (b, v) ∈ Ω.bindings → v.ListsUnconstrained Γ.toLftCtx)
    (hr : EnvRead Ω ρ v)
    (hrel : SharedSubtypeVT D Δ Γ v τ)
    (hal : BC.Value.AllValidLifetimes Γ τ)
    (hcopy : BC.Copy D Δ.toBC τ τ') :
    ∃ out,
      Copy D Δ Γ v out ∧ out.toBC = τ' ∧
      Env.WellFormedAndLive D Δ Γ (Env.consAnon out Ω) ∧
      (∀ p ∈ (Env.consAnon out Ω).bindings, ∀ {P name w},
        Read p.2 P (.var name w) → w.Frozen Γ₀) := by
  let Ξ : LftCtx := { toLftCtx := copyContext Γ₀ Γ hf, hidden := Γ₀.hidden }
  have hforward : BC.Ctx.Le Γ Ξ := ambient_to_copyContext hf
  have hback : BC.Ctx.Le Ξ Γ := copyContext_to_ambient hf
  have hvarsΞ : ∀ p ∈ Ω.bindings, ∀ {P name w},
      Read p.2 P (.var name w) → w.Frozen Ξ := by
    intro p hp P name w hr
    exact Value.Frozen.mono (Γ := Γ₀) (fun _ h => h) (fun _ h => h) (hvars p hp hr)
  have hwΞ : Env.WellFormedAndLive D Δ Ξ Ω :=
    wellFormedAndLive_restore hforward hback
      (tyVars_copyContext hf hcs hty) hvarsΞ (fun hm => Or.inr (hU hm)) hw
  obtain ⟨out, hcopied, hto, hout⟩ :=
    Value.sharedCopy hw.declsWf hwΞ hc ha hr
      (hwΞ.allLive_of_envRead hr) (hrel.mono hforward)
      (BC.Value.AllValidLifetimes.monoLive (Γ := Γ) (Γ' := Ξ) (fun _ h => h) hal) hcopy
  have houtVars : ∀ p ∈ (Env.consAnon out Ω).bindings, ∀ {P name w},
      Read p.2 P (.var name w) → w.Frozen Γ₀ := by
    intro p hp P name w hr
    exact Value.Frozen.mono (Γ := Ξ) (fun _ h => h) (fun _ h => h)
      (var_payload_frozen_of_wf (hout.bindingsWf p hp) hr (hD := hw.declsWf))
  have houtVarsΓ : ∀ p ∈ (Env.consAnon out Ω).bindings, ∀ {P name w},
      Read p.2 P (.var name w) → w.Frozen Γ := by
    intro p hp P name w hr
    exact Value.FrozenIn.mono hfh (houtVars p hp hr)
  have houtU : out.ListsUnconstrained Γ.toLftCtx := by
    intro x hx
    obtain ⟨S, T, n, c, a, t, u, ηs, p, hS, hm⟩ := Value.mem_hiddenLists.mp hx
    rw [hcopied.nilLists S T n c a t u ηs p hS] at hm
    exact absurd hm List.not_mem_nil
  have houtAmbient : Env.WellFormedAndLive D Δ Γ (Env.consAnon out Ω) :=
    wellFormedAndLive_restore hback hforward
      hw.tyVarsWf houtVarsΓ (fun {b w} hm => by
        simp only [Env.bindings_consAnon, List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨-, rfl⟩ | hm
        · exact Or.inr houtU
        · exact Or.inr (hU hm)) hout
  exact ⟨out, copy_mono hback (fun _ ha => ha) hcopied, hto, houtAmbient, houtVars⟩

/-- Held operand copying selects the original-provenance witness and leaves
the environment literally unchanged, including every caller frame. -/
theorem opCopy_sim_held_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : LftCtx} {held : List Value} {Ω : Env}
    {p : BC.Place} {τ τ' : BC.Value} {π : BC.Path}
    (hf : Γ₀.frozen ⊆ Γ.frozen) (hfh : Γ₀.hiddenFrozen.frozen ⊆ Γ.hiddenFrozen.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π)
    (hcopy : BC.Copy D Δ.toBC τ τ') :
    ∃ out,
      EvalOp D Δ Γ (Env.consAnonList held Ω) (.copy p) out (Env.consAnonList held Ω) ∧
      Env.SimInvariant D Δ Γ (out :: held) Ω ∧
      out.toBC = τ' ∧
      (∀ b ∈ (Env.consAnonList (out :: held) Ω).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨⟨hw, hanon, hview, hkept, hhid⟩, hc, ha⟩ := hinv
  have haccHeld : BC.EnvAccess Γ (Env.consAnonList held Ω).toBC p .immut τ π := by
    simpa using hacc
  obtain ⟨v, π', ρ, hp, hrel, hr, hal⟩ := access_shared hw ha haccHeld
  have halτ := access_toBC_allLive hw haccHeld
  obtain ⟨out, hcopied, hto, hout, houtVars⟩ :=
    shared_copy_framed hf hfh hcs hty hw hc ha hvars
      (fun hm => hhid.listsUnconstrained_of_mem hm) hr hrel halτ hcopy
  have houtInv : Env.SimInvariant D Δ Γ (out :: held) Ω :=
    ⟨⟨by simpa [Env.consAnonList] using hout, hanon,
        hview.consHeld out (by rw [hcopied.nilLists.hiddenLists_eq]; exact Finset.empty_subset _),
        hkept.consHeld out (by rw [hcopied.nilLists.hiddenLists_eq]; exact Finset.empty_subset _),
        by simpa [Env.consAnonList] using hhid.consAnon_nilLists hcopied.nilLists⟩,
      Env.ClosedCycles.consAnon hc hcopied.closedCycles,
      ha.consAnon_noMutOrCyclicBorrow hcopied.noMutOrCyclicBorrow⟩
  exact ⟨out, .copy rfl hp hcopied rfl,
    houtInv, hto, houtVars⟩

/-- The actual body-context constructor supplies both contextual inputs to
framed copying, for arbitrary source context, substitution and held values. -/
theorem opCopy_sim_held_liftContext {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : LftCtx} {Ξ : BC.LftCtx} {σ : Lifetime → Lifetime} {held : List Value} {Ω : Env}
    {p : BC.Place} {τ τ' : BC.Value} {π : BC.Path}
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hinv : Env.SimInvariant D Δ (Γ₀.lift Ξ σ) held Ω)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hacc : BC.EnvAccess (Γ₀.lift Ξ σ) Ω.toBC p .immut τ π)
    (hcopy : BC.Copy D Δ.toBC τ τ') :
    ∃ out,
      EvalOp D Δ (Γ₀.lift Ξ σ) (Env.consAnonList held Ω)
        (.copy p) out (Env.consAnonList held Ω) ∧
      Env.SimInvariant D Δ (Γ₀.lift Ξ σ) (out :: held) Ω ∧
      out.toBC = τ' ∧
      (∀ b ∈ (Env.consAnonList (out :: held) Ω).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) :=
  opCopy_sim_held_framed
    (fun _ hf => Finset.mem_union_left _ (Finset.mem_union_right _ hf))
    (Finset.union_subset_union
      (fun _ hf => Finset.mem_union_left _ (Finset.mem_union_right _ hf)) subset_rfl)
    (fun _ hc => .assum (LftCtx.lift_caller_constraint hc)) hty hinv hvars hacc hcopy

end BorrowCheck.LLBCA.Call

end
