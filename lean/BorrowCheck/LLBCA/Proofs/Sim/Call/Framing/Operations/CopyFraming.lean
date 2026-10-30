module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContextRestoration
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A proof-local context for selecting copies. Runtime liveness, ordering and
hidden lifetimes are unchanged; opaque payloads are checked against the original
frozen set. -/
def copyContext (Γ₀ : BC.LftCtx) (Γ : LftCtx) (hf : Γ₀.frozen ⊆ Γ.frozen) : LftCtx where
  live := Γ.live
  frozen := Γ₀.frozen
  constraints := Γ.constraints
  frozenLive := fun _ ha => Γ.frozenLive (hf ha)
  liveValid := Γ.liveValid
  hidden := Γ.hidden
  hiddenLive := Γ.hiddenLive
  hiddenFrozen := by
    apply Finset.eq_empty_of_forall_notMem
    intro α hα
    obtain ⟨hh, hfr⟩ := Finset.mem_inter.mp hα
    have h := Finset.mem_inter.mpr ⟨hh, hf hfr⟩
    rw [Γ.hiddenFrozen] at h
    exact Finset.notMem_empty _ h
  hiddenConstraints := Γ.hiddenConstraints

theorem copyContext_to_ambient {Γ₀ : BC.LftCtx} {Γ : LftCtx} (hf : Γ₀.frozen ⊆ Γ.frozen) :
    BC.Ctx.Le (copyContext Γ₀ Γ hf) Γ :=
  ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩

theorem ambient_to_copyContext {Γ₀ : BC.LftCtx} {Γ : LftCtx} (hf : Γ₀.frozen ⊆ Γ.frozen) :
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
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} (hf : Γ₀.frozen ⊆ Γ.frozen)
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

/-- Copy depends on semantic lifetime order, not on the frozen-set field (for a
    well-formed copied value). -/
theorem copy_mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {v v' : Value} (hD : D.WellFormed) (hΓ : BC.Ctx.Le Γ Γ') (hlive : Γ.live ⊆ Γ'.live)
    (hwf : ∃ Γ₀ Α₀ ad, v.WellFormed D Δ Γ₀ Α₀ ad)
    (h : Copy D Δ Γ v v') :
    Copy D Δ Γ' v v' := by
  revert hwf
  induction h with
  | lit hs ht =>
      intro _
      exact .lit hs ht
  | literalValue hs ht htags =>
      intro _
      exact .literalValue hs ht htags
  | symbolicElim hs ht hc ih =>
      intro _
      exact .symbolicElim hs ht (ih ⟨Γ, ∅, false, trivial⟩)
  | ifThenElseSkip hs hc ih =>
      intro hwf
      obtain ⟨_, _, _, hw⟩ := hwf
      subst hs
      exact .ifThenElseSkip rfl (ih ⟨_, _, _, hw.1⟩)
  | ifThenElse hs ht hc hcompat hvalid ih =>
      intro hwf
      obtain ⟨_, _, _, hw⟩ := hwf
      subst hs
      exact .ifThenElse rfl ht (ih ⟨_, _, _, hw.1⟩) hcompat
        (BC.Value.AllValidLifetimes.monoLive hlive hvalid)
  | var hs ht hc h ih =>
      intro hwf
      obtain ⟨_, _, _, hw⟩ := hwf
      subst hs
      obtain ⟨_, _, hin, _⟩ := hw
      exact .var rfl ht hc (ih ⟨_, _, _, hin⟩)
  | shrBorrow hs ht hm hsub hle =>
      intro hwf
      obtain ⟨_, _, _, hw⟩ := hwf
      subst hs
      exact .shrBorrow rfl ht hm
        (hsub.mono_ext hD hΓ (BC.Value.WellFormed.shrBorrow_iff.mpr ⟨hw.2.2.1, by simp⟩))
        (hΓ.lftLe hle)
  | tuple hs ht hl h ih =>
      intro hwf
      obtain ⟨_, _, _, hw⟩ := hwf
      subst hs
      exact .tuple rfl ht hl (fun i hi => ih i hi ⟨_, _, _, Values.WellFormed.get hw i hi⟩)
  | shrLoan hs h ih =>
      intro hwf
      obtain ⟨_, _, _, hw⟩ := hwf
      subst hs
      exact .shrLoan rfl (ih ⟨_, _, _, hw.2⟩)
  | virtualMutLoanSkip hs h ih =>
      intro hwf
      obtain ⟨_, _, _, hw⟩ := hwf
      subst hs
      exact .virtualMutLoanSkip rfl (ih ⟨_, _, _, hw.1⟩)
  | fakeMutLoanSkip hs h ih =>
      intro hwf
      obtain ⟨_, _, _, hw⟩ := hwf
      subst hs
      exact .fakeMutLoanSkip rfl (ih ⟨_, _, _, hw⟩)
  | botSkip hs h ih =>
      intro hwf
      obtain ⟨_, _, _, hw⟩ := hwf
      subst hs
      exact .botSkip rfl (ih ⟨_, _, _, hw.2.2.1⟩)
  | activatedResBorrowSkip hs h ih =>
      intro hwf
      obtain ⟨_, _, _, hw⟩ := hwf
      subst hs
      exact .activatedResBorrowSkip rfl (ih ⟨_, _, _, hw.2.1⟩)
  | activatedResLoanSkip hs h ih =>
      intro hwf
      obtain ⟨_, _, _, hw⟩ := hwf
      subst hs
      exact .activatedResLoanSkip rfl (ih ⟨_, _, _, hw.2.2.1⟩)
  | ghost hs hs' h ih =>
      intro hwf
      obtain ⟨_, _, _, hw⟩ := hwf
      subst hs hs'
      exact .ghost rfl rfl (ih ⟨_, _, _, hw⟩)
  | fnPtr hs ht hshape hsub hvalid =>
      intro hwf
      obtain ⟨_, _, _, hw⟩ := hwf
      subst hs
      exact .fnPtr rfl ht hshape (hsub.mono_ext hD hΓ hw.fnPtr_pin_wf)
        (BC.Value.AllValidLifetimes.monoLive hlive hvalid)

/-- Select the actual shared-access copy with original opaque-payload
provenance. The existing copy construction runs in `copyContext`, then its
operational derivation and full counted environment return to ambient Γ.
No caller-frame frozen condition is required in the auxiliary context. -/
theorem shared_copy_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω : Env} {ρ : Path} {m : BC.ExtSubtypeMode}
    {v : Value} {τ τ' : BC.Value}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hw : Env.WellFormedAndLive D Δ Γ Ω)
    (hc : Ω.ClosedCycles) (ha : Ω.BorrowDepAcyclic) (hsatL : Env.LoansHiddenSat Γ Ω)
    (hvars : ∀ p ∈ Ω.bindings, ∀ {P name w},
      Read p.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hr : EnvRead Ω ρ v) (hm : ExtModeLive Γ m)
    (hrel : SharedSubtypeVT D Δ Γ m v τ)
    (hal : BC.Value.AllValidLifetimes Γ τ)
    (hcopy : BC.Copy Δ.toBC τ τ') :
    ∃ out,
      Copy D Δ Γ v out ∧ out.toBC = τ' ∧
      Env.WellFormedAndLive D Δ Γ (Env.consAnon out Ω) ∧
      (∀ p ∈ (Env.consAnon out Ω).bindings, ∀ {P name w},
        Read p.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) := by
  let Ξ := copyContext Γ₀ Γ hf
  have hforward : BC.Ctx.Le Γ Ξ := ambient_to_copyContext hf
  have hback : BC.Ctx.Le Ξ Γ := copyContext_to_ambient hf
  have hvarsΞ : ∀ p ∈ Ω.bindings, ∀ {P name w},
      Read p.2 P (.var name w) → w.FrozenValue Ξ := by
    intro p hp P name w hr
    exact Value.Frozen.mono (Γ := payloadBase Γ₀ Γ.hidden) (fun _ h => h) (hvars p hp hr)
  have hwΞ : Env.WellFormedAndLive D Δ Ξ Ω :=
    wellFormedAndLive_restore hforward hback rfl
      (tyVars_copyContext hf hcs hty) hvarsΞ hw
  obtain ⟨out, hcopied, hto, hout⟩ :=
    Value.sharedCopy hw.declsWf ⟨hm.1, fun ρ he hd => hm.2 ρ he (hback.lftDead hd)⟩ hwΞ hc ha
      (hsatL.equiv hforward hback rfl) hr
      (hwΞ.allLive_of_envRead hr)
      (hrel.equiv hforward hback)
      (BC.Value.AllValidLifetimes.monoLive (Γ := Γ) (Γ' := Ξ) (fun _ h => h) hal) hcopy
  have houtVars : ∀ p ∈ (Env.consAnon out Ω).bindings, ∀ {P name w},
      Read p.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden) := by
    -- `copyContext` has the frozen lifetimes of `Γ₀` and the hidden lifetimes of `Γ`
    intro p hp P name w hr
    exact Value.Frozen.mono (Γ := Ξ.hiddenAsFrozen) (fun _ h => h)
      (var_payload_frozen_of_wf (hout.bindingsWf p hp) hr hout.declsWf)
  have houtVarsΓ : ∀ p ∈ (Env.consAnon out Ω).bindings, ∀ {P name w},
      Read p.2 P (.var name w) → w.FrozenValue Γ := by
    intro p hp P name w hr
    exact (houtVars p hp hr).payloadBase_frozenValue hf
  have houtAmbient : Env.WellFormedAndLive D Δ Γ (Env.consAnon out Ω) :=
    wellFormedAndLive_restore hback hforward rfl
      hw.tyVarsWf houtVarsΓ hout
  exact ⟨out, copy_mono hw.declsWf hback (fun _ ha => ha)
    ⟨_, _, _, (hw.wellFormed_of_envRead hr).choose_spec⟩ hcopied, hto, houtAmbient, houtVars⟩

/-- Held operand copying selects the original-provenance witness and leaves
the environment literally unchanged, including every caller frame. -/
theorem opCopy_sim_held_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {held : List Value} {Ω : Env}
    {p : BC.Place} {τ τ' : BC.Value} {π : BC.Path}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hsat : HiddenSaturated Γ (Env.consAnonList held Ω))
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π)
    (hcopy : BC.Copy Δ.toBC τ τ') :
    ∃ out,
      EvalOp D Δ Γ (Env.consAnonList held Ω) (.copy p) out (Env.consAnonList held Ω) ∧
      Env.SimInvariant D Δ Γ (out :: held) Ω ∧
      out.toBC = τ' ∧
      (∀ b ∈ (Env.consAnonList (out :: held) Ω).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) := by
  obtain ⟨⟨hw, hanon, houter⟩, hc, ha, hhwf, hhcv, hcsc⟩ := hinv
  have haccHeld : BC.EnvAccess Γ (Env.consAnonList held Ω).toBC p .immut τ π := by
    simpa using hacc
  obtain ⟨v₀, π'₀, ρ₀, hp₀, ⟨m, hm, hrel₀, -⟩, hr₀, hal₀⟩ := access_shared hw (hsat.loansHiddenSat hhwf.2.1.2.2) hhwf.2.2.1 ha haccHeld
  obtain ⟨v, π', ρ, hp, hrel, hr, hal, hng⟩ := shared_place_peelGhost hp₀ hrel₀ hr₀ hal₀
  have halτ := access_toBC_allLive hw haccHeld
  obtain ⟨out, hcopied, hto, hout, houtVars⟩ :=
    shared_copy_framed hf hcs hty hw hc ha (hsat.loansHiddenSat hhwf.2.1.2.2) hvars hr hm hrel
      halτ hcopy
  have hhwfOut : HiddenWf D Γ (Env.consAnon out (Env.consAnonList held Ω)) :=
    HiddenWf.consAnon hcopied.noAdt
      (hcopied.hiddenOf_subset.trans ((hr.hiddenOf_subset).trans hhwf.2.1.2.2))
      (Value.HiddenRBs.of_not_read hcopied.noResBorrow) hcopied.noViewHolder hhwf
  -- The premise `shc_closed(Γ, (_ ↦ v', Ω))` of Op-Copy: the copy holds no shared loan, so the
  -- saturation of `Γ` carries over to the extended environment, where it implies the closure.
  have hshcCopy : ShcClosed Γ (Env.consAnon out (Env.consAnonList held Ω)) :=
    ShcClosed.of_saturated hout.toWellFormed.sharedBorrowsBelowLoans hhwfOut.2.1.2.2
      (hsat.of_sharedLoansIn (Env.SharedLoansIn.consAnon _
        (fun _ _ _ _ _ hr => hcopied.noShrLoan hr)
        (fun _ _ _ _ _ _ _ _ _ hr => hcopied.noCyclic _ _ hr True.intro)
        (fun _ _ _ _ _ _ _ _ _ hr => hcopied.noCyclic _ _ hr True.intro)))
  have houtInv : Env.SimInvariant D Δ Γ (out :: held) Ω := by
    refine ⟨⟨by simpa [Env.consAnonList] using hout, hanon, houter⟩,
      Env.ClosedCycles.consAnon hc hcopied.closedCycles,
      ha.consAnon_noMutOrCyclicBorrow hcopied.noMutOrCyclicBorrow, ?_, hhcv.consAnon out,
      hcsc.consAnon hcopied.noCyclic, hshcCopy⟩
    simpa [Env.consAnonList] using hhwfOut
  exact ⟨out, .copy rfl hp (by rw [Value.unghost_of_not_ghost hng]; exact hcopied) hshcCopy rfl,
    houtInv, hto, houtVars⟩

end BorrowCheck.LLBCA.Call

end
