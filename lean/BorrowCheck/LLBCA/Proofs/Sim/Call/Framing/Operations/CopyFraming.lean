module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterLandingTransport98
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContextRestoration
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.HeldKits
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.WriteProvenance
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.Stage7Fields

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
  ⟨fun _ hc => .assum hc, fun _ hn => .dead rfl hn⟩

theorem ambient_to_copyContext {Γ₀ Γ : BC.LftCtx} (hf : Γ₀.frozen ⊆ Γ.frozen) :
    BC.Ctx.Le Γ (copyContext Γ₀ Γ hf) :=
  ⟨fun _ hc => .assum hc, fun _ hn => .dead rfl hn⟩

private theorem live_order_transport {Γ₀ Γ : BC.LftCtx}
    (hcs : ∀ c ∈ Γ₀.constraints,
      BC.LftLe Γ (some c.shorter) (some c.longer))
    {a b : Option BC.Lifetime} (h : BC.LftLe Γ₀ a b) :
    ∀ α, a = some α → BC.LftLive Γ₀ α → BC.LftLe Γ a b := by
  induction h with
  | refl he => exact fun _ _ _ => .reflOld he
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
      exact .dead rfl hn
  exact h.withLifetimes
    (fun ht => BC.Ty.AllFrozen.mono (Γ := Γ₀) (fun _ ha => ha) (h.frozen ht))
    (fun hc => by
      obtain ⟨τ, ht, hf⟩ := h.forget hc
      exact ⟨τ, ht, hf.mono hfr⟩)

/-- Select the actual shared-access copy with original opaque-payload
provenance. The existing copy construction runs in `copyContext`, then its
operational derivation and full counted environment return to ambient Γ.
No caller-frame frozen condition is required in the auxiliary context. -/
theorem shared_copy_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {ρ : Path} {v : Value} {τ τ' : BC.Ty}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hw : Env.WellFormedAndLive D Δ Γ Ω)
    (hc : Ω.ClosedCycles) (ha : Ω.BorrowDepAcyclic)
    (hhid : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hvars : ∀ p ∈ Ω.bindings, ∀ {P name w},
      Read p.2 P (.var name w) → w.Frozen Γ₀)
    (hr : EnvRead Ω ρ v) (hv : v.AllValidLifetimes (Env.hctx Γ Ω))
    (hrel : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v τ)
    (hal : BC.Ty.ValidLifetimes Γ τ)
    (hcopy : BC.Copy D Δ.toBC τ τ') :
    ∃ out,
      Copy D Δ (Env.hctx Γ Ω) v out ∧ out.toBC = τ' ∧
      Env.WellFormedAndLive D Δ Γ (Env.consAnon out Ω) ∧
      (∀ p ∈ (Env.consAnon out Ω).bindings, ∀ {P name w},
        Read p.2 P (.var name w) → w.Frozen Γ₀) := by
  let Ξ := copyContext Γ₀ Γ hf
  have hforward : BC.Ctx.Le Γ Ξ := ambient_to_copyContext hf
  have hback : BC.Ctx.Le Ξ Γ := copyContext_to_ambient hf
  have hvarsΞ : ∀ p ∈ Ω.bindings, ∀ {P name w},
      Read p.2 P (.var name w) → w.Frozen Ξ := by
    intro p hp P name w hr
    exact Value.Frozen.mono (Γ := Γ₀) (fun _ h => h) (hvars p hp hr)
  have hliveΞ : ∀ x, BC.LftLive Ξ x → BC.LftLive Γ x := fun x hx => by
    by_contra hn
    cases hforward.2 x hn with
    | dead hdeq hd => cases hdeq; exact hd hx
    | emptyDead hdeq => cases hdeq
  have hhidΞ : ∀ x ∈ Ω.hidden, x ∉ Ξ.live := fun x hx hl => hhid x hx (hliveΞ x hl)
  have hwΞ : Env.WellFormedAndLive D Δ Ξ Ω :=
    wellFormedAndLive_restore hforward hback
      (tyVars_copyContext hf hcs hty) hvarsΞ hhid hw
  have hpayΞ : ∀ w ∈ varPayloads v, w.Frozen Ξ := by
    intro w hw
    obtain ⟨name, P, hrw⟩ := mem_payloads_read v hw
    exact binding_var_frozen_iff.mp hvarsΞ (hr.append hrw)
  obtain ⟨out, hcopied, hto, hpay, hout⟩ :=
    Value.sharedCopy_varFrozen hw.declsWf hwΞ hc ha hhidΞ hr
      (Value.AllValidLifetimes.monoLive (Γ := Env.hctx Γ Ω) (Γ' := Env.hctx Ξ Ω)
        (fun a h => (Env.hctx_live_mem_iff Ξ Ω a).2 ((Env.hctx_live_mem_iff Γ Ω a).1 h)) hv)
      (hrel.mono (Env.hctx_le_mono hforward hhid hhidΞ fun _ _ hl => hl))
      (BC.Ty.ValidLifetimes.monoLive (Γ := Γ) (Γ' := Ξ) (fun _ h => h) hal) hcopy
  have houtVars : ∀ p ∈ (Env.consAnon out Ω).bindings, ∀ {P name w},
      Read p.2 P (.var name w) → w.Frozen Γ₀ :=
    consAnon_var_frozen
      (fun hrd => Value.Frozen.mono (Γ := Ξ) (fun _ h => h)
        (hpay hpayΞ _ (read_var_mem_payloads hrd))) hvars
  have houtVarsΓ : ∀ p ∈ (Env.consAnon out Ω).bindings, ∀ {P name w},
      Read p.2 P (.var name w) → w.Frozen Γ := by
    intro p hp P name w hr
    exact Value.Frozen.mono hf (houtVars p hp hr)
  have houtAmbient : Env.WellFormedAndLive D Δ Γ (Env.consAnon out Ω) :=
    wellFormedAndLive_restore hback hforward
      hw.tyVarsWf houtVarsΓ (by
        intro x hx
        rw [Env.hidden_consAnon, hcopied.hidden_nil, List.nil_append] at hx
        exact hhidΞ x hx) hout
  exact ⟨out, copy_mono (Env.hctx_le_mono hback hhidΞ hhid fun _ _ hl => hl)
    (fun a h => (Env.hctx_live_mem_iff Γ Ω a).2 ((Env.hctx_live_mem_iff Ξ Ω a).1 h)) hcopied,
    hto, houtAmbient, houtVars⟩

/-- Held operand copying selects the original-provenance witness and leaves
the environment literally unchanged, including every caller frame. -/
theorem opCopy_sim_held_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    {p : BC.Place} {τ τ' : BC.Ty} {π : BC.Path}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut τ π)
    (hcopy : BC.Copy D Δ.toBC τ τ') :
    ∃ out,
      EvalOp D Δ Γ (Env.consAnonList held Ω) (.copy p) out (Env.consAnonList held Ω) ∧
      Env.SimInvariant D Δ Γ (out :: held) Ω ∧
      out.toBC = τ' ∧
      (∀ b ∈ (Env.consAnonList (out :: held) Ω).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hp2₀ := hinv.hiddenPinned2
  have hacy₀ := hinv.anchorsAcyclic
  have hf2₀ := hinv.frozenKillSteps2.real
  have hkS := hinv.kitH
  have hhhS := hinv.hiddenWfHeld
  have hloS := hinv.loansLandedOuter
  have hksS := hinv.kitKS_tuD
  have hploS := hinv.promiseLandedOuter
  have hfvaS := hinv.fksViewHidUnprot
  have hrbS := hinv.rbHiddenEq
  have houS := hinv.outerUnexposed
  have hnfS := hinv.outerNFSyn
  have hmbS := hinv.outerMbSyn
  have hupS := hinv.upWf
  have hpin2VS := hinv.curHiddenPinned2V
  have hhpin2VS := hinv.heldHiddenPinned2V
  obtain ⟨⟨hw, hanon, houter, houterA⟩, hc, ha, hhw, hpin, hlinks, hfks, horc, hac⟩ := hinv
  have haccHeld : BC.Env.PlaceProj Γ (Env.consAnonList held Ω).toBC p .immut τ π := by
    simpa using hacc
  obtain ⟨v, π', ρ, hp, hrel, hr, hal⟩ := access_shared_hctx hw hhw ha haccHeld
  have halτ := access_toBC_allLive hw hhw haccHeld
  obtain ⟨out, hcopied, hto, hout, houtVars⟩ :=
    shared_copy_framed hf hcs hty hw hc ha hhw.not_live hvars hr
      hal hrel halτ hcopy
  have hanc7 : ∀ p, p ∈ (Env.consAnonList (out :: held) Ω).anchors ↔
      p ∈ (Env.consAnonList held Ω).anchors := fun p => by
    rw [show Env.consAnonList (out :: held) Ω = Env.consAnon out (Env.consAnonList held Ω)
      from rfl, Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hcopied.hidden_nil,
      List.nil_append]
  have hhid7 : ∀ a, a ∈ (Env.consAnonList (out :: held) Ω).hidden ↔
      a ∈ (Env.consAnonList held Ω).hidden := fun a => by
    simp only [Env.consAnonList, Env.hidden_consAnon, hcopied.hidden_nil, List.nil_append]
  /- The stored landing clauses (round m98I): the push keeps the frames below the current one. The
     old-clause twin of this step (call-argument path, plan item C) is `Env.SimKitP3.shift_tuD` with
     `Env.HeldLoansLanded.push_hardFree`, and `Env.SimKitPL.push_noMB`. -/
  have hlo : Env.LoansLandedOuter D Γ (Env.consAnonList (out :: held) Ω) :=
    hloS.of_shiftEq_m98I (Env.consAnonList_shift_m98I held (out :: held) Ω) hhid7
      fun p hp => (hanc7 p).mpr hp
  have hplo : Env.PromiseLandedOuter D Γ (Env.consAnonList (out :: held) Ω) :=
    hploS.of_shiftEq_m98I (Env.consAnonList_shift_m98I held (out :: held) Ω) hhid7
      fun p hp => (hanc7 p).mpr hp
  have hks : Env.SimKitKS D Δ Γ (out :: held) Ω := hksS.shift_tuD hhid7 hanc7
  -- route (K): the copy reads no mutable borrow and hides nothing
  have hkT : Env.SimKitH D Δ Γ (out :: held) Ω :=
    hkS.pushPlain hcopied.hidden_nil (fun hr => hcopied.noMutOrCyclicBorrow hr rfl)
      (hcopied.phiFoldExists ((Env.phiFoldExists_iff_in.mp hkS.phiFoldExists).envRead hr))
      (fun _ _ _ _ _ _ _ _ hr _ => absurd hr hcopied.noPinnedMutBorrow)
  have houtInv : Env.SimInvariant D Δ Γ (out :: held) Ω := Env.SimInvariant.Base.toSimHO_m98I
    ⟨⟨by simpa [Env.consAnonList] using hout,
      by
        rw [show Env.consAnonList (out :: held) Ω = Env.consAnon out (Env.consAnonList held Ω)
          from rfl]
        simp only [Env.hctx_consAnon_of_hidden_nil hcopied.hidden_nil]
        exact hanon,
      (houter.stored.consAnonList (held' := out :: held) (fun q hq => hq)).toOuterFrozen
        (Env.hctx_frozen_le_of_eq (Env.hctx_consAnon_of_hidden_nil hcopied.hidden_nil)), (houterA.stored.consAnonList (held' := out :: held) (fun q hq => hq)).toStored
        (Env.hctx_frozen_le_of_eq (Env.hctx_consAnon_of_hidden_nil hcopied.hidden_nil))⟩,
      Env.ClosedCycles.consAnon hc hcopied.closedCycles,
      ha.consAnon_noMutOrCyclicBorrow hcopied.noMutOrCyclicBorrow,
      hhw.consAnon hcopied.hidden_nil hcopied.anchorsHidden,
      (Env.selfrefFields_pushCopy hcopied ⟨hpin, hlinks, hfks⟩).1,
      (Env.selfrefFields_pushCopy hcopied ⟨hpin, hlinks, hfks⟩).2.1,
      (Env.selfrefFields_pushCopy hcopied ⟨hpin, hlinks, hfks⟩).2.2,
      horc.consAnonList (held' := out :: held) (fun q hq => hq) (fun a => by
        simp only [Env.consAnonList, Env.hidden_consAnon, hcopied.hidden_nil,
          List.nil_append])
        (by
          rw [show Env.consAnonList (out :: held) Ω = Env.consAnon out (Env.consAnonList held Ω)
            from rfl]
          simp only [Env.hctx_consAnon_of_hidden_nil hcopied.hidden_nil]),
      hac.consAnon hcopied.hidden_nil (hcopied.anchorsContained _),
      Env.VarPayloadsFrozen.mono houtVars hf, hp2₀.stack hhid7 hanc7, hacy₀.stack hanc7,
      Env.FrozenKillSteps2W.ofReal (hf2₀.consAnon_of_noMutBorrow hcopied.hidden_nil
        fun hr => hcopied.noMutOrCyclicBorrow hr rfl),
      hupS.congr (by simp) (fun a ha => (hhid7 a).mpr ha) (fun p hp => (hanc7 p).mp hp)
        (fun x w hb _ hβ => by
          simp only [Env.consAnonList, Env.bindings_consAnon, List.mem_cons] at hb
          rcases hb with hne | hb
          · cases hne
          · exact ⟨x, w, hb, hβ⟩)⟩ hkT (hlo := hlo) (hplo := hplo) (hks := hks)
    (hfva := hfvaS.consAnon_m114D hcopied.hidden_nil
      fun _ _ _ _ _ _ _ hr _ _ => (hcopied.noMutOrCyclicBorrow hr rfl).elim)
    (hou := houS.pushNoHidden_m244B hcopied.hidden_nil)
    (hnf := hnfS.consAnon_m354A)
    /- round m418B: `rb_hidden_eq` (a copy holds no reserved borrow and no hidden lifetime) -/
    (hrb := hrbS.consAnon hcopied.rbEqOn_m418B fun a ha => by
      rw [hcopied.hidden_nil] at ha
      cases ha)
    (hmb := hmbS.consAnon_m367B)
    (hpin2V := hpin2VS.consAnon hcopied.hidden_nil)
    (hhpin2V := hhpin2VS.cons_of_noMutBorrow hhid7 hanc7
      fun _ _ _ _ _ _ _ hr => hcopied.noMutOrCyclicBorrow hr rfl)
    (hhh := hhhS.push (fun a ha => (hhid7 a).mp ha)
      (fun a ha => BC.EnvAccess.not_mem_hidden hhw hacc a
        (BC.Copy.lifetimes_subset hcopy (hto ▸ ha))))
  have hcopiedH : Copy D Δ (Env.hctx Γ (Env.consAnonList held Ω)) v out :=
    copy_mono (Env.hctx_le_hctx Γ _)
      (fun x hx => (Env.hctx_live_iff Γ _ x).mpr
        ((BC.LftCtx.extend_nil_live _ _ x).2 ((Env.hctx_live_mem_iff Γ _ x).mp hx))) hcopied
  have hvv : out.VariantsValid Γ := by
    intro P T n τs vs V hvis hrd
    have hτ := halτ
    rw [BC.Ty.allValidLifetimes_iff_lifetimes] at hτ ⊢
    exact fun a ha => hτ a (BC.Copy.lifetimes_subset hcopy
      (hto ▸ Read.toBC_lifetimes_subset hrd hvis (Value.lifetimes_variants_set_none_subset_toBC ha)))
  exact ⟨out, .copy rfl hp hcopiedH rfl hvv,
    houtInv, hto, houtVars⟩

/-- The actual body-context constructor supplies both contextual inputs to
framed copying, for arbitrary source context, substitution and held values. -/
theorem opCopy_sim_held_liftContext {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Ξ : BC.LftCtx} {σ : Lifetime → Lifetime} {held : List Value} {Ω : Env}
    {p : BC.Place} {τ τ' : BC.Ty} {π : BC.Path}
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hinv : Env.SimInvariant D Δ (liftContext Γ₀ Ξ σ) held Ω)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hacc : BC.Env.PlaceProj (liftContext Γ₀ Ξ σ) Ω.toBC p .immut τ π)
    (hcopy : BC.Copy D Δ.toBC τ τ') :
    ∃ out,
      EvalOp D Δ (liftContext Γ₀ Ξ σ) (Env.consAnonList held Ω)
        (.copy p) out (Env.consAnonList held Ω) ∧
      Env.SimInvariant D Δ (liftContext Γ₀ Ξ σ) (out :: held) Ω ∧
      out.toBC = τ' ∧
      (∀ b ∈ (Env.consAnonList (out :: held) Ω).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) :=
  opCopy_sim_held_framed
    (fun _ hf => liftContext_caller_frozen Γ₀ Ξ σ (Γ₀.frozenLive hf))
    (fun _ hc => liftContext_caller_constraint hc) hty hinv hvars hacc hcopy

end BorrowCheck.LLBCA.Call

end
