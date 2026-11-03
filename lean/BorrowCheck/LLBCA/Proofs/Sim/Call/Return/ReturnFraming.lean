module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Pop
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContextRestoration

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem popFrame_outFrames (Ω : Env) :
    Ω.popFrame.outFrames = Ω.outFrames.outFrames := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v => exact ih

theorem popFrame_var_frozen_held {Γ₀ : LftCtx} {held : List Value} {Ω : Env}
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∀ b ∈ (Env.consAnonList held Ω.popFrame).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀ := by
  have he : (Env.consAnonList held Ω.popFrame).bindings.map Prod.snd =
      (Env.consAnonList held Ω).bindings.map Prod.snd := by
    simpa [Env.bindings_consAnonList, List.map_map] using
      congrArg (fun vs => held ++ vs) (popFrame_values Ω)
  intro p hp P name w hr
  have hm : p.2 ∈ (Env.consAnonList held Ω).bindings.map Prod.snd := by
    rw [← he]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hval⟩ := List.mem_map.mp hm
  rw [← hval] at hr
  exact hvars q hq hr

/-- Restoring the caller's invariant at a context `Γ` after a call, given the frozen
provenance of the opaque payloads and the frozen outer frames directly at `Γ`.
The caller may resume in a context other than its own (`Γ ◁ Γ_b`). -/
theorem restore_call_return_framed_of
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γ_b : LftCtx}
    {held : List Value} {saved Ω_r : Env}
    (hΓ : Γ_b.Le Γ.freeze)
    (hcon : ∀ c ∈ Γ.constraints, BC.LftLe Γ_b (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω_r).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hvΓ : ∀ b ∈ (Env.consAnonList held Ω_r.popFrame).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ)
    (hframe : FrameTransport saved Ω_r.outFrames)
    (ho : Env.OuterFramesFrozen Γ Ω_r.popFrame)
    (hinv : Env.SimInvariant D Δ Γ_b held Ω_r)
    (hd : ∀ p ∈ Ω_r.curFrame.bindings, Forgettable D Δ Γ_b ∅ false p.2)
    (hhid : Env.HiddenWf Γ (Env.consAnonList held Ω_r.popFrame)) :
    Env.SimInvariant D Δ Γ held Ω_r.popFrame ∧
      Ω_r.popFrame.toBC = saved.toBC ∧
      FrameTransport saved.outFrames Ω_r.popFrame.outFrames ∧
      (∀ b ∈ (Env.consAnonList held Ω_r.popFrame).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hi := popFrame_invariant_held hinv hd
  have hv := popFrame_var_frozen_held hvars
  have hi' := return_restore_held hΓ hcon hty hvΓ ho hhid hi
  refine ⟨hi', (popFrame_image Ω_r).trans hframe.toBC_eq, ?_, hv⟩
  rw [popFrame_outFrames]
  exact hframe.outFrames

/-- The constructed caller transport supplies the exact popped image and
original older-frame validity. Restore the unchanged full caller invariant
while retaining every held result and its already-counted dependency graph. -/
theorem restore_call_return_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γ_b : LftCtx}
    {held : List Value} {saved Ω_r : Env}
    (hΓ : Γ_b.Le Γ.freeze)
    (hcon : ∀ c ∈ Γ.constraints, BC.LftLe Γ_b (some c.shorter) (some c.longer))
    (hf : Γ₀.hiddenFrozen.frozen ⊆ Γ.hiddenFrozen.frozen)
    (hty : TyVarCtx.WellFormed D Δ Γ)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω_r).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hframe : FrameTransport saved Ω_r.outFrames)
    (houter : Env.OuterFramesFrozen Γ saved)
    (hinv : Env.SimInvariant D Δ Γ_b held Ω_r)
    (hd : ∀ p ∈ Ω_r.curFrame.bindings, Forgettable D Δ Γ_b ∅ false p.2)
    (hhid : Env.HiddenWf Γ (Env.consAnonList held Ω_r.popFrame)) :
    Env.SimInvariant D Δ Γ held Ω_r.popFrame ∧
      Ω_r.popFrame.toBC = saved.toBC ∧
      FrameTransport saved.outFrames Ω_r.popFrame.outFrames ∧
      (∀ b ∈ (Env.consAnonList held Ω_r.popFrame).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  refine restore_call_return_framed_of hΓ hcon hty hvars ?_ hframe ?_ hinv hd hhid
  · intro b hb P name w hr
    exact Value.FrozenIn.mono hf (popFrame_var_frozen_held hvars b hb hr)
  · unfold Env.OuterFramesFrozen
    rw [popFrame_outFrames]
    exact hframe.outerFramesFrozen houter

end BorrowCheck.LLBCA.Call
