module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.HiddenFrameTransport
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

theorem popFrame_var_frozen_held {Γ₀ : BC.LftCtx} {held : List Value} {Ω : Env}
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

/-- The constructed caller transport supplies the exact popped image and
original older-frame validity. Restore the unchanged full caller invariant
while retaining every held result and its already-counted dependency graph. -/
theorem restore_call_return_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ Γ_b : LftCtx}
    {held : List Value} {saved Ω_r : Env}
    (hΓ : Γ_b.Le Γ.freeze)
    (hcon : ∀ c ∈ Γ.constraints, BC.LftLe Γ_b (some c.shorter) (some c.longer))
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hty : TyVarCtx.WellFormed D Δ Γ)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω_r).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hframe : FrameTransport saved Ω_r.outFrames)
    (houter : Env.OuterFramesFrozen Γ saved)
    (hinv : Env.SimInvariant D Δ Γ_b held Ω_r)
    (hd : ∀ p ∈ Ω_r.curFrame.bindings, Forgettable₀ D Δ (.ext Γ_b) ∅ false p.2) :
    Env.SimInvariant D Δ Γ held Ω_r.popFrame ∧
      Ω_r.popFrame.toBC = saved.toBC ∧
      FrameTransport saved.outFrames Ω_r.popFrame.outFrames ∧
      (∀ b ∈ (Env.consAnonList held Ω_r.popFrame).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hi := popFrame_invariant_held hinv hd
  have hv := popFrame_var_frozen_held hvars
  have hvΓ : ∀ b ∈ (Env.consAnonList held Ω_r.popFrame).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.FrozenValue Γ := by
    intro b hb P name w hr
    exact Value.Frozen.mono (fun _ h => Finset.mem_union_left _ (hf h)) (hv b hb hr)
  have ho : Env.OuterFramesFrozen Γ Ω_r.popFrame := by
    unfold Env.OuterFramesFrozen
    rw [popFrame_outFrames]
    exact hframe.outerFramesFrozen houter
  have hi' := return_restore_held hΓ hcon hty hvΓ ho hi
  refine ⟨hi', (popFrame_image Ω_r).trans hframe.toBC_eq, ?_, hv⟩
  rw [popFrame_outFrames]
  exact hframe.outFrames

/-- `with_hidden(Γ, Γ_b)` exists, and BC sees the caller context `toBC(Γ)` in it, when the
    callee kept every lifetime BC sees in the caller frozen (so none of them became
    hidden). -/
theorem LftCtx.withHidden_exists {Γ Γ_b : LftCtx}
    (hfr : Γ.toBC.live ⊆ Γ_b.frozen) :
    ∃ Γ_r : LftCtx, Γ_r.IsWithHidden Γ Γ_b ∧ Γ_r.toBC = Γ.toBC := by
  have hnh : ∀ α ∈ Γ.toBC.live, α ∉ Γ_b.hidden := by
    intro α hα hh
    have hm := Finset.mem_inter.mpr ⟨hh, hfr hα⟩
    rw [Γ_b.hiddenFrozen] at hm
    exact Finset.notMem_empty _ hm
  have hfl : Γ.frozen ⊆ Γ.toBC.live := Γ.toBC.frozenLive
  let L := (Γ.live \ Γ.hidden) ∪ Γ_b.hidden
  let C := Γ.toBC.constraints ∪ Γ_b.hconstraints.filter (fun c => c.shorter ∈ L)
  have hCv : ∀ c ∈ C, c.shorter ∈ L ∧ c.longer ∈ L := by
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact ⟨Finset.mem_union_left _ (Γ.toBC.liveValid c hc).1,
        Finset.mem_union_left _ (Γ.toBC.liveValid c hc).2⟩
    · obtain ⟨hc, hs⟩ := Finset.mem_filter.mp hc
      exact ⟨hs, Finset.mem_union_right _ (Finset.mem_filter.mp hc).2⟩
  let Γ_r : LftCtx :=
    { live := L
      frozen := Γ.frozen
      constraints := C
      frozenLive := fun _ hα => Finset.mem_union_left _ (hfl hα)
      liveValid := hCv
      hidden := Γ_b.hidden
      hiddenLive := Finset.subset_union_right
      hiddenFrozen := by
        apply Finset.eq_empty_of_forall_notMem
        intro α hα
        obtain ⟨hh, hf⟩ := Finset.mem_inter.mp hα
        exact hnh α (hfl hf) hh
      hiddenConstraints := by
        intro c hc hs
        rcases Finset.mem_union.mp hc with hc | hc
        · exact absurd hs (hnh _ (Γ.toBC.liveValid c hc).1)
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2 }
  refine ⟨Γ_r, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  apply BC.LftCtx.ext
  · ext α
    simp only [LftCtx.toBC, Γ_r, L, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hn⟩
      · exact h
      · exact absurd h hn
    · intro h
      exact ⟨Or.inl h, hnh α (Finset.mem_sdiff.mpr h)⟩
  · rfl
  · ext c
    simp only [LftCtx.toBC, Γ_r, C]
    constructor
    · intro h
      obtain ⟨hc, hs, hl⟩ := Finset.mem_filter.mp h
      rcases Finset.mem_union.mp hc with hc | hc
      · exact hc
      · exact absurd (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2 hl
    · intro h
      have hv := Γ.toBC.liveValid c h
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ h, hnh _ hv.1, hnh _ hv.2⟩

/-- The return restoration of `restore_call_return_framed` when the callee changed the
    hidden lifetimes: the caller continues in `with_hidden(Γ, Γ_b)`, in which BC sees
    `toBC(Γ)`. -/
theorem restore_call_return_withHidden
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ Γ_b : LftCtx}
    {held : List Value} {saved Ω_r : Env}
    (hΓ : Γ_b.toBC.Le Γ.toBC.freeze)
    (hfr : Γ.toBC.live ⊆ Γ_b.frozen)
    (hcon : ∀ c ∈ Γ.toBC.constraints, BC.LftLe Γ_b.toBC (some c.shorter) (some c.longer))
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hty : TyVarCtx.WellFormed D Δ Γ)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω_r).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ_b.hidden))
    (hframe : HFrameTransport Γ.hidden Γ_b.hidden saved Ω_r.outFrames)
    (houter : Env.OuterFramesFrozen Γ saved)
    (hinv : Env.SimInvariant D Δ Γ_b held Ω_r)
    (hd : ∀ p ∈ Ω_r.curFrame.bindings, Forgettable₀ D Δ (.ext Γ_b) ∅ false p.2) :
    ∃ Γ_r : LftCtx, Γ_r.IsWithHidden Γ Γ_b ∧ Γ_r.toBC = Γ.toBC ∧
      Env.SimInvariant D Δ Γ_r held Ω_r.popFrame ∧
      Ω_r.popFrame.toBC = saved.toBC ∧
      HFrameTransport Γ.hidden Γ_r.hidden saved.outFrames Ω_r.popFrame.outFrames ∧
      (∀ b ∈ (Env.consAnonList held Ω_r.popFrame).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ_r.hidden)) := by
  obtain ⟨Γ_r, hr, hrBC⟩ := LftCtx.withHidden_exists hfr
  have hi := popFrame_invariant_held hinv hd
  have hv := popFrame_var_frozen_held hvars
  have hi' : Env.SimInvariant D Δ Γ_r held Ω_r.popFrame := by
    -- TODO(exadt-w3): `return_restore_held` for `Γ_r = with_hidden(Γ, Γ_b)` instead of `Γ`:
    -- from the invariant `hi` at `Γ_b`, with `toBC(Γ_b) ≤ freeze(toBC(Γ))` (`hΓ`), the
    -- caller constraints derivable in `toBC(Γ_b)` (`hcon`), `hty`, the frozen payloads
    -- (`hvars`, `hf`) and the frozen outer frames (`houter`, `hframe`). The hidden lifetimes
    -- of `Γ_r` are those of `Γ_b` with their hidden constraints (`hidden_wf`,
    -- `hidden_constraints_valid` carry over: the restored caller bindings mention no hidden
    -- lifetime of `Γ_b` outside the values it handed back, and the hidden constraints whose
    -- shorter lifetime is still live are kept); on non-hidden lifetimes `Γ_r` and `Γ_b`
    -- agree up to the frozen-set restoration of `return_restore_held`.
    sorry
  refine ⟨Γ_r, hr, hrBC, hi', (popFrame_image Ω_r).trans hframe.toBC_eq, ?_,
    payloads_frozen_hidden_mono hr.2.2.2.symm.subset hv⟩
  rw [popFrame_outFrames]
  exact hframe.outFrames.trans
    (HFrameTransport.of_plain (FrameTransport.refl _) hr.2.2.2.symm.subset)

end BorrowCheck.LLBCA.Call
