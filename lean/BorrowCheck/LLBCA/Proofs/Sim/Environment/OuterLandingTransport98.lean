module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillStepTransports
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PromiseKit
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.HeldPinned

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # The stored landing clauses across a step keeping the frames below (round m98I)

`reports/bc3-wI-m98.md`. Since round m90I `sim_inv` stores `loans_landed` / `promise_landed` only
for the frames below the current one (`Env.LoansLandedOuter`, `Env.PromiseLandedOuter`); the
current-frame clauses are derived. A step of the current frame (an operand, an rvalue, an
assignment, the store of a returned value, a push or pop of an anonymous binding) keeps the
bindings below the current frame, read relative to the current frame's length (`hout`, the shape
of `Env.SimKitKS.of_outer_tuD`), so the stored clauses survive it as soon as the hidden lifetimes
do not grow by frozen ones, the context does not freeze new lifetimes and the anchor chains grow.
These are the transports that replace the old current-frame landing kits (which went through the
temporary bridge `Env.SimKitOpen.landedBridge_m90I`, deleted in round m106I) at those producers. -/

variable {D : BC.DeclCtx}

/-- **The stored `loans_landed` across a step keeping the frames below** (read relative to the
    current frame's length): a hidden lifetime of the target was hidden in the source or is not
    frozen in the source context, a lifetime not frozen in the target context is not frozen in
    the source context, and the anchor chains grow. -/
theorem Env.LoansLandedOuter.of_shift_m98I {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.LoansLandedOuter D Γ Ω)
    (hout : ∀ i, Ω'.bindings[i + Ω'.curFrame.bindings.length]? =
      Ω.bindings[i + Ω.curFrame.bindings.length]?)
    (hH : ∀ a, a ∈ Ω'.hidden → a ∈ Ω.hidden ∨ a ∉ Γ.frozen)
    (hfr : ∀ a, a ∉ Γ'.frozen → a ∉ Γ.frozen)
    (hC : ∀ a, Env.chain Ω a ⊆ Env.chain Ω' a) :
    Env.LoansLandedOuter D Γ' Ω' := by
  intro j x root P α₀ hb hs hle hc
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_comm, hout k] at hb
  have hc₀ : α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen := by
    rcases hc with hh | hf
    · exact hH α₀ hh
    · exact .inr (hfr α₀ hf)
  exact (h (k + Ω.curFrame.bindings.length) x root P α₀ hb hs (Nat.le_add_left _ _)
    hc₀).of_chain_kst (hC α₀)

/-- **The stored `promise_landed` across a step keeping the frames below** (hypotheses as
    `Env.LoansLandedOuter.of_shift_m98I`; a newly hidden lifetime is live and not frozen in the
    source context, and the target context's live lifetimes are live in the source context). -/
theorem Env.PromiseLandedOuter.of_shift_m98I {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.PromiseLandedOuter D Γ Ω)
    (hout : ∀ i, Ω'.bindings[i + Ω'.curFrame.bindings.length]? =
      Ω.bindings[i + Ω.curFrame.bindings.length]?)
    (hH : ∀ a, a ∈ Ω'.hidden → a ∈ Ω.hidden ∨ (a ∈ Γ.live ∧ a ∉ Γ.frozen))
    (hfr : ∀ a, a ∉ Γ'.frozen → a ∉ Γ.frozen)
    (hlv : ∀ a, a ∈ Γ'.live → a ∈ Γ.live)
    (hC : ∀ a, Env.chain Ω a ⊆ Env.chain Ω' a) :
    Env.PromiseLandedOuter D Γ' Ω' := by
  intro j x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr hle hsub hexp hl ha
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_comm, hout k] at hb
  have hle₀ : Ω.curFrame.bindings.length ≤ k + Ω.curFrame.bindings.length := Nat.le_add_left _ _
  have hsub₀ : Env.PromiseSubject Γ Ω (k + Ω.curFrame.bindings.length) α₀ α := by
    rcases hsub with (hh | ⟨b, hbα, hbh⟩) | ⟨-, ⟨hl', hf⟩ | ⟨b, hbα, hl', hf⟩⟩
    · rcases hH α₀ hh with hh₀ | ⟨hl₀, hf₀⟩
      · exact .inl (.inl hh₀)
      · exact .inr ⟨hle₀, .inl ⟨hl₀, hf₀⟩⟩
    · rcases hH b hbh with hh₀ | ⟨hl₀, hf₀⟩
      · exact .inl (.inr ⟨b, hbα, hh₀⟩)
      · exact .inr ⟨hle₀, .inr ⟨b, hbα, hl₀, hf₀⟩⟩
    · exact .inr ⟨hle₀, .inl ⟨hlv α₀ hl', hfr α₀ hf⟩⟩
    · exact .inr ⟨hle₀, .inr ⟨b, hbα, hlv b hl', hfr b hf⟩⟩
  have ha₀ : a ∈ Ω.hidden ∨ a ∉ Γ.frozen := by
    rcases ha with hh | hf
    · rcases hH a hh with hh₀ | ⟨-, hf₀⟩
      · exact .inl hh₀
      · exact .inr hf₀
    · exact .inr (hfr a hf)
  exact (h (k + Ω.curFrame.bindings.length) x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr hle₀ hsub₀
    hexp hl ha₀).of_chain (hC a)

/-- `Env.LoansLandedOuter.of_shift_m98I` in the same context, with the same hidden lifetimes (up to
    membership) and no anchor pair lost. -/
theorem Env.LoansLandedOuter.of_shiftEq_m98I {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.LoansLandedOuter D Γ Ω)
    (hout : ∀ i, Ω'.bindings[i + Ω'.curFrame.bindings.length]? =
      Ω.bindings[i + Ω.curFrame.bindings.length]?)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) :
    Env.LoansLandedOuter D Γ Ω' :=
  h.of_shift_m98I hout (fun a ha => .inl ((hH a).mp ha)) (fun _ ha => ha)
    (Env.chain_mono (fun x hx => (hH x).mpr hx) hA)

/-- `Env.PromiseLandedOuter.of_shift_m98I` in the same context, with the same hidden lifetimes
    (up to membership) and no anchor pair lost. -/
theorem Env.PromiseLandedOuter.of_shiftEq_m98I {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.PromiseLandedOuter D Γ Ω)
    (hout : ∀ i, Ω'.bindings[i + Ω'.curFrame.bindings.length]? =
      Ω.bindings[i + Ω.curFrame.bindings.length]?)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) :
    Env.PromiseLandedOuter D Γ Ω' :=
  h.of_shift_m98I hout (fun a ha => .inl ((hH a).mp ha)) (fun _ ha => ha) (fun _ ha => ha)
    (Env.chain_mono (fun x hx => (hH x).mpr hx) hA)

/-- The bindings below the current frame, read relative to its length, are those of the outer
    frames. -/
theorem Env.shift_of_outFrames_m98I {Ω Ω' : Env}
    (hoF : Ω'.outFrames.bindings = Ω.outFrames.bindings) (i : Nat) :
    Ω'.bindings[i + Ω'.curFrame.bindings.length]? =
      Ω.bindings[i + Ω.curFrame.bindings.length]? := by
  rw [Env.bindings_eq_curFrame_append, Env.bindings_eq_curFrame_append Ω,
    List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
    Nat.add_sub_cancel, Nat.add_sub_cancel, ← Env.outFrames_bindings, ← Env.outFrames_bindings, hoF]

/-- A change of the held values keeps the bindings below the current frame, read relative to the
    current frame's length. -/
theorem Env.consAnonList_shift_m98I (held held' : List Value) (Ω : Env) (i : Nat) :
    (Env.consAnonList held' Ω).bindings[i + (Env.consAnonList held' Ω).curFrame.bindings.length]? =
      (Env.consAnonList held Ω).bindings[i +
        (Env.consAnonList held Ω).curFrame.bindings.length]? := by
  rw [Env.consAnonList_curFrame_length, Env.consAnonList_curFrame_length,
    show i + (held'.length + Ω.curFrame.bindings.length) =
      (i + Ω.curFrame.bindings.length) + held'.length by omega,
    show i + (held.length + Ω.curFrame.bindings.length) =
      (i + Ω.curFrame.bindings.length) + held.length by omega,
    Env.consAnonList_bindings_getElem?_add, Env.consAnonList_bindings_getElem?_add]

/-- **The stored landing clauses across a change of the held values** keeping the hidden
    lifetimes, without losing anchor pairs (pushes, pops and packs of held values). -/
theorem Env.SimInvariant.outerHeld_m98I {Δ : TyVarCtx} {Γ : BC.LftCtx} {held : List Value}
    {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω) (held' : List Value)
    (hH : ∀ a, a ∈ (Env.consAnonList held' Ω).hidden ↔ a ∈ (Env.consAnonList held Ω).hidden)
    (hA : ∀ p ∈ (Env.consAnonList held Ω).anchors, p ∈ (Env.consAnonList held' Ω).anchors) :
    Env.LoansLandedOuter D Γ (Env.consAnonList held' Ω) ∧
      Env.PromiseLandedOuter D Γ (Env.consAnonList held' Ω) :=
  ⟨h.loansLandedOuter.of_shiftEq_m98I (Env.consAnonList_shift_m98I held held' Ω) hH hA,
    h.promiseLandedOuter.of_shiftEq_m98I (Env.consAnonList_shift_m98I held held' Ω) hH hA⟩

/-- **The stored landing clauses across a step keeping the bindings below the current frame**
    (read relative to its length), the hidden lifetimes, without losing anchor pairs. -/
theorem Env.SimInvariant.outerShift_m98I {Δ : TyVarCtx} {Γ : BC.LftCtx} {held held' : List Value}
    {Ω Ω' : Env} (h : Env.SimInvariant D Δ Γ held Ω)
    (hout : ∀ i, (Env.consAnonList held' Ω').bindings[i +
        (Env.consAnonList held' Ω').curFrame.bindings.length]? =
      (Env.consAnonList held Ω).bindings[i + (Env.consAnonList held Ω).curFrame.bindings.length]?)
    (hH : ∀ a, a ∈ (Env.consAnonList held' Ω').hidden ↔ a ∈ (Env.consAnonList held Ω).hidden)
    (hA : ∀ p ∈ (Env.consAnonList held Ω).anchors, p ∈ (Env.consAnonList held' Ω').anchors) :
    Env.LoansLandedOuter D Γ (Env.consAnonList held' Ω') ∧
      Env.PromiseLandedOuter D Γ (Env.consAnonList held' Ω') :=
  ⟨h.loansLandedOuter.of_shiftEq_m98I hout hH hA, h.promiseLandedOuter.of_shiftEq_m98I hout hH hA⟩

/-- **The stored landing clauses across a step keeping the outer frames** (round m197A, K1 of
    `reports/bc3-wC-m193.md`): `Env.SimInvariant.outerShift_m98I` with the hypotheses of
    `Env.SimKitKS.of_outerSame`. The current-frame retargets use it in place of the row
    `Env.SimKitOpen.subtypeRetarget`. -/
theorem Env.SimInvariant.outerSame_m197A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ (Env.consAnonList [] Ω') ∧
      Env.PromiseLandedOuter D Γ (Env.consAnonList [] Ω') :=
  h.outerShift_m98I (held' := []) (Ω' := Ω') (fun k => by
      simp only [Env.consAnonList_nil]
      rw [hcur]
      exact hout _ (by omega))
    (fun a => by simp only [Env.consAnonList_nil]; exact hH a)
    (fun p hp => by
      simp only [Env.consAnonList_nil] at hp ⊢
      exact (hA p).mpr hp)

/-- **The stored landing clauses after pushing a held value hiding no lifetime** (literals,
    copies of plain values, function pointers). -/
theorem Env.SimInvariant.outerPushPlain_m98I {Δ : TyVarCtx} {Γ : BC.LftCtx} {held : List Value}
    {Ω : Env} {u : Value} (h : Env.SimInvariant D Δ Γ held Ω) (hu : u.hidden = []) :
    Env.LoansLandedOuter D Γ (Env.consAnonList (u :: held) Ω) ∧
      Env.PromiseLandedOuter D Γ (Env.consAnonList (u :: held) Ω) := by
  have hT : Env.consAnonList (u :: held) Ω = Env.consAnon u (Env.consAnonList held Ω) := rfl
  refine h.outerHeld_m98I (u :: held) (fun a => ?_) (fun p hp => ?_)
  · rw [hT, Env.hidden_consAnon, hu, List.nil_append]
  · rw [hT, Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hu, List.nil_append]
    exact hp

/-- **The stored landing clauses after popping a held value hiding no lifetime.** -/
theorem Env.SimInvariant.outerPopPlain_m98I {Δ : TyVarCtx} {Γ : BC.LftCtx} {held : List Value}
    {Ω : Env} {u : Value} (h : Env.SimInvariant D Δ Γ (u :: held) Ω) (hu : u.hidden = []) :
    Env.LoansLandedOuter D Γ (Env.consAnonList held Ω) ∧
      Env.PromiseLandedOuter D Γ (Env.consAnonList held Ω) := by
  have hT : Env.consAnonList (u :: held) Ω = Env.consAnon u (Env.consAnonList held Ω) := rfl
  refine h.outerHeld_m98I held (fun a => ?_) (fun p hp => ?_)
  · rw [hT, Env.hidden_consAnon, hu, List.nil_append]
  · rw [hT, Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hu, List.nil_append] at hp
    exact hp

end BorrowCheck.LLBCA

end
