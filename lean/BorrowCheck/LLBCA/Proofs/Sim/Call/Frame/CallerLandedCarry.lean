module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableD
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillStepTransports
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PromiseKit

/-!
# The caller's landing across a call body (round m21, w3)

`Call.simInvariant_restore_held` moves `sim_inv` of the popped environment from the callee's
context `Γ_b` to the caller's `Γ'` (same live lifetimes, fewer frozen ones). `loans_landed` and
`promise_landed` read the context only in their outer-frame disjuncts, so the gap is (spec of
`reports/bc3-w1-m18.md` §3) a landing or promise subject of a named binding outside the current
frame whose lifetime is frozen in `Γ_b` but not in `Γ'`: a caller lifetime the callee froze.

This file gives the carry of those facts, as a depth-1 slice of `Env.OuterLoansLandedD` and of
`Env.TrackedCrossPromise` (the caller's outer frames, seen from the body):

* `Env.CallerLandedCarry_m21w3` — the carried facts at a body environment;
* `Env.CallerLandedCarry.entry_m21w3` — at the body's entry, from the caller's `loans_landed`
  and `promise_landed` (the caller's outer frames are depth 1 of the entry environment);
* `Env.CallerLandedCarry.return_m21w3` — at the return, read back at depth 1 into the popped
  environment (`Env.RestoreLandedGap_m21w3`, the outer-frame disjuncts of the two conjuncts for
  the caller's frozen set);
* `Env.LoansLanded.restore_m21w3`, `Env.PromiseLandedInv.restore_m21w3` — the two conjuncts at
  `Γ'` from those at `Γ_b` and the gap (old full clauses; unused since round m98I);
* `Env.LoansLandedOuter.restore_m98I`, `Env.PromiseLandedOuter.restore_m98I`,
  `Env.SimInvariant.restoreLandedOuter_m98I` — the stored (outer-frame) clauses at `Γ'`, for
  `Call.simInvariant_restore_held` (round m98I, LL-HS/EC: no current-frame or held clause needed).

The body's transport is the open constructor `Env.P3DTransportOpen.callBodyLandedRes_m130I`
(round m132D: only the residual the body's final stored outer clauses do not cover; the former
row `callBodyLanded`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m21, w3): **the caller's landing at depth 1 of a body environment** `Ω`
    (the frames below the caller's current frame, `Ω.outFrames`'s outer frames), for the caller's
    live set `L` and frozen set `F`: the depth-1 slice of `Env.OuterLoansLandedD` (subjects
    untracked against `F`) and of `Env.TrackedCrossPromise` (for subjects tracked in `L` against
    `F`, and for hidden subjects, as `Env.PromiseSubject`), both read in the whole of `Ω`. -/
def Env.CallerLandedCarry_m21w3 (D : BC.DeclCtx) (L F : Finset Lifetime) (Ω : Env) : Prop :=
  (∀ (π : Path) (x : String) (root : Value) (α₀ : Lifetime),
    Ω.outFrames.OutsideCurFrame π → Ω.outFrames.bindings[π.pos]? = some (.named x, root) →
    root.LandSubjectAt π.projs α₀ → α₀ ∉ F → root.LandedAt D Ω π.projs α₀) ∧
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
    Ω.outFrames.OutsideCurFrame π → Ω.outFrames.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ((α₀ ∈ Ω.hidden ∨ ∃ b, α = some b ∧ b ∈ Ω.hidden) ∨
      ((α₀ ∈ L ∧ α₀ ∉ F) ∨ ∃ b, α = some b ∧ b ∈ L ∧ b ∉ F)) →
    root.ExposedMB D π.projs → w.LandSubjectAt X a → a ∉ F →
    Value.PromiseLanded D Ω root π.projs w τ_p X a

/-- Proof-only (round m21, w3): **the outer-frame disjuncts of `loans_landed` and
    `promise_landed`** at an environment `X`, for the live set `L` and the frozen set `F`: what
    `Call.simInvariant_restore_held` needs at the caller's context (`L = Γ'.live`,
    `F = Γ'.frozen`) beyond the callee's invariant. -/
def Env.RestoreLandedGap_m21w3 (D : BC.DeclCtx) (L F : Finset Lifetime) (X : Env) : Prop :=
  (∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (α₀ : Lifetime),
    X.bindings[i]? = some (.named x, root) → X.curFrame.bindings.length ≤ i →
    root.LandSubjectAt P α₀ → α₀ ∉ F → root.LandedAt D X P α₀) ∧
  ∀ (i : Nat) (x : String) (root : Value) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (Y : PathElems) (a : Lifetime),
    X.bindings[i]? = some (.named x, root) → X.curFrame.bindings.length ≤ i →
    Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ((α₀ ∈ X.hidden ∨ ∃ b, α = some b ∧ b ∈ X.hidden) ∨
      ((α₀ ∈ L ∧ α₀ ∉ F) ∨ ∃ b, α = some b ∧ b ∈ L ∧ b ∉ F)) →
    root.ExposedMB D S → w.LandSubjectAt Y a → a ∉ F →
    Value.PromiseLanded D X root S w τ_p Y a

/-- **The carry at a call body's entry**: the entry environment `Ω_e` has the caller's
    environment `E` as its frames below the current one (`hf`), and keeps the anchor chains of `E`
    with the held arguments on top (`hC`), adding no hidden lifetime (`hhid`); the caller's
    `loans_landed` and `promise_landed` at `Γ` (with the held arguments) give the carry for
    `(Γ.live, Γ.frozen)`. -/
theorem Env.CallerLandedCarry.entry_m21w3 {Γ : BC.LftCtx} {held : List Value} {E Ω_e : Env}
    (hl : Env.LoansLanded D Γ (Env.consAnonList held E))
    (hp : Env.PromiseLandedInv D Γ (Env.consAnonList held E)) (hf : Ω_e.outFrames = E)
    (hC : Env.ChainSubTuD (Env.consAnonList held E) Ω_e)
    (hhid : ∀ a ∈ Ω_e.hidden, a ∈ (Env.consAnonList held E).hidden) :
    Env.CallerLandedCarry_m21w3 D Γ.live Γ.frozen Ω_e := by
  subst hf
  have hb' : ∀ {π : Path} {x : String} {root : Value},
      Ω_e.outFrames.bindings[π.pos]? = some (.named x, root) →
      (Env.consAnonList held Ω_e.outFrames).bindings[held.length + π.pos]? =
        some (.named x, root) := fun hb => by
    rw [Env.bindings_consAnonList, List.getElem?_append_right (by simp)]
    simpa only [List.length_map, Nat.add_sub_cancel_left] using hb
  have hout' : ∀ {π : Path}, Ω_e.outFrames.OutsideCurFrame π →
      (Env.consAnonList held Ω_e.outFrames).curFrame.bindings.length ≤ held.length + π.pos :=
    fun hout => by
      rw [Env.consAnonList_curFrame_length]
      exact Nat.add_le_add_left hout _
  refine ⟨fun π x root α₀ hout hb hs hF => ?_, fun π x root ℓ α₀ α τ_p_0 τ_p w X a hout hb hr
    hsub hexp hs ha => ?_⟩
  · exact (hl _ x root π.projs α₀ (hb' hb) hs (.inr ⟨hout' hout, hF⟩)).of_chain_kst (hC α₀)
  · have hsub' : Env.PromiseSubject Γ (Env.consAnonList held Ω_e.outFrames)
        (held.length + π.pos) α₀ α := by
      rcases hsub with (h | ⟨b, hb', h⟩) | h
      · exact .inl (.inl (hhid _ h))
      · exact .inl (.inr ⟨b, hb', hhid _ h⟩)
      · exact .inr ⟨hout' hout, h⟩
    exact (hp _ x root π.projs ℓ α₀ α τ_p_0 τ_p w X a (hb' hb) hr hsub' hexp hs
      (.inr ⟨hout' hout, ha⟩)).of_chain (hC a)

/-- **The carry read back at the return**: the environment `X` after the return and the pop has
    the body's frames from depth 2 on as its frames below the current one (`hfin`), keeps the
    body's anchor chains (`hC`) and adds no hidden lifetime (`hhid`); the carry at depth 1 of the
    body's final environment `Ω_b` gives the outer-frame disjuncts at `X`. -/
theorem Env.CallerLandedCarry.return_m21w3 {L F : Finset Lifetime} {Ω_b X : Env}
    (h : Env.CallerLandedCarry_m21w3 D L F Ω_b) (hfin : X.outFrames = Ω_b.outFrames.outFrames)
    (hC : Env.ChainSubTuD Ω_b X) (hhid : ∀ a ∈ X.hidden, a ∈ Ω_b.hidden) :
    Env.RestoreLandedGap_m21w3 D L F X := by
  refine ⟨fun i x root P α₀ hb hi hs hF => ?_, fun i x root S ℓ α₀ α τ_p_0 τ_p w Y a hb hi hr
    hsub hexp hs ha => ?_⟩
  · obtain ⟨π₀, hp, ho₀, hb₀⟩ := Env.iterate_outFrames_of_eq_tuD (k := 0) (π := ⟨i, P⟩) hfin
      hi hb
    have h₁ := h.1 π₀ x root α₀ ho₀ hb₀ (by rw [hp]; exact hs) hF
    rw [hp] at h₁
    exact h₁.of_chain_kst (hC α₀)
  · obtain ⟨π₀, hp, ho₀, hb₀⟩ := Env.iterate_outFrames_of_eq_tuD (k := 0) (π := ⟨i, S⟩) hfin
      hi hb
    have hsub' : (α₀ ∈ Ω_b.hidden ∨ ∃ b, α = some b ∧ b ∈ Ω_b.hidden) ∨
        ((α₀ ∈ L ∧ α₀ ∉ F) ∨ ∃ b, α = some b ∧ b ∈ L ∧ b ∉ F) := by
      rcases hsub with (h' | ⟨b, hb', h'⟩) | h'
      · exact .inl (.inl (hhid _ h'))
      · exact .inl (.inr ⟨b, hb', hhid _ h'⟩)
      · exact .inr h'
    have h₁ := h.2 π₀ x root ℓ α₀ α τ_p_0 τ_p w Y a ho₀ hb₀ (by rw [hp]; exact hr) hsub'
      (by rw [hp]; exact hexp) hs ha
    rw [hp] at h₁
    exact h₁.of_chain (hC a)

/-- **`loans_landed` at the caller's context** (`Call.simInvariant_restore_held`): a hidden
    subject is one of the callee's context `Γ`; an outer one whose lifetime is not frozen in `Γ'`
    is in the gap. -/
theorem Env.LoansLanded.restore_m21w3 {Γ Γ' : BC.LftCtx} {X : Env}
    (h : Env.LoansLanded D Γ X) (hg : Env.RestoreLandedGap_m21w3 D Γ'.live Γ'.frozen X) :
    Env.LoansLanded D Γ' X := by
  intro i x root P α₀ hb hs hc
  rcases hc with hh | ⟨hi, hF⟩
  · exact h i x root P α₀ hb hs (.inl hh)
  · exact hg.1 i x root P α₀ hb hi hs hF

/-- **`promise_landed` at the caller's context** (`Call.simInvariant_restore_held`): a borrow of
    the current frame is a hidden subject with a hidden landing subject, one of the callee's
    context `Γ`; an outer one is in the gap (a hidden lifetime is not frozen, `hnl`). -/
theorem Env.PromiseLandedInv.restore_m21w3 {Γ Γ' : BC.LftCtx} {X : Env}
    (h : Env.PromiseLandedInv D Γ X) (hg : Env.RestoreLandedGap_m21w3 D Γ'.live Γ'.frozen X)
    (hnl : ∀ a ∈ X.hidden, a ∉ Γ'.frozen) :
    Env.PromiseLandedInv D Γ' X := by
  intro i x root S ℓ α₀ α τ_p_0 τ_p w Y a hb hr hsub hexp hs ha
  by_cases hi : X.curFrame.bindings.length ≤ i
  · have hsub' : (α₀ ∈ X.hidden ∨ ∃ b, α = some b ∧ b ∈ X.hidden) ∨
        ((α₀ ∈ Γ'.live ∧ α₀ ∉ Γ'.frozen) ∨ ∃ b, α = some b ∧ b ∈ Γ'.live ∧ b ∉ Γ'.frozen) := by
      rcases hsub with h' | ⟨-, h'⟩
      · exact .inl h'
      · exact .inr h'
    have ha' : a ∉ Γ'.frozen := by
      rcases ha with h' | ⟨-, h'⟩
      · exact hnl a h'
      · exact h'
    exact hg.2 i x root S ℓ α₀ α τ_p_0 τ_p w Y a hb hi hr hsub' hexp hs ha'
  · have hsub' : Env.PromiseSubject Γ X i α₀ α := by
      rcases hsub with h' | ⟨hi', -⟩
      · exact .inl h'
      · exact absurd hi' hi
    have ha' : a ∈ X.hidden ∨ (X.curFrame.bindings.length ≤ i ∧ a ∉ Γ.frozen) := by
      rcases ha with h' | ⟨hi', -⟩
      · exact .inl h'
      · exact absurd hi' hi
    exact h i x root S ℓ α₀ α τ_p_0 τ_p w Y a hb hr hsub' hexp hs ha'

/-- **The stored `loans_landed` at the caller's context** (round m98I, LL-HS/EC): a hidden subject
    of a frame below the current one is one of the callee's stored clause; one whose lifetime is
    not frozen in `Γ'` is in the gap. -/
theorem Env.LoansLandedOuter.restore_m98I {Γ Γ' : BC.LftCtx} {X : Env}
    (h : Env.LoansLandedOuter D Γ X) (hg : Env.RestoreLandedGap_m21w3 D Γ'.live Γ'.frozen X) :
    Env.LoansLandedOuter D Γ' X := by
  intro i x root P α₀ hb hs hi hc
  rcases hc with hh | hF
  · exact h i x root P α₀ hb hs hi (.inl hh)
  · exact hg.1 i x root P α₀ hb hi hs hF

/-- **The stored `promise_landed` at the caller's context** (round m98I, LL-HS/EC): every
    subject of a frame below the current one is in the gap (a hidden lifetime is not frozen,
    `hnl`). -/
theorem Env.PromiseLandedOuter.restore_m98I {Γ' : BC.LftCtx} {X : Env}
    (hg : Env.RestoreLandedGap_m21w3 D Γ'.live Γ'.frozen X)
    (hnl : ∀ a ∈ X.hidden, a ∉ Γ'.frozen) :
    Env.PromiseLandedOuter D Γ' X := by
  intro i x root S ℓ α₀ α τ_p_0 τ_p w Y a hb hr hi hsub hexp hs ha
  have hsub' : (α₀ ∈ X.hidden ∨ ∃ b, α = some b ∧ b ∈ X.hidden) ∨
      ((α₀ ∈ Γ'.live ∧ α₀ ∉ Γ'.frozen) ∨ ∃ b, α = some b ∧ b ∈ Γ'.live ∧ b ∉ Γ'.frozen) := by
    rcases hsub with h' | ⟨-, h'⟩
    · exact .inl h'
    · exact .inr h'
  have ha' : a ∉ Γ'.frozen := by
    rcases ha with h' | h'
    · exact hnl a h'
    · exact h'
  exact hg.2 i x root S ℓ α₀ α τ_p_0 τ_p w Y a hb hi hr hsub' hexp hs ha'

/-- **The stored landing clauses at the caller's context** (round m98I; replaces the old-kit
    `Env.SimInvariant.restoreLandedKits_m21w3`, which read the current-frame and held clauses
    through the temporary bridge): from the callee's invariant at `Γ`, the caller's context `Γ'`
    with no more live lifetimes (`hlive'`), and the gap at `Γ'`. -/
theorem Env.SimInvariant.restoreLandedOuter_m98I {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω)
    (hlive' : ∀ x ∈ Γ'.live, x ∈ Γ.live)
    (hgap : Env.RestoreLandedGap_m21w3 D Γ'.live Γ'.frozen (Env.consAnonList held Ω)) :
    Env.LoansLandedOuter D Γ' (Env.consAnonList held Ω) ∧
      Env.PromiseLandedOuter D Γ' (Env.consAnonList held Ω) :=
  ⟨h.loansLandedOuter.restore_m98I hgap,
    Env.PromiseLandedOuter.restore_m98I hgap fun a ha hf =>
      h.hiddenWf.not_live a ha (hlive' a (Γ'.frozenLive hf))⟩

end BorrowCheck.LLBCA

end
