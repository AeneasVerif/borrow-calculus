module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealRefineCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.MixedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.PreparationFrame

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

/-!
# The kill-step carry across the preparation of a `match`

The refinements of a `match` keep the frames and the hidden lifetimes. The initial-view
preparation keeps the BC views of the contents of the mutable borrows, in every frame. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A binding-wise relation of two environments of the same frame shape relates their outer
    frames binding-wise, at every depth. -/
theorem Env.iterate_outFrames_bindingsRel {R : Binder × Value → Binder × Value → Prop}
    {Ω Ω' : Env} (hfr : Ω.frames = Ω'.frames)
    (hb : ∀ i : Nat, Option.Rel R Ω.bindings[i]? Ω'.bindings[i]?) (k : Nat) :
    (Env.outFrames^[k] Ω).frames = (Env.outFrames^[k] Ω').frames ∧
      ∀ i : Nat, Option.Rel R (Env.outFrames^[k] Ω).bindings[i]?
        (Env.outFrames^[k] Ω').bindings[i]? := by
  induction k generalizing Ω Ω' with
  | zero => exact ⟨hfr, hb⟩
  | succ k ih =>
      simp only [Function.iterate_succ_apply]
      exact ih (Env.outFrames_frames_of_frames hfr) (Env.bindingsRel_outFrames hfr hb)

/-- **The carry across an initial-view preparation.** -/
theorem Env.KillCarry.initialPreparation {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : InitialPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) : Env.KillCarry D Δ L Γ Ω Γ Ω' := by
  refine ⟨fun k F _ hk => ?_, Env.RevealCarry.refine h.refinement hinv⟩
  rw [h.refinement.hidden_eq]
  obtain ⟨hfr, hb⟩ :=
    Env.iterate_outFrames_bindingsRel (refine_frames h.refinement).symm h.views k
  exact hk.initialViews hfr hb

/-- **The carry across a cyclic preparation of a `match`**, in the step's own context: the
    contents of the mutable borrows only lower, in that very context
    (`Env.CallerKillSteps.cyclicRepr`). -/
theorem Env.KillCarry.cyclicPreparation {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : CyclicPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) : Env.KillCarry D Δ L Γ Ω Γ Ω' := by
  refine ⟨fun k F _ hk => ?_, Env.RevealCarry.refine h.refinement hinv⟩
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  rw [h.refinement.hidden_eq]
  let R : Binder × Value → Binder × Value → Prop := fun p q => p.1 = q.1 ∧
    (LLBCA.CyclicRepr D Δ (Γ.extend Ω.hidden []) p.2 q.2 ∧
      CyclicRepr.OrdinaryBases D Δ (Γ.extend Ω.hidden []) p.2 q.2 ∧
      p.2.WellFormed D Δ (Γ.extend Ω.hidden []) ∅ false)
  have hb : ∀ i : Nat, Option.Rel R Ω.bindings[i]? Ω'.bindings[i]? := by
    intro i
    have hr := h.views i
    generalize hget : Ω.bindings[i]? = o at hr ⊢
    generalize hget' : Ω'.bindings[i]? = o' at hr ⊢
    cases hr with
    | none => exact .none
    | @some p q hpq =>
        obtain ⟨b, v⟩ := p
        obtain ⟨b', v'⟩ := q
        have hl : Ω.lookup i = some v := by simp [Env.lookup, hget]
        have hl' : Ω'.lookup i = some v' := by simp [Env.lookup, hget']
        have hwf := hinv.core.wellFormedAndLive.bindingsWf (b, v) (List.mem_of_getElem? hget)
        simp only [Env.consAnonList] at hwf
        exact .some ⟨hpq.1, hpq.2, h.ordinaryBases i v v' hl hl', hwf⟩
  obtain ⟨hfrk, hbk⟩ := Env.iterate_outFrames_bindingsRel (refine_frames h.refinement).symm hb k
  refine hk.cyclicRepr (Γs := Γ.extend Ω.hidden []) (Γw := Γ.extend Ω.hidden [])
    (allowDead := false) hD hfrk (fun i => ?_) (fun {i b b' v v'} hg hg' => ?_)
    (BC.Ctx.Le.extend_thaw Γ Ω.hidden)
  · have := hbk i
    revert this
    cases (Env.outFrames^[k] Ω).bindings[i]? <;>
      cases (Env.outFrames^[k] Ω').bindings[i]? <;> intro hr <;> cases hr
    · exact .none
    · rename_i hpq
      exact .some ⟨hpq.1, hpq.2.1⟩
  · have := hbk i
    rw [hg, hg'] at this
    cases this with
    | some hpq => exact hpq.2.2

/-- **The carry across the preparation of a `match`.** -/
theorem _root_.BorrowCheck.LLBCA.MatchPreparation.killCarry {D : BC.DeclCtx} {Δ : TyVarCtx}
    {L : Finset Lifetime} {Γ : BC.LftCtx} {Ω Ω' : Env} (h : MatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) : Env.KillCarry D Δ L Γ Ω Γ Ω' := by
  revert hinv
  induction h with
  | initial h => exact fun hinv => Env.KillCarry.initialPreparation h hinv
  | cyclic h => exact fun hinv => Env.KillCarry.cyclicPreparation h hinv
  | trans h₁ _ ih₁ ih₂ =>
      exact fun hinv => (ih₁ hinv).trans (ih₂ (h₁.refinement.preserves hinv))

/-- The carry of a refinement keeping the outer frames. -/
theorem _root_.BorrowCheck.LLBCA.Refine.killCarry_of_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx}
    {L : Finset Lifetime} {Γ Ξ : BC.LftCtx} {Ω Ω' : Env} (h : Refine D Δ Γ Ω Ω')
    (hout : Ω'.outFrames = Ω.outFrames) : Env.KillCarry D Δ L Ξ Ω Ξ Ω' :=
  Env.KillCarry.of_outFrames_eq hout fun a ha => by rwa [h.hidden_eq] at ha

end BorrowCheck.LLBCA.Call
