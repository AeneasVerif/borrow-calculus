module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksLower
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.CheckedTrace
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsReorg

/-!
# The kill-step carry across the cleanup run of Reorg-EndLifetimes

The callee's runtime `ReorgEnd` steps may rewrite the frames of its callers. A lowering step
writes one node, and the lifetime it drops is dead in the step's context, hence in every reference
context whose live lifetimes are frozen (`no_outlive_frozen`); the lowering lemmas of
`KillStepsOuter.lean` then apply at the depth of the write (`EnvWrite.iterate_outFrames`). The
moving steps and MB-Keep carry when they keep the outer frames, and otherwise go to
`Env.KillCarry.of_gap`. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A write is, at every depth below the current frame, either outside the frames there, or the
    same write there. -/
theorem EnvWrite.iterate_outFrames {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (k : Nat) :
    Env.outFrames^[k] Ω' = Env.outFrames^[k] Ω ∨
      ∃ π', EnvRead (Env.outFrames^[k] Ω) π' old ∧
        EnvWrite (Env.outFrames^[k] Ω) π' new (Env.outFrames^[k] Ω') := by
  induction k generalizing Ω Ω' π with
  | zero => exact .inr ⟨π, hr, hw⟩
  | succ k ih =>
      simp only [Function.iterate_succ_apply]
      by_cases hc : π.pos < Ω.curFrame.bindings.length
      · left
        cases hw with
        | base _ _ hΩ =>
            subst hΩ
            rw [Env.outFrames_update_of_lt Ω _ _ hc]
      · have hle : Ω.curFrame.bindings.length ≤ π.pos := by omega
        exact ih (hr.outFrames_of_ge hle) (hw.outFrames_of_ge hle)

theorem Env.CyclicSetsEq.iterate_outFrames {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω') (k : Nat) :
    Env.CyclicSetsEq (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω') := by
  induction k generalizing Ω Ω' with
  | zero => exact h
  | succ k ih =>
      simp only [Function.iterate_succ_apply]
      exact ih h.outFrames

/-- **The carry up to the sets of the cyclic values** (`Reorg-EnlargeCyclicSets`). -/
theorem Env.KillCarry.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Ω Ω' : Env} {Ξ : BC.LftCtx} (h : Env.CyclicSetsEq Ω Ω') : Env.KillCarry D Δ L Ξ Ω Ξ Ω' := by
  intro k F _ hk
  rw [h.hidden]
  exact hk.of_cyclicSetsEq (Env.CyclicSetsEq.iterate_outFrames h (k + 1))

/-- **The carry across a write keeping the hidden lifetimes**, given the step on the outer frames
    at the depth of the write. -/
theorem Env.KillCarry.of_write {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Ω Ω' : Env} {Ξ : BC.LftCtx} {π : Path} {old new : Value} (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω') (hh : new.hidden = old.hidden)
    (hstep : ∀ (F : Finset Lifetime) (E E' : Env) (π' : Path),
      EnvRead E π' old → EnvWrite E π' new E' →
      Env.CallerKillSteps D Δ Ξ.thaw F Ω.hidden E → Env.CallerKillSteps D Δ Ξ.thaw F Ω.hidden E') :
    Env.KillCarry D Δ L Ξ Ω Ξ Ω' := by
  intro k F _ hk
  have hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden := fun a ha =>
    (hw.hidden_mem_iff_of_eq hr hh a).mp ha
  rcases EnvWrite.iterate_outFrames hr hw (k + 1) with heq | ⟨π', hr', hw'⟩
  · rw [heq]
    exact hk.mono_hidden hhid
  · exact (hstep F _ _ π' hr' hw' hk).mono_hidden hhid

/-- A lifetime dead in the context of a cleanup run is dead in its thawed form, with fewer hidden
    lifetimes. -/
theorem lftDead_of_end {Ξ : BC.LftCtx} {X Y : List Lifetime} (hY : ∀ a ∈ Y, a ∈ X)
    {α : Option Lifetime} (hd : BC.LftDead (Ξ.extend X []) α) : BC.LftDead (Ξ.thaw.extend Y []) α :=
  ((BC.Ctx.Le.extend_thaw Ξ X).trans (BC.Ctx.Le.extend_nil_subset Ξ.thaw hY)).lftDead hd

/-- **The carry across a step of the cleanup run.** The lowerings carry by the lemmas of
    `KillStepsOuter.lean`; the moving steps and MB-Keep carry when they keep the outer frames
    and otherwise go to the gap. -/
theorem Env.KillCarry.reorgEndStep {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormed D Δ (Ξ.extend Ω.hidden []) Ω true)
    (hstep : DirectReorgEnd D Δ (Ξ.extend Ω.hidden []) Ω Ω')
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) :
    Env.KillCarry D Δ L Ξ Ω Ξ Ω' := by
  have hext : (Ξ.extend Ω.hidden []).extend Ω.hidden [] = Ξ.extend Ω.hidden [] :=
    BC.LftCtx.extend_nil_of_live fun x hx => (BC.LftCtx.extend_nil_live _ _ x).2 (Or.inr hx)
  have hwfb := hwf.bindingsWf
  rw [hext] at hwfb
  have hdead : ∀ {α : Option Lifetime}, BC.LftDead (Ξ.extend Ω.hidden []) α →
      BC.LftDead (Ξ.thaw.extend Ω.hidden []) α :=
    fun hd => lftDead_of_end (fun _ h => h) hd
  have hgap : Env.KillCarry D Δ L Ξ Ω Ξ Ω' := by
    by_cases hout : Ω'.outFrames = Ω.outFrames
    · exact Env.KillCarry.of_outFrames_eq hout hhid
    · exact Env.KillCarry.of_gap (.reorgEndStep hwf hstep hout)
  cases hstep with
  | deadMutBorrow hr hw =>
      have hd := (Env.wellFormed_read_at hwfb hr hwf.declsWf).2.1
      exact Env.KillCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.deadMutBorrow h hr' (hdead hd) hw'
  | deadShrBorrow hr hw =>
      have hd := (Env.wellFormed_read_at hwfb hr hwf.declsWf).1
      exact Env.KillCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.deadShrBorrow h hr' (hdead hd) hw'
  | shrBorrowKeep hr hd _ hw =>
      exact Env.KillCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.shrBorrowKeep h hr' (hdead hd) hw'
  | shrBorrowKill hr hd hw =>
      have hle := (Env.wellFormed_read_at hwfb hr hwf.declsWf).1
      exact Env.KillCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.shrBorrowKill h hr' (hdead (BC.LftDead.leDead hd hle)) hw'
  | shrLoan hr _ hw =>
      exact Env.KillCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.shrLoan h hr' hw'
  | mutBorrowKeep => exact hgap
  | mutBorrowKill => exact hgap
  | virtualMutLoan => exact hgap
  | fakeMutLoan hr _ hw =>
      exact Env.KillCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.fakeMutLoan h hr' hw'
  | cyclicMutBorrowKeep hr hw =>
      have hd := (Env.wellFormed_read_at hwfb hr hwf.declsWf).2.1
      exact Env.KillCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.cyclicMutBorrowKeep h hr' (hdead hd) hw'
  | cyclicMutLoan hr _ hw =>
      exact Env.KillCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.cyclicMutLoan h hr' hw'
  | mutBorrowCyclic => exact hgap
  | pinnedMutBorrowKill => exact hgap
  | pinnedMutBorrowCyclic => exact hgap
  | cyclicMutBorrow => exact hgap
  | resBorrowKeep hr hd _ hw =>
      exact Env.KillCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.resBorrowKeep h hr' (hdead hd) hw'
  | resBorrowActivate => exact hgap
  | resBorrowCyclic => exact hgap
  | cyclicResBorrow => exact hgap
  | cyclicResBorrowMutReturn => exact hgap
  | cyclicResBorrowKeep hr hd _ hw =>
      exact Env.KillCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.cyclicResBorrowKeep h hr' (hdead hd) hw'
  | activatedResBorrow hr hα hβ hw =>
      subst hα hβ
      exact Env.KillCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.activatedResBorrow h (fun _ hd => hdead hd) hr' hw'
  | resLoanKeep hr hd _ hw =>
      exact Env.KillCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.resLoanKeep h hr' (hdead hd) hw'
  | activatedResLoan hr hα hβ hw =>
      subst hα hβ
      exact Env.KillCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.activatedResLoan h (fun _ hd => hdead hd) hr' hw'
  | enlargeCyclicSets he => exact Env.KillCarry.of_cyclicSetsEq he.cyclicSetsEq

/-- **The carry across a checked cleanup run**, whose context keeps the hidden lifetimes of its
    source. -/
theorem Env.KillCarry.reorgEndChecked {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Γs : BC.LftCtx} {Alpha : Finset Lifetime} {X : List Lifetime} {Ω Ω' : Env}
    (hhw : Env.HiddenWfEnd Γs Alpha Ω) (hX : ∀ a, a ∈ Ω.hidden ↔ a ∈ X)
    (hsteps : ReorgEnd.Checked D Δ ((Γs.killSet Alpha).extend X []) Ω Ω') :
    Env.KillCarry D Δ L (Γs.killSet Alpha) Ω (Γs.killSet Alpha) Ω' := by
  have hctx₀ : (Γs.killSet Alpha).extend X [] = (Γs.killSet Alpha).extend Ω.hidden [] :=
    BC.LftCtx.extend_nil_congr _ fun a => (hX a).symm
  rw [hctx₀] at hsteps
  induction hsteps with
  | refl => exact Env.KillCarry.refl _ _
  | @tail b c hprefix hlast ih =>
      have hh' := (Env.HiddenWfEnd.reorgEnd_selfref
        (ReorgEnd.Checked.toReorgEnd (.tail hprefix hlast)) hhw).1
      obtain ⟨hwf, -, hstep, -⟩ := hlast
      have hh := (Env.HiddenWfEnd.reorgEnd_selfref (ReorgEnd.Checked.toReorgEnd hprefix) hhw).1
      have hctx : (Γs.killSet Alpha).extend b.hidden [] =
          (Γs.killSet Alpha).extend Ω.hidden [] :=
        BC.LftCtx.extend_nil_congr _ hh
      rw [← hctx] at hwf hstep
      exact ih.trans (Env.KillCarry.reorgEndStep hwf hstep
        fun a ha => (hh a).mpr ((hh' a).mp ha))

/-- **The carry across the batch of hard shared borrows**: each step is
    ReorgEnd-SharedBorrow-Kill on a shared borrow of the source, whose current lifetime is below
    its initial one. -/
theorem Env.KillCarry.shrEnvEnd {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hsteps : ShrEnvEnd (Ξ.extend Ω.hidden []) Ω Ω')
    (hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Ξ.extend Ω.hidden []) α (some α₀)) :
    Env.KillCarry D Δ L Ξ Ω Ξ Ω' ∧ ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := by
  induction hsteps with
  | refl => exact ⟨Env.KillCarry.refl _ _, fun _ => Iff.rfl⟩
  | @tail b c hprefix hlast ih =>
      obtain ⟨hk, hh⟩ := ih
      cases hlast with
      | kill hr hd hw =>
          have hle := hsb _ _ _ _ _ _ (ShrEnvEnd.shrBorrow_read_back hprefix hr)
          refine ⟨hk.trans (Env.KillCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
            Env.KillStepsOutside.shrBorrowKill h hr'
              (lftDead_of_end (fun a ha => (hh a).mp ha) (BC.LftDead.leDead hd hle)) hw'),
            fun a => (hw.hidden_mem_iff_of_eq hr rfl a).trans (hh a)⟩

end BorrowCheck.LLBCA.Call

end
