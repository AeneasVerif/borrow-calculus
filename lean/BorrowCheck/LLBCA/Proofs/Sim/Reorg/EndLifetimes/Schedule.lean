module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.Evidence
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.VarFrozenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.KillStepBound
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.Ncd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.ForgetBound
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.SubtypeDescent
public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Typing.EndableGate

public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HardStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.ReservedReturn
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedReturn
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedReturnShared
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.DissolveStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ReservedActivation
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.PairedNormalization
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedActivateShared
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedCyclicActivateShared
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins
import all BorrowCheck.LLBCA.Proofs.ProtWP2

@[expose] public section

namespace BorrowCheck.LLBCA

open private ReturnObservation ReturnObservation.At Value.returnObservations
  ReturnObservation.mem_head Value.returnObservations_read Read.returnObservations
  Write.returnObservation_head SubtypeSteps.returnObservations EnvWrite.returnObservation_origin
  ReturnObservation.symbolic_at ReturnObservation.conditional_at
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins

open scoped Classical

/-- **The outer mutable borrows, from the outer part of `frozen_kill_steps`.** A mutable borrow outside the current
    frame, at a position BC does not see, whose initial lifetime dies in `Ξh`, keeps its kill-step
    in `Ξh`: its initial lifetime is neither hidden (hidden lifetimes are live in `Ξh`), so the
    borrow lies in no folded value hiding it, nor frozen (frozen lifetimes are live in
    `kill(Γ, Α)`). -/
private theorem Env.ReorgInvariant.outer_mutBorrow_killStep {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hfks : Env.OuterKillSteps D Δ (Γ.kill Alpha) Ω) {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hout : Ω.OutsideCurFrame π)
    (hvis : ¬ Ω.VisiblePath π)
    (hdead : ¬ BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀) :
    BC.Subtype D Δ.toBC ((Env.hctx (Γ.kill Alpha) Ω).killOpt (some α₀)) ∅ w.toBC τ_p := by
  have hnhid : α₀ ∉ Ω.hidden := fun h =>
    hdead ((Env.hctx_live_mem_iff _ _ α₀).2 (Or.inr h))
  have hnfr : α₀ ∉ (Γ.kill Alpha).frozen := fun h =>
    hdead ((Env.hctx_live_mem_iff _ _ _).2 (.inl ((Γ.kill Alpha).frozenLive h)))
  have hnin : ¬ Ω.InsideFoldedHidingChain π α₀ := by
    rintro ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, -, -, hrf, hη | ⟨η, -, hη⟩⟩
    · exact hnhid (hrf.hidden_subset α₀ (by simp [Value.hidden, hη]))
    · exact Env.notMem_chain_of_not_hidden hnhid η hη
  obtain ⟨hlive, hkill⟩ := hfks π ℓ α₀ α τ_p_0 τ_p w hr hvis hout
    (fun h => (Finset.mem_union.mp h).elim hnfr fun h' => hnhid (List.mem_toFinset.mp h'))
    hnin
  cases α with
  | none => exact (hlive rfl).mono (BC.Ctx.Le.kill_self _ _)
  | some a => exact hkill (by simp)

/-- Proof-only (case N, `reports/bc3-callerloan-reveal.md` §5, `reports/bc3-r22w1-caseN.md`):
    below a typed container `y` (pinned or cyclic mutable borrow, folded ADT value) at a visible
    path of a named binding of a frame outside the current one, every node `u` other than a
    mutable borrow, read along a path crossing no forgettability source, whose hard head is not
    live in `Γh`, has an ancestor-or-self `w` below `y` whose BC view is forgettable in `Γh`.
    It is `outer_revealed_covered` (`Env.OuterRevealedCovered`) at a state of the phase
    (`Env.SimInvariant.outerContentCovered`). -/
def Env.OuterContentCovered (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Ω : Env) :
    Prop :=
  ∀ (pos : Nat) (x : String) (root : Value) (Q₀ : PathElems) (e : PathElem) (R : PathElems)
    (y c u : Value),
    Ω.curFrame.bindings.length ≤ pos →
    Ω.bindings[pos]? = some (BC.Binder.named x, root) →
    root.VisibleAlong Q₀ → Read root Q₀ y → y.IsContentContainer → y.childAt e = some c →
    Read c R u → root.ForgetFreeAlong (Q₀ ++ e :: R) →
    (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ u.HardHeadLive Γh →
    ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC Γh Α inside w.toBC

/-- The outer-frame facts of the runtime phase of `Reorg-EndLifetimes` at a state `Ω`:
    `frozen_kill_steps(kill(Γ, Α), Ω)`, `outer_frozen(Γ, Ω)`, no cycle entry at a visible
    outer path (`Env.OuterCycleFree`), and the forgettable covers of the revealed heads in the
    contents of the outer typed containers (`Env.OuterContentCovered`).
    `Env.ReorgInvariant` carries none of them; they follow from the phase entry and the trace
    reaching `Ω` (`Env.SimInvariant.phaseOuterFacts_entry`,
    `Env.SimInvariant.phaseOuterFacts_batch`). -/
def Env.PhaseOuterFacts (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  Env.OuterKillSteps D Δ (Γ.kill Alpha) Ω ∧ Env.OuterFrozen Γ Ω ∧ Ω.OuterCycleFree ∧
    Env.OuterContentCovered D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω

/-- At a visible path of a named binding of an outer frame, the initial lifetimes are frozen in
    `Γ^Ω` (`outer_frozen`), hence live in `Ξh`: those of `Γ` by `no_outlive_frozen`, those of
    `frz(Γ, Ω)` because they are hidden. -/
private theorem Env.ReorgInvariant.outer_visible_initLfts_live {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hof : Env.OuterFrozen Γ Ω)
    {pos : Nat} {x : String} {root u : Value} {Q : PathElems}
    (hpos : Ω.curFrame.bindings.length ≤ pos)
    (hget : Ω.bindings[pos]? = some (BC.Binder.named x, root)) (hread : Read root Q u)
    (hvis : Ω.VisiblePath ⟨pos, Q⟩) :
    ∀ a ∈ u.initLfts, BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) a := by
  obtain ⟨x', v, hv, hvisv⟩ := hvis
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (hget.symm.trans hv))
  have hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings := by
    have hp := hget
    rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_right hpos] at hp
    rw [Env.outFrames_bindings]
    exact List.mem_of_getElem? hp
  intro a ha
  rcases Finset.mem_union.mp (show a ∈ Γ.frozen ∪ Env.frz Γ Ω from
      hof x root hmem (Finset.mem_union_right _ (hread.initLfts_subset hvisv ha))) with h | h
  · exact (Env.hctx_live_mem_iff _ _ _).2 (.inl (hinv.group.frozen_live h))
  · exact (Env.hctx_live_mem_iff _ _ _).2 (.inr (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω h)))

/-- A path crossing no forgettability source enters no forgettability source on the way. -/
private theorem Value.ForgetFreeAlong.at :
    ∀ {v y : Value} {Q R : PathElems} {e : PathElem},
      v.ForgetFreeAlong (Q ++ e :: R) → Read v Q y → y.forgetSourceAt e = none
  | v, y, [], R, e, hf, hr => by
      obtain rfl : y = v := Read.det hr (.base rfl rfl)
      exact hf.1
  | v, y, e' :: Q, R, e, hf, hr => by
      obtain ⟨c, hc, hrest⟩ := Read.cons_iff.mp hr
      exact Value.ForgetFreeAlong.at (hf.2 c hc) hrest

/-- The hard heads of a frozen value are live. -/
private theorem Value.Frozen.hardHeadLive {Γh : BC.LftCtx} {u : Value} (h : u.Frozen Γh) :
    u.HardHeadLive Γh := by
  cases u with
  | mutLoan => exact Γh.frozenLive h.1
  | mutBorrow => exact Γh.frozenLive h.1
  | resLoan => exact ⟨fun _ => Γh.frozenLive h.1, Γh.frozenLive h.2.2.1⟩
  | resBorrow => exact ⟨Γh.frozenLive h.1, Γh.frozenLive h.2.2.1⟩
  | cyclicResLoan => exact Γh.frozenLive h.1
  | cyclicResBorrow => exact Γh.frozenLive h.1
  | lit | var | tuple | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResLoan | activatedResBorrow | box | adt | variants | bot | fnPtr | ifThenElse =>
      trivial

/-- A well-formed typed container whose child `toBC` does not convert is a content container:
    an unfolded ADT value converts its fields, and a well-formed set of variants has an entry for
    its actual constructor. -/
private theorem Value.IsTypedContainer.isContentContainer {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {a : Bool} {y c : Value} {e : PathElem}
    (h : y.IsTypedContainer) (hw : y.WellFormed D Δ Γ Α a) (hc : y.childAt e = some c)
    (hv : y.visibleChildAt e = none) :
    y.IsContentContainer := by
  cases y with
  | adt T n cons =>
      cases cons with
      | false => trivial
      | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
            simp_all [Value.childAt, Value.visibleChildAt]
  | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow => trivial
  | variants =>
      exact absurd hw.variants_lt_length_ksb (Nat.not_lt.mpr h)
  | _ => simp [Value.IsTypedContainer] at h

/-- **The residual heads of the outer frames** (Q6). A node `u` with a dying hard head, read in a
    named binding of a frame outside the current one along a path crossing no forgettability
    source, below no node whose BC view is forgettable in `Ξh = kill(Γ, Α) ∪ {hidden(Ω), ∅}`, is
    covered in `Ξh` by the forgettability of its BC view or by its own kill-step (for a mutable
    borrow, the kill-step of its content only: the content is covered on its own,
    `Env.ReorgInvariant.outer_hardCovered`). Such a head was revealed by the callee
    (`reports/bc3-callerloan-reveal.md` §1–3). The mutable borrows by `frozen_kill_steps`
    (`outer_mutBorrow_killStep`); every head at a visible path by `outer_frozen` (its initial
    lifetimes are live, so is the `β₀ ≥ α₀` of a reserved borrow; no cyclic reserved borrow is
    visible there); at an invisible path, every head below a type-variable value (frozen), and
    every other head below a typed container at a visible outer path (a pinned or cyclic mutable
    borrow, an activated reserved loan or borrow, a folded ADT value): a forgettable ancestor by
    `Env.OuterContentCovered`, excluded by `hnf`. -/
private theorem Env.ReorgInvariant.outerHead_selfref {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {pos : Nat} {x : String} {root u : Value}
    {Q : PathElems} (hpos : Ω.curFrame.bindings.length ≤ pos)
    (hget : Ω.bindings[pos]? = some (BC.Binder.named x, root)) (hread : Read root Q u)
    (hfree : root.ForgetFreeAlong Q)
    (hnf : ∀ Q₁ Q₂ w, Q = Q₁ ++ Q₂ → Read root Q₁ w →
      ¬ ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) Α inside
        w.toBC)
    (hhard : ¬ u.HardHeadLive (Env.hctx (Γ.kill Alpha) Ω)) :
    (∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) Α inside
        u.toBC) ∨
      (∃ (w : Value) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty),
        u = .mutBorrow ℓ α₀ α τ_p_0 τ_p w ∧
        BC.Subtype D Δ.toBC ((Env.hctx (Γ.kill Alpha) Ω).killOpt (some α₀)) ∅ w.toBC
          τ_p) ∨
      u.KillStepCovered D Δ (Env.hctx (Γ.kill Alpha) Ω) := by
  obtain ⟨hfks, hof, hcf, hcov⟩ := hfacts
  have hr : EnvRead Ω ⟨pos, Q⟩ u := .base (by simp only [Env.lookup, hget, Option.map_some]) hread
  by_cases hvis : Ω.VisiblePath ⟨pos, Q⟩
  · have hl := hinv.outer_visible_initLfts_live hof hpos hget hread hvis
    cases u with
    | mutBorrow =>
        exact absurd (hl _ (by simp [Value.initLfts])) hhard
    | mutLoan =>
        exact absurd (hl _ (by simp [Value.initLfts])) hhard
    | resLoan =>
        exact absurd ⟨fun _ => hl _ (by simp [Value.initLfts]), hl _ (by simp [Value.initLfts])⟩
          hhard
    | cyclicResLoan =>
        exact absurd (hl _ (by simp [Value.initLfts])) hhard
    | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
        have hα₀ := hl α₀ (by simp [Value.initLfts])
        have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf
        exact absurd ⟨hα₀, hw.2.2.1.live hα₀⟩ hhard
    | cyclicResBorrow =>
        exact absurd (hcf hr hvis hpos) (by simp [Value.isCycleEntry])
    | lit | var | tuple | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | activatedResLoan | activatedResBorrow | box | adt | variants | bot | fnPtr | ifThenElse =>
        exact absurd trivial hhard
  · cases u with
    | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
        exact .inr (.inl ⟨w, ℓ, α₀, α, τ_p_0, τ_p, rfl,
          outer_mutBorrow_killStep hfks hr hpos hvis hhard⟩)
    | mutLoan | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow =>
        have hD := hinv.wellFormed.declsWf
        rcases Read.visibleAlong_cover' hread with
          hQv | ⟨Q₀, e, R, y, c, rfl, hQ₀, hy, hyc, hyv, hcR⟩
        · exact absurd ⟨x, root, hget, hQv⟩ hvis
        have hfe := Value.ForgetFreeAlong.at hfree hy
        obtain ⟨Α, hwfy⟩ := (hinv.wellFormed.bindingsWf _ (List.mem_of_getElem? hget)).read hy hD
        rcases Value.visibleBlocked_cases hyc hyv with
          ⟨name, rfl⟩ | htc | ⟨α₀', α', τ_f, τs, rfl⟩ |
            ⟨ℓ', α₀', α', τ_p', vis, β₀, β, τ_f, τs, rfl⟩ | ⟨vis, ℓ', Α_c, β₀, β, τ_f, τs, rfl⟩ |
            ⟨τ, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · obtain ⟨τ, -, -, -, hfz, -⟩ := hwfy
          exact absurd (Value.Frozen.hardHeadLive (Value.Frozen.read hfz hcR)) hhard
        · by_cases hmc : y.IsContentContainer
          · obtain ⟨R₁, R₂, w, rfl, hR₁, hfw⟩ := hcov pos x root Q₀ e R y c _ hpos hget hQ₀ hy hmc
              hyc hcR hfree (fun _ _ _ _ _ _ h => by cases h) hhard
            exact absurd hfw (hnf (Q₀ ++ e :: R₁) R₂ w (by simp)
              (hy.append (Read.cons_iff.mpr ⟨c, hyc, hR₁⟩)))
          · exact absurd (Value.IsTypedContainer.isContentContainer htc hwfy hyc hyv) hmc
        · cases e with
          | loan => simp [Value.forgetSourceAt] at hfe
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyc
        · cases e with
          | loan => simp [Value.forgetSourceAt] at hfe
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyc
        · cases e with
          | loan => simp [Value.forgetSourceAt] at hfe
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyc
        · cases e with
          | bot => simp [Value.forgetSourceAt] at hfe
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hyc
        · cases e with
          | bot => simp [Value.forgetSourceAt] at hfe
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hyc
        · cases e with
          | bot => simp [Value.forgetSourceAt] at hfe
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hyc
    | lit | var | tuple | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | activatedResLoan | activatedResBorrow | box | adt | variants | bot | fnPtr | ifThenElse =>
        exact absurd trivial hhard

/-- A strict prefix of `Q ++ [e]` is a prefix of `Q`. -/
private theorem List.prefix_of_append_singleton {α : Type} {Q Q₁ Q₂ : List α} {e : α}
    (h : Q ++ [e] = Q₁ ++ Q₂) (hne : Q₂ ≠ []) : ∃ Q₂', Q = Q₁ ++ Q₂' := by
  obtain ⟨Q₂', e', rfl⟩ := List.eq_nil_or_concat Q₂ |>.resolve_left hne
  rw [List.concat_eq_append, ← List.append_assoc] at h
  exact ⟨Q₂', (List.append_inj' h rfl).1⟩

/-- **A named binding of an outer frame is covered** in `Ξh`: a node whose BC view is forgettable
    in `Ξh` by that forgettability; below a forgettability source by its forgettability (local
    well-formedness, in `Ξh`); elsewhere through its live heads and the residual heads of
    `Env.ReorgInvariant.outerHead_selfref`, below no forgettable node. -/
private theorem Env.ReorgInvariant.outer_hardCovered {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω) {pos : Nat} {x : String} {root : Value}
    (hpos : Ω.curFrame.bindings.length ≤ pos)
    (hget : Ω.bindings[pos]? = some (BC.Binder.named x, root)) :
    ∀ {Q : PathElems} {u : Value}, Read root Q u → root.ForgetFreeAlong Q →
      (∀ Q₁ Q₂ w, Q = Q₁ ++ Q₂ → Q₂ ≠ [] → Read root Q₁ w →
        ¬ ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) Α inside
          w.toBC) →
      ∀ {Α : BC.LftSet} {a : Bool}, u.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) Α a →
      u.HardCovered D Δ (Env.hctx (Γ.kill Alpha) Ω) := by
  have hD := hinv.wellFormed.declsWf
  intro Q u
  induction hsize : sizeOf u using Nat.strong_induction_on generalizing Q u with
  | h n ih =>
      subst hsize
      intro hread hfree hnf Α a hwf
      by_cases hfu : ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω)
          Α inside u.toBC
      · obtain ⟨Α', inside, hf⟩ := hfu
        exact .forgettable hf
      have hnf' : ∀ Q₁ Q₂ w, Q = Q₁ ++ Q₂ → Read root Q₁ w →
          ¬ ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) Α inside
            w.toBC := by
        intro Q₁ Q₂ w hQ hw
        by_cases hQ₂ : Q₂ = []
        · subst hQ₂
          rw [List.append_nil] at hQ
          subst hQ
          rw [Read.det hw hread]
          exact hfu
        · exact hnf Q₁ Q₂ w hQ hQ₂ hw
      have hchild : ∀ {e : PathElem} {c : Value}, u.childAt e = some c →
          u.forgetSourceAt e = none → c.HardCovered D Δ (Env.hctx (Γ.kill Alpha) Ω) :=
        fun {e c} hc hs => by
          obtain ⟨Αc, hwc⟩ := hwf.read (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩) hD
          refine ih (sizeOf c) (Value.sizeOf_childAt hc) rfl
            (hread.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩))
            (Value.ForgetFreeAlong.snoc hread hfree hs) ?_ hwc
          intro Q₁ Q₂ w hQ hQ₂ hw
          obtain ⟨Q₂', hQ'⟩ := List.prefix_of_append_singleton hQ hQ₂
          exact hnf' Q₁ Q₂' w hQ' hw
      by_cases hh : u.HardHeadLive (Env.hctx (Γ.kill Alpha) Ω)
      · exact .node hh fun e c hc hs => hchild hc hs
      · rcases hinv.outerHead_selfref hfacts hpos hget hread hfree hnf' hh with
          ⟨Α', inside, hf⟩ | ⟨w, ℓ, α₀, α, τ_p_0, τ_p, rfl, hk⟩ | hks
        · exact .forgettable hf
        · exact .killStep rfl hk (hchild (e := .deref) rfl rfl)
        · exact hks.hardCovered

/-- **The endable evidence in `Ξh` of a read with a dying hard head**, or its own kill-step.
    A read starts at a binding: an anonymous one is forgettable in `Ξh` (`anon_droppable`, every
    frame); a named one of the current frame is endable (lifted to `Ξh`), has no hard head, or is
    covered (`Value.HardCovered`); a named one of an outer frame is covered
    (`Env.ReorgInvariant.outer_hardCovered`). -/
private theorem Env.ReorgInvariant.envRead_evidenceH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {π : Path} {target : Value}
    (htarget : EnvRead Ω π target)
    (hhard : ¬ target.HardHeadLive (Env.hctx (Γ.kill Alpha) Ω)) :
    target.EndableEvidence D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
        (Alpha.filter (· ∉ Ω.hidden)) ∨
      target.KillStepCovered D Δ (Env.hctx (Γ.kill Alpha) Ω) := by
  cases htarget with
  | @base root hlook hinner =>
      obtain ⟨binding, hget, hroot⟩ := Option.map_eq_some_iff.mp hlook
      have hmem : binding ∈ Ω.bindings := List.mem_of_getElem? hget
      have hrootRead : EnvRead Ω ⟨π.pos, []⟩ root := EnvRead.base hlook (Read.base rfl rfl)
      obtain ⟨binder, root'⟩ := binding
      change root' = root at hroot
      subst root'
      cases binder with
      | anon =>
          exact .inl (hinv.read_evidenceH hrootRead (.forgettable rfl
            (by rw [hinv.killSet_hidden]; exact BorrowCheck.BC.Ctx.Le.refl _)
            (hinv.anonDroppable (b := .anon) (v := root) hmem rfl)) hinner)
      | named x =>
          by_cases hcur : π.pos < Ω.curFrame.bindings.length
          · have hmemCur : (BC.Binder.named x, root) ∈ Ω.curFrame.bindings :=
              List.mem_of_getElem? (by rw [Env.curFrame_bindings_getElem? hcur]; exact hget)
            rcases hinv.endable hmemCur with hend | hnh | hcov
            · exact .inl (hinv.read_evidenceH hrootRead
                (.endable rfl (hinv.endable_namedH hend)) hinner)
            · exact absurd (hnh.read hinner).hardHeadLive hhard
            · exact hinv.hardCovered_evidenceH hrootRead hcov hinner hhard
          · exact hinv.hardCovered_evidenceH hrootRead
              (hinv.outer_hardCovered hfacts (Nat.le_of_not_lt hcur) hget (.base rfl rfl) trivial
                (fun Q₁ Q₂ _ hQ hQ₂ _ => absurd (List.append_eq_nil_iff.mp hQ.symm).2 hQ₂)
                (hinv.wellFormed.bindingsWf _ hmem))
              hinner hhard

/-- The hard heads whose BC view carries no LLBCα content: their Forgettable rules state a BC
    forgettability of that view (or of a mutable loan of it). -/
private def Value.ContentFreeHead : Value → Prop
  | .mutLoan .. | .cyclicMutLoan .. | .cyclicResLoan .. | .cyclicResBorrow .. => True
  | .resBorrow false .. | .resLoan false .. => True
  | _ => False

/-- **LLBCα forgettability of a content-free head gives an endable source of its BC view**, from
    the BC premise of its Forgettable rule, with no `Forgettable.toBC` (S4). -/
private theorem Forgettable.headSource_ofBC {Δ : TyVarCtx} {Γ Γv Γf : BC.LftCtx}
    {Alpha : Finset Lifetime} {Αf : BC.LftSet} {inside : Bool} {v : Value}
    (hle : BC.Ctx.Le Γf (Γ.kill Alpha)) (hf : Forgettable D Δ Γf Αf inside v)
    (hcf : v.ContentFreeHead) :
    BCValueEndableSource D Δ Γ Γv Alpha v.toBC := by
  have hloan : ∀ {β : Option Lifetime} {τ : BC.Ty},
      BC.Forgettable D Δ.toBC Γf Αf inside
        (.mutLoan (β >>= fun a => pure (BC.LftVar.free a)) τ) →
      BCValueEndableSource D Δ Γ Γv Alpha τ := fun hbc =>
    BCValueEndableSource_of_forgettable
      ((BC.Forgettable.subtype (.mutLoanRightOld rfl rfl (.reflOld rfl)) hbc).mono hle)
  cases v with
  | mutLoan vis =>
      cases hf with
      | mutLoan htarget hbc =>
          cases htarget
          cases vis
          · simp only [Value.toBC]; exact hloan (β := some _) hbc
          · simp only [Value.toBC]; exact BCValueEndableSource_of_forgettable (hbc.mono hle)
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutLoan vis =>
      cases hf with
      | cyclicMutLoan htarget hbc =>
          cases htarget
          cases vis
          · simp only [Value.toBC]; exact hloan hbc
          · simp only [Value.toBC]; exact BCValueEndableSource_of_forgettable (hbc.mono hle)
      | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan vis =>
      cases hf with
      | cyclicResLoan htarget hbc =>
          cases htarget
          cases vis
          · simp only [Value.toBC]; exact hloan (β := some _) hbc
          · simp only [Value.toBC]; exact BCValueEndableSource_of_forgettable (hbc.mono hle)
      | _ => simp only [reduceCtorEq] at *
  | cyclicResBorrow =>
      cases hf with
      | cyclicResBorrow htarget hbc =>
          cases htarget
          simp only [Value.toBC]; exact BCValueEndableSource_of_forgettable (hbc.mono hle)
      | _ => simp only [reduceCtorEq] at *
  | resBorrow res =>
      cases res
      · cases hf with
        | resBorrow htarget hbc =>
            cases htarget
            simp only [Value.toBC]; exact BCValueEndableSource_of_forgettable (hbc.mono hle)
        | _ => simp only [reduceCtorEq] at *
      · simp [Value.ContentFreeHead] at hcf
  | resLoan res _ _ _ _ _ vis =>
      cases res
      · cases hf with
        | resLoan htarget _ _ hbc =>
            cases htarget
            cases vis
            · simp only [Value.toBC]; exact hloan hbc
            · simp only [Value.toBC]; exact BCValueEndableSource_of_forgettable (hbc.mono hle)
        | _ => simp only [reduceCtorEq] at *
      · simp [Value.ContentFreeHead] at hcf
  | _ => simp [Value.ContentFreeHead] at hcf

/-- The evidence for a value read in `Ω` whose hard head `a` dies: its own kill-step
    (`Value.KillStepCovered`), an endable source of its BC view in `Ξh`, or its LLBCα
    forgettability, kept as such for the heads whose BC view carries LLBCα content (S4). -/
private theorem Env.ReorgInvariant.killCovered_or_source {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {π : Path} {v : Value} {a : Lifetime} (hr : EnvRead Ω π v)
    (hd : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a))
    (hnh : v.HardHeadLive (Env.hctx (Γ.kill Alpha) Ω) →
      BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) a) :
    v.KillStepCovered D Δ (Env.hctx (Γ.kill Alpha) Ω) ∨
      BCValueEndableSource D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
        (Alpha.filter (· ∉ Ω.hidden)) v.toBC ∨
      ∃ (Αf : BC.LftSet) (inside : Bool) (Γf : BC.LftCtx),
        BC.Ctx.Le Γf (Env.hctx (Γ.kill Alpha) Ω) ∧ Forgettable D Δ Γf Αf inside v := by
  have hDw := hinv.wellFormed.declsWf
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hDw
  rcases hinv.envRead_evidenceH hfacts hr (fun h => hd.not_live (hnh h)) with he | hk
  · rcases he.forgettable_or_source hDw hw (hinv.allValid.read_hctx hr) with
      ⟨Αf, inside, Γf, hle, hf⟩ | hs
    · exact .inr (.inr ⟨Αf, inside, Γf, by rwa [hinv.killSet_hidden] at hle, hf⟩)
    · exact .inr (.inl hs)
  · exact .inl hk

/-- The dead-borrow facts of a value read in `Ω` whose lifetime `a` is dead in `Ξh`, in `Ξh`. -/
private theorem Env.ReorgInvariant.deadBorrowH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {π : Path} {v : Value} {a : Lifetime} (hr : EnvRead Ω π v)
    (hd : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a))
    (hnh : v.HardHeadLive (Env.hctx (Γ.kill Alpha) Ω) →
      BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) a)
    (hks : v.KillStepCovered D Δ (Env.hctx (Γ.kill Alpha) Ω) →
      BCValueDeadBorrow D Δ (Env.hctx (Γ.kill Alpha) Ω) v.toBC)
    (hfg : ∀ {Αf : BC.LftSet} {inside : Bool} {Γf : BC.LftCtx},
      BC.Ctx.Le Γf (Env.hctx (Γ.kill Alpha) Ω) → Forgettable D Δ Γf Αf inside v →
      BCValueDeadBorrow D Δ (Env.hctx (Γ.kill Alpha) Ω) v.toBC) :
    BCValueDeadBorrow D Δ (Env.hctx (Γ.kill Alpha) Ω) v.toBC := by
  have hDw := hinv.wellFormed.declsWf
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hDw
  rcases hinv.killCovered_or_source hfacts hr hd hnh with hk | hs | ⟨Αf, inside, Γf, hle, hf⟩
  · exact hks hk
  · have h := hs.deadBorrow hDw (hw.weak hDw).toBCWF (hw.weak hDw).toBC_closed
    rwa [hinv.killSet_hidden] at h
  · exact hfg hle hf

/-- The dead-borrow fact of a mutable borrow from its LLBCα forgettability: the premise of
    Forgettable-MutableBorrow, with no `Forgettable.toBC` of its content (S4). -/
private theorem Forgettable.mutBorrow_deadBorrow {Δ : TyVarCtx} {Ξ Γf : BC.LftCtx}
    {Αf : BC.LftSet} {inside : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v : Value}
    (hle : BC.Ctx.Le Γf Ξ) (hf : Forgettable D Δ Γf Αf inside (.mutBorrow ℓ α₀ α τ_p_0 τ_p v)) :
    BCValueDeadBorrow D Δ Ξ (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).toBC := by
  cases hf with
  | mutBorrow htarget hsub _ =>
      injection htarget
      subst_vars
      simp only [Value.toBC, BCValueDeadBorrow]
      intro hd
      rw [BC.LftVar.toFree?_monadLift] at hd
      have h := hsub.mono (hle.kill _)
      rwa [BC.LftCtx.kill_eq_of_dead hd] at h
  | _ => simp only [reduceCtorEq] at *



private theorem Env.ReorgInvariant.pending_resLoan_current {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {π : Path} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β : Option Lifetime}
    {α : Option Lifetime} {p f : BC.Ty} {ts : List BC.Ty} {current : Value}
    (hr : EnvRead Ω π (.resLoan res ℓ α₀ α p current vis β₀ β f ts))
    (hd : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀)) :
    HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ current p ∧
      Forgettable D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ true current := by
  have hDw := hinv.wellFormed.declsWf
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf
  cases res with
  | false => exact (hw.2.2.2.2.2.2.2.1 rfl).2
  | true =>
      rcases hinv.killCovered_or_source hfacts hr hd (fun h => h.1 rfl) with hk | hs |
        ⟨Αf, inside, Γf, hle, hfg⟩
      · exact (hk.elim rfl).elim
      rotate_left
      · -- the premises of Forgettable-ReservedLoan, with no BC round trip (S4)
        cases hfg with
        | resLoan htarget hsub hfc _ =>
            cases htarget
            have hα := BC.LftDead.leDead hd hw.1
            have ht := hsub.mono (hle.kill _)
            rw [BC.LftCtx.kill_eq_of_dead hα] at ht
            refine ⟨ht, (hfc.change_alpha_inside (Α' := ∅)).mono hle fun η hη _ => ?_⟩
            exact (Env.hctx_live_mem_iff _ _ η).2 (Or.inr ((hr.append
              (.resLoan rfl rfl (.base rfl rfl))).hidden_subset η hη))
        | _ => simp only [reduceCtorEq] at *
      have hdb : BCValueDeadBorrow D Δ (Env.hctx (Γ.kill Alpha) Ω)
          (Value.resLoan true ℓ α₀ α p current vis β₀ β f ts).toBC := by
        have h := hs.deadBorrow hDw (hw.weak hDw).toBCWF (hw.weak hDw).toBC_closed
        rwa [hinv.killSet_hidden] at h
      simp only [Value.toBC, BCValueDeadBorrow] at hdb
      obtain ⟨ht, hf⟩ := hdb.1
        (by rw [BC.LftVar.toFree?_monadLift]; exact .leDead hd hw.1)
      exact ⟨ht, Forgettable.of_toBC hinv.wellFormed.declsWf
        (hw.2.2.2.1.to_empty_alpha (hHL := (hr.append (.resLoan rfl rfl (.base rfl rfl))).hiddenLive_hctx _)
          (fun _ h => BC.LftSet.dead_of_mem_filterLe hd h))
        (hinv.allValid.read_hctx hr).2.2.2.2.1 rfl hf
        ((hr.append (.resLoan rfl rfl (.base rfl rfl))).hiddenLive_hctx _)
        (Value.AnchorsDead.hctx_iff_hctx.mp (hr.resLoan_anchorsDead
          (fun b v hp => hinv.hiddenWf.2.2.2.2 b v hp) (Iff.rfl.mp hd)))⟩

private theorem Env.ReorgInvariant.pending_resBorrow_return {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {π : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Ty} {ts : List BC.Ty}
    (hr : EnvRead Ω π (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f))
    (hd : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some β₀)) :
    BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅ (latestFuture p ts) f := by
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf
  have hdb := hinv.deadBorrowH hfacts hr hd (fun h => h.2) (fun hk => by
    rcases hk with ⟨_, _, _, _, _, _, ⟨⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, heq, hk, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, ⟨⟩, -⟩
    cases heq
    rw [BC.LftCtx.kill_eq_of_dead hd] at hk
    cases res_b with
    | false =>
        simp only [Value.toBC, BCValueDeadBorrow]
        exact fun _ => hk
    | true =>
        simp only [Value.toBC, BCValueDeadBorrow]
        exact fun _ => hk) (fun hle hfg => by
    have hD := hinv.wellFormed.declsWf
    have hwbc := (hw.weak hD).toBCWF
    cases hfg with
    | resBorrow htarget hbc =>
        cases htarget
        have hf' := hbc.mono hle
        rw [← hinv.killSet_hidden] at hf' ⊢
        cases res_b with
        | false =>
            simp only [Value.toBC] at hwbc ⊢
            exact BCValueDeadBorrow_of_forgettable hD hwbc.toL hwbc.closed hf'
        | true =>
            simp only [Value.toBC, BC.Ty.WellFormed.resBorrow_iff] at hwbc
            have hmb := BC.Ty.WellFormed.mutBorrow_iff.mpr
              ⟨hwbc.1.symm, hwbc.2.2.1, hwbc.2.1, hwbc.2.2.2.2⟩
            simpa only [Value.toBC, BCValueDeadBorrow] using
              BCValueDeadBorrow_of_forgettable hD hmb.toL hmb.closed hf'
    | _ => simp only [reduceCtorEq] at *)
  cases res_b with
  | false =>
      simp only [Value.toBC, BCValueDeadBorrow] at hdb
      exact hdb (by rw [BC.LftVar.toFree?_monadLift]; exact .leDead hd hw.2.1)
  | true =>
      simp only [Value.toBC, BCValueDeadBorrow] at hdb
      exact hdb (by rw [BC.LftVar.toFree?_monadLift]; exact .leDead hd hw.2.1)

private theorem Env.ReorgInvariant.pending_cyclicResBorrow_return {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {π : Path} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Ty} {ts : List BC.Ty}
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts))
    (hd : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some β₀)) :
    BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅ (latestFuture p ts) f := by
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf
  have hdb := hinv.deadBorrowH hfacts hr hd (fun h => h) (fun hk => by
    rcases hk with ⟨_, _, _, _, _, _, ⟨⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟩, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, heq, hk, -⟩
    cases heq
    rw [BC.LftCtx.kill_eq_of_dead hd] at hk
    simp only [Value.toBC, BCValueDeadBorrow]
    exact fun _ => hk) (fun hle hfg => by
    have hD := hinv.wellFormed.declsWf
    have hwbc := (hw.weak hD).toBCWF
    cases hfg with
    | cyclicResBorrow htarget hbc =>
        cases htarget
        have hf' := hbc.mono hle
        rw [← hinv.killSet_hidden] at hf' ⊢
        simp only [Value.toBC] at hwbc ⊢
        exact BCValueDeadBorrow_of_forgettable hD hwbc.toL hwbc.closed hf'
    | _ => simp only [reduceCtorEq] at *)
  simp only [Value.toBC, BCValueDeadBorrow] at hdb
  exact hdb (by rw [BC.LftVar.toFree?_monadLift]; exact .leDead hd hw.1)

/-- **A pending mutable borrow's retained value has its loan's future type**, in `Ξh`: the
    dead-borrow facts of the borrow's BC view give `Ξh ⊢ v : τ_p`, and `Env.WellFormed.mlToMbH`
    relates the loan to that borrow with `Ξh ⊢ τ_p ≤ τ_f`. No induction over the borrow graph is
    involved — that graph is cyclic. -/
private theorem Env.ReorgInvariant.pending_mutBorrow_hasFutureType {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v : Value}
    (hread : EnvRead Ω π
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hα₀ : ¬ BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀)
    {π_l : Path} {vis : Bool} {α_l : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hloan : EnvRead Ω π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs)) :
    HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ v τ_f := by
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf
  have hdb := hinv.deadBorrowH hfacts hread (.dead rfl hα₀) (fun h => h) (fun hk => by
    rcases hk with ⟨_, _, _, _, _, _, heq, hk, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟩, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, ⟨⟩, -⟩
    cases heq
    rw [BC.LftCtx.kill_eq_of_dead (.dead rfl hα₀)] at hk
    simp only [Value.toBC, BCValueDeadBorrow]
    exact fun _ => hk) (fun hle hfg => hfg.mutBorrow_deadBorrow hle)
  simp only [Value.toBC, BCValueDeadBorrow] at hdb
  have hpromise : HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ v τ_p :=
    hdb (by rw [BC.LftVar.toFree?_monadLift]; exact .leDead (.dead rfl hα₀) hw.1)
  obtain ⟨π'_b, α'₀, α', τ'_p_0, τ'_p, current',
      hborrow', hfixed, hrelated⟩ :=
    hinv.wellFormed.mlToMbH hloan
  rcases hborrow' with hborrow' | ⟨τ_c, hborrow'⟩
  · have hpath :=
      hinv.wellFormed.mbUnique hread hborrow'
    subst π'_b
    have hvalue := EnvRead.det hread hborrow'
    injection hvalue
    subst_vars
    exact BC.Subtype.trans hpromise hrelated
  · have hpath := hinv.wellFormed.borrowUnique hread hborrow' rfl rfl
    subst π'_b
    cases EnvRead.det hread hborrow'

/-- A hard obligation ready to be performed, decided and typed in `Ξ`; the schedule uses
    `Ξh = kill(Γ, Α) ∪ {hidden(Ω), ∅}`. -/
inductive Env.HardReady
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (Ω : Env) : Prop where
  | resBorrow : ∀ {π : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
      {β : Option Lifetime} {p f₀ f : BC.Ty} {ts : List BC.Ty},
      EnvRead Ω π (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f) →
      BC.LftDead Ξ (some α₀) →
      (∀ {π_l : Path} {res vis : Bool} {α_l β_l : Option Lifetime}
        {p_l f_l : BC.Ty} {ts_l : List BC.Ty} {current : Value},
        EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l) →
        HasType D Δ Ξ ∅ current p ∧
          Forgettable D Δ Ξ ∅ true current) →
      (BC.LftDead Ξ (some β₀) →
        BC.Subtype D Δ.toBC Ξ ∅ (latestFuture p ts) f) →
      HardReady D Δ Ξ Ω
  | cyclicResBorrow : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β : Option Lifetime} {f₀ f p : BC.Ty} {ts : List BC.Ty},
      EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) →
      BC.LftDead Ξ (some β₀) →
      BC.Subtype D Δ.toBC Ξ ∅ (latestFuture p ts) f →
      HardReady D Δ Ξ Ω
  | shrBorrow : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Ty}
      {α : Option Lifetime} {τ : BC.Ty},
      EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ) →
      (¬ BC.LftLive Ξ α₀) →
      HardReady D Δ Ξ Ω
  | virtualMutLoan : ∀ {π : Path} {α₀ α : Lifetime}
      {v : Value} {τ_f : BC.Ty} {τs : List BC.Ty},
      EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs) →
      (¬ BC.LftLive Ξ α₀) →
      v.NoHardPendingIn Ξ →
      HardReady D Δ Ξ Ω
  | mutBorrow : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {v : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) →
      (¬ BC.LftLive Ξ α₀) →
      (∀ {π_l : Path} {vis : Bool} {α_l : Lifetime}
        {τ_f : BC.Ty} {τs : List BC.Ty},
        EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
        HasType D Δ Ξ ∅ v τ_f) →
      HardReady D Δ Ξ Ω
  /-- A hard pinned mutable borrow, whose content is typed at its loan's base future type by
      `pinned_links`; it is ended by `ReorgEnd-PinnedMutableBorrow-Kill` or `-Cyclic`. -/
  | pinnedMutBorrow : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v : Value},
      EnvRead Ω π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v) →
      (¬ BC.LftLive Ξ α₀) →
      (∀ {π_l : Path} {vis : Bool} {α_l : Lifetime}
        {τ_f : BC.Ty} {τs : List BC.Ty},
        EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
        HasType D Δ Ξ ∅ v τ_f) →
      HardReady D Δ Ξ Ω
  /-- A hard cyclic mutable loan has a nonempty target-dead current lifetime. It
      stores no value and has no initial lifetime, so `ReorgEnd-CyclicMutableLoan`
      ends it in a single simple step. -/
  | cyclicMutLoan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty},
      EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      (¬ BC.LftValid Ξ α) →
      HardReady D Δ Ξ Ω

private theorem Env.ReorgInvariant.ready_resBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {π : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Ty} {ts : List BC.Ty}
    (hr : EnvRead Ω π (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f))
    (hd : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀)) : Env.HardReady D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω := by
  refine .resBorrow hr hd ?_ (hinv.pending_resBorrow_return hfacts hr)
  intro π_l res vis α_l β_l p_l f_l ts_l current hloan
  obtain ⟨π_l', res', vis', α_l', β_l', p_l', f_l', ts_l', current', hloan', hp, hf⟩ :=
    hinv.wellFormed.rbToRlH hr
  have hpath := hinv.wellFormed.loanUnique hloan hloan' rfl rfl
  subst π_l'
  cases hloan.det hloan'
  obtain ⟨ht, hf⟩ := hinv.pending_resLoan_current hfacts hloan hd
  exact ⟨BC.Subtype.trans ht hp, hf⟩

private theorem Env.ReorgInvariant.ready_cyclicResBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {π : Path} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Ty} {ts : List BC.Ty}
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts))
    (hd : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some β₀)) : Env.HardReady D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω :=
  .cyclicResBorrow hr hd (hinv.pending_cyclicResBorrow_return hfacts hr hd)

private theorem Env.ReorgInvariant.ready_of_hardMutBorrowSet {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    (hne : (Ω.hardMutBorrowSetFor (Env.hctx (Γ.kill Alpha) Ω)).Nonempty) :
    Env.HardReady D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω := by
  /- **No scheduling.**  Recursive ADTs make the borrow graph cyclic, so there
     is no acyclicity to search a leaf in. Any element of the nonempty set is
     taken instead: `Env.ReorgInvariant.end_mutBorrow` does not demand that the
     retained value be free of hard obligations, so *every* hard mutable borrow
     is ready, and progress comes from the finite runtime `Env.hardCountIn`
     alone. -/
  obtain ⟨ℓ, hℓ⟩ := hne
  obtain ⟨π, α₀, α, τ_p_0, τ_p, v, hborrow, hα₀⟩ :=
    Env.mem_hardMutBorrowSetFor.mp hℓ
  rcases hborrow with hborrow | ⟨τ_c, hborrow⟩
  · exact .mutBorrow hborrow hα₀ (fun hloan =>
      hinv.pending_mutBorrow_hasFutureType hfacts hborrow hα₀ hloan)
  · refine .pinnedMutBorrow hborrow hα₀ (fun hloan => ?_)
    obtain ⟨π_l', vis', α_l', τ_f', τs', hloan', -, htype⟩ := hinv.pinnedLinks.at_hctx hborrow
    have hpath := hinv.wellFormed.loanUnique hloan hloan' rfl rfl
    subst hpath
    have hval := hloan.det hloan'
    injection hval with _ _ _ _ hτ
    subst hτ
    exact htype

private theorem Env.ReorgInvariant.exists_hardReady {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    (hpos : 0 < Ω.hardCountIn (Env.hctx (Γ.kill Alpha) Ω)) :
    Env.HardReady D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω := by
  by_cases hne : (Ω.hardMutBorrowSetFor (Env.hctx (Γ.kill Alpha) Ω)).Nonempty
  · exact hinv.ready_of_hardMutBorrowSet hfacts hne
  · obtain ⟨π, r, hread, hhead, hinner⟩ :=
      Env.hardCount_pos_ready_read hpos
    cases hhead with
    | resBorrow hr hpending =>
        subst hr
        have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf
        refine hinv.ready_resBorrow hfacts hread (.dead rfl ?_)
        intro hl
        exact hpending ⟨hl, hw.1.live hl, hw.2.2.1.live hl⟩
    | resLoan hr hpending =>
        subst hr
        have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf
        obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hborrow, hp, hf⟩ :=
          hinv.wellFormed.rlToRbH hread
        refine hinv.ready_resBorrow hfacts hborrow (.dead rfl ?_)
        intro hl
        have hβ₀ := hw.2.2.1.live hl
        obtain ⟨β, he, hβ⟩ := hw.2.1.live_right _ rfl hβ₀
        refine hpending ⟨hl, hβ₀, ?_⟩
        rw [he]
        exact BC.LftValid_some.mpr hβ
    | cyclicResBorrow hr hpending =>
        subst hr
        exact hinv.ready_cyclicResBorrow hfacts hread (.dead rfl hpending)
    | cyclicResLoan hr hpending =>
        subst hr
        have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf
        obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hborrow, ht, hf⟩ :=
          hinv.wellFormed.crlToCrbH hread
        refine hinv.ready_cyclicResBorrow hfacts hborrow (.dead rfl ?_)
        intro hl
        exact hpending ⟨hl, hw.1.live hl⟩
    | @mutLoanFixed vis' ℓ' α'₀ α' τ'_f τs' hr hfixed =>
        subst hr
        obtain ⟨π_b, β, τ_p_0, τ_p, v, hborrow, hα₀⟩ :=
          hinv.pending_mutLoan_borrow hread (Or.inl hfixed)
        exact (hne ⟨ℓ', Env.mem_hardMutBorrowSetFor.mpr
          ⟨π_b, α'₀, β, τ_p_0, τ_p, v, hborrow, hα₀⟩⟩).elim
    | @mutLoanCurrent vis' ℓ' α'₀ α' τ'_f τs' hr hcurrent =>
        subst hr
        obtain ⟨π_b, β, τ_p_0, τ_p, v, hborrow, hα₀⟩ :=
          hinv.pending_mutLoan_borrow hread (Or.inr hcurrent)
        exact (hne ⟨ℓ', Env.mem_hardMutBorrowSetFor.mpr
          ⟨π_b, α'₀, β, τ_p_0, τ_p, v, hborrow, hα₀⟩⟩).elim
    | @mutBorrow ℓ' α'₀ α' τ'_p_0 τ'_p v' hr hfixed =>
        subst hr
        exact (hne ⟨ℓ', Env.mem_hardMutBorrowSetFor.mpr
          ⟨π, α'₀, α', τ'_p_0, τ'_p, v', Or.inl hread, hfixed⟩⟩).elim
    | @pinnedMutBorrow ℓ' α'₀ β' τ'_p_0 τ'_p τ'_c v' hr hfixed =>
        subst hr
        exact (hne ⟨ℓ', Env.mem_hardMutBorrowSetFor.mpr
          ⟨π, α'₀, β', τ'_p_0, τ'_p, v', Or.inr ⟨τ'_c, hread⟩, hfixed⟩⟩).elim
    | @virtualMutLoanFixed α'₀ α' v' τ'_f τs' hr hfixed =>
        subst hr
        exact .virtualMutLoan hread hfixed hinner
    | @virtualMutLoanCurrent α'₀ α' v' τ'_f τs' hr hcurrent =>
        subst hr
        have hfixed : ¬ BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α'₀ := by
          intro hlive
          have hle :=
            (Env.wellFormed_read_at
              hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf).2.1
          have hlive' :=
            hle.live hlive
          exact hcurrent hlive'
        exact .virtualMutLoan hread hfixed hinner
    | @shrBorrow ℓ' α'₀ τ'₀ α' τ' hr hfixed =>
        subst hr
        exact .shrBorrow hread hfixed
    | cyclicMutLoan hr hmem =>
        subst hr
        exact .cyclicMutLoan hread hmem

/-- The pinned analogue of `Env.ReorgInvariant.end_mutBorrow_dead_checked` (HardStep): a hard
    pinned mutable borrow whose content is typed at its loan's base future type (`hfuture`, from
    `Env.ReorgInvariant.pinnedLinks`) is ended by `ReorgEnd-PinnedMutableBorrow-Kill` when its loan
    is disjoint from it, and by `-Cyclic` when the loan lies inside its content. -/
private theorem Env.ReorgInvariant.end_pinnedMutBorrow_dead_checked {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v : Value}
    (hborrow : EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v))
    (hα₀ : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀))
    (hfuture : ∀ {π_l : Path} {vis : Bool} {α_l : Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty},
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ v τ_f)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω)) :
    ∃ Ω',
      ReorgEnd.CheckedAt D Δ (Env.hctx (Γ.kill Alpha) Ω) Γ Alpha Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω') ∧
      Ω'.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) <
        Ω.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) ∧
      BC.Env.EndLifetimes D (Γ.kill Alpha) Ω'.toBC Ω'_r := by
  have hwfH : Env.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω true :=
    hinv.wellFormed.hctx_self' (Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha)
  obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, hdichotomy,
      v_r, hsequence, hto_r, hwf_r, hvalid_r, hclean_r, hlinks_r, hac_r⟩ :=
    hinv.restore_pinnedMutBorrow_at hborrow hα₀ (fun hl => hfuture hl)
  by_cases hdisj : Path.Disjoint π_l π_b
  case neg =>
    obtain ⟨Ω', -, -, -, -, -, -, hchk, -, -, hlt, hend', hinv', hnosb'⟩ :=
      hinv.end_pinnedMutBorrow_cyclic_checked hborrow hα₀ hloan
        (hdichotomy.resolve_left hdisj) (hfuture hloan) hnosb
    exact ⟨Ω', hchk, hinv', hnosb', hlt, hend'⟩
  obtain ⟨π_src, v_src, P_src, hsrc, houter⟩ :
      ∃ (π_src : Path) (v_src : Value) (P_src : Projs),
        EnvRead Ω π_src v_src ∧
        OuterSharedLoans (Env.hctx (Γ.kill Alpha) Ω) Ω ∅ π_src v_src P_src
          (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π_l) π_l := by
    rcases Env.outerSharedLoans_alphaAt (Γ := (Env.hctx (Γ.kill Alpha) Ω))
        hinv.wellFormed.bindingsWf hinv.wellFormed.cmbHasCml hloan hinv.wellFormed.declsWf with
      hwalk | hfroz
    · exact hwalk
    · simp only [Value.Frozen] at hfroz
      exact (hα₀.not_live ((Env.hctx (Γ.kill Alpha) Ω).frozenLive hfroz.1)).elim
  obtain ⟨α'_l, hsplit⟩ :
      ∃ α'_l : Option Lifetime,
        (BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α_l ∧ α'_l = some α_l) ∨
          (BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α_l) ∧ α'_l = none) := by
    by_cases hα_l : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α_l)
    · exact ⟨none, Or.inr ⟨hα_l, rfl⟩⟩
    · exact ⟨some α_l, Or.inl ⟨BC.LftLiveOpt.of_not_dead (α := some α_l) hα_l, rfl⟩⟩
  obtain ⟨Ω₁, hwrite_b⟩ :=
    hborrow.write_exists (new := .deadMutBorrow none τ_p_0 τ_p (v.sharedCore D) τ_c none)
  have hloan₁ : EnvRead Ω₁ π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
    (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
  obtain ⟨Ω₂, hwrite_l⟩ :=
    hloan₁.write_exists (new := if vis then Value.fakeMutLoan α'_l v_r else v_r)
  have hstep : DirectReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω₂ :=
    .pinnedMutBorrowKill hborrow hloan hdisj.symm hα₀ hsplit hwrite_b hsrc houter hsequence
      hwrite_l
  have hbalanceBorrow :=
    Env.hardCount_write_balance (Γ := (Env.hctx (Γ.kill Alpha) Ω)) hborrow hwrite_b
  have hbalanceLoan :=
    Env.hardCount_write_balance (Γ := (Env.hctx (Γ.kill Alpha) Ω)) hloan₁ hwrite_l
  have hdeadZero :
      (Value.deadMutBorrow none τ_p_0 τ_p (v.sharedCore D) τ_c none).hardCountIn
        (Env.hctx (Γ.kill Alpha) Ω) = 0 := rfl
  have hborrowCount :
      (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v).hardCountIn
          (Env.hctx (Γ.kill Alpha) Ω) =
        1 + v.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) := by
    simp only [Value.hardCountIn_pinnedMutBorrow, hα₀.not_live, not_false_eq_true, ↓reduceIte]
  have hloanPos :
      0 < (Value.mutLoan vis ℓ α₀ α_l τ_f τs).hardCountIn
        (Env.hctx (Γ.kill Alpha) Ω) := by
    simp only [Value.hardCountIn_mutLoan, hα₀.not_live, not_false_eq_true, ↓reduceIte]
    omega
  have hgivenCount :
      (if vis then Value.fakeMutLoan α'_l v_r else v_r).hardCountIn
          (Env.hctx (Γ.kill Alpha) Ω) =
        v_r.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) := by
    cases vis with
    | true => rfl
    | false => rfl
  have hclean_v := Value.hardCountIn_le_of_forall (Γ := Env.hctx (Γ.kill Alpha) Ω) hclean_r
  rw [hdeadZero] at hbalanceBorrow
  obtain ⟨Ω_r, hto, hend⟩ := hinv.bcEnd
  rw [← hto] at hend
  have hβdead : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) β_c :=
    (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf).2.2.2.2.2.2
  have htarget₁ : BC.Env.EndLifetimes D (Γ.kill Alpha) Ω₁.toBC Ω'_r :=
    BC.Env.EndLifetimes.write_left_llbca hend hborrow hwrite_b (by
      intro target hold
      have hold' :
          BC.Ty.EndLifetimes D (Γ.kill Alpha) (.mutBorrow β_c τ_p τ_c) target := by
        simpa only [Value.toBC] using hold
      simpa [Value.toBC] using
        BC.Ty.EndLifetimes.mutBorrow_none_left (BC.LftDead.of_hctx hβdead) hold')
  have htarget₂ : BC.Env.EndLifetimes D (Γ.kill Alpha) Ω₂.toBC Ω'_r :=
    BC.Env.EndLifetimes.write_left_llbca htarget₁ hloan₁ hwrite_l (by
      intro target hold
      cases vis with
      | true =>
          show BC.Ty.EndLifetimes D (Γ.kill Alpha)
            (Value.fakeMutLoan α'_l v_r).toBC target
          simp only [Value.toBC]
          rw [hto_r]
          rcases hsplit with ⟨-, rfl⟩ | ⟨hα_l, rfl⟩
          · simpa [Value.toBC] using hold
          · have hold' :
                BC.Ty.EndLifetimes D (Γ.kill Alpha)
                  (.mutLoan (some α_l) (latestFuture τ_f τs)) target := by
              simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some,
                BC.LftVar.ofOpt_none] using hold
            simpa [Value.toBC] using
              BC.Ty.EndLifetimes.mutLoan_none_left (BC.LftDead.of_hctx hα_l) hold'
      | false =>
          show BC.Ty.EndLifetimes D (Γ.kill Alpha) v_r.toBC target
          rw [hto_r]
          simpa only [Value.toBC] using hold)
  have hfacts := Env.giveBack_pinnedMutBorrow_facts (Ξ := Env.hctx (Γ.kill Alpha) Ω)
    hinv.wellFormed.declsWf hinv.wellFormed.bindingsWf hinv.allValid hborrow
  have hvalid₁ : ∀ p ∈ Ω₁.bindings, p.2.AllValidLifetimes (Env.hctx Γ Ω) :=
    hwrite_b.allValid_in (fun r hr => id (hinv.allValid r hr))
      (Value.AllValidLifetimes.hctx_iff.mpr hfacts.2.2.2.1)
  have hvalid₂ : Env.AllValidLifetimes Γ Ω₂ := by
    have hnew :
        (if vis then Value.fakeMutLoan α'_l v_r else v_r).AllValidLifetimes
          (Env.hctx Γ Ω) := by
      cases vis with
      | true =>
          refine ⟨?_, Value.AllValidLifetimes.hctx_iff.mpr hvalid_r⟩
          rcases hsplit with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact BC.LftValid_some.mpr (hinv.allValid.read_hctx hloan).2.1
          · exact Or.inl rfl
      | false => exact Value.AllValidLifetimes.hctx_iff.mpr hvalid_r
    intro r hr
    rw [ReorgEnd.hctx_eq (.single hstep)]
    exact (hwrite_l.allValid_in hvalid₁ hnew r hr)
  have hendable_r :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable
        D Δ (Env.hctx (Γ.kill Alpha) Ω) →
      v_r.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) := by
    intro hold
    simp only [Value.Endable] at hold
    have h := Value.Endable.of_toBC (Γ := Env.hctx (Γ.kill Alpha) Ω) (Alpha := ∅)
      hto_r (subset_refl _) hwf_r
      (fun α hα => by
        rw [BC.LftCtx.killSet_empty]
        exact (Env.hctx (Γ.kill Alpha) Ω).frozenLive hα)
      (by rw [BC.LftCtx.killSet_empty]; exact hold)
    rwa [BC.LftCtx.killSet_empty] at h
  have hα'_l : BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α'_l (some α_l) := by
    rcases hsplit with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .reflOld rfl
    · exact .deadLe (.emptyDead rfl)
  have hpres : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω₂ ∧
      Ω₂.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω₂) :=
    hinv.preserve_giveBack_dead_of hnosb hborrow (.pinned τ_c) hloan hdisj hα₀ hfacts rfl
      hwrite_b hsequence hto_r hwf_r hendable_r hlinks_r hα'_l hwrite_l hstep hac_r hvalid₂
      htarget₂
  exact ⟨Ω₂, ReorgEnd.CheckedAt.single hwfH hinv.cyclicResPairsUnderVar hstep hinv,
    hpres.1, hpres.2, by omega, htarget₂⟩

private theorem Env.HardReady.perform_checked {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hready : Env.HardReady D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω)) :
    ∃ Ω',
      ReorgEnd.CheckedAt D Δ (Env.hctx (Γ.kill Alpha) Ω) Γ Alpha Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω') ∧
      Ω'.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) <
        Ω.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) ∧
      BC.Env.EndLifetimes D (Γ.kill Alpha) Ω'.toBC Ω'_r := by
  have hwfH : Env.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω true :=
    hinv.wellFormed.hctx_self' (Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha)
  cases hready with
  | @resBorrow π_b res_b ℓ α₀ α_b β₀ β_b p_b f_b_0 f_b ts_b hborrow hdead htyped hreturn =>
      obtain ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, current, hloan, hpromise, hfuture⟩ :=
        hinv.wellFormed.rbToRlH hborrow
      obtain ⟨hcurrent, hforgetCurrent⟩ := htyped hloan
      rcases hloan.resBorrow_disjoint_or_inside hborrow with hdisj | ⟨P, hπ, hinner⟩
      · by_cases hpaired : ∃ (k : LoanId) (a₀ : Lifetime) (a_l : Option Lifetime)
            (p_i : BC.Ty) (child : Value) (b₀ b_l : Lifetime)
            (f_i : BC.Ty) (ts_i : List BC.Ty)
            (π_i : Path) (res_b_i : Bool) (a_b : Lifetime) (b_b : Option Lifetime)
            (p_ib f_ib_0 f_ib : BC.Ty) (ts_ib : List BC.Ty),
            current = .resLoan false k a₀ a_l p_i child true b₀ b_l f_i ts_i ∧
            EnvRead Ω π_i (.resBorrow res_b_i k a₀ a_b p_ib ts_ib b₀ b_b f_ib_0 f_ib) ∧
            BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a₀) ∧
            child.NoHardPendingIn (Env.hctx (Γ.kill Alpha) Ω) ∧
            BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) b₀ ∧ BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) b_l ∧
            π_l.pos ≠ π_b.pos ∧ π_i.pos ≠ π_l.pos ∧ π_i.pos ≠ π_b.pos
        case pos =>
          obtain ⟨k, a₀, a_l, p_i, child, b₀, b_l, f_i, ts_i,
            π_i, res_b_i, a_b, b_b, p_ib, f_ib_0, f_ib, ts_ib, he, hinnerBorrow,
            hinnerDead, hnh, hb₀, hb_l, houterPos, hinnerLoanPos, hinnerBorrowPos⟩ := hpaired
          subst current
          have hinnerLoan := hloan.append (.resLoan rfl rfl (.base rfl rfl))
          obtain ⟨π_i', res_b_i', a_b', b_b', p_ib', f_ib_0', f_ib', ts_ib', hpartner, hp_i, hf_i⟩ :=
            hinv.wellFormed.rlToRbH hinnerLoan
          have hpath := hinv.wellFormed.borrowUnique hinnerBorrow hpartner rfl rfl
          subst π_i'
          cases hinnerBorrow.det hpartner
          exact hinv.resBorrow_activate_paired_checked hnosb hloan hborrow hinnerBorrow
            hdead hinnerDead hcurrent hfuture hp_i hf_i hnh hb₀ (BC.LftValid_some.mpr (hb_l))
            houterPos hinnerLoanPos hinnerBorrowPos
        case neg =>
          obtain ⟨Ω₁, Ω₂, returned, hseq, hto, hw, hl, -, hac, hwLoan, hwBorrow, -, hstrict,
              htarget⟩ :=
            hinv.resBorrow_activation_step hloan hborrow hdead hdisj hcurrent
          obtain ⟨hchk, hinv₂, hnosb₂⟩ := hinv.resBorrow_activate_invariant hnosb hloan hborrow
            hdead hdisj hcurrent hfuture hseq hw hl hto hac hwLoan hwBorrow
          exact ⟨Ω₂, hchk, hinv₂, hnosb₂, hstrict, htarget⟩
      · obtain ⟨Ω', cut, hwrite, hlocal, hto, houterWrite, hstep, hstrict, htarget⟩ :=
          hinv.resBorrow_cyclic_step hloan hinner hdead
        have hk0 := BC.LftCtx.killSet_empty (Env.hctx (Γ.kill Alpha) Ω)
        have hnosb' : Ω'.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω) :=
          Env.resBorrow_cyclic_noHardShr hloan hwrite houterWrite hnosb
        have hforgetCut : Forgettable D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ true cut := by
          have h := hlocal.forgettable (EndFieldCtx.self _) ForgetSide.inside
            (by rw [hk0]; exact hforgetCurrent)
          rwa [hk0] at h
        have hwCut : cut.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ true := by
          have h := hlocal.wellFormed
          rwa [hk0] at h
        have hlLoan := hinv.allValid.read_hctx hloan
        have hlBorrow := hinv.allValid.read_hctx hborrow
        have hlCut : cut.AllValidLifetimes (Env.hctx Γ Ω) :=
          hlLoan.2.2.2.2.1.write hwrite (Value.resBorrow_cyclic_lifetimes hlBorrow)
        have hlocal' := hinv.resBorrow_cyclic_local hloan hdead hwCut hto hforgetCut
          (Value.AllValidLifetimes.hctx_iff.mp hlCut) houterWrite
        have hcutD : ∀ {Γa : BC.LftCtx}, current.AnchorsDead Γa → cut.AnchorsDead Γa :=
          hwrite.anchorsDead (by
            simp only [apply_ite (Value.AnchorsDead _), Value.AnchorsDead, ite_self])
        have hcontained : Env.ContainedStep (Env.hctx (Γ.kill Alpha) Ω) Ω Ω' :=
          .single hloan houterWrite
            (fun _ h => by
              simpa only [apply_ite (Value.AnchorsDead _), Value.AnchorsDead,
                Value.activationCyclicResLoan, Value.reservedFutureView, ite_self] using hcutD h)
            fun hc => by
              have hd := hc.1
              rw [BC.LftCtx.kill_eq_of_dead hdead] at hd
              have hcrl : cut.AnchorsDead (Env.hctx (Γ.kill Alpha) Ω) ∧
                  cut.AnchorsContained (Env.hctx (Γ.kill Alpha) Ω) :=
                ⟨hcutD hd, hwrite.anchorsContained hinner
                  (by simp only [apply_ite (Value.AnchorsContained _), Value.AnchorsContained,
                    ite_self])
                  (fun _ _ => by
                    simp only [apply_ite (Value.AnchorsDead _), Value.AnchorsDead, ite_self])
                  hc.2⟩
              simpa only [apply_ite (Value.AnchorsContained _), Value.AnchorsContained,
                Value.activationCyclicResLoan, Value.reservedFutureView, ite_self] using hcrl
        obtain ⟨hhidMem, hhw'⟩ :=
          Env.HiddenWfEnd.directReorgEnd_selfref_hctx hstep hcontained hinv.hiddenWf
        have hctx' : Env.hctx (Γ.kill Alpha) Ω' = Env.hctx (Γ.kill Alpha) Ω :=
          id (ReorgEnd.hctx_eq (.single hstep))
        have hkillLive : ∀ {a : Lifetime}, BC.LftLive (Γ.kill Alpha) a →
            BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) a :=
          fun h => (Env.hctx_live_mem_iff _ _ _).2 (Or.inl h)
        refine ⟨Ω', ReorgEnd.CheckedAt.single hwfH hinv.cyclicResPairsUnderVar hstep hinv,
          ?_, by rw [hctx']; exact hnosb', hstrict, htarget⟩
        have hlCutBC : cut.toBC.ValidLifetimes (Env.hctx Γ Ω) :=
          toBC_allLive (hwCut.weak hinv.wellFormed.declsWf) hlCut rfl
        have hlOut : Env.AllValidLifetimes Γ Ω' := by
          intro r hr
          rw [ReorgEnd.hctx_eq (.single hstep)]
          exact (houterWrite.allValid_in (fun r hr => id (hinv.allValid r hr))
            (Value.resLoan_cyclic_lifetimes hlLoan hlCut hlCutBC) r hr)
        have hwf'H := Env.activateCyclic_wellFormed hwfH (Env.hctx_idem (Γ.kill Alpha) Ω) hloan hinner hwrite hto houterWrite
          hwCut hlocal' hdead hcurrent hfuture hforgetCut hnosb
          (Env.hctx_hctx_of_hctx_eq (Γ.kill Alpha) (ReorgEnd.hctx_eq (.single hstep)))
        have hwf : Env.WellFormed D Δ (Γ.kill Alpha) Ω' true :=
          hwf'H.congr_hctx ((id (ReorgEnd.hctx_eq (.single hstep))).trans
            ((Env.hctx_idem _ _).trans hctx'.symm)) hinv.wellFormed.tyVarsWf
        obtain ⟨hallΞ', hdropΞ'⟩ := hinv.resBorrow_cyclic_killSide hloan hdead hwCut hto
          hforgetCut (Value.AllValidLifetimes.hctx_iff.mp hlCut) houterWrite
        have hendable' : Env.EndableOrNoHard D Δ (Env.hctx (Γ.kill Alpha) Ω')
            (Env.hctx (Γ.kill Alpha) Ω') Ω' :=
          Env.EndableOrNoHard.of_hctx_eq hctx' hallΞ'
        have hdrop' : Env.AnonDroppable D Δ (Env.hctx (Γ.kill Alpha) Ω') Ω' := by
          rw [hctx']
          exact hdropΞ'
        exact
          { group := hinv.group
            endable := hendable'
            allValid := hlOut
            bcEnd := ⟨Ω'.toBC, rfl, htarget⟩
            wellFormed := hwf
            anonDroppable := hdrop'
            cyclicResPairsUnderVar := Env.CyclicResPairsUnderVar.envWrite_no_var
              hinv.cyclicResPairsUnderVar hinv.wellFormed hwf hloan houterWrite
              ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).envRead_no_var hloan
                (fun hf => hdead.not_live (hkillLive ((Γ.kill Alpha).frozenLive hf.1))))
              (by
                have he := hwrite.varPayloads_eq_of_no_var hinner
                  ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).read_no_var
                    (hloan.append (.resLoan rfl rfl (.base rfl rfl))) hinner
                    (fun hf => hdead.not_live (hkillLive ((Γ.kill Alpha).frozenLive hf.1))))
                  (by simp only [apply_ite Call.varPayloads, Call.varPayloads, ite_self])
                simpa only [Value.activationCyclicResLoan, Value.reservedFutureView,
                  apply_ite Call.varPayloads, Call.varPayloads, ite_self] using he)
            borrowDepAcyclic := hstep.borrowDepAcyclic hinv.borrowDepAcyclic
            hiddenWf := hhw'
            pinnedLinks :=
              (Env.activateCyclic_pinnedLinksAt hloan hinner hwrite hto houterWrite
                hinv.pinnedLinks.at_hctx).toPinnedLinks_of_hidden (ReorgEnd.hctx_eq (.single hstep))
            varFrozen := hinv.varFrozen.write_samePayloads hloan houterWrite
                ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).envRead_no_var hloan
                  (fun hf => hdead.not_live (hkillLive ((Γ.kill Alpha).frozenLive hf.1))))
                (by
                  have he := hwrite.varPayloads_eq_of_no_var hinner
                    ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).read_no_var
                      (hloan.append (.resLoan rfl rfl (.base rfl rfl))) hinner
                      (fun hf => hdead.not_live (hkillLive ((Γ.kill Alpha).frozenLive hf.1))))
                    (by simp only [apply_ite Call.varPayloads, Call.varPayloads, ite_self])
                  simpa only [Value.activationCyclicResLoan, Value.reservedFutureView,
                    apply_ite Call.varPayloads, Call.varPayloads, ite_self] using he)
            anchorsAcyclic := hstep.anchorsAcyclicW hinv.anchorsAcyclic
            upWf := hstep.upWfPair hinv.upWf }
  | @cyclicResBorrow π_b ℓ Α_c β₀ β_b f_b_0 f_b p ts_b hborrow hdead hreturn =>
      obtain ⟨π_l, vis, β_l, f_l, ts_l, current, hloan, hcurrent, hfuture⟩ :=
        hinv.wellFormed.crbToCrlH hborrow
      rcases hloan.cyclicResBorrow_disjoint_or_inside hborrow with hdisj | hinside
      · exact hinv.end_cyclicResBorrow_disjoint_checked hnosb hloan hborrow
          hcurrent hfuture hdisj hdead hreturn
      · obtain ⟨P, hP⟩ := hinside.2
        have hpath : π_b = ⟨π_l.pos, (π_l.projs ++ [PathElem.loan]) ++ P⟩ := by
          cases π_b with
          | mk pos projs =>
              have he : pos = π_l.pos := hinside.1.symm
              subst pos
              exact congrArg (fun Q => (⟨π_l.pos, Q⟩ : Path)) hP.symm
        have hb' : EnvRead Ω ⟨π_l.pos, (π_l.projs ++ [PathElem.loan]) ++ P⟩
            (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b) := hpath ▸ hborrow
        obtain ⟨w, hw, hinner⟩ := hb'.split
        have he : w = current := hw.det (hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
        subst w
        obtain ⟨cut, v_p, v_f, hwrite, hcut, hseqP, hseqF, htoP, htoF,
            hwF, hlF, hlinksP, hlinksF, hmass, hcutMass, hacP, hacF⟩ :=
          hinv.prepare_cyclicResBorrow_return hloan hinner hcurrent hfuture hdead hreturn
        obtain ⟨Ω', β'_l, hβ, houterWrite, hstep, hstrict, htarget⟩ :=
          hinv.cyclicResBorrow_return_step hloan hinner hdead hwrite hseqP hseqF htoF
            (lt_of_le_of_lt hmass hcutMass)
        have hnosb' : Ω'.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω) :=
          Env.cyclicResBorrow_return_noHardShrBorrow hloan hwrite hlinksP hlinksF houterWrite hnosb
        have hcontained : Env.ContainedStep (Env.hctx (Γ.kill Alpha) Ω) Ω Ω' :=
          .single hloan houterWrite
            (fun _ h => by
              have h' := hseqF.anchors (hseqP.anchors (hwrite.anchorsDead trivial h))
              cases vis with
              | true => exact h'
              | false => exact h')
            fun hc => by
              have hcutD := hwrite.anchorsDead trivial hc.1
              have hcutC := hwrite.anchorsContained hinner trivial (fun _ _ => trivial) hc.2
              have hf := (hacF (hacP hcutD).1).2 ((hacP hcutD).2 hcutC)
              cases vis with
              | true => exact hf
              | false => exact hf
        obtain ⟨hhidMem, hhw'⟩ :=
          Env.HiddenWfEnd.directReorgEnd_selfref_hctx hstep hcontained hinv.hiddenWf
        have hctx' : Env.hctx (Γ.kill Alpha) Ω' = Env.hctx (Γ.kill Alpha) Ω :=
          id (ReorgEnd.hctx_eq (.single hstep))
        refine ⟨Ω', ReorgEnd.CheckedAt.single hwfH hinv.cyclicResPairsUnderVar hstep hinv,
          ?_, by rw [hctx']; exact hnosb', hstrict, htarget⟩
        have hk0 := BC.LftCtx.killSet_empty (Env.hctx (Γ.kill Alpha) Ω)
        have hliveΞ : ∀ x ∈ Ω.hidden, x ∈ (Env.hctx (Γ.kill Alpha) Ω).live :=
          fun x hx => (Env.hctx_live_mem_iff _ _ x).2 (Or.inr hx)
        have hliveΞ' : ∀ x ∈ Ω'.hidden, x ∈ (Env.hctx (Γ.kill Alpha) Ω).live :=
          fun x hx => hliveΞ x ((hhidMem x).1 hx)
        have hkillLive : ∀ {a : Lifetime}, BC.LftLive (Γ.kill Alpha) a →
            BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) a :=
          fun h => (Env.hctx_live_mem_iff _ _ _).2 (Or.inl h)
        have hfHL : v_f.HiddenLive (Env.hctx (Γ.kill Alpha) Ω) := by
          intro η hη
          rw [hseqF.hidden_eq, hseqP.hidden_eq] at hη
          rcases hwrite.hidden_subset η hη with h | h
          · exact (hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl))).hiddenLive_hctx _ η h
          · simp [Value.hidden] at h
        have hfAD : v_f.AnchorsDead (Env.hctx (Γ.kill Alpha) Ω) :=
          hseqF.anchorsDead (hseqP.anchorsDead (hwrite.anchorsDead (by simp [Value.AnchorsDead])
            (Value.AnchorsDead.hctx_iff_hctx.mp (hloan.anchorsContained hinv.hiddenWf.2.2.2.2).1)))
        obtain ⟨hlocal, hallΞ', hdropΞ'⟩ := hinv.preserve_cyclicResBorrow_return_local hloan
          hdead hβ htoF hwF hlF hfHL hfAD houterWrite
        have hlLoan := hinv.allValid.read_hctx hloan
        have hβValid : BC.LftValid (Env.hctx Γ Ω) β'_l := by
          rw [hβ]
          split
          · exact Or.inl rfl
          · exact (BC.LftValid_some.mpr (hlLoan.2.1))
        have hlNew : (if vis then Value.fakeMutLoan β'_l v_f else v_f).AllValidLifetimes
            (Env.hctx Γ Ω) := by
          cases vis with
          | false => exact Value.AllValidLifetimes.hctx_iff.mpr hlF
          | true => exact ⟨hβValid, Value.AllValidLifetimes.hctx_iff.mpr hlF⟩
        have hlOut : Env.AllValidLifetimes Γ Ω' := by
          intro r hr
          rw [ReorgEnd.hctx_eq (.single hstep)]
          exact (houterWrite.allValid_in (fun r hr => id (hinv.allValid r hr))
            hlNew r hr)
        have hendable' : Env.EndableOrNoHard D Δ (Env.hctx (Γ.kill Alpha) Ω')
            (Env.hctx (Γ.kill Alpha) Ω') Ω' :=
          Env.EndableOrNoHard.of_hctx_eq hctx' hallΞ'
        have hdrop' : Env.AnonDroppable D Δ (Env.hctx (Γ.kill Alpha) Ω') Ω' := by
          rw [hctx']
          exact hdropΞ'
        suffices hboth : Env.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω' true ∧
            Env.PinnedLinks D Δ (Γ.kill Alpha) Ω' by
          obtain ⟨hwf'H, hpinLinks'⟩ := hboth
          have hwf : Env.WellFormed D Δ (Γ.kill Alpha) Ω' true :=
            hwf'H.congr_hctx ((id (ReorgEnd.hctx_eq (.single hstep))).trans
            ((Env.hctx_idem _ _).trans hctx'.symm)) hinv.wellFormed.tyVarsWf
          exact
            { group := hinv.group
              endable := hendable'
              allValid := hlOut
              bcEnd := ⟨Ω'.toBC, rfl, htarget⟩
              wellFormed := hwf
              anonDroppable := hdrop'
              cyclicResPairsUnderVar := Env.CyclicResPairsUnderVar.envWrite_no_var
                hinv.cyclicResPairsUnderVar hinv.wellFormed hwf hloan houterWrite
                ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).envRead_no_var hloan
                  (fun hf => hdead.not_live (hkillLive ((Γ.kill Alpha).frozenLive hf.1))))
                (by
                  have he := hwrite.varPayloads_eq_of_no_var hinner
                    ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).read_no_var
                      (hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl))) hinner
                      (fun hf => hdead.not_live (hkillLive ((Γ.kill Alpha).frozenLive hf.1))))
                    (by simp only [Call.varPayloads])
                  have hs := (Call.sequence_varPayloads hseqF).trans
                    ((Call.sequence_varPayloads hseqP).trans he)
                  cases vis with
                  | false | true =>
                      simpa only [Bool.false_eq_true, ↓reduceIte, Call.varPayloads] using hs)
              borrowDepAcyclic := hstep.borrowDepAcyclic hinv.borrowDepAcyclic
              hiddenWf := hhw'
              pinnedLinks := hpinLinks'
              varFrozen := hinv.varFrozen.write_samePayloads hloan houterWrite
                  ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).envRead_no_var hloan
                    (fun hf => hdead.not_live (hkillLive ((Γ.kill Alpha).frozenLive hf.1))))
                  (by
                    have he := hwrite.varPayloads_eq_of_no_var hinner
                      ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).read_no_var
                        (hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl))) hinner
                        (fun hf => hdead.not_live (hkillLive ((Γ.kill Alpha).frozenLive hf.1))))
                      (by simp only [Call.varPayloads])
                    have hs := (Call.sequence_varPayloads hseqF).trans
                      ((Call.sequence_varPayloads hseqP).trans he)
                    cases vis with
                    | false | true =>
                        simpa only [Bool.false_eq_true, ↓reduceIte, Call.varPayloads] using hs)
              anchorsAcyclic := hstep.anchorsAcyclicW hinv.anchorsAcyclic
              upWf := hstep.upWfPair hinv.upWf }
        have hΓ' : Env.hctx (Env.hctx (Γ.kill Alpha) Ω) Ω' = Env.hctx (Γ.kill Alpha) Ω :=
          Env.hctx_hctx_of_hctx_eq _ (ReorgEnd.hctx_eq (.single hstep))
        have hlinks := hlinksP.compose hlinksF
        have hwBorrow := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf
        have hβDead : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) β_b := .leDead hdead hwBorrow.1
        have hbackCut : BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅
            (Value.deadMutBorrow none f_b_0 f_b p (latestFuture p ts_b) none).toBC
            (Value.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b).toBC := by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hβDead) (.refl) (.refl)
        have hbackRoot : BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅
            (if vis then Value.fakeMutLoan β'_l v_f else v_f).toBC
            (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).toBC := by
          have hle : BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) β'_l (some β_l) := by
            rw [hβ]
            split
            · exact .deadLe (.emptyDead rfl)
            · exact .refl
          cases vis with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, htoF]
              exact .refl
          | true =>
              simp only [↓reduceIte, Value.toBC, htoF]
              exact .mutLoan rfl rfl hle (.refl)
        have hreserved := Env.returnReserved_reservedPairs hloan hinner hwrite hlinks houterWrite
          hbackCut hbackRoot hwfH (Env.hctx_idem (Γ.kill Alpha) Ω)
        have hcutShared : cut.SharedLoanUnique :=
          Env.returnReserved_cut_sharedLoanUnique hloan hwrite hwfH
        have hreturnedShared : v_f.SharedLoanUnique :=
          hseqF.sharedLoanUnique (hseqP.sharedLoanUnique hcutShared)
        have htypeF : HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ v_p f_l := by
          unfold HasType
          rw [htoP]
          exact BC.Subtype.trans hreturn hfuture
        have hwCut : cut.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ true := by
          have h := hcut.wellFormed
          rwa [hk0] at h
        have hcutOrigin : ∀ {Q w} {a : ReturnObservation}, Read cut Q w → a.At w →
            ∃ R u, Read current R u ∧ a.At u := by
          intro Q w a hr ha
          rcases hwrite.read_cases hr with ⟨hp, hs⟩ | ⟨R, he, hi⟩ | ⟨R, he, hn, old, hs, hi⟩
          · exact ⟨_, _, hs, ha⟩
          · have hmem := hi.returnObservations (ReturnObservation.mem_head ha)
            simp only [Value.returnObservations, List.not_mem_nil] at hmem
          · exact ⟨_, _, hs, hi.returnObservation_head hn ha⟩
        have horigin : ∀ {ρ v} {a : ReturnObservation}, EnvRead Ω' ρ v → a.At v →
            ∃ σ w, EnvRead Ω σ w ∧ a.At w := by
          apply EnvWrite.returnObservation_origin houterWrite (fun hr ha => ⟨_, _, hr, ha⟩)
          intro a ha
          have ha' : a ∈ v_f.returnObservations := by
            cases vis with
            | false => simpa only [Bool.false_eq_true, if_false] using ha
            | true => simpa only [if_true, Value.returnObservations] using ha
          have hcutMem := SubtypeSteps.returnObservations hseqP.subtypeSteps
            (SubtypeSteps.returnObservations hseqF.subtypeSteps ha')
          obtain ⟨Q, w, hr, hat⟩ := Value.returnObservations_read hcutMem
          obtain ⟨R, u, hu, hau⟩ := hcutOrigin hr hat
          exact ⟨π_l ++ (.loan :: R), u, hloan.append (.cyclicResLoan rfl rfl hu), hau⟩
        have hsymOrigin {ρ s visible lv} (hr : EnvRead Ω' ρ (.lit (some (s, visible)) lv)) :
            ∃ ρ₀ visible₀ lv₀, EnvRead Ω ρ₀ (.lit (some (s, visible₀)) lv₀) ∧ lv.lit = lv₀.lit := by
          obtain ⟨ρ₀, w, hs, ha⟩ := horigin (a := .symbolic s lv.lit) hr ⟨rfl, rfl⟩
          obtain ⟨visible₀, lv₀, rfl, he⟩ := ReturnObservation.symbolic_at ha
          exact ⟨ρ₀, visible₀, lv₀, hs, he⟩
        have hcondOrigin {ρ s b child pin other} (hr : EnvRead Ω' ρ (.ifThenElse s b child pin other)) :
            ∃ ρ₀ child₀ pin₀ other₀, EnvRead Ω ρ₀ (.ifThenElse s b child₀ pin₀ other₀) := by
          obtain ⟨ρ₀, w, hs, ha⟩ := horigin (a := .conditional s b) hr ⟨rfl, rfl⟩
          obtain ⟨child₀, pin₀, other₀, rfl⟩ := ReturnObservation.conditional_at ha
          exact ⟨ρ₀, child₀, pin₀, other₀, hs⟩
        have hwf'H : Env.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω' true :=
          { declsWf := hinv.wellFormed.declsWf
            tyVarsWf := hwfH.tyVarsWf
            bindingsWf := by simp only [hΓ']; exact hlocal
            symbolicAgreement := fun hr hr' => by
              obtain ⟨ρ, visible, lv, hs, he⟩ := hsymOrigin hr
              obtain ⟨ρ', visible', lv', hs', he'⟩ := hsymOrigin hr'
              exact he.trans ((hinv.wellFormed.symbolicAgreement hs hs').trans he'.symm)
            symbolicConditionalAgreement := fun hr hr' => by
              obtain ⟨ρ, visible, lv, hs, he⟩ := hsymOrigin hr
              obtain ⟨ρ', child, pin, other, hs'⟩ := hcondOrigin hr'
              exact he.trans (hinv.wellFormed.symbolicConditionalAgreement hs hs')
            conditionalAgreement := fun hr hr' => by
              obtain ⟨ρ, child, pin, other, hs⟩ := hcondOrigin hr
              obtain ⟨ρ', child', pin', other', hs'⟩ := hcondOrigin hr'
              exact hinv.wellFormed.conditionalAgreement hs hs'
            mlToMbH := by
              simp only [hΓ']
              exact Env.returnReserved_mlToMb hloan hinner hwrite hlinks houterWrite hwfH
                (Env.hctx_le_of_eq (Env.hctx_idem (Γ.kill Alpha) Ω))
            mbToMlH := by
              simp only [hΓ']
              exact Env.returnReserved_mbToMl hloan hinner hwrite hlinks houterWrite hwfH
                (Env.hctx_le_of_eq (Env.hctx_idem (Γ.kill Alpha) Ω))
            cmlToCmbH := by
              simp only [hΓ']
              exact Env.returnReserved_cmlToCmb hloan hinner hwrite hlinks houterWrite
                hbackCut hbackRoot hwfH (Env.hctx_le_of_eq (Env.hctx_idem (Γ.kill Alpha) Ω))
            cmbToCmlH := by
              simp only [hΓ']
              exact Env.returnReserved_cmbToCml hloan hinner hwrite hlinks houterWrite
                hbackCut hbackRoot hwfH (Env.hctx_le_of_eq (Env.hctx_idem (Γ.kill Alpha) Ω))
            rlToRbH := by
              simp only [hΓ']
              exact hreserved.rlToRb
            rbToRlH := by
              simp only [hΓ']
              exact hreserved.rbToRl
            crlToCrbH := by
              simp only [hΓ']
              exact hreserved.crlToCrb
            crbToCrlH := by
              simp only [hΓ']
              exact hreserved.crbToCrl
            loanUnique := Env.returnReserved_loanUnique hloan hwrite hlinks houterWrite
              hwfH hreturnedShared
            borrowUnique := Env.returnReserved_borrowUnique hloan hwrite hlinks houterWrite hwfH
            sbToSlH := by
              simp only [hΓ']
              exact Env.returnReserved_sbToSl hwfH (Env.hctx_idem (Γ.kill Alpha) Ω) hloan hinner hwrite hwCut
                hseqP hseqF htypeF htoF hwF hdead houterWrite hlocal hnosb }
        exact ⟨hwf'H,
          (Env.returnReserved_pinnedLinksAt hloan hinner hwrite hlinks houterWrite hbackCut
            hbackRoot hwfH hwf'H.borrowUnique hinv.pinnedLinks.at_hctx).toPinnedLinks_of_hidden (ReorgEnd.hctx_eq (.single hstep))⟩
  | shrBorrow hread hα₀ =>
      exact (hα₀ (hnosb hread)).elim
  | virtualMutLoan hread hα₀ hhard =>
      obtain ⟨Ω', v, α, hsteps, hread',
          hvalid, hnone, hlt, htarget, hinv', hnosb'⟩ :=
        hinv.end_virtualMutLoan_dead_checked hread (.dead rfl hα₀) hhard hnosb
      exact ⟨Ω', hsteps, hinv', hnosb', hlt, htarget⟩
  | mutBorrow hread hα₀ hfuture =>
      rcases hinv.end_mutBorrow_dead_checked hread (.dead rfl hα₀) hfuture hnosb with
        ⟨π_l, Ω', v, α, τ_p_0, τ_p, τ_c_0, τ_c,
          hsteps, hborrow, hloan, hvalid, hlt,
          htarget, hinv', hnosb'⟩ |
        ⟨Ω', ℓ, τ_p_0, τ_p, τ_c_0, τ_c, v_c,
          hsteps, hborrow, hvalid, hlt, htarget, hinv', hnosb'⟩
      · exact ⟨Ω', hsteps, hinv', hnosb', hlt, htarget⟩
      · exact ⟨Ω', hsteps, hinv', hnosb', hlt, htarget⟩
  | pinnedMutBorrow hread hα₀ hfuture =>
      exact hinv.end_pinnedMutBorrow_dead_checked hread (.dead rfl hα₀) hfuture hnosb
  | @cyclicMutLoan π vis ℓ Α_c α τ_f τs hread hmem =>
      /- ReorgEnd-CyclicMutableLoan: a single `DirectSimpleEnd` step drops the
         loan's current lifetime to `∅`. -/
      have hdead : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α := by
        cases α with
        | none => exact (hmem (Or.inl rfl)).elim
        | some a => exact .dead rfl (fun h => hmem (BC.LftValid_some.mpr h))
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists (new := .cyclicMutLoan vis ℓ Α_c none τ_f τs)
      have hstep : DirectSimpleEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω' :=
        .cyclicMutLoan hread hmem hdead hwrite
      obtain ⟨hinv', hnosb'⟩ := hinv.preserve_simple hnosb hstep
      obtain ⟨Ω_r, hto, hend⟩ := hinv.bcEnd
      rw [← hto] at hend
      refine ⟨Ω', ReorgEnd.CheckedAt.single hwfH hinv.cyclicResPairsUnderVar hstep.toDirect hinv,
        hinv', hnosb', ?_,
        hstep.endTargetOf (fun _ h => BC.LftDead.of_hctx h) hend⟩
      refine Env.hardCount_write_lt hread hwrite ?_
      cases α with
      | none => exact (hmem (Or.inl rfl)).elim
      | some a =>
          rw [Value.hardCountIn_cyclicMutLoan, Value.hardCountIn_cyclicMutLoan]
          rw [if_pos hmem]
          split
          · next hnone => exact absurd (Or.inl rfl) hnone
          · exact Nat.zero_lt_one

private theorem Env.HardReady.perform {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hready : Env.HardReady D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω)) :
    ∃ Ω',
      ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω') ∧
      Ω'.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) <
        Ω.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) ∧
      BC.Env.EndLifetimes D (Γ.kill Alpha) Ω'.toBC Ω'_r := by
  obtain ⟨Ω', hs, hi, hn, hm, ht⟩ := hready.perform_checked hinv hnosb
  exact ⟨Ω', hs.toReorgEnd, hi, hn, hm, ht⟩

theorem Env.ReorgInvariant.runHard_checkedAt {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω))
    (hfacts : ∀ s, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω s →
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r s → Env.PhaseOuterFacts D Δ Γ Alpha s) :
    ∃ Ω',
      ReorgEnd.CheckedAt D Δ (Env.hctx (Γ.kill Alpha) Ω) Γ Alpha Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω') ∧
      Ω'.AllNoHard (Env.hctx (Γ.kill Alpha) Ω) := by
  induction hmeasure : Ω.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) using
      Nat.strong_induction_on generalizing Ω with
  | h n ih =>
    by_cases hzero : Ω.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) = 0
    · exact ⟨Ω, .refl, hinv, hnosb,
        Env.hardCount_eq_zero.mp hzero⟩
    · have hpos : 0 < Ω.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) :=
        Nat.pos_of_ne_zero hzero
      have hready := hinv.exists_hardReady (hfacts Ω .refl hinv) hpos
      obtain ⟨Ω₁, hsteps, hinv₁, hnosb₁,
          hlt, htarget⟩ :=
        hready.perform_checked hinv hnosb
      have hctx₁ : Env.hctx (Γ.kill Alpha) Ω₁ = Env.hctx (Γ.kill Alpha) Ω :=
        id (ReorgEnd.hctx_eq hsteps.toReorgEnd)
      obtain ⟨Ω', hrest, hinv', hnosb', hhard'⟩ :=
        ih (Ω₁.hardCountIn (Env.hctx (Γ.kill Alpha) Ω₁))
          (by rw [hctx₁, ← hmeasure]; exact hlt) hinv₁ hnosb₁
          (fun s hs hi => hfacts s (hsteps.toChecked.trans (by rw [hctx₁] at hs; exact hs)) hi) rfl
      rw [hctx₁] at hrest hhard'
      exact ⟨Ω', hsteps.trans hrest,
        hinv', hnosb', hhard'⟩

/-- `Env.ReorgInvariant.runHard_checkedAt`, forgetting the run's witness. -/
theorem Env.ReorgInvariant.runHard_checked {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω))
    (hfacts : ∀ s, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω s →
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r s → Env.PhaseOuterFacts D Δ Γ Alpha s) :
    ∃ Ω',
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω') ∧
      Ω'.AllNoHard (Env.hctx (Γ.kill Alpha) Ω) := by
  obtain ⟨Ω', hs, hi, hn, hh⟩ := hinv.runHard_checkedAt hnosb hfacts
  exact ⟨Ω', hs.toChecked, hi, hn, hh⟩

theorem Env.ReorgInvariant.runHard {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω))
    (hfacts : ∀ s, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω s →
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r s → Env.PhaseOuterFacts D Δ Γ Alpha s) :
    ∃ Ω',
      ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω') ∧
      Ω'.AllNoHard (Env.hctx (Γ.kill Alpha) Ω) := by
  obtain ⟨Ω', hs, hi, hn, hh⟩ := hinv.runHard_checkedAt hnosb hfacts
  exact ⟨Ω', hs.toReorgEnd, hi, hn, hh⟩

end BorrowCheck.LLBCA

end
