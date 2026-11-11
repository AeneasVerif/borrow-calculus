module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DropHidden
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndPins
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameRelations
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WrapPending
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WrapWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # The post-phase eager ⊥-wrap

`reports/bc3-assess-typedcontainer.md` §3 (approved, proof-internal). After `Reorg-EndLifetimes`
the live form of `frozen_kill_steps` fails for a live tracked borrow inside a folded value not
hiding its initial lifetime whose region in the folded value's field typing is `⊥` (TC-L, false:
TC1, TC3). The phase therefore keeps only `Env.FrozenKillStepsPreWrap`
(`Env.FrozenKillStepsPreWrap.reorgEnd_exit`). The simulation appends to the closing drop of the
hidden shared loans at `∅` LLBCα-only `Reorg-Subtype` steps (BC image `Reorg-Refl`) that wrap every
such borrow into an LLBCα bottom (Subtype-Adt folded→folded, Subtype-Bot at the field, premise
`Forgettable(false, M)` from TC-K and the enclosing `⊥`). Below `⊥` the borrow is no longer inside
a folded value not hiding its initial lifetime, so `frozen_kill_steps` holds; at non-`⊥` regions
the live form follows from the phase's evidence (E1 BC `endable`, E2 `endable_dying`, E3). -/

/-- **The outer live arrivals at a `⊥` region are wrapped** (design v17 R16.2, the third end
    condition of the walk): at the end of the walk no live mutable borrow of an outer frame at a
    pin path of a named binding, whose hidden initial lifetime is unprotected in the exit context
    `Γ'` and was not frozen-protected at the phase entry `Ω₀` (an arrival, R15.2), sits at a `⊥`
    region (`Value.BotRegionAlong`): the walk wrapped every such borrow below an LLBCα `⊥`, which
    is not a pin path. -/
def Env.WrapDoneArrivals (D : BC.DeclCtx) (Γ Γ' : BC.LftCtx) (Ω₀ Ω : Env) : Prop :=
  ∀ (π_b : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value),
    Ω.OutsideCurFrame π_b → Ω.bindings[π_b.pos]? = some (.named x, root) →
    Read root π_b.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) → root.PinAlong π_b.projs →
    α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ' Ω → α₀ ∉ Env.frz Γ Ω₀ →
    ¬ root.BotRegionAlong D π_b.projs

/-- Proof-only (`reports/bc3-assess-g17.md` §4 (i) 2, NCD-pos): **every mutable borrow with
    initial lifetime `a` inside a folded value of a named binding of an outer frame lies below a
    BC `⊥` of that value's field typing** (some prefix of its path in the field is at a `⊥`). Such
    a borrow is never crossed by a ⊥-wrap at depth (`Env.PostWrapStep` wraps at a structural `⊥`
    of the field typing, and `StructAt` stops at `⊥`). The caller carry of `Env.postPhaseWrap` is
    stated, at each depth `k`, for the tracked lifetimes satisfying it of
    `Env.outFrames^[k] Ω` (the frames below the current one there, the only ones the depth-`k`
    clauses read): at depth `0`, the arrivals of the call body, the only ones its consumer reads
    (`Env.AvoidsHard` at the call entry, `ExecutionStep`); at depth `k + 1`, the caller-era
    lifetimes, which reach the frames below the caller's only by give-backs into their loans
    (`reports/bc3-swap-l7l8-aliases.md` Round 64; crate A of `reports/bc3-assess-g17.md`: `'a`
    satisfies it vacuously at depth `1`). They satisfy it by the give-back typing into outer
    loans, BC-invisible hence below a BC `⊥` (NCD-pos, a fact for the caller carry to
    supply). -/
def Env.OuterBelowBot (D : BC.DeclCtx) (Ω : Env) (a : Lifetime) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (R : PathElems) (ℓ : LoanId) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) →
    root.FoldedSpineAlong Q → Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) →
    Read vs[k] R (.mutBorrow ℓ a α τ_p_0 τ_p w) →
    ∃ (P S : PathElems) (A : BC.Ty), R = P ++ S ∧
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCBB P)
            (.bot A)

/-- TODO(selfref): **the walk of the post-phase eager ⊥-wrap exists**
    (`reports/bc3-assess-typedcontainer.md` §3, route (b), approved; outer frames per
    `reports/bc3-refute-postwrap.md` §3; design v17 R10.4). After the closing End of a checked
    `Reorg-EndLifetimes` phase and the drop of the hidden shared loans at `∅`, a walk of ⊥-wraps
    at depth (`Env.PostWrapStep`), in the current frame and in the outer frames (F2: a tracked
    outer-class borrow with a live view inside a folded value not hiding its initial lifetime, at
    a `⊥` region, G3 item 7), reaches a state where the live form of `frozen_kill_steps` and the
    FKS v2 deltas hold (`Env.WrapDone`). Each step's premises: wrap legality at the `⊥` region
    (outer: ORC's forgettable ancestor), the crossing fact (`Value.WrapCrossTracked`, G-17) of the
    crossed borrows that are FKS subjects at the step or whose initial lifetime is frozen in `Γ`
    and below a BC `⊥` in the frames below the current one of `Env.outFrames^[d]` at a depth `d`
    whose such frames contain the wrapped binding (`Env.OuterBelowBot`, depth-indexed,
    `reports/bc3-swap-l7l8-aliases.md` Round 64; such a borrow is never crossed by a wrap in those
    frames, so this part is vacuous; `reports/bc3-assess-g17.md` §4 (i) 1–2: the former
    unrestricted `Γ.frozen` form was FALSE, crate B, a current-frame wrap, which checks no depth;
    crate A's `'a` fails the predicate at depth `0` only, and its crossing is not checked at
    depth `1`, whose frames exclude `g`'s) (the crossed dead subjects are pinned first, R8.5
    item 3, so none is crossed), and the
    tracked hard lifetimes of the wrapped content frozen or hidden. End condition: the live form
    at the other regions from the phase evidence (outer: the entry clause for unmoved borrows, E2
    for given-back ones); the FKS v2 deltas (R: revealable hidden-class live borrows; O: the
    outer-view kill-steps) at the exit; and (design v17 R16.2, `Env.WrapDoneArrivals`) no outer
    live arrival with a hidden initial lifetime unprotected in the exit context at a `⊥` region:
    the walk's trigger, §3.3 (O), extends from `α₀ ∉ frozen ∪ hidden` to `α₀ ∈ hidden \ prot(Γ')`
    live at a `⊥` region outside the current frame, with the same OWRAP step (legality and
    crossing unchanged; a hidden `α₀` needs no Cross, R7.1 (b)). TRUE (argued, typed-container §2.1–§2.3, §3; refutation
    §2.2–§2.3), with the residuals of `Env.postPhaseWrap` before this split: CE-A1 (anchored,
    owner), R-b′ (P9/Q5), and G-17's (R-live) (design v17.8 R8.5: unsettled, no exclusion found;
    if (R-live) is reachable the end condition fails, and so did `Env.postPhaseWrap`). Everything
    above is the statement of `b5246db0f` and its argued status. NEW (merge with `main`,
    Subtype-MutableBorrow-Dead-Right), NOT argued: each step of the walk also crosses no mutable
    borrow of the declared field type that is dead in the field's context
    (`Env.WrapStepPathLive`), for every crossed borrow, tracked or not. It is the per-step premise
    of `Env.PostWrapStep.carry` (`BC.Subtype.replace_botAt` in `Env.RetargetFacts.wrapAtDepthF_outer`
    and `Env.OuterWrapStepAtDepthF.reorg`), and stronger than the retyping needs: at a tracked
    crossed borrow the crossing fact (`Value.WrapCrossTracked`, `BC.Ty.BotPromisesAlong`) would
    let `BC.SubtypeTF.replaceBot_pre` / `BC.Subtype.replace_botAtOf` handle Dead-Right, so only
    the untracked crossed borrows need it; restricting it to them needs those per-step lemmas to
    take the weaker premise (not done). Status of this conjunct UNKNOWN, possibly FALSE: no
    argument excludes a wrap required by the end condition below a field-type mutable borrow whose
    region is dead (owner review). -/
theorem Env.postPhaseWrap_walk {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω₀)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω₀) Ω₀ Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω₀) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω)
    (hw : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω true)
    (hd : Env.AnonDroppable D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) Ω) (hc : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic) (hhw : Env.HiddenWf (Γ.endLifetimes Alpha) Ω)
    (hf : Env.OuterFrozen (Γ.endLifetimes Alpha) Ω)
    (hp : Env.OuterPinned (Γ.endLifetimes Alpha) Ω)
    (hpl : Env.PinnedLinks D Δ (Γ.endLifetimes Alpha) Ω)
    (horc : Env.OuterRevealedCovered D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden)
    (hac : Env.AnchorsContained (Γ.endLifetimes Alpha) Ω)
    (hvf : Env.VarPayloadsFrozen (Γ.endLifetimes Alpha) Ω) :
    ∃ Ω_w, Relation.ReflTransGen
        (fun Ω₁ Ω₂ => Env.PostWrapStep D Δ (Γ.endLifetimes Alpha)
          (fun k a => a ∈ Γ.frozen ∧
            Env.OuterBelowBot D (Env.outFrames^[k] Ω.dropDeadHidden) a) Ω₁ Ω₂ ∧
          Env.WrapStepPathLive D (Γ.endLifetimes Alpha) Ω₁ Ω₂)
        Ω.dropDeadHidden Ω_w ∧
      Env.WrapDone D Δ (Γ.endLifetimes Alpha) Ω_w ∧
      Env.WrapDoneArrivals D Γ (Γ.endLifetimes Alpha) Ω₀ Ω_w := by
  sorry

/-- **The post-phase eager ⊥-wrap** (`reports/bc3-assess-typedcontainer.md` §3,
    route (b), approved; outer frames per `reports/bc3-refute-postwrap.md` §3). After the closing
    End of a checked `Reorg-EndLifetimes` phase, the drop of the hidden shared loans at `∅`
    followed by the wrap walk, in the current frame and in the outer frames (F2: a tracked
    outer-class borrow with a live view inside a folded value not hiding its initial lifetime, at
    a `⊥` region, G3 item 7), reaches a state of `sim_inv` up to policy P's pins, with the same
    BC image, the outer frames related by outer ⊥-wraps (`Env.OuterWrapped`, hence a
    `FrameTransport`: `NamedImage.of_eq`), the kill-step carry, at each depth `k`, of the
    caller-frozen lifetimes below a BC `⊥` in the frames below the current one of
    `Env.outFrames^[k]` (`Env.OuterBelowBot`, the arrivals, `reports/bc3-assess-g17.md` §4 (i) 2,
    depth-indexed per `reports/bc3-swap-l7l8-aliases.md` Round 64; for the current-frame wraps by
    `Call.Env.KillCarry.of_outFrames_eq`, for the outer wraps by `Call.Env.KillCarry.outerWrapAt`,
    as in `Env.postPhaseWrap_outer`; a wrapped borrow may be caller-born, design v17.1 §3.3), the same hidden
    lifetimes and anchor pairs, the var payloads kept and the pin premises kept (the wrapped
    borrows are invisible). The walk is
    `Env.postPhaseWrap_walk`; each step keeps the FKS-free part of `sim_inv` and the pre-wrap
    form of `frozen_kill_steps` (`Env.postWrapWalk_carry`). -/
theorem Env.postPhaseWrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω₀)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω₀) Ω₀ Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω₀) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω)
    (hw : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω true)
    (hd : Env.AnonDroppable D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) Ω) (hc : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic) (hhw : Env.HiddenWf (Γ.endLifetimes Alpha) Ω)
    (hf : Env.OuterFrozen (Γ.endLifetimes Alpha) Ω)
    (hp : Env.OuterPinned (Γ.endLifetimes Alpha) Ω)
    (hpl : Env.PinnedLinks D Δ (Γ.endLifetimes Alpha) Ω)
    (horc : Env.OuterRevealedCovered D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden)
    (hac : Env.AnchorsContained (Γ.endLifetimes Alpha) Ω)
    (hvf : Env.VarPayloadsFrozen (Γ.endLifetimes Alpha) Ω) :
    ∃ Ω_w, Reorg D Δ (Γ.endLifetimes Alpha) Ω (Γ.endLifetimes Alpha) Ω_w ∧
      Env.SimInvariantPending D Δ (Γ.endLifetimes Alpha) Ω_w ∧ Ω_w.toBC = Ω.toBC ∧
      (∀ Γ₀ : BC.LftCtx, (∀ b ∈ Ω.bindings, ∀ {P name w},
          Read b.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ b ∈ Ω_w.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      (Env.EndPinPremises D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden →
        Env.EndPinPremises D Δ (Γ.endLifetimes Alpha) Ω_w) ∧
      Env.OuterWrapped Ω.dropDeadHidden Ω_w ∧
      Call.FrameTransport Ω.dropDeadHidden.outFrames Ω_w.outFrames ∧
      (∀ L Φ : Nat → Finset Lifetime,
        (∀ k a, a ∈ L k →
          a ∈ Γ.frozen ∧ Env.OuterBelowBot D (Env.outFrames^[k] Ω.dropDeadHidden) a) →
        Call.Env.KillCarry D Δ L Φ (Γ.endLifetimes Alpha) Ω.dropDeadHidden (Γ.endLifetimes Alpha) Ω_w) ∧
      Ω_w.hidden = Ω.dropDeadHidden.hidden ∧
      Ω_w.anchors.Perm Ω.dropDeadHidden.anchors ∧
      Env.WrapDoneArrivals D Γ (Γ.endLifetimes Alpha) Ω₀ Ω_w := by
  /- The walk starts after the closing drop, at the strict mode: `sim_inv⁻` over
     `Env.wrapPending` (`Env.dropDeadHidden_simPreWrap`). -/
  have haa : Env.AnchorsAcyclic Ω :=
    (hinvf.anchorsAcyclic.mono fun _ hp => (hend.mem_anchors.mp hp).1).real
  have hfks : Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden :=
    Env.FrozenKillStepsPreWrap.reorgEnd_exit (S := ∅) hinv hbatch hsteps hinvf hend
      fun hS => absurd hS (Set.notMem_empty _)
  obtain ⟨hdropStep, hstart, htoStart⟩ :=
    Env.dropDeadHidden_simPreWrap hw.declsWf hw hd hc hacyc hhw hf hp hpl hfks horc hac hvf haa
  obtain ⟨Ω_w, hwalk, hdone, harr⟩ := Env.postPhaseWrap_walk hinv hbatch hsteps hinvf hend hw hd hc
    hacyc hhw hf hp hpl horc hac hvf
  obtain ⟨hr, hcore, hfks', hto, hh, ha, hv, hpin, hO, hF, hK⟩ :=
    Env.postWrapWalk_carry hwalk hstart.toCore hstart.frozenKillStepsPre.preWrap
  refine ⟨Ω_w, hdropStep.trans hr, hcore.toPending_wrapDone hfks' hdone, hto.trans htoStart,
    fun Γ₀ hv₀ => hv Γ₀ (Env.VarPayloadsFrozen.dropDeadHidden hv₀), hpin, hO, hF,
    fun L Φ hL => hK L Φ _ hL, hh, ?_, harr⟩
  rw [ha]

end BorrowCheck.LLBCA

end
