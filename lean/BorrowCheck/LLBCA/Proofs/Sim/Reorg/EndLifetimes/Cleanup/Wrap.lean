module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DropHidden
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndPins
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.KillCarry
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
the live form follows from the phase's evidence (E1 BC `endable`, E2 `endable_dying`, E3).

Round 40: the old walk (`Env.PostWrapStep`, `Env.postPhaseWrap_kit` and its progress
`Env.postWrapWalk_progress_TODO`) is deleted; the walk is `Env.PostWalkStep`
(`Cleanup/PostWalk.lean`), its kit `Env.postPhaseWalk_kit` (`Cleanup/PostWalkKit.lean`). This file
keeps the walk's termination scheme (round m136D: the arrivals' end condition
`Env.WrapDoneArrivals` and its trigger `Env.WrapArrivalTrigger` are deleted — the walk's kit's only
caller discarded the conclusion). -/

/-- **A walk exists once every reachable state is done or makes progress**: a relation `r`, an
    invariant `I`, a goal `Done` and a measure `μ`, every `I`-state being done or having an
    `r`-successor in `I` of smaller measure. -/
theorem Env.walk_of_progress {α : Type} {r : α → α → Prop} {I Done : α → Prop} (μ : α → Nat)
    (h : ∀ a, I a → Done a ∨ ∃ b, r a b ∧ I b ∧ μ b < μ a) :
    ∀ a, I a → ∃ b, Relation.ReflTransGen r a b ∧ Done b := by
  intro a
  induction hμ : μ a using Nat.strong_induction_on generalizing a with
  | _ n ih =>
      intro ha
      rcases h a ha with hd | ⟨b, hab, hb, hlt⟩
      · exact ⟨a, .refl, hd⟩
      · obtain ⟨c, hbc, hc⟩ := ih (μ b) (hμ ▸ hlt) b rfl hb
        exact ⟨c, Relation.ReflTransGen.head hab hbc, hc⟩

/-- `Env.walk_of_progress` with a lexicographic pair of naturals as measure (F6″ §9.3.5: the
    post-phase walk's `(openMbCount, rlTrueCount)`). -/
theorem Env.walk_of_progressLex {α : Type} {r : α → α → Prop} {I Done : α → Prop}
    (μ : α → Nat × Nat)
    (h : ∀ a, I a → Done a ∨ ∃ b, r a b ∧ I b ∧ Prod.Lex (· < ·) (· < ·) (μ b) (μ a)) :
    ∀ a, I a → ∃ b, Relation.ReflTransGen r a b ∧ Done b := by
  have hwf : WellFounded (fun x y : α => Prod.Lex (· < ·) (· < ·) (μ x) (μ y)) :=
    InvImage.wf μ (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  intro a
  induction a using hwf.induction with
  | _ a ih =>
      intro ha
      rcases h a ha with hd | ⟨b, hab, hb, hlt⟩
      · exact ⟨a, .refl, hd⟩
      · obtain ⟨c, hbc, hc⟩ := ih b hlt hb
        exact ⟨c, Relation.ReflTransGen.head hab hbc, hc⟩

end BorrowCheck.LLBCA

end
