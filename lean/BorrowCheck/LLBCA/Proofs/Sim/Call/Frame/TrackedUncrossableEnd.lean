module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableCore
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackDef
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.CheckedTrace
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsReorg
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossablePrep
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableEval
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PathElemCases

@[expose] public section

/-! # P3 across the End phase (proof layer, round 22)

`reports/bc3-w1-r22.md` part 2. The End phase's runtime cleanup (`ReorgEnd.Checked`) keeps P3
(`Env.TrackedUncrossable`) at every step but the give-backs (`DirectReorgEnd.GiveBack`):

* the kill, keep and cyclic steps write a leaf (`Env.TrackedUncrossable.envWrite_leaf`: the new
  node opens no box/borrow/conditional path or folded spine, and is neither a folded ADT nor a
  mutable borrow);
* the view and loan-metadata resets rewrite a node keeping its children
  (`Env.TrackedUncrossable.envWrite_same`; a mutable borrow's view becomes `none`, so it is
  tracked only if it was);
* `ReorgEnd-EnlargeCyclicSets` writes two leaves.

`DirectReorgEnd.trackedUncrossable` is the step lemma; `ReorgEnd.Checked.trackedUncrossable` the
trace form, given P3 across the give-backs. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftDead)

variable {D : BC.DeclCtx}

/-- **P3 across `ReorgEnd-EnlargeCyclicSets`**: both writes are leaves (cyclic borrows and loans
    open no box/borrow path or folded spine). -/
theorem Env.TrackedUncrossable.enlargeCyclicSets {L Φ : Nat → Finset Lifetime} {Γ : LftCtx}
    {Ω Ω' : Env} (hP3 : Env.TrackedUncrossable D L Φ Ω) (h : EnlargeCyclicSets Γ Ω Ω') :
    Env.TrackedUncrossable D L Φ Ω' := by
  induction h with
  | refl => exact hP3
  | tail _ hs ih =>
      cases hs with
      | mutable _ _ _ _ hw₁ hw₂ =>
          refine (ih.envWrite_leaf hw₁ ?_ ?_ (fun _ _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ h => by cases h)).envWrite_leaf hw₂ ?_ ?_
            (fun _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
          · intro e Y h
            cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h
          · intro e Y h
            cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h
          · intro e Y h
            cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h
          · intro e Y h
            cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h
      | reserved _ _ _ _ hw₁ hw₂ =>
          refine (ih.envWrite_leaf hw₁ ?_ ?_ (fun _ _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ h => by cases h)).envWrite_leaf hw₂ ?_ ?_
            (fun _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
          · intro e Y h
            cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h
          · intro e Y h
            cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h
          · intro e Y h
            cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h
          · intro e Y h
            cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h

/-- **P3 across one End-phase step** (`DirectReorgEnd`), given P3 across it when it is a
    give-back (`hgb`). -/
theorem DirectReorgEnd.trackedUncrossable {L Φ : Nat → Finset Lifetime} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : DirectReorgEnd D Δ Γ Ω Ω')
    (hgb : DirectReorgEnd.GiveBack D Δ Γ Ω Ω' →
      Env.TrackedUncrossable D L Φ Ω → Env.TrackedUncrossable D L Φ Ω')
    (hP3 : Env.TrackedUncrossable D L Φ Ω) : Env.TrackedUncrossable D L Φ Ω' := by
  cases h with
  | deadMutBorrow h1 h2 =>
      exact hP3.envWrite_leaf h2 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | pinnedMutBorrowReset h1 h2 h3 =>
      exact hP3.envWrite_leaf h3 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | deadShrBorrow h1 h2 =>
      exact hP3.envWrite_leaf h2 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | shrBorrowKeep h1 h2 h3 h4 =>
      exact hP3.envWrite_leaf h4 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | shrBorrowKill h1 h2 h3 =>
      exact hP3.envWrite_leaf h3 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | shrLoan h1 h2 h3 =>
      exact hP3.envWrite_same h1 h3 (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
              cases Y with
              | nil => trivial
              | cons e Y =>
                  cases e with
                  | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong] at h)
          (fun Y h => by
              cases Y with
              | nil => trivial
              | cons e Y =>
                  cases e with
                  | loan => simpa [Value.FoldedSpineAlong] using h
                  | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
  | mutBorrowKeep h1 h2 h3 h4 =>
      exact hP3.envWrite_same h1 h4 (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
              cases Y with
              | nil => trivial
              | cons e Y =>
                  cases e with
                  | deref => simpa [Value.BoxBorrowAlong] using h
                  | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong] at h)
          (fun Y h => by
              cases Y with
              | nil => trivial
              | cons e Y =>
                  cases e with
                  | deref => simpa [Value.FoldedSpineAlong] using h
                  | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h; exact ⟨_, rfl⟩)
          (fun _ _ _ _ _ _ _ _ hx _ h => by obtain ⟨a, ha, -⟩ := h; cases hx; cases ha)
  | mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) hP3
  | virtualMutLoan h1 h2 h3 h4 h5 h6 h7 =>
      exact hgb (.virtualMutLoan h1 h2 h3 h4 h5 h6 h7) hP3
  | fakeMutLoan h1 h2 h3 =>
      exact hP3.envWrite_same h1 h3 (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
              cases Y with
              | nil => trivial
              | cons e Y =>
                  cases e with
                  | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong] at h)
          (fun Y h => by
              cases Y with
              | nil => trivial
              | cons e Y =>
                  cases e with
                  | loan => simpa [Value.FoldedSpineAlong] using h
                  | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
  | cyclicMutBorrowKeep h1 h2 =>
      exact hP3.envWrite_leaf h2 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | cyclicMutLoan h1 h2 h3 =>
      exact hP3.envWrite_leaf h3 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | mutBorrowCyclic h1 h2 h3 h4 h5 h6 =>
      exact hP3.envWrite_leaf h6 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) hP3
  | pinnedMutBorrowCyclic h1 h2 h3 h4 h5 h6 =>
      exact hP3.envWrite_leaf h6 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8) hP3
  | resBorrowKeep h1 h2 h3 h4 =>
      exact hP3.envWrite_leaf h4 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      exact hgb (.resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16) hP3
  | resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      exact hgb (.resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) hP3
  | cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8) hP3
  | cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact hgb (.cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11) hP3
  | cyclicResBorrowKeep h1 h2 h3 h4 =>
      exact hP3.envWrite_leaf h4 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | activatedResBorrow h1 h2 h3 h4 =>
      exact hP3.envWrite_same h1 h4 (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
              cases Y with
              | nil => trivial
              | cons e Y =>
                  cases e with
                  | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong] at h)
          (fun Y h => by
              cases Y with
              | nil => trivial
              | cons e Y =>
                  cases e with
                  | loan => simpa [Value.FoldedSpineAlong] using h
                  | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
  | @resLoanKeep _ res _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 =>
      cases res with
      | false =>
        exact hP3.envWrite_same h1 h4 (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
            (fun Y h => by
                cases Y with
                | nil => trivial
                | cons e Y =>
                    cases e with
                    | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong] at h)
            (fun Y h => by
                cases Y with
                | nil => trivial
                | cons e Y =>
                    cases e with
                    | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
            (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ _ h => by cases h)
      | true =>
        exact hP3.envWrite_same h1 h4 (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
            (fun Y h => by
                cases Y with
                | nil => trivial
                | cons e Y =>
                    cases e with
                    | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong] at h)
            (fun Y h => by
                cases Y with
                | nil => trivial
                | cons e Y =>
                    cases e with
                    | loan => simpa [Value.FoldedSpineAlong] using h
                    | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
            (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ _ h => by cases h)
  | activatedResLoan h1 h2 h3 h4 =>
      exact hP3.envWrite_same h1 h4 (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
              cases Y with
              | nil => trivial
              | cons e Y =>
                  cases e with
                  | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong] at h)
          (fun Y h => by
              cases Y with
              | nil => trivial
              | cons e Y =>
                  cases e with
                  | loan => simpa [Value.FoldedSpineAlong] using h
                  | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
  | enlargeCyclicSets h1 =>
      exact hP3.enlargeCyclicSets h1

/-- **P3 across the End phase's runtime cleanup**, given P3 across its give-back steps. -/
theorem ReorgEnd.Checked.trackedUncrossable {L Φ : Nat → Finset Lifetime} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : ReorgEnd.Checked D Δ Γ Ω Ω')
    (hgb : ∀ a b, ReorgEnd.Checked D Δ Γ Ω a → DirectReorgEnd.GiveBack D Δ Γ a b →
      Env.TrackedUncrossable D L Φ a → Env.TrackedUncrossable D L Φ b)
    (hP3 : Env.TrackedUncrossable D L Φ Ω) : Env.TrackedUncrossable D L Φ Ω' := by
  induction h with
  | refl => exact hP3
  | tail hprefix hlast ih =>
      exact hlast.2.2.1.trackedUncrossable (fun hg => hgb _ _ hprefix hg) ih

/-! ### The metadata End (`Env.EndLifetimes`) -/

/-- Pointwise related lists relate their entries. -/
theorem List.rel_getElem?_tu {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (hlen : l.length = l'.length)
    (h : ∀ i (h₁ : i < l.length) (h₂ : i < l'.length), R l[i] l'[i]) (i : Nat) :
    Option.Rel R l[i]? l'[i]? := by
  by_cases hi : i < l.length
  · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen ▸ hi)]
    exact .some (h i hi (hlen ▸ hi))
  · have h₁ : l.length ≤ i := Nat.le_of_not_lt hi
    have h₂ : l'.length ≤ i := hlen ▸ h₁
    rw [List.getElem?_eq_none h₁, List.getElem?_eq_none h₂]
    exact .none

/-- The metadata End relates the children. -/
theorem Value.EndLifetimes.childAt_tu {Γ : LftCtx} {v v' : Value}
    (h : Value.EndLifetimes D Γ v v') (e : PathElem) :
    Option.Rel (Value.EndLifetimes D Γ) (v.childAt e) (v'.childAt e) := by
  cases h with
  | lit h1 h2 =>
      subst h1 h2
      cases e with
      | deref | loan | bot | var | cycle | field _ | ifThenElse => exact .none
  | var h1 h2 h3 =>
      subst h1 h2
      cases e with
      | var => exact .some h3
      | deref | loan | bot | cycle | field _ | ifThenElse => exact .none
  | mutLoan h1 h2 h3 h4 h5 =>
      subst h1 h2
      cases e with
      | deref | loan | bot | var | cycle | field _ | ifThenElse => exact .none
  | cyclicMutLoan h1 h2 h3 h4 h5 =>
      subst h1 h2
      cases e with
      | deref | loan | bot | var | cycle | field _ | ifThenElse => exact .none
  | fakeMutLoan h1 h2 h3 =>
      subst h1 h2
      cases e with
      | loan => exact .some h3
      | deref | bot | var | cycle | field _ | ifThenElse => exact .none
  | shrLoan h1 h2 h3 =>
      subst h1 h2
      cases e with
      | loan => exact .some h3
      | deref | bot | var | cycle | field _ | ifThenElse => exact .none
  | shrBorrow h1 h2 h3 h4 =>
      subst h1 h2
      cases e with
      | deref | loan | bot | var | cycle | field _ | ifThenElse => exact .none
  | deadShrBorrowNone h1 h2 h3 h4 =>
      subst h1 h2
      cases e with
      | deref | loan | bot | var | cycle | field _ | ifThenElse => exact .none
  | deadShrBorrowSome h1 h2 h3 h4 h5 =>
      subst h1 h2
      cases e with
      | bot => exact .some h5
      | deref | loan | var | cycle | field _ | ifThenElse => exact .none
  | resBorrow h1 h2 h3 h4 h5 h6 h7 =>
      subst h1 h2
      cases e with
      | deref | loan | bot | var | cycle | field _ | ifThenElse => exact .none
  | activatedResBorrow h1 h2 h3 h4 h5 =>
      subst h1 h2
      cases e with
      | loan => exact .some h5
      | deref | bot | var | cycle | field _ | ifThenElse => exact .none
  | cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 =>
      subst h1 h2
      cases e with
      | deref | loan | bot | var | cycle | field _ | ifThenElse => exact .none
  | resLoan h1 h2 h3 h4 h5 h6 h7 =>
      subst h1 h2
      cases e with
      | loan => exact .some h4
      | deref | bot | var | cycle | field _ | ifThenElse => exact .none
  | activatedResLoan h1 h2 h3 h4 h5 h6 =>
      subst h1 h2
      cases e with
      | loan => exact .some h6
      | deref | bot | var | cycle | field _ | ifThenElse => exact .none
  | cyclicResLoan h1 h2 h3 h4 h5 h6 =>
      subst h1 h2
      cases e with
      | loan => exact .some h6
      | deref | bot | var | cycle | field _ | ifThenElse => exact .none
  | box h1 h2 h3 =>
      subst h1 h2
      cases e with
      | deref => exact .some h3
      | loan | bot | var | cycle | field _ | ifThenElse => exact .none
  | botNone h1 h2 h3 =>
      subst h1 h2
      cases e with
      | deref | loan | bot | var | cycle | field _ | ifThenElse => exact .none
  | botSome h1 h2 h3 h4 =>
      subst h1 h2
      cases e with
      | bot => exact .some h3
      | deref | loan | var | cycle | field _ | ifThenElse => exact .none
  | tuple h1 h2 h3 h4 =>
      subst h1 h2
      cases e with
      | field j => exact List.rel_getElem?_tu h3 (fun i hi _ => h4 i hi) j
      | deref | loan | bot | var | cycle | ifThenElse => exact .none
  | mutBorrow h1 h2 h3 h4 h5 =>
      subst h1 h2
      cases e with
      | deref => exact .some h5
      | loan | bot | var | cycle | field _ | ifThenElse => exact .none
  | deadMutBorrowNone h1 h2 h3 h4 h5 h6 =>
      subst h1 h2
      cases e with
      | deref | loan | bot | var | cycle | field _ | ifThenElse => exact .none
  | deadMutBorrowSome h1 h2 h3 h4 h5 h6 h7 =>
      subst h1 h2
      cases e with
      | bot => exact .some h7
      | deref | loan | var | cycle | field _ | ifThenElse => exact .none
  | cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 =>
      subst h1 h2
      cases e with
      | cycle => exact .some h7
      | deref | loan | bot | var | field _ | ifThenElse => exact .none
  | pinnedMutBorrow h1 h2 h3 h4 h5 h6 =>
      subst h1 h2
      cases e with
      | deref => exact .some h6
      | loan | bot | var | cycle | field _ | ifThenElse => exact .none
  | virtualMutLoan h1 h2 h3 h4 h5 h6 =>
      subst h1 h2
      cases e with
      | loan => exact .some h3
      | deref | bot | var | cycle | field _ | ifThenElse => exact .none
  | adt h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      subst h1 h2
      cases e with
      | field j => exact List.rel_getElem?_tu h8 (fun i hi _ => h9 i hi) j
      | deref | loan | bot | var | cycle | ifThenElse => exact .none
  | cons h1 h2 h3 h4 h5 h6 =>
      subst h1 h2
      cases e with
      | field j => exact List.rel_getElem?_tu h5 (fun i hi _ => h6 i hi) j
      | deref | loan | bot | var | cycle | ifThenElse => exact .none
  | variants h1 h2 h3 h4 _ =>
      subst h1 h2
      cases e with
      | field j => exact List.rel_getElem?_tu h3 (fun i hi _ => h4 i hi) j
      | deref | loan | bot | var | cycle | ifThenElse => exact .none
  | fnPtr h1 h2 h3 h4 h5 h6 =>
      subst h1 h2
      cases e with
      | deref | loan | bot | var | cycle | field _ | ifThenElse => exact .none
  | ifThenElse h1 h2 h3 h4 h5 =>
      subst h1 h2
      cases e with
      | ifThenElse => exact .some h3
      | deref | loan | bot | var | cycle | field _ => exact .none

/-- The metadata End keeps the single folded-spine and box/borrow/conditional steps (it keeps
    the head of every node and a reserved loan's flag). -/
theorem Value.EndLifetimes.single_tu {Γ : LftCtx} {v v' : Value}
    (h : Value.EndLifetimes D Γ v v') (e : PathElem) :
    (v'.FoldedSpineAlong [e] → v.FoldedSpineAlong [e]) ∧
      (v'.BoxBorrowIteAlong [e] → v.BoxBorrowIteAlong [e]) := by
  cases h with
  | lit h1 h2 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | var h1 h2 h3 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | mutLoan h1 h2 h3 h4 h5 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | cyclicMutLoan h1 h2 h3 h4 h5 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | fakeMutLoan h1 h2 h3 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | shrLoan h1 h2 h3 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | shrBorrow h1 h2 h3 h4 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | deadShrBorrowNone h1 h2 h3 h4 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | deadShrBorrowSome h1 h2 h3 h4 h5 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | resBorrow h1 h2 h3 h4 h5 h6 h7 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | activatedResBorrow h1 h2 h3 h4 h5 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | @resLoan _ _ _ _ res _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 =>
      subst h1 h2
      cases res with
      | false =>
          cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
      | true =>
          cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | activatedResLoan h1 h2 h3 h4 h5 h6 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | cyclicResLoan h1 h2 h3 h4 h5 h6 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | box h1 h2 h3 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | botNone h1 h2 h3 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | botSome h1 h2 h3 h4 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | tuple h1 h2 h3 h4 =>
      subst h1 h2
      cases e with
      | field j =>
          have hc := List.rel_getElem?_tu h3 (fun i hi _ => h4 i hi) j
          refine ⟨fun hw => ?_, fun hw => ?_⟩
          · simp only [Value.FoldedSpineAlong] at hw ⊢
            obtain ⟨x, hx, -⟩ := hw
            rw [hx] at hc
            obtain ⟨y, hy, -⟩ := Option.Rel.some_right_tu hc
            exact ⟨y, hy, trivial⟩
          · simp only [Value.BoxBorrowIteAlong] at hw ⊢
            obtain ⟨x, hx, -⟩ := hw
            rw [hx] at hc
            obtain ⟨y, hy, -⟩ := Option.Rel.some_right_tu hc
            exact ⟨y, hy, trivial⟩
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | mutBorrow h1 h2 h3 h4 h5 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | deadMutBorrowNone h1 h2 h3 h4 h5 h6 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | deadMutBorrowSome h1 h2 h3 h4 h5 h6 h7 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | pinnedMutBorrow h1 h2 h3 h4 h5 h6 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | virtualMutLoan h1 h2 h3 h4 h5 h6 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | adt h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      subst h1 h2
      cases e with
      | field j =>
          have hc := List.rel_getElem?_tu h8 (fun i hi _ => h9 i hi) j
          refine ⟨fun hw => ?_, fun hw => ?_⟩
          · simp only [Value.FoldedSpineAlong] at hw ⊢
            obtain ⟨x, hx, -⟩ := hw
            rw [hx] at hc
            obtain ⟨y, hy, -⟩ := Option.Rel.some_right_tu hc
            exact ⟨y, hy, trivial⟩
          · simp [Value.BoxBorrowIteAlong] at hw
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | cons h1 h2 h3 h4 h5 h6 =>
      subst h1 h2
      cases e with
      | field j =>
          have hc := List.rel_getElem?_tu h5 (fun i hi _ => h6 i hi) j
          refine ⟨fun hw => ?_, fun hw => ?_⟩
          · simp only [Value.FoldedSpineAlong] at hw ⊢
            obtain ⟨x, hx, -⟩ := hw
            rw [hx] at hc
            obtain ⟨y, hy, -⟩ := Option.Rel.some_right_tu hc
            exact ⟨y, hy, trivial⟩
          · simp [Value.BoxBorrowIteAlong] at hw
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | variants h1 h2 h3 h4 _ =>
      subst h1 h2
      cases e with
      | field j =>
          have hc := List.rel_getElem?_tu h3 (fun i hi _ => h4 i hi) j
          refine ⟨fun hw => ?_, fun hw => ?_⟩
          · simp only [Value.FoldedSpineAlong] at hw ⊢
            obtain ⟨x, hx, -⟩ := hw
            rw [hx] at hc
            obtain ⟨y, hy, -⟩ := Option.Rel.some_right_tu hc
            exact ⟨y, hy, trivial⟩
          · simp [Value.BoxBorrowIteAlong] at hw
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | fnPtr h1 h2 h3 h4 h5 h6 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]
  | ifThenElse h1 h2 h3 h4 h5 =>
      subst h1 h2
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowIteAlong]

/-- Folded spines pull back across the metadata End. -/
theorem Value.EndLifetimes.foldedSpineAlong_back_tu {Γ : LftCtx} :
    ∀ (Y : PathElems) {v v' : Value}, Value.EndLifetimes D Γ v v' → v'.FoldedSpineAlong Y →
      v.FoldedSpineAlong Y
  | [], _, _, _, _ => trivial
  | e :: Y, v, v', h, hw => by
      obtain ⟨hs, d, hd, hY⟩ := Value.foldedSpineAlong_cons_iff.mp hw
      have hc := h.childAt_tu e
      rw [hd] at hc
      obtain ⟨c, hcv, hcd⟩ := Option.Rel.some_right_tu hc
      exact Value.foldedSpineAlong_cons_iff.mpr ⟨(h.single_tu e).1 hs, c, hcv,
        Value.EndLifetimes.foldedSpineAlong_back_tu Y hcd hY⟩

/-- Box/borrow/conditional paths pull back across the metadata End. -/
theorem Value.EndLifetimes.boxBorrowIteAlong_back_tu {Γ : LftCtx} :
    ∀ (Y : PathElems) {v v' : Value}, Value.EndLifetimes D Γ v v' → v'.BoxBorrowIteAlong Y →
      v.BoxBorrowIteAlong Y
  | [], _, _, _, _ => trivial
  | e :: Y, v, v', h, hw => by
      obtain ⟨hs, d, hd, hY⟩ := Value.boxBorrowIteAlong_cons_iff.mp hw
      have hc := h.childAt_tu e
      rw [hd] at hc
      obtain ⟨c, hcv, hcd⟩ := Option.Rel.some_right_tu hc
      exact Value.boxBorrowIteAlong_cons_iff.mpr ⟨(h.single_tu e).2 hs, c, hcv,
        Value.EndLifetimes.boxBorrowIteAlong_back_tu Y hcd hY⟩

/-- Reads pull back across the metadata End. -/
theorem Value.EndLifetimes.read_back_tu {Γ : LftCtx} :
    ∀ (P : PathElems) {v v' r' : Value}, Value.EndLifetimes D Γ v v' → Read v' P r' →
      ∃ r, Read v P r ∧ Value.EndLifetimes D Γ r r'
  | [], v, _, _, h, hr => ⟨v, .base rfl rfl, (Read.det (.base rfl rfl) hr) ▸ h⟩
  | e :: P, _, _, _, h, hr => by
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      have hc := h.childAt_tu e
      rw [hc'] at hc
      obtain ⟨c, hcv, hcd⟩ := Option.Rel.some_right_tu hc
      obtain ⟨r, hr₀, hrel⟩ := Value.EndLifetimes.read_back_tu P hcd hr'
      exact ⟨r, Read.cons_iff.mpr ⟨c, hcv, hr₀⟩, hrel⟩

/-- The metadata End keeps a mutable borrow's loan, initial lifetime and view. -/
theorem Value.EndLifetimes.mutBorrow_back_tu {Γ : LftCtx} {r : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (h : Value.EndLifetimes D Γ r (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ τ₁ τ₂ w₀, r = .mutBorrow ℓ α₀ α τ₁ τ₂ w₀ := by
  cases h with
  | mutBorrow h₁ h₂ =>
      subst h₁
      simp only [Value.mutBorrow.injEq] at h₂
      obtain ⟨rfl, rfl, rfl, -, -, -⟩ := h₂
      exact ⟨_, _, _, rfl⟩
  | _ => contradiction

/-- **Wrap-crossability pulls back across the metadata End**: a folded value of the target is
    the End of a folded value of the source (EndValue-ADT), whose field types have the same `⊥`
    skeleton (`BC.TypeDecl.fieldTypes_structAtI_end`). -/
theorem Value.WrapCrossableAt.of_endLifetimes {Γ : LftCtx} {v v' : Value} {S : PathElems}
    (h : Value.EndLifetimes D Γ v v') (hcr : v'.WrapCrossableAt D S) : v.WrapCrossableAt D S := by
  obtain ⟨Q, T, n, αs', θ'₀, ρs, vs', ηs, ζ', φ, k, hk, R, P₂, rfl, hQ, hrK, hB, hT⟩ := hcr
  obtain ⟨r, hr, hrel⟩ := h.read_back_tu Q hrK
  cases hrel with
  | adt h₁ h₂ _ _ hlenτ hτs _ hlenυ hυs _ =>
      subst h₁
      simp only [Value.adt.injEq, Option.some.injEq, Prod.mk.injEq] at h₂
      obtain ⟨rfl, rfl, -, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := h₂
      have hk₀ : k < _ := hlenυ ▸ hk
      refine ⟨Q, T, n, _, _, _, _, ηs, _, φ, k, hk₀, R, P₂, rfl,
        h.foldedSpineAlong_back_tu Q hQ, hr, (hυs k hk₀).boxBorrowIteAlong_back_tu _ hB,
        fun T_d hT' hk' => ?_⟩
      have hk'' : k < (T_d.fieldTypesExists n αs' ρs (ηs.map some)).length := by
        simpa [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl] using hk'
      obtain ⟨A, hA⟩ := hT T_d hT' hk''
      exact BC.TypeDecl.fieldTypes_structAtI_end hlenτ (fun i hi _ => hτs i hi) hk'' hk' hA
  | cons _ h₂ => simp at h₂
  | _ => contradiction

/-- `Call.Env.outOffset` only depends on the frame shape. -/
theorem Call.Env.outOffset_of_frames : ∀ (d : Nat) {Ω Ω' : Env}, Ω.frames = Ω'.frames →
    Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω
  | 0, _, _, _ => rfl
  | d + 1, _, _, h => by
      simp only [Call.Env.outOffset]
      rw [Env.curFrame_bindings_length_of_frames h,
        Call.Env.outOffset_of_frames d (Env.outFrames_frames_of_frames h)]

/-- **P3 across a pointwise binding relation** keeping the frame shape and the binders, whose
    target values' crossable tracked borrows pull back (`hback`). -/
theorem Env.TrackedUncrossable.of_bindingsRel {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {R : Value → Value → Prop} (hP3 : Env.TrackedUncrossable D L Φ Ω)
    (hfr : Ω.frames = Ω'.frames)
    (hrel : List.Forall₂ (fun p p' : Binder × Value => p.1 = p'.1 ∧ R p.2 p'.2)
      Ω.bindings Ω'.bindings)
    (hback : ∀ {v v' : Value} {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}, R v v' →
      Read v' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → v'.WrapCrossableAt D S →
      ∃ τ₁ τ₂ w₀, Read v S (.mutBorrow ℓ α₀ α τ₁ τ₂ w₀) ∧ v.WrapCrossableAt D S) :
    Env.TrackedUncrossable D L Φ Ω' := by
  have hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω := fun d =>
    Call.Env.outOffset_of_frames d hfr
  intro d π x' root' ℓ α₀ α τ_p_0 τ_p w ho hb hrr htr hcr
  have hcur : (Env.outFrames^[d] Ω').curFrame.bindings.length =
      (Env.outFrames^[d] Ω).curFrame.bindings.length := by
    have h₁ := Call.Env.outOffset_succ_iterate d Ω'
    have h₂ := Call.Env.outOffset_succ_iterate d Ω
    rw [hoff, hoff] at h₁
    omega
  have ho' : (Env.outFrames^[d] Ω).OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at ho ⊢
    rw [← hcur]
    exact ho
  rw [Call.Env.iterate_outFrames_getElem?, hoff] at hb
  obtain ⟨⟨b₀, v⟩, hsrc, hb₀, hR⟩ := List.Forall₂.exists_of_getElem?_right hrel hb
  simp only at hb₀
  subst hb₀
  obtain ⟨τ₁, τ₂, w₀, hr₀, hcr₀⟩ := hback hR hrr hcr
  refine hP3 d π x' v ℓ α₀ α τ₁ τ₂ w₀ ho' ?_ hr₀ htr hcr₀
  rw [Call.Env.iterate_outFrames_getElem?]
  exact hsrc

/-- **P3 across the metadata End** (`Env.EndLifetimes`). -/
theorem Env.TrackedUncrossable.endLifetimes {L Φ : Nat → Finset Lifetime} {Γ : LftCtx}
    {Ω Ω' : Env} (hP3 : Env.TrackedUncrossable D L Φ Ω) (h : Env.EndLifetimes D Γ Ω Ω') :
    Env.TrackedUncrossable D L Φ Ω' :=
  hP3.of_bindingsRel h.1 h.2.1 fun hR hr hcr => by
    obtain ⟨r, hr₀, hrel⟩ := hR.read_back_tu _ hr
    obtain ⟨τ₁, τ₂, w₀, rfl⟩ := hrel.mutBorrow_back_tu
    exact ⟨τ₁, τ₂, w₀, hr₀, Value.WrapCrossableAt.of_endLifetimes hR hcr⟩

/-- **P3 across the ending of the hard shared borrows** (`ShrEnvEnd`: kills of shared borrows,
    leaf writes). -/
theorem Env.TrackedUncrossable.shrEnvEnd {L Φ : Nat → Finset Lifetime} {Γ : LftCtx}
    {Ω Ω' : Env} (hP3 : Env.TrackedUncrossable D L Φ Ω) (h : ShrEnvEnd Γ Ω Ω') :
    Env.TrackedUncrossable D L Φ Ω' := by
  induction h with
  | refl => exact hP3
  | tail _ hs ih =>
      cases hs with
      | kill _ _ hw =>
          refine ih.envWrite_leaf hw ?_ ?_ (fun _ _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ h => by cases h)
          · intro e Y h
            cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h
          · intro e Y h
            cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h

end BorrowCheck.LLBCA

end
