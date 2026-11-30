module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArb332

/-!
# RAISE-DR: the post-phase walk's fifth step kind (round m391A, R-DR1)

Design `reports/bc3-wI-m385.md` (cp. 2, investigator m385I), corrected by the attacker
`reports/bc3-wC-m387.md` (C-RL: no between-raise clause; C-CONS: the consumers' branches follow
the AW pattern). The fifth kind `Env.PostWalkStepRD_m385I` (`Cleanup/PostWalk.lean`) writes, at a
current-frame binding, a raise chain of nested folded headers ending in a Dead-Right leaf
(`Value.RaiseDR_m385I`). This file proves the facts that need no chain-kind kit:

* `Value.RaiseDR_m385I.allValid`, `.anchors`, `.openMbCount_lt`: the field facts of the chain;
* `Env.PostWalkStepRD_m385I.update`, `.outFrames_eq`, `.curLen_eq`, `.frames`: a one-binding
  update of the current frame — every OUTER-frame carried fact is kept by the `of_outFrames_eq`
  lemmas;
* `Env.PostWalkStepRD_m385I.rootData`: the anchor keeps its header, so the root keeps its BC view;
* `Env.PostWalkStepRD_m385I.outside`: at a position outside the current frame nothing changes.

The LLBCα subtyping, the walk tree, the mutable-borrow correspondence and the carry
(`Env.PostWalkStepRD_m385I.carry`) are in `Cleanup/PostWalkChain.lean` (they use the chain kind's
kit); the measure (`Env.PostWalkStepRD_m385I.walkLex`) is in `Cleanup/PostWalkKit.lean`.

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

namespace Value.RaiseDR_m385I

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {K K' C : Value} {P : PathElems}

/-- **RAISE-DR keeps the validity of the lifetimes** (raised arguments valid, leaf valid). -/
theorem allValid (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) :
    K.AllValidLifetimes Γ → K'.AllValidLifetimes Γ := by
  induction h with
  | leafDR hk _ _ hval _ _ _ hwP _ hxal =>
      rintro ⟨ha₁, -, ha₃, ha₄, ha₅⟩
      have hf := vav_getElem_pwc ha₅ _ hk
      exact ⟨ha₁, hval, ha₃, ha₄, vav_set_pwc (hf.write hwP hxal) ha₅ _⟩
  | step hk _ _ hval _ _ hrK₁ _ hwR _ ih =>
      rintro ⟨ha₁, -, ha₃, ha₄, ha₅⟩
      have hf := vav_getElem_pwc ha₅ _ hk
      exact ⟨ha₁, hval, ha₃, ha₄, vav_set_pwc (hf.write hwR (ih (hf.read hrK₁))) ha₅ _⟩

/-- **RAISE-DR keeps the dead and contained fold anchors** (a DMB has none of its own). -/
theorem anchors (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) :
    ∀ {Γa : BC.LftCtx}, (K.AnchorsDead Γa → K'.AnchorsDead Γa) ∧
      (K.AnchorsContained Γa → K'.AnchorsContained Γa) := by
  induction h with
  | leafDR hk _ _ _ _ _ hrN hwP =>
      intro Γa
      exact Value.anchors_setField hk (hwP.anchors_of_anchors hrN ⟨fun _ => trivial, fun hc => hc⟩)
  | step hk _ _ _ _ _ hrK₁ _ hwR _ ih =>
      intro Γa
      exact Value.anchors_setField hk (hwR.anchors_of_anchors hrK₁ ih)

/-- **RAISE-DR lowers `openMbCount`**: the subject `C` is an open mutable borrow, the DMB has none,
    a header raise creates none. -/
theorem openMbCount_lt (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) :
    K'.openMbCount < K.openMbCount := by
  induction h with
  | leafDR hk _ _ _ _ hP hrN hwP =>
      refine Value.openMbCount_adt_set_lt hk ?_
      obtain ⟨hb, hnv⟩ := hP.botVml
      have h1 := hwP.openMbCount_add hrN hb hnv
      simp only [Value.openMbCount] at h1
      omega
  | step hk _ _ _ _ hR hrK₁ _ hwR _ ih =>
      refine Value.openMbCount_adt_set_lt hk ?_
      obtain ⟨hb, hnv⟩ := hR.botVml
      have h1 := hwR.openMbCount_add hrK₁ hb hnv
      omega

end Value.RaiseDR_m385I

namespace Env.PostWalkStepRD_m385I

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}

/-- **RAISE-DR is a one-binding update of the current frame.** -/
theorem update (h : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω') :
    ∃ (i : Nat) (out : Value), i < Ω.curFrame.bindings.length ∧ Ω' = Ω.update i out :=
  h.cur_m364A

/-- **RAISE-DR keeps the outer frames.** -/
theorem outFrames_eq (h : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω') :
    Ω'.outFrames = Ω.outFrames := by
  obtain ⟨i, out, hi, rfl⟩ := h.update
  exact Env.outFrames_update_of_lt Ω i out hi

/-- **RAISE-DR keeps the current frame's length.** -/
theorem curLen_eq (h : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω') :
    Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  obtain ⟨i, out, -, rfl⟩ := h.update
  exact Env.curFrame_bindings_length_update Ω i out

/-- **RAISE-DR keeps the frames.** -/
theorem frames (h : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω') : Ω'.frames = Ω.frames := by
  obtain ⟨i, out, -, rfl⟩ := h.update
  exact Env.frames_update Ω i out

/-- **RAISE-DR at the root of its binding** (the AW template `Env.PostWalkStepAW_m323I.rootData`):
    the anchor keeps its header, so the root keeps its BC view. -/
theorem rootData (h : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω') :
    ∃ (i : Nat) (x : String) (root out : Value), Ω.bindings[i]? = some (.named x, root) ∧
      i < Ω.curFrame.bindings.length ∧ out.toBC = root.toBC ∧ Ω' = Ω.update i out := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, R, P₁, K₁, K₁', f', C,
    -, hget, -, hrK, hwK, -, -, -, -, -, -, rfl, hi⟩ := h
  exact ⟨i, x, root, out, hget, hi, Write.toBC_congr hwK hrK (Value.toBC_fold_content _ vs _), rfl⟩

/-- **At a position outside the current frame a RAISE-DR step changes nothing** (the reads, the
    visibility, the folds hiding or not hiding, the binding; copy of
    `Env.PostWalkStepAW_m323I.outside_m332A`). -/
theorem outside (h : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω') {q : Path}
    (hout : Ω'.OutsideCurFrame q) :
    Ω.OutsideCurFrame q ∧ (∀ v, EnvRead Ω' q v ↔ EnvRead Ω q v) ∧
      (Ω'.VisiblePath q ↔ Ω.VisiblePath q) ∧
      (∀ a, Ω'.InsideFoldedHiding q a ↔ Ω.InsideFoldedHiding q a) ∧
      (∀ a, Ω'.InsideFoldedNotHiding q a ↔ Ω.InsideFoldedNotHiding q a) ∧
      Ω'.bindings[q.pos]? = Ω.bindings[q.pos]? := by
  obtain ⟨i, x, root, out, hget, hi, -, rfl⟩ := h.rootData
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hout₀ : Ω.OutsideCurFrame q := by
    unfold Env.OutsideCurFrame at hout ⊢
    rwa [Env.curFrame_bindings_length_update] at hout
  have hne : i ≠ q.pos := by
    unfold Env.OutsideCurFrame at hout₀
    omega
  have hw : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hl (.base rfl rfl) rfl
  have hq : ∀ (e : PathElem) (S : PathElems), q ≠ (⟨i, []⟩ : Path) ++ (e :: S) := by
    intro e S he
    exact hne (congrArg Path.pos he).symm
  have hlk : (Ω.update i out).lookup q.pos = Ω.lookup q.pos := Env.lookup_update_ne hne
  refine ⟨hout₀, fun v => ⟨fun hr => ?_, fun hr => ?_⟩, EnvWrite.visiblePath_iff hw q hq,
    fun a => EnvWrite.insideFoldedHiding_iff hw q hq,
    fun a => EnvWrite.insideFoldedNotHiding_iff hw q hq, ?_⟩
  · obtain ⟨hl', hrd⟩ := hr
    exact .base (hlk ▸ hl') hrd
  · obtain ⟨hl', hrd⟩ := hr
    exact .base (hlk.symm ▸ hl') hrd
  · rw [Env.bindings_update Ω i out hget, List.getElem?_set_ne hne]

end Env.PostWalkStepRD_m385I

end BorrowCheck.LLBCA

end
