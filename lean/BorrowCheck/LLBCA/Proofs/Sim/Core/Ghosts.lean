/-
  BorrowCheck.LLBCA.Proofs.Sim.Core.Ghosts — LLBCα evaluation keeps frozen ghosts.

  See `doc/Proofs/llbca.typ` (§ Lifetime contexts and ghost lifetimes): the lifted context
  operations keep the ghosts, except that killing keeps only the ghosts that stay live
  and a substitution maps them. Frozen lifetimes are never killed (`EndableLifetimeCtx`) nor
  renamed, so ghosts that are frozen stay unchanged along any reorganization or
  evaluation.
-/
module

public import BorrowCheck.LLBCA.EvalStatement
public import BorrowCheck.LLBCA.Proofs.LftCtx
public import BorrowCheck.BC.Proofs.EndContext

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The ghosts of `Γ'` are those of `Γ`, and they are frozen in `Γ'`. -/
def LftCtx.GhostsKept (Γ Γ' : LLBCA.LftCtx) : Prop :=
  Γ'.ghosts = Γ.ghosts ∧ Γ'.ghosts ⊆ Γ'.frozen

theorem LftCtx.GhostsKept.refl {Γ : LLBCA.LftCtx} (hg : Γ.ghosts ⊆ Γ.frozen) :
    Γ.GhostsKept Γ :=
  ⟨rfl, hg⟩

theorem LftCtx.GhostsKept.trans {Γ Γ' Γ'' : LLBCA.LftCtx} (h : Γ.GhostsKept Γ')
    (h' : Γ'.GhostsKept Γ'') : Γ.GhostsKept Γ'' :=
  ⟨h'.1.trans h.1, h'.2⟩

theorem LftCtx.GhostsKept.of_le {Γ Γ' : LLBCA.LftCtx} (hle : Γ.Le Γ')
    (hg : Γ.ghosts ⊆ Γ.frozen) : Γ.GhostsKept Γ' :=
  ⟨hle.2.symm, fun _ h => hle.1.2.1 _ (hg (hle.2 ▸ h))⟩

/-- A BC context above the underlying context of `Γ` is the underlying context of an
    LLBCα context above `Γ` (with the ghosts of `Γ`). -/
theorem LftCtx.exists_le_of_toBC {Γ : LLBCA.LftCtx} {Γ' : BC.LftCtx} (h : Γ.toLftCtx.Le Γ') :
    ∃ Γf : LLBCA.LftCtx, Γf.toLftCtx = Γ' ∧ Γ.Le Γf :=
  ⟨⟨Γ', Γ.ghosts, fun _ hg => h.1 _ (Γ.ghostsLive hg)⟩, rfl, h, rfl⟩

private theorem image_fixed {σ : BC.Lifetime → BC.Lifetime} {s : Finset BC.Lifetime}
    (h : ∀ α ∈ s, σ α = α) : s.image σ = s := by
  calc
    _ = s.image id := Finset.image_congr h
    _ = s := by simp

theorem LftCtx.GhostsKept.substLifetimes {Γ : LLBCA.LftCtx} {σ : BC.Lifetime → BC.Lifetime}
    (hg : Γ.ghosts ⊆ Γ.frozen) (hfixed : ∀ α ∈ Γ.frozen, σ α = α) :
    Γ.GhostsKept (LftCtx.substLifetimes σ Γ) := by
  have hfrozen : (LftCtx.substLifetimes σ Γ).frozen = Γ.frozen := image_fixed hfixed
  have hghosts : (LftCtx.substLifetimes σ Γ).ghosts = Γ.ghosts :=
    image_fixed (fun α ha => hfixed α (hg ha))
  exact ⟨hghosts, by rw [hghosts, hfrozen]; exact hg⟩

theorem LftCtx.GhostsKept.killSet {Γ : LLBCA.LftCtx} {Alpha : Finset BC.Lifetime}
    (hg : Γ.ghosts ⊆ Γ.frozen) (hend : BC.EndableLifetimeCtx Γ.toLftCtx Alpha) :
    Γ.GhostsKept (Γ.killSet Alpha) := by
  classical
  have hkept : ∀ g ∈ Γ.ghosts, g ∈ (Γ.killSet Alpha).frozen := by
    intro g hgm
    have hl := hend.frozen_live (hg hgm)
    simp only [BC.LftLive, BC.LftCtx.killSet, Finset.mem_filter] at hl
    change g ∈ Γ.frozen.filter _
    exact Finset.mem_filter.mpr ⟨hg hgm, hl.2⟩
  have hghosts : (Γ.killSet Alpha).ghosts = Γ.ghosts :=
    Finset.inter_eq_left.mpr fun g hgm => hend.frozen_live (hg hgm)
  exact ⟨hghosts, fun g hgm => hkept g (hghosts ▸ hgm)⟩

theorem DirectReorg.ghostsKept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LLBCA.LftCtx}
    {Ω Ω' : Env} (h : DirectReorg D Δ Γ Ω Γ' Ω') (hg : Γ.ghosts ⊆ Γ.frozen) :
    Γ.GhostsKept Γ' := by
  cases h with
  | equiv hle _ _ => exact .of_le hle hg
  | freshLifetime _ hΓ _ => subst hΓ; exact .refl hg
  | addConstraint _ _ hΓ _ => subst hΓ; exact .refl hg
  | collapseLifetimes _ _ hnot hfixed hΓ _ =>
      subst hΓ
      exact .substLifetimes hg fun α ha => hfixed α (fun he => hnot (he ▸ ha))
  | substLifetimes _ hfixed hΓ _ => subst hΓ; exact .substLifetimes hg hfixed
  | subtype hΓ _ _ => subst hΓ; exact .refl hg
  | enlargeCyclicSets _ hΓ => subst hΓ; exact .refl hg
  | endLifetimes hend _ hΓ _ _ _ _ => subst hΓ; exact .killSet hg hend
  | freshSymbolic _ _ _ _ hΓ => subst hΓ; exact .refl hg
  | addIfThenElseTrue _ _ _ _ _ _ hΓ => subst hΓ; exact .refl hg
  | addIfThenElseFalse _ _ _ _ _ _ hΓ => subst hΓ; exact .refl hg

theorem Reorg.ghostsKept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LLBCA.LftCtx}
    {Ω Ω' : Env} (h : Reorg D Δ Γ Ω Γ' Ω') (hg : Γ.ghosts ⊆ Γ.frozen) :
    Γ.GhostsKept Γ' := by
  have hpairs : ∀ {s t : LLBCA.LftCtx × Env},
      Relation.ReflTransGen (fun s t : LLBCA.LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2)
        s t → s.1.ghosts ⊆ s.1.frozen → s.1.GhostsKept t.1 := by
    intro s t hst hs
    induction hst with
    | refl => exact .refl hs
    | tail _ hstep ih => exact ih.trans (hstep.ghostsKept ih.2)
  exact hpairs h hg

private theorem ghostsKept_of_same {o : Outcome} {r r₀ : BC.Result}
    {Γ Γ' : LLBCA.LftCtx} {Ω Ω₀ : Env}
    (heq : o = .state r Γ' Ω) (ho : o = .state r₀ Γ Ω₀) (hg : Γ.ghosts ⊆ Γ.frozen) :
    Γ.GhostsKept Γ' := by
  subst heq
  cases ho
  exact .refl hg

private theorem not_state_of_stop {o : Outcome} {r : BC.Result} {Γ : LLBCA.LftCtx} {Ω : Env}
    (heq : o = .state r Γ Ω) (h : o.isAbort ∨ o.isOutOfFuel) : False := by
  subst heq
  rcases h with h | h
  · cases h
  · cases h

private theorem Outcome.lift_eq_state {o : Outcome} {r : BC.Result} {Γ : LLBCA.LftCtx}
    {Ω : Env} (h : o.lift = some (.state r Γ Ω)) : ∃ r', o = .state r' Γ Ω := by
  unfold Outcome.lift at h
  split at h
  next => cases h
  next => cases h
  next => cases h
  next => cases h; exact ⟨_, rfl⟩
  next => cases h; exact ⟨_, rfl⟩
  next => cases h; exact ⟨_, rfl⟩
  next => cases h
  next => cases h; exact ⟨_, rfl⟩

/-- Evaluation from a context whose ghosts are frozen keeps them, frozen, in every
    resulting context. -/
theorem EvalStmt.ghostsKept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
    {n : Nat} {s : BC.Statement} {o : Outcome} (h : EvalStmt D Δ Γ Ω n s o) :
    Γ.ghosts ⊆ Γ.frozen → ∀ r Γ' Ω', o = .state r Γ' Ω' → Γ.GhostsKept Γ' := by
  apply EvalStmt.rec (t := h)
    (motive_1 := fun Γ _ _ _ o _ =>
      Γ.ghosts ⊆ Γ.frozen → ∀ r Γ' Ω', o = .state r Γ' Ω' → Γ.GhostsKept Γ')
    (motive_2 := fun Γ _ _ _ o _ =>
      Γ.ghosts ⊆ Γ.frozen → ∀ r Γ' Ω', o = .state r Γ' Ω' → Γ.GhostsKept Γ')
  case abort =>
    intros
    rename_i ho _ _ _ _ heq
    cases ho.symm.trans heq
  case nop =>
    intros
    rename_i hg _ _ _ heq
    exact ghostsKept_of_same heq ‹_› hg
  case «return» =>
    intros
    rename_i hg _ _ _ heq
    exact ghostsKept_of_same heq ‹_› hg
  case «break» =>
    intros
    rename_i hg _ _ _ heq
    exact ghostsKept_of_same heq ‹_› hg
  case «continue» =>
    intros
    rename_i hg _ _ _ heq
    exact ghostsKept_of_same heq ‹_› hg
  case assign =>
    intros
    rename_i hg _ _ _ heq
    exact ghostsKept_of_same heq ‹_› hg
  case free =>
    intros
    rename_i hg _ _ _ heq
    exact ghostsKept_of_same heq ‹_› hg
  case switchBranch =>
    intros
    rename_i ih hg r Γ' Ω' heq
    exact ih hg r Γ' Ω' heq
  case switchFallback =>
    intros
    rename_i ih hg r Γ' Ω' heq
    exact ih hg r Γ' Ω' heq
  case «match» =>
    intros
    rename_i ih hg r Γ' Ω' heq
    exact ih hg r Γ' Ω' heq
  case loopOutOfFuel =>
    intros
    rename_i ho _ _ _ _ heq
    cases ho.symm.trans heq
  case loopContinue =>
    intros
    rename_i hle _ _ _ _ ihb ihs hg r Γ'' Ω'' heq
    have h₁ := LftCtx.GhostsKept.of_le hle hg
    have h₂ := ihb h₁.2 _ _ _ rfl
    exact h₁.trans (h₂.trans (ihs h₂.2 r Γ'' Ω'' heq))
  case loopExit =>
    intros
    rename_i hle _ _ _ hlift ihb hg r Γ'' Ω'' heq
    subst heq
    obtain ⟨r', ho⟩ := Outcome.lift_eq_state hlift
    have h₁ := LftCtx.GhostsKept.of_le hle hg
    exact h₁.trans (ihb h₁.2 r' Γ'' Ω'' ho)
  case callOutOfFuel =>
    intros
    rename_i ho _ _ _ _ heq
    cases ho.symm.trans heq
  case callBodyReturn =>
    intros
    rename_i hg _ _ _ heq
    exact ghostsKept_of_same heq ‹_› hg
  case callBodyStop =>
    intros
    rename_i hstop _ _ _ _ _ heq
    exact (not_state_of_stop heq hstop).elim
  case callPtrOutOfFuel =>
    intros
    rename_i ho _ _ _ _ heq
    cases ho.symm.trans heq
  case callPtrBodyReturn =>
    intros
    rename_i hg _ _ _ heq
    exact ghostsKept_of_same heq ‹_› hg
  case callPtrBodyStop =>
    intros
    rename_i hstop _ _ _ _ _ heq
    exact (not_state_of_stop heq hstop).elim
  case switchSymbolic =>
    intros
    rename_i ih hg r Γ' Ω' heq
    exact ih hg r Γ' Ω' heq
  case empty =>
    intros
    rename_i hr ho hg _ _ _ heq
    exact (hr.ghostsKept hg).trans (ghostsKept_of_same heq ho (hr.ghostsKept hg).2)
  case seqContinue =>
    intros
    rename_i hr _ _ ihs ihb hg r Γ'' Ω'' heq
    have h₁ := hr.ghostsKept hg
    have h₂ := ihs h₁.2 _ _ _ rfl
    exact h₁.trans (h₂.trans (ihb h₂.2 r Γ'' Ω'' heq))
  case seqExit =>
    intros
    rename_i hr _ _ ihs hg r Γ'' Ω'' heq
    have h₁ := hr.ghostsKept hg
    exact h₁.trans (ihs h₁.2 r Γ'' Ω'' heq)

/-- `EvalStmt.ghostsKept` for blocks. -/
theorem EvalBlock.ghostsKept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
    {n : Nat} {b : BC.Block} {o : Outcome} (h : EvalBlock D Δ Γ Ω n b o) :
    Γ.ghosts ⊆ Γ.frozen → ∀ r Γ' Ω', o = .state r Γ' Ω' → Γ.GhostsKept Γ' := by
  apply EvalBlock.rec (t := h)
    (motive_1 := fun Γ _ _ _ o _ =>
      Γ.ghosts ⊆ Γ.frozen → ∀ r Γ' Ω', o = .state r Γ' Ω' → Γ.GhostsKept Γ')
    (motive_2 := fun Γ _ _ _ o _ =>
      Γ.ghosts ⊆ Γ.frozen → ∀ r Γ' Ω', o = .state r Γ' Ω' → Γ.GhostsKept Γ')
  case abort =>
    intros
    rename_i ho _ _ _ _ heq
    cases ho.symm.trans heq
  case nop =>
    intros
    rename_i hg _ _ _ heq
    exact ghostsKept_of_same heq ‹_› hg
  case «return» =>
    intros
    rename_i hg _ _ _ heq
    exact ghostsKept_of_same heq ‹_› hg
  case «break» =>
    intros
    rename_i hg _ _ _ heq
    exact ghostsKept_of_same heq ‹_› hg
  case «continue» =>
    intros
    rename_i hg _ _ _ heq
    exact ghostsKept_of_same heq ‹_› hg
  case assign =>
    intros
    rename_i hg _ _ _ heq
    exact ghostsKept_of_same heq ‹_› hg
  case free =>
    intros
    rename_i hg _ _ _ heq
    exact ghostsKept_of_same heq ‹_› hg
  case switchBranch =>
    intros
    rename_i ih hg r Γ' Ω' heq
    exact ih hg r Γ' Ω' heq
  case switchFallback =>
    intros
    rename_i ih hg r Γ' Ω' heq
    exact ih hg r Γ' Ω' heq
  case «match» =>
    intros
    rename_i ih hg r Γ' Ω' heq
    exact ih hg r Γ' Ω' heq
  case loopOutOfFuel =>
    intros
    rename_i ho _ _ _ _ heq
    cases ho.symm.trans heq
  case loopContinue =>
    intros
    rename_i hle _ _ _ _ ihb ihs hg r Γ'' Ω'' heq
    have h₁ := LftCtx.GhostsKept.of_le hle hg
    have h₂ := ihb h₁.2 _ _ _ rfl
    exact h₁.trans (h₂.trans (ihs h₂.2 r Γ'' Ω'' heq))
  case loopExit =>
    intros
    rename_i hle _ _ _ hlift ihb hg r Γ'' Ω'' heq
    subst heq
    obtain ⟨r', ho⟩ := Outcome.lift_eq_state hlift
    have h₁ := LftCtx.GhostsKept.of_le hle hg
    exact h₁.trans (ihb h₁.2 r' Γ'' Ω'' ho)
  case callOutOfFuel =>
    intros
    rename_i ho _ _ _ _ heq
    cases ho.symm.trans heq
  case callBodyReturn =>
    intros
    rename_i hg _ _ _ heq
    exact ghostsKept_of_same heq ‹_› hg
  case callBodyStop =>
    intros
    rename_i hstop _ _ _ _ _ heq
    exact (not_state_of_stop heq hstop).elim
  case callPtrOutOfFuel =>
    intros
    rename_i ho _ _ _ _ heq
    cases ho.symm.trans heq
  case callPtrBodyReturn =>
    intros
    rename_i hg _ _ _ heq
    exact ghostsKept_of_same heq ‹_› hg
  case callPtrBodyStop =>
    intros
    rename_i hstop _ _ _ _ _ heq
    exact (not_state_of_stop heq hstop).elim
  case switchSymbolic =>
    intros
    rename_i ih hg r Γ' Ω' heq
    exact ih hg r Γ' Ω' heq
  case empty =>
    intros
    rename_i hr ho hg _ _ _ heq
    exact (hr.ghostsKept hg).trans (ghostsKept_of_same heq ho (hr.ghostsKept hg).2)
  case seqContinue =>
    intros
    rename_i hr _ _ ihs ihb hg r Γ'' Ω'' heq
    have h₁ := hr.ghostsKept hg
    have h₂ := ihs h₁.2 _ _ _ rfl
    exact h₁.trans (h₂.trans (ihb h₂.2 r Γ'' Ω'' heq))
  case seqExit =>
    intros
    rename_i hr _ _ ihs hg r Γ'' Ω'' heq
    have h₁ := hr.ghostsKept hg
    exact h₁.trans (ihs h₁.2 r Γ'' Ω'' heq)

end BorrowCheck.LLBCA

end
