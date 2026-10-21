/-
  BorrowCheck.LLBCA.Proofs.Sim.Core.Ghosts — LLBCα evaluation keeps frozen ghosts.

  See `doc/Proofs/llbca.typ` (§ Lifetime contexts and ghost lifetimes): the lifted context
  operations keep the ghosts, except that killing keeps only the ghosts that stay live
  and a substitution maps them. Frozen lifetimes are never killed (`EndableLifetimeCtx`) nor
  renamed, so ghosts that are frozen stay frozen ghosts along any reorganization or
  evaluation. `Reorg-FreshGhost` adds ghosts, so the ghost set itself is not preserved
  by an arbitrary evaluation.
-/
module

public import BorrowCheck.LLBCA.EvalStatement
public import BorrowCheck.LLBCA.Proofs.LftCtx
public import BorrowCheck.BC.Proofs.EndContext

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The lifetimes `S` are frozen ghosts of `Γ`. -/
def LftCtx.KeepsGhosts (S : Finset BC.Lifetime) (Γ : LLBCA.LftCtx) : Prop :=
  S ⊆ Γ.ghosts ∧ S ⊆ Γ.frozen

theorem LftCtx.KeepsGhosts.of_le {S : Finset BC.Lifetime} {Γ Γ' : LLBCA.LftCtx}
    (hg : Γ.KeepsGhosts S) (hle : Γ.Le Γ') : Γ'.KeepsGhosts S :=
  ⟨hle.2.1 ▸ hg.1, fun _ h => hle.1.2.1 _ (hg.2 h)⟩

/-- A BC context above the underlying context of `Γ` is the underlying context of an
    LLBCα context above `Γ` (with the ghosts of `Γ`). -/
theorem LftCtx.exists_le_of_toBC {Γ : LLBCA.LftCtx} {Γ' : BC.LftCtx} (h : Γ.toLftCtx.Le Γ') :
    ∃ Γf : LLBCA.LftCtx, Γf.toLftCtx = Γ' ∧ Γ.Le Γf :=
  ⟨⟨Γ', Γ.ghosts, fun _ hg => h.1 _ (Γ.ghostsLive hg), Γ.anchors,
    fun _ ha => ⟨h.2.1 _ (Γ.anchorsFrozen _ ha).1, h.2.1 _ (Γ.anchorsFrozen _ ha).2⟩⟩,
    rfl, h, rfl, rfl⟩

private theorem image_fixed {σ : BC.Lifetime → BC.Lifetime} {s : Finset BC.Lifetime}
    (h : ∀ α ∈ s, σ α = α) : s.image σ = s := by
  calc
    _ = s.image id := Finset.image_congr h
    _ = s := by simp

theorem LftCtx.KeepsGhosts.substLifetimes {S : Finset BC.Lifetime} {Γ : LLBCA.LftCtx}
    {σ : BC.Lifetime → BC.Lifetime} (hg : Γ.KeepsGhosts S)
    (hfixed : ∀ α ∈ S, σ α = α) : (LftCtx.substLifetimes σ Γ).KeepsGhosts S := by
  refine ⟨fun α hα => ?_, fun α hα => ?_⟩
  · exact Finset.mem_image.mpr ⟨α, hg.1 hα, hfixed α hα⟩
  · exact Finset.mem_image.mpr ⟨α, hg.2 hα, hfixed α hα⟩

theorem LftCtx.KeepsGhosts.killSet {S : Finset BC.Lifetime} {Γ : LLBCA.LftCtx}
    {Alpha : Finset BC.Lifetime} (hg : Γ.KeepsGhosts S)
    (hend : BC.EndableLifetimeCtx Γ.toLftCtx Alpha) : (Γ.killSet Alpha).KeepsGhosts S := by
  classical
  have hlive : ∀ g ∈ S, g ∈ (Γ.toLftCtx.killSet Alpha).live := fun g hgm =>
    hend.frozen_live (hg.2 hgm)
  refine ⟨fun g hgm => Finset.mem_inter.mpr ⟨hg.1 hgm, hlive g hgm⟩, fun g hgm => ?_⟩
  have hl := hlive g hgm
  simp only [BC.LftCtx.killSet, Finset.mem_filter] at hl
  change g ∈ Γ.frozen.filter _
  exact Finset.mem_filter.mpr ⟨hg.2 hgm, hl.2⟩

/-- A reorganization step keeps every set of frozen ghosts (`Reorg-FreshGhost` only adds
    a ghost; frozen lifetimes are never ended nor renamed). -/
theorem DirectReorg.keepsGhosts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LLBCA.LftCtx}
    {Ω Ω' : Env} {S : Finset BC.Lifetime} (h : DirectReorg D Δ Γ Ω Γ' Ω')
    (hg : Γ.KeepsGhosts S) : Γ'.KeepsGhosts S := by
  cases h with
  | equiv hle _ _ => exact hg.of_le hle
  | freshLifetime _ hΓ _ => subst hΓ; exact hg
  | freshGhost _ hΓ _ =>
      subst hΓ
      exact ⟨fun _ h => Finset.mem_union_left _ (hg.1 h), hg.2⟩
  | addConstraint _ _ _ hΓ _ => subst hΓ; exact hg
  | collapseLifetimes _ _ hnot hfixed hΓ _ =>
      subst hΓ
      exact hg.substLifetimes fun α ha => hfixed α (fun he => hnot (he ▸ hg.2 ha))
  | substLifetimes _ hfixed hΓ _ => subst hΓ; exact hg.substLifetimes fun α ha => hfixed α (hg.2 ha)
  | subtype hΓ _ _ => subst hΓ; exact hg
  | enlargeCyclicSets _ hΓ => subst hΓ; exact hg
  | endLifetimes hend _ hΓ _ _ _ _ => subst hΓ; exact hg.killSet hend
  | freshSymbolic _ _ _ _ hΓ => subst hΓ; exact hg
  | addIfThenElseTrue _ _ _ _ _ _ hΓ => subst hΓ; exact hg
  | addIfThenElseFalse _ _ _ _ _ _ hΓ => subst hΓ; exact hg

theorem Reorg.keepsGhosts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LLBCA.LftCtx}
    {Ω Ω' : Env} {S : Finset BC.Lifetime} (h : Reorg D Δ Γ Ω Γ' Ω')
    (hg : Γ.KeepsGhosts S) : Γ'.KeepsGhosts S := by
  have hpairs : ∀ {s t : LLBCA.LftCtx × Env},
      Relation.ReflTransGen (fun s t : LLBCA.LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2)
        s t → s.1.KeepsGhosts S → t.1.KeepsGhosts S := by
    intro s t hst hs
    induction hst with
    | refl => exact hs
    | tail _ hstep ih => exact hstep.keepsGhosts ih
  exact hpairs h hg

private theorem keepsGhosts_of_same {o : Outcome} {r r₀ : BC.Result}
    {Γ Γ' : LLBCA.LftCtx} {Ω Ω₀ : Env} {S : Finset BC.Lifetime}
    (heq : o = .state r Γ' Ω) (ho : o = .state r₀ Γ Ω₀) (hg : Γ.KeepsGhosts S) :
    Γ'.KeepsGhosts S := by
  subst heq
  cases ho
  exact hg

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

/-- Evaluation keeps every set of frozen ghosts in every resulting context. It may add
    ghosts (`Reorg-FreshGhost`), so the ghosts of a resulting context are in general not
    those of the initial one. -/
theorem EvalStmt.keepsGhosts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
    {n : Nat} {s : BC.Statement} {o : Outcome} {S : Finset BC.Lifetime} (h : EvalStmt D Δ Γ Ω n s o) :
    Γ.KeepsGhosts S → ∀ r Γ' Ω', o = .state r Γ' Ω' → Γ'.KeepsGhosts S := by
  apply EvalStmt.rec (t := h)
    (motive_1 := fun Γ _ _ _ o _ =>
      Γ.KeepsGhosts S → ∀ r Γ' Ω', o = .state r Γ' Ω' → Γ'.KeepsGhosts S)
    (motive_2 := fun Γ _ _ _ o _ =>
      Γ.KeepsGhosts S → ∀ r Γ' Ω', o = .state r Γ' Ω' → Γ'.KeepsGhosts S)
  case abort =>
    intros
    rename_i ho _ _ _ _ heq
    cases ho.symm.trans heq
  case nop =>
    intros
    rename_i hg _ _ _ heq
    exact keepsGhosts_of_same heq ‹_› hg
  case «return» =>
    intros
    rename_i hg _ _ _ heq
    exact keepsGhosts_of_same heq ‹_› hg
  case «break» =>
    intros
    rename_i hg _ _ _ heq
    exact keepsGhosts_of_same heq ‹_› hg
  case «continue» =>
    intros
    rename_i hg _ _ _ heq
    exact keepsGhosts_of_same heq ‹_› hg
  case assign =>
    intros
    rename_i hg _ _ _ heq
    exact keepsGhosts_of_same heq ‹_› hg
  case free =>
    intros
    rename_i hg _ _ _ heq
    exact keepsGhosts_of_same heq ‹_› hg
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
    rename_i hle _ _ _ _ _ ihb ihs hg r Γ'' Ω'' heq
    exact ihs (ihb (hg.of_le hle) _ _ _ rfl) r Γ'' Ω'' heq
  case loopExit =>
    intros
    rename_i hle _ _ _ _ hlift ihb hg r Γ'' Ω'' heq
    subst heq
    obtain ⟨r', ho⟩ := Outcome.lift_eq_state hlift
    exact ihb (hg.of_le hle) r' Γ'' Ω'' ho
  case callOutOfFuel =>
    intros
    rename_i ho _ _ _ _ heq
    cases ho.symm.trans heq
  case callBodyReturn =>
    intros
    rename_i hg _ _ _ heq
    exact keepsGhosts_of_same heq ‹_› hg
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
    exact keepsGhosts_of_same heq ‹_› hg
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
    exact keepsGhosts_of_same heq ho (hr.keepsGhosts hg)
  case seqContinue =>
    intros
    rename_i hr _ _ ihs ihb hg r Γ'' Ω'' heq
    exact ihb (ihs (hr.keepsGhosts hg) _ _ _ rfl) r Γ'' Ω'' heq
  case seqExit =>
    intros
    rename_i hr _ _ ihs hg r Γ'' Ω'' heq
    exact ihs (hr.keepsGhosts hg) r Γ'' Ω'' heq

/-- `EvalStmt.keepsGhosts` for blocks. -/
theorem EvalBlock.keepsGhosts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
    {n : Nat} {b : BC.Block} {o : Outcome} {S : Finset BC.Lifetime} (h : EvalBlock D Δ Γ Ω n b o) :
    Γ.KeepsGhosts S → ∀ r Γ' Ω', o = .state r Γ' Ω' → Γ'.KeepsGhosts S := by
  apply EvalBlock.rec (t := h)
    (motive_1 := fun Γ _ _ _ o _ =>
      Γ.KeepsGhosts S → ∀ r Γ' Ω', o = .state r Γ' Ω' → Γ'.KeepsGhosts S)
    (motive_2 := fun Γ _ _ _ o _ =>
      Γ.KeepsGhosts S → ∀ r Γ' Ω', o = .state r Γ' Ω' → Γ'.KeepsGhosts S)
  case abort =>
    intros
    rename_i ho _ _ _ _ heq
    cases ho.symm.trans heq
  case nop =>
    intros
    rename_i hg _ _ _ heq
    exact keepsGhosts_of_same heq ‹_› hg
  case «return» =>
    intros
    rename_i hg _ _ _ heq
    exact keepsGhosts_of_same heq ‹_› hg
  case «break» =>
    intros
    rename_i hg _ _ _ heq
    exact keepsGhosts_of_same heq ‹_› hg
  case «continue» =>
    intros
    rename_i hg _ _ _ heq
    exact keepsGhosts_of_same heq ‹_› hg
  case assign =>
    intros
    rename_i hg _ _ _ heq
    exact keepsGhosts_of_same heq ‹_› hg
  case free =>
    intros
    rename_i hg _ _ _ heq
    exact keepsGhosts_of_same heq ‹_› hg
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
    rename_i hle _ _ _ _ _ ihb ihs hg r Γ'' Ω'' heq
    exact ihs (ihb (hg.of_le hle) _ _ _ rfl) r Γ'' Ω'' heq
  case loopExit =>
    intros
    rename_i hle _ _ _ _ hlift ihb hg r Γ'' Ω'' heq
    subst heq
    obtain ⟨r', ho⟩ := Outcome.lift_eq_state hlift
    exact ihb (hg.of_le hle) r' Γ'' Ω'' ho
  case callOutOfFuel =>
    intros
    rename_i ho _ _ _ _ heq
    cases ho.symm.trans heq
  case callBodyReturn =>
    intros
    rename_i hg _ _ _ heq
    exact keepsGhosts_of_same heq ‹_› hg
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
    exact keepsGhosts_of_same heq ‹_› hg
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
    exact keepsGhosts_of_same heq ho (hr.keepsGhosts hg)
  case seqContinue =>
    intros
    rename_i hr _ _ ihs ihb hg r Γ'' Ω'' heq
    exact ihb (ihs (hr.keepsGhosts hg) _ _ _ rfl) r Γ'' Ω'' heq
  case seqExit =>
    intros
    rename_i hr _ _ ihs hg r Γ'' Ω'' heq
    exact ihs (hr.keepsGhosts hg) r Γ'' Ω'' heq

end BorrowCheck.LLBCA

end
