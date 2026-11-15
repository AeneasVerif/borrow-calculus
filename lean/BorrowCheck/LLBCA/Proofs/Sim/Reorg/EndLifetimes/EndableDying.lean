module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule

@[expose] public section

namespace BorrowCheck.LLBCA

open private BCValueChildSources BCValueEndableSource_childSources
  Value.EndableEvidence Value.EndableEvidence.toSource
  Env.ReorgInvariant.endableEvidence_of_deadReal Env.ReorgInvariant.envRead_endableTargetFact
  Env.ReorgInvariant.mutBorrow_current_pending Env.ReorgInvariant.pending_resLoan_current
  Env.ReorgInvariant.pending_resBorrow_return Env.ReorgInvariant.pending_cyclicResBorrow_return
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule

/-- The index of a subtyping towards an endable type can be emptied: every
    member of `Α` becomes a target-side shared loan (`Subtype-SharedLoan-Right`),
    which endability ignores. -/
private theorem BC.Subtype.wrapShrLoans {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (Α : BC.LftSet) :
    ∀ {τ T : BC.Value}, BC.Subtype D Δ Γ Α τ T → T.Endable D Δ Γ →
      ∃ T', BC.Subtype D Δ Γ ∅ τ T' ∧ T'.Endable D Δ Γ := by
  induction Α using Finset.induction_on with
  | empty => exact fun hsub hend => ⟨_, hsub, hend⟩
  | insert a S _ ih =>
      intro τ T hsub hend
      exact ih (.shrLoanRight rfl rfl hsub) (.shrLoan rfl hend)

/-- An endable source of the existential form of the scheduling machinery is an
    `endable_source` at any enclosing set `Α`. -/
private theorem EndableSource.of_source {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Α : BC.LftSet} {τ : BC.Value}
    (hs : BCEndableSource D Δ Γ Alpha τ) :
    EndableSource D Δ (Γ.killSet Alpha) Α τ := by
  rcases hs with ⟨Α', T, hsub, hend, -⟩ | ⟨Α', inside', hforget⟩ | ⟨Α', T, hsub, hinst⟩
  · obtain ⟨T', hsub', hend'⟩ := BC.Subtype.wrapShrLoans Α' hsub hend
    exact Or.inl ⟨T', hsub'.mono_alpha (Finset.empty_subset Α), Or.inl hend'⟩
  · have htrue : BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α' true τ :=
      hforget.mono_inside (fun _ => rfl)
    exact Or.inl ⟨τ, .refl rfl, Or.inr htrue.change_alpha_inside⟩
  · obtain ⟨T, T_d, hc, αs, τs, Α_d, inside, f, hd, hargs, hadt, hforget, -, hvalf, -, rfl⟩ :=
      hinst
    exact Or.inr ⟨Α', _, hsub,
      ⟨T, T_d, f, Α_d, inside, αs, τs, hd, hargs.1, hargs.2.1, ⟨hc, hforget, hvalf⟩,
        hargs.2.2.1, hadt, hargs.2.2.2.1, rfl⟩⟩

private theorem EnvRead.child {Ω : Env} {v w : Value} {e : PathElem}
    (hr : ∃ π, EnvRead Ω π v) (hstep : Read v [e] w) : ∃ π, EnvRead Ω π w := by
  obtain ⟨⟨pos, P⟩, hr⟩ := hr
  exact ⟨_, hr.append hstep⟩

section
variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
  {Ω : Env} {Ω'_r : BC.Env}

/-- The existential endable source of a dying head. -/
private theorem Env.ReorgInvariant.headSource
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {v : Value} {Α : BC.LftSet} {a : Lifetime} (hr : EnvRead Ω π v)
    (hwf : v.WellFormed D Δ (Γ.killSet Alpha) Α true)
    (hd : BC.LftDead (Γ.killSet Alpha) (some a))
    (hcases : π.pos < Ω.curFrame.bindings.length ∨
      ∃ b root, Ω.bindings[π.pos]? = some (b, root) ∧
        (b = .anon ∨ ¬ Value.KeptPath root π.projs v))
    (hnh : v.HardHeadLive (Γ.killSet Alpha) → BC.LftLive (Γ.killSet Alpha) a) :
    BCEndableSource D Δ Γ Alpha v.toBC :=
  (hinv.endableEvidence_of_deadReal hr hd hcases hnh).toSource hinv.wellFormed.declsWf hwf
    (hinv.allValid.read hr)

/-- The kill-step context of `endable_dying` with `V = ∅` is the context itself, when the
    hidden lists of the content are free in it. -/
private theorem Value.killStepCtx_empty_of_free {Γ : LftCtx} {v : Value}
    (h : v.ListsFree Γ.toLftCtx) :
    ((Γ.dropConstraints v.hiddenLists).addLiveSet ∅).toLftCtx = Γ.toLftCtx := by
  rw [LftCtx.toLftCtx_addLiveSet_empty, LftCtx.toLftCtx_dropConstraints_of_free h]

/-- The give-back obligation of a dying mutable borrow. -/
private theorem Env.ReorgInvariant.mutBorrow_giveBack
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {v : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hd : BC.LftDead (Γ.killSet Alpha) (some α₀)) :
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ v.toBC τ_p := by
  have hα₀ : ¬ BC.LftLive (Γ.killSet Alpha) α₀ := hd.not_live
  rcases hinv.envRead_endableTargetFact hr
      (Env.dyingTarget_cases_mutBorrow hinv.group hinv.hiddenKillLive hinv.outerKept
        hinv.hiddenListsWf hr hα₀) (fun h => hα₀ h) (Or.inl ⟨α₀, α, τ_p_0, τ_p, v,
      rfl⟩) with
    ⟨α'₀, α', τ'_p_0, τ'_p, current', heq, htype⟩ | ⟨vis', α'₀, α', τ'_f, τs', heq, -⟩
  · injection heq
    subst_vars
    exact htype (hinv.mutBorrow_current_pending hr hα₀)
  · simp at heq

mutual
/-- **`endable_dying` of every value read in the environment**, at the
    enclosing set of its position. -/
private theorem Value.endableDying_of_read
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) :
    ∀ (v : Value) {Α : BC.LftSet}, (∃ π, EnvRead Ω π v) →
      v.WellFormed D Δ (Γ.killSet Alpha) Α true →
      v.EndableDying D Δ (Γ.killSet Alpha) Α
  | .lit _ _, _, _, _ => by simp only [Value.EndableDying]
  | .var _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      obtain ⟨_, _, hwfw, _⟩ := hwf
      exact Value.endableDying_of_read hinv w (EnvRead.child hr (.var rfl rfl (.base rfl rfl))) hwfw
  | .tuple vs, _, hr, hwf => by
      simp only [Value.EndableDying]
      refine Values.endableDying_of_read hinv vs (fun w hw => ?_) hwf
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
      exact EnvRead.child hr (.fieldTuple rfl hi rfl (.base rfl rfl))
  | .mutLoan vis _ _ _ _ _, _, hr, hwf => by
      simp only [Value.EndableDying]
      intro hd
      obtain ⟨π, hr⟩ := hr
      have hs := hinv.headSource hr hwf hd
        (Env.dyingTarget_cases hinv.group hinv.hiddenKillLive hinv.outerKept hinv.hiddenListsWf hr
          (fun _ hY => hY.mutLoan_inv) hd.not_live) (fun h => h.1)
      cases vis with
      | true =>
          have hc := BCValueEndableSource_childSources hinv.wellFormed.declsWf
            (by simpa only [Value.toBC] using hwf.toBC)
            (by simpa only [Value.toBC, BC.Value.Closed] using
              (hwf.weak hinv.wellFormed.declsWf).toBC_closed) hs
          simp only [Value.toBC, BCValueChildSources] at hc
          exact EndableSource.of_source hc
      | false =>
          simp only [Value.toBC] at hs
          exact EndableSource.of_source hs
  | .mutBorrow _ _ _ _ τ_p w, _, hr, hwf => by
      simp only [Value.EndableDying]
      refine ⟨fun hd => ?_, Value.endableDying_of_read hinv w
        (EnvRead.child hr (.derefMutBorrow rfl rfl (.base rfl rfl))) hwf.2.2.2.1⟩
      obtain ⟨π, hr⟩ := hr
      have hctx := Value.killStepCtx_empty_of_free (Γ := Γ.killSet Alpha) (v := w)
        ((hinv.hiddenListsWf.listsFree_killSet Alpha hr).of_subset
          Value.hiddenLists_mutBorrow.ge)
      refine ⟨∅, ∅, w.toBC, τ_p, Finset.empty_inter _, Finset.empty_subset _, .refl rfl, ?_, ?_⟩
      · rw [hctx]
        exact hinv.mutBorrow_giveBack hr hd
      · rw [hctx]
        exact killStep_ext _
  | .deadMutBorrow .., _, _, _ => by simp only [Value.EndableDying]
  | .cyclicMutLoan .., _, _, _ => by simp only [Value.EndableDying]
  | .cyclicMutBorrow _ _ _ _ _ _ _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv w
        (EnvRead.child hr (.cyclicMutBorrow rfl rfl (.base rfl rfl))) hwf.2.2.2.1
  | .virtualMutLoan _ _ w _ _, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv w
        (EnvRead.child hr (.virtualMutLoan rfl rfl (.base rfl rfl))) hwf.1
  | .fakeMutLoan _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv w
        (EnvRead.child hr (.fakeMutLoan rfl rfl (.base rfl rfl))) hwf
  | .shrLoan _ _ _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv w
        (EnvRead.child hr (.shrLoan rfl rfl (.base rfl rfl))) hwf.2
  | .shrBorrow .., _, _, _ => by simp only [Value.EndableDying]
  | .deadShrBorrow .., _, _, _ => by simp only [Value.EndableDying]
  | .resBorrow res _ _ _ _ _ _ _ _ _, _, hr, hwf => by
      simp only [Value.EndableDying]
      obtain ⟨π, hr⟩ := hr
      refine ⟨fun hd => ?_, fun hd => hinv.pending_resBorrow_return hr hd⟩
      have hs := hinv.headSource hr hwf hd
        (Env.dyingTarget_cases hinv.group hinv.hiddenKillLive hinv.outerKept hinv.hiddenListsWf hr
          (fun _ hY => hY.resBorrow_inv.1) hd.not_live) (fun h => h.1)
      have hc := BCValueEndableSource_childSources hinv.wellFormed.declsWf hwf.toBC
        ((hwf.weak hinv.wellFormed.declsWf).toBC_closed) hs
      cases res with
      | true =>
          simp only [Value.toBC, BCValueChildSources] at hc
          exact EndableSource.of_source hc
      | false =>
          simp only [Value.toBC, BCValueChildSources] at hc
          exact EndableSource.of_source hc
  | .activatedResBorrow _ _ _ _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv w
        (EnvRead.child hr (.activatedResBorrow rfl rfl (.base rfl rfl))) hwf.2.1
  | .cyclicResBorrow .., _, hr, hwf => by
      simp only [Value.EndableDying]
      obtain ⟨π, hr⟩ := hr
      intro hd
      refine ⟨hinv.pending_cyclicResBorrow_return hr hd, ?_⟩
      have hs := hinv.headSource hr hwf hd
        (hinv.outerCycleTargetsUnkept.framingWritePos hr (by simp)).dyingCases (fun h => h)
      have hc := BCValueEndableSource_childSources hinv.wellFormed.declsWf hwf.toBC
        ((hwf.weak hinv.wellFormed.declsWf).toBC_closed) hs
      simp only [Value.toBC, BCValueChildSources] at hc
      exact EndableSource.of_source hc
  | .resLoan res _ _ αl τ_p w vis _ _ _ _, _, hr, hwf => by
      simp only [Value.EndableDying]
      have hrest := Value.endableDying_of_read hinv w
        (EnvRead.child hr (.resLoan rfl rfl (.base rfl rfl))) hwf.2.2.2.1
      obtain ⟨π, hr⟩ := hr
      refine ⟨fun h => ?_, fun hd => ?_, hrest⟩
      · obtain ⟨hres, hd⟩ := h
        subst hres
        have h := hinv.pending_resLoan_current hr hd
        have hctx := Value.killStepCtx_empty_of_free (Γ := Γ.killSet Alpha) (v := w)
          ((hinv.hiddenListsWf.listsFree_killSet Alpha hr).of_subset
            Value.hiddenLists_resLoan.ge)
        refine ⟨∅, ∅, w.toBC, τ_p, Finset.empty_inter _, Finset.empty_subset _,
          Value.LocalVis.empty _, .refl rfl, ?_, ?_, ?_⟩
        · rw [hctx]
          exact h.1
        · rw [hctx]
          exact killStep_ext _
        · rw [Finset.sdiff_self]
          exact h.2.extendC_leSet_empty _
      · have hs := hinv.headSource hr hwf hd
          (Env.dyingTarget_cases hinv.group hinv.hiddenKillLive hinv.outerKept hinv.hiddenListsWf hr
            (fun _ hY => hY.resLoan_inv.2.1) hd.not_live) (fun h => h.2)
        have hc := BCValueEndableSource_childSources hinv.wellFormed.declsWf hwf.toBC
          ((hwf.weak hinv.wellFormed.declsWf).toBC_closed) hs
        cases res with
        | true =>
            simp only [Value.toBC, BCValueChildSources] at hc
            exact EndableSource.of_source hc.2
        | false =>
            cases vis with
            | true =>
                simp only [Value.toBC, BCValueChildSources] at hc
                exact EndableSource.of_source hc
            | false =>
                simp only [Value.toBC] at hs
                exact EndableSource.of_source hs
  | .activatedResLoan _ _ _ _ _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv w
        (EnvRead.child hr (.activatedResLoan rfl rfl (.base rfl rfl))) hwf.2.2.1
  | .cyclicResLoan vis _ _ _ _ _ _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      have hrest := Value.endableDying_of_read hinv w
        (EnvRead.child hr (.cyclicResLoan rfl rfl (.base rfl rfl))) hwf.2.2.2.1
      obtain ⟨π, hr⟩ := hr
      refine ⟨fun hd => ?_, hrest⟩
      have hs := hinv.headSource hr hwf hd
        (Env.dyingTarget_cases hinv.group hinv.hiddenKillLive hinv.outerKept hinv.hiddenListsWf hr
          (fun _ hY => hY.cyclicResLoan_inv) hd.not_live) (fun h => h.1)
      cases vis with
      | true =>
          have hc := BCValueEndableSource_childSources hinv.wellFormed.declsWf
            (by simpa only [Value.toBC] using hwf.toBC)
            (by simpa only [Value.toBC, BC.Value.Closed] using
              (hwf.weak hinv.wellFormed.declsWf).toBC_closed) hs
          simp only [Value.toBC, BCValueChildSources] at hc
          exact EndableSource.of_source hc
      | false =>
          simp only [Value.toBC] at hs
          exact EndableSource.of_source hs
  | .box w, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv w
        (EnvRead.child hr (.derefBox rfl rfl (.base rfl rfl))) hwf
  | .adt _ _ _ _ _ vs _ _, _, hr, hwf => by
      simp only [Value.EndableDying]
      refine Values.endableDying_of_read hinv vs (fun w hw => ?_) hwf.1
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
      exact EnvRead.child hr (.fieldAdt rfl hi rfl (.base rfl rfl))
  | .bot none _, _, _, _ => by simp only [Value.EndableDying]
  | .bot (some w) _, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv w
        (EnvRead.child hr (.bot rfl rfl (.base rfl rfl))) hwf.2.2.1
  | .fnPtr .., _, _, _ => by simp only [Value.EndableDying]
  | .ifThenElse _ _ w _ _, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv w
        (EnvRead.child hr (.ifThenElse rfl rfl (.base rfl rfl))) hwf.1

private theorem Values.endableDying_of_read
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) :
    ∀ (vs : List Value) {Α : BC.LftSet}, (∀ w ∈ vs, ∃ π, EnvRead Ω π w) →
      Values.WellFormed D Δ (Γ.killSet Alpha) Α vs true →
      Values.EndableDying D Δ (Γ.killSet Alpha) Α vs
  | [], _, _, _ => by simp only [Values.EndableDying]
  | w :: tl, _, hr, hwf => by
      simp only [Values.EndableDying]
      exact ⟨Value.endableDying_of_read hinv w (hr w (List.mem_cons_self ..)) hwf.1,
        Values.endableDying_of_read hinv tl (fun x hx => hr x (List.mem_cons_of_mem _ hx))
          hwf.2⟩
end

end

/-- **The `endable_dying` premise of `Reorg-EndLifetimes`**, at the entry of the
    lifetime-ending phase (regular case). Every binding, named or anonymous, in
    every frame, is read at the root path, where its enclosing set is `∅`. -/
theorem Env.ReorgInvariant.endableDying {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) :
    Env.EndableDying D Δ (Γ.killSet Alpha) Ω := by
  intro p hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have hr : EnvRead Ω ⟨i, []⟩ p.2 :=
    .base (by simp only [Env.lookup, hi, Option.map_some]) (.base rfl rfl)
  exact Value.endableDying_of_read hinv p.2 ⟨_, hr⟩ (hinv.wellFormed.bindingsWf p hp)

end BorrowCheck.LLBCA

end
