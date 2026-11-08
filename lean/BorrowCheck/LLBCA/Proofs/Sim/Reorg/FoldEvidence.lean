module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Initialize
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPins
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldContext
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Initialize

/-!
# Kill-steps of dead mutable borrows from BC endability

A mutable borrow of the current frame whose current lifetime is dead has its content typed at
its promise, as soon as BC's `endable(Γ, Ω)` holds: the endable evidence of
`Reorg-EndLifetimes` (`Value.EndableEvidence`, with no lifetime to end) is carried from the
root binding down to the borrow. Used for the borrows that a hide makes subject to
`frozen_kill_steps`.
-/

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

@[expose] public section

namespace BorrowCheck.LLBCA

open scoped Classical

/-- BC endability only depends on the lifetime context up to equivalence. -/
theorem BC.Value.Endable.of_ctxLe {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : BC.LftCtx}
    (h₁ : BC.Ctx.Le Γ Γ') (h₂ : BC.Ctx.Le Γ' Γ) {τ : BC.Value}
    (h : τ.Endable D Δ Γ) : τ.Endable D Δ Γ' := by
  induction h with
  | lit hv => exact .lit hv
  | var hv => exact .var hv
  | tuple hv _ ih => exact .tuple hv ih
  | mutBorrow hv hd _ ih => exact .mutBorrow hv (fun hd' => (hd (h₂.lftDead hd')).mono h₁) ih
  | shrBorrow hv => exact .shrBorrow hv
  | mutLoan hv _ ih => exact .mutLoan hv ih
  | shrLoan hv _ ih => exact .shrLoan hv ih
  | resBorrow hv _ hd ih => exact .resBorrow hv ih (fun hd' => (hd (h₂.lftDead hd')).mono h₁)
  | resLoan hv _ _ hd ihc ihf =>
      exact .resLoan hv ihc ihf (fun hd' => (hd (h₂.lftDead hd')).mono h₁)
  | box hv _ ih => exact .box hv ih
  | bot hv => exact .bot hv
  | fnPtr hv => exact .fnPtr hv
  | adtPending hv hd hp hf =>
      obtain ⟨i, hi, hdi⟩ := hp
      exact .adtPending hv hd ⟨i, hi, h₁.lftDead hdi⟩ (hf.mono h₁)
  | adt hv hd hnp _ ih =>
      exact .adt hv hd (fun ⟨i, hi, hdi⟩ => hnp ⟨i, hi, h₂.lftDead hdi⟩) ih
  | cons hv _ ih => exact .cons hv ih
  | symbolic hv => exact .symbolic hv
  | ifThenElse hv _ _ ih₀ ih₁ => exact .ifThenElse hv ih₀ ih₁

/-- Every BC environment has an ending image. -/
theorem BC.Env.exists_endLifetimes {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    (Ξ : BC.LftCtx) (Ω : BC.Env) (hl : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) :
    ∃ Ω', BC.Env.EndLifetimes D Ξ Ω Ω' := by
  cases Ω with
  | mk bs =>
      induction bs with
      | nil => exact ⟨⟨[]⟩, .nil⟩
      | cons p ps ih =>
          obtain ⟨⟨qs⟩, hqs⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
          obtain ⟨τ', hτ'⟩ := BC.Value.existsEndLifetimes hD Ξ p.2
            (hl p (List.mem_cons_self ..))
          exact ⟨⟨(p.1, τ') :: qs⟩, .cons ⟨rfl, hτ'⟩ hqs⟩

/-- BC's `endable` descends to the BC view of every value read along a visible path. -/
theorem Value.endable_visibleRead {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {c : Value} : ∀ {P : PathElems} {v : Value}, v.VisibleAlong P → Read v P c →
      v.toBC.Endable D Δ Γ → c.toBC.Endable D Δ Γ
  | [], v, _, hr, hend => by
      have h := hr.det (.base rfl rfl)
      subst h
      exact hend
  | e :: P, v, hvis, hr, hend => by
      obtain ⟨c', hc, hvis'⟩ := Value.visibleAlong_cons.mp hvis
      exact Value.endable_visibleRead hvis' (hr.after_child (Value.visibleChildAt_childAt hc))
        (Value.endable_visibleChild hc hend)

/-- Environment well-formedness of `sim_inv`, moved to `kill(Γ, Α)` at the permissive mode (the
    `wellFormed` component of `Env.SimInvariant.toReorgInvariantOf`). -/
theorem Env.SimInvariant.wellFormed_killSet {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha) :
    Env.WellFormed D Δ (Γ.killSet Alpha) Ω true := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := by
    have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
    exact hhw.not_live
  have hfrozenSubset :
      Γ.frozen ⊆ (Γ.killSet Alpha).frozen := by
    rw [hgroup.killSet_frozen]
  have hallFrozen : ∀ {τ : BC.Value},
      τ.AllFrozen Γ → τ.AllFrozen (Γ.killSet Alpha) := by
    intro τ hτ
    have hopt : ∀ {β : Option BC.LftVar},
        BC.LftFrozenOptOrBound Γ β →
        BC.LftFrozenOptOrBound (Γ.killSet Alpha) β := by
      intro β hβ
      rcases β with _ | ⟨β⟩ | b
      · exact hβ
      · exact hfrozenSubset hβ
      · exact hβ
    induction τ using BC.Value.induct with
    | lit => simp only [BC.Value.AllFrozen]
    | var => simp only [BC.Value.AllFrozen]
    | tuple τs ihs =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        intro τ hmem
        exact ihs τ hmem (hτ τ hmem)
    | mutBorrow β τ_p τ_c ihp ihc =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨hopt hτ.1, ihp hτ.2.1, ihc hτ.2.2⟩
    | shrBorrow β τ ih
    | mutLoan β τ ih
    | shrLoan β τ ih =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨hopt hτ.1, ih hτ.2⟩
    | resLoan α p c β f ihp ihc ihf =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨hopt hτ.1, hopt hτ.2.1, ihp hτ.2.2.1, ihc hτ.2.2.2.1, ihf hτ.2.2.2.2⟩
    | resBorrow α p β f ihp ihf =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨hopt hτ.1, hopt hτ.2.1, ihp hτ.2.2.1, ihf hτ.2.2.2⟩
    | box τ ih =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ih hτ
    | fnPtr n C τs τ ihs ih =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨fun α hα => hfrozenSubset (hτ.1 α hα),
          fun τ' hτ' => ihs τ' hτ' (hτ.2.1 τ' hτ'), ih hτ.2.2⟩
    | adt T αs τs ihs =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨fun β hβ => hopt (hτ.1 β hβ),
          fun τ' hτ' => ihs τ' hτ' (hτ.2 τ' hτ')⟩
    | cons T n τs υs ihτ ihυ =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact fun υ hυ => ihυ υ hυ (hτ υ hυ)
    | bot => simp only [BC.Value.AllFrozen]
    | symbolic => simp only [BC.Value.AllFrozen]
    | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨ih₀ hτ.1, ih₁ hτ.2⟩
  have hfrozenCtx :
      BC.Ctx.Le Γ.frozenOnly (Γ.killSet Alpha).frozenOnly := by
    constructor
    · intro c hc
      have hc := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
      exact BC.LftLe.assum (BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mpr
        ⟨hfrozenSubset hc.1, hfrozenSubset hc.2.1,
          (BC.Ctx.Le.killSet_self Γ Alpha).lftLe hc.2.2⟩)
    · intro β hβ
      exact BC.LftDead.mem (fun hlive => hβ (Finset.mem_filter.mp hlive).1)
  exact
    Env.WellFormed.mono (BC.Ctx.Le.killSet_self Γ Alpha)
      hfrozenSubset
      (fun hmode => absurd hmode (by simp))
      (fun hlookup => hallFrozen (hwf.tyVarsWf.frozen hlookup))
      (fun hconstraint => by
        obtain ⟨τ, hlookup, hforget⟩ :=
          hwf.tyVarsWf.forget hconstraint
        exact ⟨τ, hlookup, hforget.mono hfrozenCtx⟩)
      hX (fun x hx hl => hX x hx (Finset.mem_filter.mp hl).1)
      hwf.toWellFormed.mono_allowDead

/-- The descent of `Value.EndableEvidence` along a read (`read_endableEvidence` of
    `Reorg/EndLifetimes/Schedule.lean`), from environment well-formedness in `kill(Γ, Α)` and
    `NoOutliveFrozen` only: the endability of the other bindings is not needed. -/
private theorem Value.EndableEvidence.read_of_wellFormed {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env}
    (hwfK : Env.WellFormed D Δ (Γ.killSet Alpha) Ω true) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    {Γw : BC.LftCtx} (hle : BC.Ctx.Le Γw (Γ.killSet Alpha))
    (hfr : Γw.frozen ⊆ (Γ.killSet Alpha).frozen)
    {source target : Value} {π : Path} {Α : BC.LftSet}
    (henv : EnvRead Ω π source)
    (hwf : source.WellFormed D Δ Γw Α true)
    (hvalid : source.AllValidLifetimes Γv)
    (hevidence : source.EndableEvidence D Δ Γ Γv Alpha)
    {P : PathElems} (hread : Read source P target) :
    target.EndableEvidence D Δ Γ Γv Alpha := by
  have hDw := hwfK.declsWf
  induction hread generalizing π Α with
  | @ifThenElse source current target s b τ_i_0 τ P Q hv hP hi ih =>
      subst hv; subst hP
      rcases hevidence.forgettable_or_source hwfK.declsWf hwf hvalid with
        ⟨Αf, inside, Γf, hle', hf⟩ | hsource
      · cases hf with
        | ifThenElse htarget hc _ =>
            injection htarget
            subst_vars
            exact ih (henv.append (.ifThenElse rfl rfl (.base rfl rfl))) hwf.1 hvalid.1
              (.forgettable rfl hle' hc)
        | _ => simp only [reduceCtorEq] at *
      have hchildren := BCValueEndableSource_childSources
        hwfK.declsWf hwf.toBC (by simpa only [Value.toBC, BC.Value.Closed] using
            (hwf.weak hwfK.declsWf).toBC_closed) hsource
      refine ih (henv.append (.ifThenElse rfl rfl (.base rfl rfl)))
        hwf.1 hvalid.1 (.source rfl ?_)
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BCValueChildSources] at hchildren
          exact hchildren.2
      | true =>
          simp only [Value.toBC, ↓reduceIte, BCValueChildSources] at hchildren
          exact hchildren.1
  | @resLoan source result current res vis ℓ a₀ b₀ α β p f ts P Q hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.resLoan rfl rfl (.base rfl rfl))
      refine ih henv' hwf.2.2.2.1 hvalid.2.2.2.2.1 ?_
      cases res with
      | false => exact .forgettable rfl hle ((hwf.2.2.2.2.2.2.2.1 rfl).2.2)
      | true =>
          rcases hevidence.forgettable_or_source hwfK.declsWf hwf hvalid with
            ⟨Αf, inside, Γf, hle', hf⟩ | hs
          · cases hf with
            | resLoan htarget _ hfc _ =>
                injection htarget
                subst_vars
                exact .forgettable rfl hle' hfc
            | _ => simp only [reduceCtorEq] at *
          have hc := BCValueEndableSource_childSources hwfK.declsWf hwf.toBC (by simpa
              only [Value.toBC, BC.Value.Closed] using (hwf.weak
              hwfK.declsWf).toBC_closed) hs
          simp only [Value.toBC, BCValueChildSources] at hc
          exact .source rfl hc.1
  | cyclicResLoan hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.cyclicResLoan rfl rfl (.base rfl rfl))
      exact ih henv' hwf.2.2.2.1 hvalid.2.2.2.1
        (.forgettable rfl (BC.Ctx.Le.extend_nil _ _)
          (hwfK.crlCurrentForgettableH henv))
  | @activatedResLoan source result current α β p c f P Q hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.activatedResLoan rfl rfl (.base rfl rfl))
      rcases hevidence.forgettable_or_source hwfK.declsWf hwf hvalid with
        ⟨Αf, inside, Γf, hle', hf⟩ | hs
      · cases hf with
        | activatedResLoan htarget _ hfl =>
            injection htarget
            subst_vars
            exact ih henv' hwf.2.2.1 hvalid.2.2.1 (.forgettable rfl hle' hfl)
        | _ => simp only [reduceCtorEq] at *
      have hm := BC.Value.WellFormed.resLoan_iff.mp hwf.2.1
      have hbc : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α
          (.mutLoan β f) (.resLoan α p c β f) :=
        .resLoanDeadRight rfl rfl (by decide) (hle.lftDead hwf.1) hm.1 (hm.1.symm.trans hm.2.1)
      exact ih henv' hwf.2.2.1 hvalid.2.2.1
        (.of_hasType (hwf.2.2.2.mono hle) hbc
          (by simpa only [Value.toBC] using hs))
  | @activatedResBorrow source result current α β p f P Q hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.activatedResBorrow rfl rfl (.base rfl rfl))
      rcases hevidence.forgettable_or_source hwfK.declsWf hwf hvalid with
        ⟨Αf, inside, Γf, hle', hf⟩ | hs
      · cases hf with
        | activatedResBorrow htarget _ hfb =>
            injection htarget
            subst_vars
            exact ih henv' hwf.2.1 hvalid.2.2.1 (.forgettable rfl hle' hfb)
        | _ => simp only [reduceCtorEq] at *
      have hbc : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α
          (.mutBorrow β f p) (.resBorrow α p β f) :=
        .transRule (.resBorrowRight (α := none) rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl))
      exact ih henv' hwf.2.1 hvalid.2.2.1
        (.of_hasType (hwf.2.2.mono hle) hbc
          (by simpa only [Value.toBC] using hs))
  | base hP htarget =>
      subst_vars
      exact hevidence
  | var hvalue hP hinner ih =>
      subst_vars
      obtain ⟨_, _, hwfInner, _, hfrozen, _⟩ := hwf
      have henv' := henv.append
        (Read.var rfl rfl (Read.base rfl rfl))
      refine ih henv' hwfInner hvalid ?_
      exact .endable rfl
        (Value.Endable.of_wellFormed_frozen
          (fun γ hmem => by
            have hmem' : γ ∈ (Γ.killSet Alpha).frozen := hfr hmem
            exact (Finset.mem_filter.mp hmem').1)
          hwfInner hfrozen hgroup)
  | derefBox hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.derefBox rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf hvalid ?_
      · cases hevidence with
        | endable heq hend =>
            subst_vars
            exact .endable rfl (by
              simpa only [Value.Endable] using hend)
        | forgettable heq hle' hforget =>
            subst_vars
            cases hforget with
            | box htarget hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hle' hforgetInner
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            exact .source rfl (by
              simpa [Value.toBC, BCValueChildSources] using
                BCValueEndableSource_childSources hwfK.declsWf
                   (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
                       BC.Value.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
                       hsource)
  | @derefMutBorrow v target k α₀ α τ_p_0 τ_p current
      projs Pi hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf.2.2.2.1 hvalid.2.2.2.2 ?_
      · cases hevidence with
        | endable heq hend =>
            subst_vars
            /- `Value.Endable` always carries the endability of the current
               value, so the pending case does not have to go through the
               promised type. -/
            simp only [Value.Endable] at hend
            exact .endable rfl hend.2
        | forgettable heq hle' hforget =>
            subst_vars
            cases hforget with
            | mutBorrow htarget hsub hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hle' hforgetInner
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            have hwhole :
                BCValueEndableSource D Δ Γ Γv Alpha
                  (.mutBorrow α τ_p current.toBC) := by
              simpa [Value.toBC] using hsource
            exact .source rfl
              (BCValueEndableSource_mutBorrow_current
                hwfK.declsWf
                (by simpa only [Value.toBC] using hwf.toBC)
                (by simpa only [Value.toBC, BC.Value.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
 hwhole)
  | @cyclicMutBorrow v target v_c k Α_c β σ_p_0 σ_p σ_c_0 σ_c projs Pi
      hvalue hP hinner ih =>
      /- `Read-CyclicMutableBorrow`: BC does not see the retained value, but the
         borrow *stores* its current type `σ_c`, `Value.WellFormed` types the
         retained value at it, and each of the three forms of evidence at the
         borrow yields an endable source for `σ_c` — endability because
         `Value.Endable`'s clause is BC's own on the projection, whose recursion
         into the current type is unconditional; forgettability because
         `Forgettable-CyclicMutableBorrow` states its obligation directly on
         `σ_c`; and an endable source because BC's projection is
         `mut_borrow β σ_p σ_c`. -/
      subst_vars
      have henv' := henv.append
        (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))
      have hcurrentSource : BCValueEndableSource D Δ Γ Γv Alpha σ_c := by
        cases hevidence with
        | endable heq hend =>
            subst_vars
            simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at hend
            exact Or.inl ⟨∅, σ_c, .refl rfl, (BC.Value.Endable_mutBorrow.mp hend).2,
              hvalid.2.2.2.2.2.1⟩
        | forgettable heq hle' hforget =>
            subst_vars
            cases hforget with
            | cyclicMutBorrow htarget hsub hforgetInner =>
                injection htarget
                subst_vars
                exact BCValueEndableSource_of_forgettable (hforgetInner.mono hle')
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            exact BCValueEndableSource_mutBorrow_current
              hwfK.declsWf
              (by simpa only [Value.toBC] using hwf.toBC)
              (by simpa only [Value.toBC, BC.Value.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
              (by simpa [Value.toBC] using hsource)
      exact ih henv' hwf.2.2.2.1 hvalid.2.2.2.2.2.2
        (Value.EndableEvidence.of_hasType (hwf.2.2.1.mono hle) (BC.SubtypeM.refl rfl)
          hcurrentSource)
  | pinnedMutBorrow hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.pinnedMutBorrow rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf.2.2.2.1 hvalid.2.2.2.2.2
        (Value.EndableEvidence.of_hasType (hwf.2.2.1.mono hle) (BC.SubtypeM.refl rfl) ?_)
      cases hevidence with
      | endable heq hend =>
          subst_vars
          simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at hend
          exact Or.inl ⟨∅, _, .refl rfl, BC.Value.Endable_mutBorrow.mp hend |>.2,
            hvalid.2.2.2.2.1⟩
      | forgettable heq hle' hforget =>
          subst_vars
          cases hforget with
          | pinnedMutBorrow htarget hsub hforgetInner =>
              injection htarget
              subst_vars
              exact BCValueEndableSource_of_forgettable (hforgetInner.mono hle')
          | _ => simp only [reduceCtorEq] at *
      | source heq hsource =>
          subst_vars
          exact BCValueEndableSource_mutBorrow_current
            hwfK.declsWf
            (by simpa [Value.toBC] using hwf.toBC)
            (by simpa [Value.toBC, BC.Value.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
            (by simpa [Value.toBC] using hsource)
  | virtualMutLoan hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.1 hvalid.2.2.1
        (.forgettable rfl hle hwf.2.2.2.2.1)
  | fakeMutLoan hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.fakeMutLoan rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf hvalid.2 ?_
      · cases hevidence with
        | endable heq hend =>
            subst_vars
            exact .endable rfl (by
              simpa only [Value.Endable] using hend)
        | forgettable heq hle' hforget =>
            subst_vars
            cases hforget with
            | fakeMutLoan htarget hallow hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hle' hforgetInner
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            exact .source rfl (by
              simpa [Value.toBC, BCValueChildSources] using
                BCValueEndableSource_childSources hwfK.declsWf
                   (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
                       BC.Value.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
                       hsource)
  | bot hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.bot rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.2.2.1 hvalid
        (.forgettable rfl hle hwf.1)
  | @shrLoan _ _ _ vis _ _ _ _ hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf.2 hvalid.2 ?_
      · cases hevidence with
        | endable heq hend =>
            subst_vars
            exact .endable rfl (by
              simpa only [Value.Endable] using hend)
        | forgettable heq hle' hforget =>
            subst_vars
            cases hforget with
            | shrLoan htarget hallow hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hle' hforgetInner
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            refine .source rfl ?_
            cases vis with
            | true =>
                simpa [Value.toBC, BCValueChildSources] using
                  BCValueEndableSource_childSources
                    hwfK.declsWf
                    (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
                        BC.Value.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
                        hsource
            | false =>
                simpa only [Value.toBC] using hsource
  | @fieldTuple _ _ component values index _ Q
      hvalue hlookup hP hinner ih =>
      subst hvalue
      have henv' := henv.append
        (Read.fieldTuple rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hwfComponent := Values.WellFormed.get hwf index hi
      have hvalidComponent :=
        Values.AllValidLifetimes.get hvalid index hi
      rw [hget] at hwfComponent hvalidComponent
      refine ih henv' hwfComponent hvalidComponent ?_
      · cases hevidence with
        | endable heq hend =>
            have hendTuple :
                (Value.tuple values).Endable
                  D Δ (Γ.killSet Alpha) :=
              heq.symm ▸ hend
            simp only [Value.Endable] at hendTuple
            exact .endable rfl
              (by
                have hcomponent :=
                  Values.Endable.get hendTuple index hi
                rwa [hget] at hcomponent)
        | forgettable heq hle' hforget =>
            subst heq
            have hforgetComponent :=
              hforget.tuple_get index hi
            rw [hget] at hforgetComponent
            exact .forgettable rfl hle' hforgetComponent
        | source heq hsource =>
            have hsourceTuple :
                BCValueEndableSource D Δ Γ Γv Alpha
                  (Value.tuple values).toBC :=
              heq.symm ▸ hsource
            exact .source rfl
              (by
                have hs :=
                  BCValueEndableSource_childSources hwfK.declsWf
                     (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
                         BC.Value.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
                         hsourceTuple
                simp only [Value.toBC, BCValueChildSources] at hs
                have hcomponentSource :=
                  hs index (by simpa using hi)
                simpa only [List.getElem_map, hget] using
                  hcomponentSource)
  | @fieldAdt _ _ component T n consFlag αs τs values ηs ζ φ index _ Q
      hvalue hlookup hP hinner ih =>
      subst hvalue
      have henv' := henv.append
        (Read.fieldAdt rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hwfComponent := Values.WellFormed.get hwf.adt_values index hi
      have hvalidFields : Values.AllValidLifetimes Γv values := by
        cases αs with
        | none => simpa only [Value.AllValidLifetimes] using hvalid.2
        | some lfts =>
            simp only [Value.AllValidLifetimes] at hvalid
            exact hvalid.2.2.2.2
      have hvalidComponent :=
        Values.AllValidLifetimes.get hvalidFields index hi
      rw [hget] at hwfComponent hvalidComponent
      refine ih henv' hwfComponent hvalidComponent ?_
      rw [← hget]
      by_cases hsimple : ηs = [] ∧ ζ = none
      · exact Value.EndableEvidence.adt_field hDw hle hwf hvalid hevidence hsimple hi
      · exact Value.EndableEvidence.adt_field_selfref hDw hle hwf hvalid hevidence hsimple hi

/-- **The kill-step of a dead mutable borrow from BC endability.** In an environment of the
    simulation whose BC view is endable, a mutable borrow of the current frame with a dead
    current lifetime has its content typed at its promise. -/
theorem Env.SimInvariant.deadMutBorrow_of_endable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hall : BC.Endable D Δ.toBC Γ Ω.toBC)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {w : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hcur : π.pos < Ω.curFrame.bindings.length) (hdead : BC.LftDead Γ α) :
    HasType D Δ Γ ∅ w τ_p := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  have hgroup : BC.NoOutliveFrozen Γ ∅ := fun a ha => by
    rw [BC.LftCtx.killSet_empty]
    exact Γ.frozenLive ha
  have hall' : BC.Endable D Δ.toBC (Γ.killSet ∅) Ω.toBC := by
    rw [BC.LftCtx.killSet_empty]
    exact hall
  obtain ⟨Ω'_r, hend⟩ := BC.Env.exists_endLifetimes hD (Γ.killSet ∅) Ω.toBC (by
    intro p hp
    simp only [Env.toBC, bindingsToBC, List.mem_filterMap] at hp
    obtain ⟨⟨b, v⟩, hm, hb⟩ := hp
    cases b with
    | named x =>
        simp only [Option.some.injEq] at hb
        subst hb
        exact ((hwf.bindingsWf _ (Env.mem_bindings_of_mem_curFrame hm)).weak hD).toBCWF
    | anon => simp at hb)
  have hri : Env.ReorgInvariant D Δ Γ ∅ Ω'_r Ω := hinv.toReorgInvariant hgroup hall' hend
  have hLE : Endable D Δ (Γ.killSet ∅) Ω := Env.SimInvariant.endable_of_toBC hwf hgroup hall'
  cases hr with
  | @base root hlook hinner =>
      obtain ⟨binding, hget, hroot⟩ := Option.map_eq_some_iff.mp hlook
      have hmem : binding ∈ Ω.bindings := List.mem_of_getElem? hget
      have hmemCur : binding ∈ Ω.curFrame.bindings :=
        List.mem_of_getElem? (by rw [Env.curFrame_bindings_getElem? hcur]; exact hget)
      have hrootRead : EnvRead Ω ⟨π.pos, []⟩ root := EnvRead.base hlook (Read.base rfl rfl)
      have hrootWf :=
        Env.wellFormed_read_at hri.wellFormed.bindingsWf hrootRead hri.wellFormed.declsWf
      have hrootValid := hri.allValid.read hrootRead
      obtain ⟨binder, root'⟩ := binding
      change root' = root at hroot
      subst root'
      have hev : root.EndableEvidence D Δ Γ (Γ.extend Ω.hidden []) ∅ := by
        cases binder with
        | named x => exact .endable rfl (hLE hmemCur)
        | anon =>
            exact .forgettable rfl (BC.Ctx.Le.extend_nil _ _)
              (hri.anonDroppable (b := .anon) (v := root) hmem rfl)
      have htarget : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .base hlook hinner
      have hevt := hri.read_endableEvidence (BC.Ctx.Le.extend_nil _ _)
        (extend_nil_frozen_subset _ _) hrootRead hrootWf hrootValid hev hinner
      have hfact := hevt.targetFact hD (BC.Ctx.Le.extend_nil _ _)
        (Env.wellFormed_read_at hri.wellFormed.bindingsWf htarget hri.wellFormed.declsWf)
        (hri.allValid.read htarget) (ℓ := ℓ) (.inl ⟨α₀, α, τ_p_0, τ_p, w, rfl⟩)
      rcases hfact with ⟨a₀, a, p₀, p, c, heq, hty⟩ | ⟨vis, a₀, a, f, fs, heq, -⟩
      · injection heq with _ _ ha _ hp hc
        subst ha hp hc
        have h := hty (by rw [BC.LftCtx.killSet_empty]; exact hdead)
        rwa [BC.LftCtx.killSet_empty] at h
      · cases heq

/-- **The kill-step of a mutable borrow whose current lifetime dies with hidden lifetimes.**
    In a `sim_inv` environment, a mutable borrow below a value `c` whose BC view is endable and
    mentions none of the lifetimes `γ⃗` to hide (or below an anonymous binding), and whose current
    lifetime is dead once `γ⃗` is killed, has its content typed at its promise in `kill(Γ, γ⃗)`. -/
theorem Env.SimInvariant.mutBorrow_killSet_of_endable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {γs : List Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hh : HideCtx Γ γs) {pos : Nat} {Q : PathElems}
    {c : Value} (hρ : EnvRead Ω ⟨pos, Q⟩ c)
    (hsrc : (c.toBC.Endable D Δ.toBC Γ ∧ ∀ a ∈ c.toBC.lifetimes, a ∉ γs) ∨
      (Q = [] ∧ Ω.bindings[pos]? = some (.anon, c)))
    {R : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {w : Value} (hr : Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hdead : BC.LftDead (Γ.killSet γs.toFinset) α) :
    HasType D Δ (Γ.killSet γs.toFinset) ∅ w τ_p := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  have hgroup : BC.NoOutliveFrozen Γ γs.toFinset := fun a ha =>
    hh.mem_kill_live.mpr ⟨Γ.frozenLive ha, fun hg => by
      have hm : a ∈ γs.toFinset ∩ Γ.frozen :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hg, ha⟩
      rw [hh.notFrozen] at hm
      simp at hm⟩
  have hwfK := hinv.wellFormed_killSet hgroup
  have hle : BC.Ctx.Le (Γ.extend Ω.hidden []) (Γ.killSet γs.toFinset) :=
    (BC.Ctx.Le.extend_nil _ _).trans (BC.Ctx.Le.killSet_self _ _)
  have hfr : (Γ.extend Ω.hidden []).frozen ⊆ (Γ.killSet γs.toFinset).frozen := by
    rw [BC.LftCtx.extend_nil_frozen, hgroup.killSet_frozen]
  obtain ⟨Α, hcwf⟩ := hwf.toWellFormed.readValue hρ
  have hev : c.EndableEvidence D Δ Γ (Γ.extend Ω.hidden []) γs.toFinset := by
    rcases hsrc with ⟨hend, hcγ⟩ | ⟨rfl, hget⟩
    · have hLE : BC.Ctx.LeExcept γs.toFinset (Γ.killSet γs.toFinset) Γ :=
        ⟨fun c hc => .assum (Finset.mem_filter.mp hc).1, fun x hx hnl =>
          .mem fun hl => hnl (hh.mem_kill_live.mpr ⟨hl, fun hg => hx (List.mem_toFinset.mpr hg)⟩)⟩
      have hendK := BC.Value.Endable.of_leExcept (BC.Ctx.Le.killSet_self Γ γs.toFinset) hLE hend
        (fun z hz hzi => hcγ z hzi (List.mem_toFinset.mp hz))
      exact .endable rfl (Value.Endable.of_toBC rfl (extend_nil_frozen_subset _ _) hcwf hgroup
        hendK)
    · exact .forgettable rfl hle
        (hinv.core.anonDroppable (b := .anon) (v := c) (by
          simpa [Env.consAnonList] using List.mem_of_getElem? hget) rfl |>.mono (by
            simp [Env.wfCtx_eq_extend, Env.consAnonList]
            exact BC.Ctx.Le.refl _)
          (fun _ _ h => by simpa [Env.wfCtx_eq_extend, Env.consAnonList] using h))
  have htarget : EnvRead Ω ⟨pos, Q ++ R⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := hρ.append hr
  have hevt := Value.EndableEvidence.read_of_wellFormed hwfK hgroup hle hfr hρ hcwf
    (hwf.allLive.read hρ) hev hr
  obtain ⟨Α', hmwf⟩ := hwf.toWellFormed.readValue htarget
  have hfact := hevt.targetFact hD hle hmwf (hwf.allLive.read htarget) (ℓ := ℓ)
    (.inl ⟨α₀, α, τ_p_0, τ_p, w, rfl⟩)
  rcases hfact with ⟨a₀, a, p₀, p, c', heq, hty⟩ | ⟨vis, a₀, a, f, fs, heq, -⟩
  · injection heq with _ _ ha _ hp hc
    subst ha hp hc
    exact hty hdead
  · cases heq

/-- **`mutBorrow_killSet_of_endable` with the hidden lifetimes live** (the Q5 instantiation of
    `Schedule.lean`, covers in `Γ ∪ {hidden(Ω), ∅}`): the endable evidence is taken at
    `Γ ∪ {hidden(Ω), ∅}`, where the named views stay endable (they mention no hidden lifetime)
    and the anonymous bindings forgettable, so the content of the borrow is typed at its promise
    in `kill(Γ ∪ {hidden(Ω), ∅}, γ⃗)`, without any condition on the hidden lifetimes it mentions. -/
theorem Env.SimInvariant.mutBorrow_killSetH_of_endable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {γs : List Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hh : HideCtx Γ γs) {pos : Nat} {Q : PathElems}
    {c : Value} (hρ : EnvRead Ω ⟨pos, Q⟩ c)
    (hsrc : (c.toBC.Endable D Δ.toBC Γ ∧ ∀ a ∈ c.toBC.lifetimes, a ∉ γs ∧ a ∉ Ω.hidden) ∨
      (Q = [] ∧ Ω.bindings[pos]? = some (.anon, c)))
    {R : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {w : Value} (hr : Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hdead : BC.LftDead ((Γ.extend Ω.hidden []).killSet γs.toFinset) α) :
    HasType D Δ ((Γ.extend Ω.hidden []).killSet γs.toFinset) ∅ w τ_p := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := by
    have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
    exact hhw.not_live
  have hγX : ∀ a ∈ γs.toFinset, a ∉ Ω.hidden := fun a ha hx =>
    hX a hx (hh.live ha)
  have hgroup : BC.NoOutliveFrozen Γ γs.toFinset := fun a ha =>
    hh.mem_kill_live.mpr ⟨Γ.frozenLive ha, fun hg => by
      have hm : a ∈ γs.toFinset ∩ Γ.frozen :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hg, ha⟩
      rw [hh.notFrozen] at hm
      simp at hm⟩
  have hkx : (Γ.extend Ω.hidden []).killSet γs.toFinset =
      (Γ.killSet γs.toFinset).extend Ω.hidden [] :=
    BC.LftCtx.killSet_extend_nil hX hγX
  have hXk : ∀ x ∈ Ω.hidden, x ∉ (Γ.killSet γs.toFinset).live := fun x hx hl =>
    hX x hx (hh.mem_kill_live.mp hl).1
  have hgroupE : BC.NoOutliveFrozen (Γ.extend Ω.hidden []) γs.toFinset := fun a ha => by
    rw [hkx]
    rw [BC.LftCtx.extend_nil_frozen] at ha
    exact BC.LftCtx.live_extend_nil (hgroup a ha)
  have hwfK : Env.WellFormed D Δ ((Γ.extend Ω.hidden []).killSet γs.toFinset) Ω true := by
    rw [hkx]
    exact (Env.WellFormed.extend_hidden_iff hXk).mpr (hinv.wellFormed_killSet hgroup)
  have hle : BC.Ctx.Le (Γ.extend Ω.hidden []) ((Γ.extend Ω.hidden []).killSet γs.toFinset) :=
    BC.Ctx.Le.killSet_self _ _
  have hfr : (Γ.extend Ω.hidden []).frozen ⊆
      ((Γ.extend Ω.hidden []).killSet γs.toFinset).frozen := by
    rw [hgroupE.killSet_frozen]
  obtain ⟨Α, hcwf⟩ := hwf.toWellFormed.readValue hρ
  have hev : c.EndableEvidence D Δ (Γ.extend Ω.hidden []) (Γ.extend Ω.hidden [])
      γs.toFinset := by
    rcases hsrc with ⟨hend, hcγ⟩ | ⟨rfl, hget⟩
    · have hLE : BC.Ctx.LeExcept γs.toFinset (Γ.killSet γs.toFinset) Γ :=
        ⟨fun c hc => .assum (Finset.mem_filter.mp hc).1, fun x hx hnl =>
          .mem fun hl => hnl (hh.mem_kill_live.mpr ⟨hl, fun hg => hx (List.mem_toFinset.mpr hg)⟩)⟩
      have hendK := BC.Value.Endable.of_leExcept (BC.Ctx.Le.killSet_self Γ γs.toFinset) hLE hend
        (fun z hz hzi => (hcγ z hzi).1 (List.mem_toFinset.mp hz))
      have hendKX := BC.Value.Endable.extend_nil_of_not_mem (X := Ω.hidden) hD hendK
        (fun x hx hm => (hcγ x hm).2 hx) (hcwf.weak hD).toBCWF.toL (hcwf.weak hD).toBC_closed
      rw [← hkx] at hendKX
      exact .endable rfl (Value.Endable.of_toBC rfl (fun _ h => h) hcwf hgroupE hendKX)
    · exact .forgettable rfl hle
        (hinv.core.anonDroppable (b := .anon) (v := c) (by
          simpa [Env.consAnonList] using List.mem_of_getElem? hget) rfl |>.mono (by
            simp [Env.wfCtx_eq_extend, Env.consAnonList]
            exact BC.Ctx.Le.refl _)
          (fun _ _ h => by simpa [Env.wfCtx_eq_extend, Env.consAnonList] using h))
  have htarget : EnvRead Ω ⟨pos, Q ++ R⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := hρ.append hr
  have hevt := Value.EndableEvidence.read_of_wellFormed hwfK hgroupE hle hfr hρ hcwf
    (hwf.allLive.read hρ) hev hr
  obtain ⟨Α', hmwf⟩ := hwf.toWellFormed.readValue htarget
  have hfact := hevt.targetFact hD hle hmwf (hwf.allLive.read htarget) (ℓ := ℓ)
    (.inl ⟨α₀, α, τ_p_0, τ_p, w, rfl⟩)
  rcases hfact with ⟨a₀, a, p₀, p, c', heq, hty⟩ | ⟨vis, a₀, a, f, fs, heq, -⟩
  · injection heq with _ _ ha _ hp hc
    subst ha hp hc
    exact hty hdead
  · cases heq

/-- `mutBorrow_killSet_of_endable` from BC's `endable(Γ, Ω)`, below a visible value of the
    current frame whose BC view mentions none of `γ⃗`. -/
theorem Env.SimInvariant.mutBorrow_killSet_of_visible {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {γs : List Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hh : HideCtx Γ γs)
    (hall : BC.Endable D Δ.toBC Γ Ω.toBC) {pos : Nat} {Q : PathElems} {c : Value}
    (hρ : EnvRead Ω ⟨pos, Q⟩ c) (hvis : Ω.VisiblePath ⟨pos, Q⟩)
    (hcur : pos < Ω.curFrame.bindings.length) (hcγ : ∀ a ∈ c.toBC.lifetimes, a ∉ γs)
    {R : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {w : Value} (hr : Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hdead : BC.LftDead (Γ.killSet γs.toFinset) α) :
    HasType D Δ (Γ.killSet γs.toFinset) ∅ w τ_p := by
  obtain ⟨x, root, hget, hvroot⟩ := hvis
  change Ω.bindings[pos]? = _ at hget
  have hmemCur : (BC.Binder.named x, root) ∈ Ω.curFrame.bindings :=
    List.mem_of_getElem? (by rw [Env.curFrame_bindings_getElem? hcur]; exact hget)
  have hroot : root.toBC.Endable D Δ.toBC Γ := hall (x, root.toBC) (bindingsToBC_mem_named hmemCur)
  have hrc : Read root Q c := by
    cases hρ with
    | base hl hrd =>
        change Ω.lookup pos = _ at hl
        rw [show Ω.lookup pos = some root by simp [Env.lookup, hget]] at hl
        cases hl
        exact hrd
  exact hinv.mutBorrow_killSet_of_endable hh hρ
    (.inl ⟨Value.endable_visibleRead hvroot hrc hroot, hcγ⟩) hr hdead

/-- `mutBorrow_killSet_of_visible` with the hidden lifetimes live
    (`mutBorrow_killSetH_of_endable`): the BC view of a visible value of a named binding mentions
    no hidden lifetime (`hidden_wf`). -/
theorem Env.SimInvariant.mutBorrow_killSetH_of_visible {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {γs : List Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hh : HideCtx Γ γs)
    (hall : BC.Endable D Δ.toBC Γ Ω.toBC) {pos : Nat} {Q : PathElems} {c : Value}
    (hρ : EnvRead Ω ⟨pos, Q⟩ c) (hvis : Ω.VisiblePath ⟨pos, Q⟩)
    (hcur : pos < Ω.curFrame.bindings.length) (hcγ : ∀ a ∈ c.toBC.lifetimes, a ∉ γs)
    {R : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {w : Value} (hr : Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hdead : BC.LftDead ((Γ.extend Ω.hidden []).killSet γs.toFinset) α) :
    HasType D Δ ((Γ.extend Ω.hidden []).killSet γs.toFinset) ∅ w τ_p := by
  obtain ⟨x, root, hget, hvroot⟩ := hvis
  change Ω.bindings[pos]? = _ at hget
  have hmemCur : (BC.Binder.named x, root) ∈ Ω.curFrame.bindings :=
    List.mem_of_getElem? (by rw [Env.curFrame_bindings_getElem? hcur]; exact hget)
  have hroot : root.toBC.Endable D Δ.toBC Γ := hall (x, root.toBC) (bindingsToBC_mem_named hmemCur)
  have hrc : Read root Q c := by
    cases hρ with
    | base hl hrd =>
        change Ω.lookup pos = _ at hl
        rw [show Ω.lookup pos = some root by simp [Env.lookup, hget]] at hl
        cases hl
        exact hrd
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hfree : ∀ a ∈ c.toBC.lifetimes, a ∉ Ω.hidden := fun a ha hx => by
    have hin : a ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hx, Read.toBC_lifetimes_subset hrc hvroot ha⟩
    rw [hhw.2.2.1 x root (List.mem_of_getElem? hget)] at hin
    simp at hin
  exact hinv.mutBorrow_killSetH_of_endable hh hρ
    (.inl ⟨Value.endable_visibleRead hvroot hrc hroot, fun a ha => ⟨hcγ a ha, hfree a ha⟩⟩) hr
    hdead

end BorrowCheck.LLBCA
