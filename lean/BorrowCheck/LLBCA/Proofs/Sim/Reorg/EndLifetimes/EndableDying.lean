module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndableSource
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveDissolve

@[expose] public section

namespace BorrowCheck.LLBCA

open private BCValueEndableSource BCValueChildSources BCValueEndableSource_childSources
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndableSource

open private Value.EndableEvidence Value.EndableEvidence.toSource Value.TypedLeaf
  Value.EndableEvidence.resLoan_cases Value.EndableEvidenceB.toSource
  Env.ReorgInvariant.endableEvidence_of_deadReal Env.ReorgInvariant.envRead_endableTargetFact
  Env.ReorgInvariant.mutBorrow_current_pending Env.ReorgInvariant.pending_resLoan_current
  Env.ReorgInvariant.pending_resBorrow_return Env.ReorgInvariant.pending_cyclicResBorrow_return
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule

open private extSubtype_withExists_mono
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveDissolve

/-- The index of an extended subtyping in `ext(Γ)` towards an endable or extended-forgettable
    type can be emptied: every member of `Α` becomes a target-side shared loan
    (ExtSubtype-SharedLoan-Right), which endability ignores and which is forgotten inside
    (ExtForgettable-SharedLoan). -/
private theorem BC.ExtSubtype.wrapShrLoans {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ₀ : BC.LftCtx}
    (Α : BC.LftSet) :
    ∀ {τ T : BC.Value}, BC.ExtSubtype D Δ (.ext Γ₀) Α .regular τ T →
      (T.Endable D Δ Γ₀ ∨ ∃ inside, BC.ExtForgettable D Δ (.ext Γ₀) none Α inside T) →
      ∃ T', BC.ExtSubtype D Δ (.ext Γ₀) ∅ .regular τ T' ∧
        (T'.Endable D Δ Γ₀ ∨ BC.ExtForgettable D Δ (.ext Γ₀) none ∅ true T') := by
  induction Α using Finset.induction_on with
  | empty =>
      intro τ T hsub hend
      refine ⟨T, hsub, hend.imp id fun ⟨inside, hf⟩ => ?_⟩
      cases inside with
      | false => exact hf.inside_true
      | true => exact hf
  | insert a S _ ih =>
      intro τ T hsub hend
      refine ih (.shrLoanRight rfl rfl (BC.ExtLftCtx.notForbidden_ext _ _)
        (by rw [BC.ExtLftCtx.restrict_ext]; exact hsub)) ?_
      rcases hend with hend | ⟨inside, hf⟩
      · exact .inl (.shrLoan rfl hend)
      · have hf' : BC.ExtForgettable D Δ (.ext Γ₀) none (insert a S) true T := by
          cases inside with
          | false => exact hf.inside_true
          | true => exact hf
        exact .inr ⟨true, .shrLoan rfl (BC.ExtLftCtx.notForbidden_ext _ _)
          (by rw [BC.ExtLftCtx.restrict_ext]; exact hf') (.inl rfl)⟩

/-- An endable source of the scheduling machinery is an `endable_source` at any enclosing set
    `Α`: its extended subtyping in `ext(Γ)` is a one-step chain binding nothing, after wrapping
    the target in shared loans of its index. -/
private theorem EndableSource.of_source {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Α : BC.LftSet} {τ : BC.Value}
    (hs : BCValueEndableSource D Δ Γ Alpha τ) :
    EndableSource D Δ (Γ.killSet Alpha) Α τ := by
  have hhid : (0 : Multiset Lifetime).toFinset ∪ ∅ ⊆ (Γ.killSet Alpha).hidden := by
    simp
  obtain ⟨Α', T, hsub, hend⟩ := hs
  obtain ⟨T', hsub', hend'⟩ := BC.ExtSubtype.wrapShrLoans Α' hsub (hend.imp (fun h => h.1) id)
  have hch : Chain D Δ (.ext (Γ.killSet Alpha)) (0 : Multiset Lifetime) Α .regular τ T' :=
    Chain.of_step_ext (X := ∅) (by simp [LftMultiset.Bounds])
      (hsub'.retarget_alpha (fun _ hβ => absurd hβ (Finset.notMem_empty _)))
  exact ⟨0, ∅, T', hhid, hch, hend'.imp id fun hf => hf.change_alpha_inside⟩

private theorem EnvRead.child {Ω : Env} {v w : Value} {e : PathElem}
    (hr : ∃ π, EnvRead Ω π v) (hstep : Read v [e] w) : ∃ π, EnvRead Ω π w := by
  obtain ⟨⟨pos, P⟩, hr⟩ := hr
  exact ⟨_, hr.append hstep⟩

section
variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
  {Ω : Env} {Ω'_r : BC.Env}

/-- The existential endable source of a dying head. -/
private theorem Env.ReorgInvariant.headSource
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π : Path} {v : Value} {Α : BC.LftSet} {a : Lifetime} (hr : EnvRead Ω π v)
    (hwf : v.WellFormed D Δ (Γ.killSet Alpha) Α true)
    (hd : BC.LftDead (Γ.killSet Alpha) (some a))
    (hreal : v.FrozenLifetimes Γ → BC.LftLive Γ.frozenOrHidden a)
    (hnh : v.HardHeadLive (Γ.killSet Alpha) → BC.LftLive (Γ.killSet Alpha) a)
    (hleaf : v.TypedLeaf) :
    BCValueEndableSource D Δ Γ Alpha v.toBC :=
  (hinv.endableEvidence_of_deadReal hhid hr hd hreal hnh).toSource hinv.wellFormed.declsWf hwf
    (hinv.allValid.read hr) hleaf

/-- The give-back obligation of a dying mutable borrow. -/
private theorem Env.ReorgInvariant.mutBorrow_giveBack
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {v : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hd : BC.LftDead (Γ.killSet Alpha) (some α₀)) :
    HasType D Δ (Γ.killSet Alpha) ∅ v τ_p := by
  have hα₀ : ¬ BC.LftLive (Γ.killSet Alpha) α₀ := hd.not_live
  have hcur : π.pos < Ω.curFrame.bindings.length := by
    by_contra hout
    have hfrozen := Env.frozenLifetimes_of_envRead_not_curFrame hinv.outerFrozen hr hout
    exact hinv.frozenOrHidden_not_dead hhid hd hfrozen.1
  rcases hinv.envRead_endableTargetFact hhid hr hcur (fun h => hα₀ h) (Or.inl ⟨α₀, α, τ_p_0, τ_p, v,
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
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅) :
    ∀ (v : Value) {Α : BC.LftSet}, (∃ π, EnvRead Ω π v) →
      v.WellFormed D Δ (Γ.killSet Alpha) Α true →
      v.EndableDying D Δ (Γ.killSet Alpha) Α
  | .lit _ _, _, _, _ => by simp only [Value.EndableDying]
  | .var _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      obtain ⟨_, _, hwfw, _⟩ := hwf
      exact Value.endableDying_of_read hinv hhid w (EnvRead.child hr (.var rfl rfl (.base rfl rfl))) hwfw
  | .tuple vs, _, hr, hwf => by
      simp only [Value.EndableDying]
      refine Values.endableDying_of_read hinv hhid vs (fun w hw => ?_) hwf
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
      exact EnvRead.child hr (.fieldTuple rfl hi rfl (.base rfl rfl))
  | .mutLoan vis _ _ _ _ _, _, hr, hwf => by
      simp only [Value.EndableDying]
      intro hd
      obtain ⟨π, hr⟩ := hr
      have hs := hinv.headSource hhid hr hwf hd (fun hf => hf.1) (fun h => h.1) trivial
      cases vis with
      | true =>
          have hc := BCValueEndableSource_childSources hinv.wellFormed.declsWf
            (by simpa only [Value.toBC] using hwf.toBC (hD := hinv.wellFormed.declsWf))
            (by simpa only [Value.toBC, BC.Value.Closed] using
              (hwf.weak hinv.wellFormed.declsWf).toBC_closed) hs
          simp only [Value.toBC, BCValueChildSources] at hc
          exact EndableSource.of_source hc
      | false =>
          simp only [Value.toBC] at hs
          exact EndableSource.of_source hs
  | .mutBorrow _ _ _ _ _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      refine ⟨fun hd => ?_, Value.endableDying_of_read hinv hhid w
        (EnvRead.child hr (.derefMutBorrow rfl rfl (.base rfl rfl))) hwf.2.2.2.1⟩
      obtain ⟨π, hr⟩ := hr
      exact hinv.mutBorrow_giveBack hhid hr hd
  | .deadMutBorrow .., _, _, _ => by simp only [Value.EndableDying]
  | .cyclicMutLoan .., _, _, _ => by simp only [Value.EndableDying]
  | .cyclicMutBorrow _ _ _ _ _ _ _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv hhid w
        (EnvRead.child hr (.cyclicMutBorrow rfl rfl (.base rfl rfl))) hwf.2.2.2.1
  | .virtualMutLoan _ _ w _ _, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv hhid w
        (EnvRead.child hr (.virtualMutLoan rfl rfl (.base rfl rfl))) hwf.1
  | .fakeMutLoan _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv hhid w
        (EnvRead.child hr (.fakeMutLoan rfl rfl (.base rfl rfl))) hwf
  | .shrLoan _ _ _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv hhid w
        (EnvRead.child hr (.shrLoan rfl rfl (.base rfl rfl))) hwf.2
  | .shrBorrow .., _, _, _ => by simp only [Value.EndableDying]
  | .deadShrBorrow .., _, _, _ => by simp only [Value.EndableDying]
  | .resBorrow res _ _ _ _ _ _ _ _ _, _, hr, hwf => by
      simp only [Value.EndableDying]
      obtain ⟨π, hr⟩ := hr
      refine ⟨fun hd => ?_, fun hd => hinv.pending_resBorrow_return hhid hr hd⟩
      have hs := hinv.headSource hhid hr hwf hd (fun hf => hf.1) (fun h => h.1) trivial
      have hc := BCValueEndableSource_childSources hinv.wellFormed.declsWf (hwf.toBC (hD := hinv.wellFormed.declsWf))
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
      exact Value.endableDying_of_read hinv hhid w
        (EnvRead.child hr (.activatedResBorrow rfl rfl (.base rfl rfl))) hwf.2.1
  | .cyclicResBorrow .., _, hr, hwf => by
      simp only [Value.EndableDying]
      obtain ⟨π, hr⟩ := hr
      intro hd
      refine ⟨hinv.pending_cyclicResBorrow_return hhid hr hd, ?_⟩
      have hs := hinv.headSource hhid hr hwf hd (fun hf => hf.1) (fun h => h) trivial
      have hc := BCValueEndableSource_childSources hinv.wellFormed.declsWf (hwf.toBC (hD := hinv.wellFormed.declsWf))
        ((hwf.weak hinv.wellFormed.declsWf).toBC_closed) hs
      simp only [Value.toBC, BCValueChildSources] at hc
      exact EndableSource.of_source hc
  | .resLoan res _ _ _ _ w vis _ _ _ _, _, hr, hwf => by
      simp only [Value.EndableDying]
      have hrest := Value.endableDying_of_read hinv hhid w
        (EnvRead.child hr (.resLoan rfl rfl (.base rfl rfl))) hwf.2.2.2.1
      obtain ⟨π, hr⟩ := hr
      refine ⟨fun h => ?_, fun hd => ?_, hrest⟩
      · obtain ⟨hres, hd⟩ := h
        subst hres
        obtain ⟨ht, hf⟩ := hinv.pending_resLoan_current hhid hr hd
        exact ⟨ht, hf⟩
      · cases res with
        | true =>
            have hαd : BC.LftDead (Γ.killSet Alpha) _ := .leDead (.leDead hd hwf.2.2.1) hwf.1
            have hdist := (hinv.hiddenInv.hiddenDistinct.read hr).read
              (.resLoan rfl rfl (.base rfl rfl))
            rcases (hinv.endableEvidence_of_deadReal hhid hr hd (fun hf => hf.2.2.1)
                (fun h => h.2)).resLoan_cases hinv.wellFormed.declsWf
                ((hwf.weak hinv.wellFormed.declsWf).toBCWF hinv.wellFormed.declsWf) hdist with
                hb | hfacts
            case inr => exact EndableSource.of_source (hfacts.2 hαd)
            have hs := hb.toSource hinv.wellFormed.declsWf hwf (hinv.allValid.read hr)
            have hc := BCValueEndableSource_childSources hinv.wellFormed.declsWf
              (hwf.toBC (hD := hinv.wellFormed.declsWf))
              ((hwf.weak hinv.wellFormed.declsWf).toBC_closed) hs
            simp only [Value.toBC, BCValueChildSources] at hc
            exact EndableSource.of_source
              (hc.2 (by rw [BC.LftVar.toFree?_monadLift]; exact hαd))
        | false =>
            have hs := hinv.headSource hhid hr hwf hd (fun hf => hf.2.2.1) (fun h => h.2) rfl
            have hc := BCValueEndableSource_childSources hinv.wellFormed.declsWf
              (hwf.toBC (hD := hinv.wellFormed.declsWf))
              ((hwf.weak hinv.wellFormed.declsWf).toBC_closed) hs
            cases vis with
            | true =>
                simp only [Value.toBC, BCValueChildSources] at hc
                exact EndableSource.of_source hc
            | false =>
                simp only [Value.toBC] at hs
                exact EndableSource.of_source hs
  | .activatedResLoan _ _ _ _ _ w _, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv hhid w
        (EnvRead.child hr (.activatedResLoan rfl rfl (.base rfl rfl))) hwf.2.2.1
  | .cyclicResLoan vis _ _ _ _ _ _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      have hrest := Value.endableDying_of_read hinv hhid w
        (EnvRead.child hr (.cyclicResLoan rfl rfl (.base rfl rfl))) hwf.2.2.2.1
      obtain ⟨π, hr⟩ := hr
      refine ⟨fun hd => ?_, hrest⟩
      have hs := hinv.headSource hhid hr hwf hd (fun hf => hf.1) (fun h => h.1) trivial
      cases vis with
      | true =>
          have hc := BCValueEndableSource_childSources hinv.wellFormed.declsWf
            (by simpa only [Value.toBC] using hwf.toBC (hD := hinv.wellFormed.declsWf))
            (by simpa only [Value.toBC, BC.Value.Closed] using
              (hwf.weak hinv.wellFormed.declsWf).toBC_closed) hs
          simp only [Value.toBC, BCValueChildSources] at hc
          exact EndableSource.of_source hc
      | false =>
          simp only [Value.toBC] at hs
          exact EndableSource.of_source hs
  | .box w, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv hhid w
        (EnvRead.child hr (.derefBox rfl rfl (.base rfl rfl))) hwf
  | .ghost w _, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv hhid w
        (EnvRead.child hr (.ghost rfl rfl (.base rfl rfl))) (by simpa only [Value.WellFormed] using hwf)
  | .adt _ _ _ _ _ vs _, _, hr, hwf => by
      simp only [Value.EndableDying]
      refine Values.endableDying_of_read hinv hhid vs (fun w hw => ?_) hwf.2.1
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
      exact EnvRead.child hr (.fieldAdt rfl hi rfl (.base rfl rfl))
  | .bot none _, _, _, _ => by simp only [Value.EndableDying]
  | .bot (some w) _, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv hhid w
        (EnvRead.child hr (.bot rfl rfl (.base rfl rfl))) hwf.2.2.1
  | .fnPtr .., _, _, _ => by simp only [Value.EndableDying]
  | .ifThenElse _ _ w _ _, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv hhid w
        (EnvRead.child hr (.ifThenElse rfl rfl (.base rfl rfl))) hwf.1

private theorem Values.endableDying_of_read
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅) :
    ∀ (vs : List Value) {Α : BC.LftSet}, (∀ w ∈ vs, ∃ π, EnvRead Ω π w) →
      Values.WellFormed D Δ (Γ.killSet Alpha) Α vs true →
      Values.EndableDying D Δ (Γ.killSet Alpha) Α vs
  | [], _, _, _ => by simp only [Values.EndableDying]
  | w :: tl, _, hr, hwf => by
      simp only [Values.EndableDying]
      exact ⟨Value.endableDying_of_read hinv hhid w (hr w (List.mem_cons_self ..)) hwf.1,
        Values.endableDying_of_read hinv hhid tl (fun x hx => hr x (List.mem_cons_of_mem _ hx))
          hwf.2⟩
end

end

/-- **The `endable_dying` premise of `Reorg-EndLifetimes`**, at the entry of the
    lifetime-ending phase (regular case). Every binding, named or anonymous, in
    every frame, is read at the root path, where its enclosing set is `∅`. -/
theorem Env.ReorgInvariant.endableDying {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅) :
    Env.EndableDying D Δ (Γ.killSet Alpha) Ω := by
  intro p hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have hr : EnvRead Ω ⟨i, []⟩ p.2 :=
    .base (by simp only [Env.lookup, hi, Option.map_some]) (.base rfl rfl)
  exact Value.endableDying_of_read hinv hhid p.2 ⟨_, hr⟩ (hinv.wellFormed.bindingsWf p hp)

end BorrowCheck.LLBCA

end
