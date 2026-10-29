/- Completeness of LLBCα value retargeting through exact materialization,
   mode-correct cleanup, and independently proved physical linkage transport. -/
module

public import BorrowCheck.BC.Proofs.Variance
public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.LLBCA.Proofs.Retarget
public import BorrowCheck.LLBCA.Proofs.Sim.Core.TypeInversion
public import BorrowCheck.LLBCA.Proofs.Typing.WellFormedSubtype
public import BorrowCheck.LLBCA.Proofs.Typing.TransportLiveSubtypeBackward
public import BorrowCheck.LLBCA.Proofs.Typing.Strictify
public import BorrowCheck.LLBCA.Proofs.Typing.LinkedSubtype
public import BorrowCheck.LLBCA.Proofs.Typing.CyclicSet

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem Values.strictView_eq_map' (vs : List Value) :
    Values.strictView vs = vs.map Value.strictView := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Values.strictView, List.map_cons, ih]

/-- A value read in `strictView(v)` is read in `v`, either as is or as the strict view of a
    value which is not an empty hidden shared loan (the only node `strictView` removes). -/
theorem Read.strictView_reflect :
    ∀ (v : Value) {Q : PathElems} {u : Value}, Read v.strictView Q u →
      ∃ (Q' : PathElems) (u' : Value), Read v Q' u' ∧
        (u = u' ∨ (u = u'.strictView ∧ ∀ ℓ w, u' ≠ .shrLoan false ℓ none w))
  | .shrLoan false ℓ none c, Q, u, h => by
      simp only [Value.strictView] at h
      obtain ⟨Q', u', hr, hu⟩ := Read.strictView_reflect c h
      exact ⟨.loan :: Q', u', .shrLoan rfl rfl hr, hu⟩
  | .shrLoan false ℓ (some α) c, Q, u, h => by
      simp only [Value.strictView] at h
      cases h with
      | base hp hu =>
          subst hp
          exact ⟨[], _, .base rfl rfl, .inr ⟨hu, fun _ _ he => by cases he⟩⟩
      | shrLoan hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hu⟩ := Read.strictView_reflect c hi
          exact ⟨.loan :: Q', u', .shrLoan rfl rfl hr, hu⟩
      | _ => simp only [reduceCtorEq] at *
  | .shrLoan true ℓ α c, Q, u, h => by
      simp only [Value.strictView] at h
      cases h with
      | base hp hu =>
          subst hp
          exact ⟨[], _, .base rfl rfl, .inr ⟨hu, fun _ _ he => by cases he⟩⟩
      | shrLoan hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hu⟩ := Read.strictView_reflect c hi
          exact ⟨.loan :: Q', u', .shrLoan rfl rfl hr, hu⟩
      | _ => simp only [reduceCtorEq] at *
  | .mutBorrow ℓ α₀ α p₀ p c, Q, u, h => by
      simp only [Value.strictView] at h
      cases h with
      | base hp hu =>
          subst hp
          exact ⟨[], _, .base rfl rfl, .inr ⟨hu, fun _ _ he => by cases he⟩⟩
      | derefMutBorrow hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hu⟩ := Read.strictView_reflect c hi
          exact ⟨.deref :: Q', u', .derefMutBorrow rfl rfl hr, hu⟩
      | _ => simp only [reduceCtorEq] at *
  | .virtualMutLoan α₀ α c f ts, Q, u, h => by
      simp only [Value.strictView] at h
      cases h with
      | base hp hu =>
          subst hp
          exact ⟨[], _, .base rfl rfl, .inr ⟨hu, fun _ _ he => by cases he⟩⟩
      | virtualMutLoan hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hu⟩ := Read.strictView_reflect c hi
          exact ⟨.loan :: Q', u', .virtualMutLoan rfl rfl hr, hu⟩
      | _ => simp only [reduceCtorEq] at *
  | .fakeMutLoan α c, Q, u, h => by
      simp only [Value.strictView] at h
      cases h with
      | base hp hu =>
          subst hp
          exact ⟨[], _, .base rfl rfl, .inr ⟨hu, fun _ _ he => by cases he⟩⟩
      | fakeMutLoan hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hu⟩ := Read.strictView_reflect c hi
          exact ⟨.loan :: Q', u', .fakeMutLoan rfl rfl hr, hu⟩
      | _ => simp only [reduceCtorEq] at *
  | .resLoan res ℓ α₀ α p c vis β₀ β f ts, Q, u, h => by
      simp only [Value.strictView] at h
      cases h with
      | base hp hu =>
          subst hp
          exact ⟨[], _, .base rfl rfl, .inr ⟨hu, fun _ _ he => by cases he⟩⟩
      | resLoan hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hu⟩ := Read.strictView_reflect c hi
          exact ⟨.loan :: Q', u', .resLoan rfl rfl hr, hu⟩
      | _ => simp only [reduceCtorEq] at *
  | .activatedResLoan α p cτ β f c ηs, Q, u, h => by
      simp only [Value.strictView] at h
      cases h with
      | base hp hu =>
          subst hp
          exact ⟨[], _, .base rfl rfl, .inr ⟨hu, fun _ _ he => by cases he⟩⟩
      | activatedResLoan hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hu⟩ := Read.strictView_reflect c hi
          exact ⟨.loan :: Q', u', .activatedResLoan rfl rfl hr, hu⟩
      | _ => simp only [reduceCtorEq] at *
  | .activatedResBorrow α p β f c, Q, u, h => by
      simp only [Value.strictView] at h
      cases h with
      | base hp hu =>
          subst hp
          exact ⟨[], _, .base rfl rfl, .inr ⟨hu, fun _ _ he => by cases he⟩⟩
      | activatedResBorrow hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hu⟩ := Read.strictView_reflect c hi
          exact ⟨.loan :: Q', u', .activatedResBorrow rfl rfl hr, hu⟩
      | _ => simp only [reduceCtorEq] at *
  | .ghost c ηs, Q, u, h => by
      simp only [Value.strictView] at h
      cases h with
      | base hp hu =>
          subst hp
          exact ⟨[], _, .base rfl rfl, .inr ⟨hu, fun _ _ he => by cases he⟩⟩
      | ghost hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hu⟩ := Read.strictView_reflect c hi
          exact ⟨.loan :: Q', u', .ghost rfl rfl hr, hu⟩
      | _ => simp only [reduceCtorEq] at *
  | .box c, Q, u, h => by
      simp only [Value.strictView] at h
      cases h with
      | base hp hu =>
          subst hp
          exact ⟨[], _, .base rfl rfl, .inr ⟨hu, fun _ _ he => by cases he⟩⟩
      | derefBox hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hu⟩ := Read.strictView_reflect c hi
          exact ⟨.deref :: Q', u', .derefBox rfl rfl hr, hu⟩
      | _ => simp only [reduceCtorEq] at *
  | .bot (some c) τ, Q, u, h => by
      simp only [Value.strictView] at h
      cases h with
      | base hp hu =>
          subst hp
          exact ⟨[], _, .base rfl rfl, .inr ⟨hu, fun _ _ he => by cases he⟩⟩
      | bot hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hu⟩ := Read.strictView_reflect c hi
          exact ⟨.bot :: Q', u', .bot rfl rfl hr, hu⟩
      | _ => simp only [reduceCtorEq] at *
  | .ifThenElse s b c τ_i_0 τ, Q, u, h => by
      simp only [Value.strictView] at h
      cases h with
      | base hp hu =>
          subst hp
          exact ⟨[], _, .base rfl rfl, .inr ⟨hu, fun _ _ he => by cases he⟩⟩
      | ifThenElse hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hu⟩ := Read.strictView_reflect c hi
          exact ⟨.ifThenElse :: Q', u', .ifThenElse rfl rfl hr, hu⟩
      | _ => simp only [reduceCtorEq] at *
  | .tuple vs, Q, u, h => by
      simp only [Value.strictView, Values.strictView_eq_map'] at h
      cases h with
      | base hp hu =>
          subst hp
          refine ⟨[], _, .base rfl rfl, .inr ⟨?_, fun _ _ he => by cases he⟩⟩
          simp only [hu, Value.strictView, Values.strictView_eq_map']
      | fieldTuple hv hg hp hi =>
          cases hv
          rw [List.getElem?_map] at hg
          obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hg
          obtain ⟨Q', u', hr, hu⟩ := Read.strictView_reflect w hi
          exact ⟨.field _ :: Q', u', .fieldTuple rfl hw rfl hr, hu⟩
      | _ => simp only [reduceCtorEq] at *
  | .adt T n cons αs ts vs ηs, Q, u, h => by
      simp only [Value.strictView, Values.strictView_eq_map'] at h
      cases h with
      | base hp hu =>
          subst hp
          refine ⟨[], _, .base rfl rfl, .inr ⟨?_, fun _ _ he => by cases he⟩⟩
          simp only [hu, Value.strictView, Values.strictView_eq_map']
      | fieldAdt hv hg hp hi =>
          cases hv
          rw [List.getElem?_map] at hg
          obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hg
          obtain ⟨Q', u', hr, hu⟩ := Read.strictView_reflect w hi
          exact ⟨.field _ :: Q', u', .fieldAdt rfl hw rfl hr, hu⟩
      | _ => simp only [reduceCtorEq] at *
  | .lit .., Q, u, h | .var .., Q, u, h | .mutLoan .., Q, u, h | .deadMutBorrow .., Q, u, h
  | .cyclicMutLoan .., Q, u, h | .cyclicMutBorrow .., Q, u, h | .shrBorrow .., Q, u, h
  | .deadShrBorrow .., Q, u, h | .resBorrow .., Q, u, h | .cyclicResLoan .., Q, u, h
  | .cyclicResBorrow .., Q, u, h | .bot none _, Q, u, h | .fnPtr .., Q, u, h =>
      ⟨Q, u, h, .inl rfl⟩
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem (List.mem_of_getElem? ‹_›); omega)

private theorem Value.strictView_eq_cmb {u' : Value} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {c : Value}
    (hne : ∀ ℓ w, u' ≠ .shrLoan false ℓ none w)
    (h : u'.strictView = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) :
    u' = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c := by
  cases u' with
  | cyclicMutBorrow => simpa only [Value.strictView] using h
  | shrLoan vis ℓ' α w =>
      cases vis with
      | false =>
          cases α with
          | none => exact (hne ℓ' w rfl).elim
          | some α => simp only [Value.strictView, reduceCtorEq] at h
      | true => simp only [Value.strictView, reduceCtorEq] at h
  | bot o τ =>
      cases o with
      | none => simp only [Value.strictView, reduceCtorEq] at h
      | some w => simp only [Value.strictView, reduceCtorEq] at h
  | _ => simp only [Value.strictView, reduceCtorEq] at h

private theorem Value.strictView_eq_crl {u' : Value} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value} {c : Value}
    (hne : ∀ ℓ w, u' ≠ .shrLoan false ℓ none w)
    (h : u'.strictView = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c) :
    u' = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c := by
  cases u' with
  | cyclicResLoan => simpa only [Value.strictView] using h
  | shrLoan vis' ℓ' α w =>
      cases vis' with
      | false =>
          cases α with
          | none => exact (hne ℓ' w rfl).elim
          | some α => simp only [Value.strictView, reduceCtorEq] at h
      | true => simp only [Value.strictView, reduceCtorEq] at h
  | bot o τ =>
      cases o with
      | none => simp only [Value.strictView, reduceCtorEq] at h
      | some w => simp only [Value.strictView, reduceCtorEq] at h
  | _ => simp only [Value.strictView, reduceCtorEq] at h

/-- `strictView` keeps the cyclic values: those read in `strictView(w)` are read in `w`. -/
theorem Value.CyclicContentsKept.strictView {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w : Value} (h : Value.CyclicContentsKept D Δ Γ v w) :
    Value.CyclicContentsKept D Δ Γ v w.strictView := by
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · obtain ⟨Q', u', hr', hu⟩ := Read.strictView_reflect w hr
    rcases hu with hu | ⟨hu, hne⟩
    · subst hu
      exact h.1 hr'
    · rw [Value.strictView_eq_cmb hne hu.symm] at hr'
      exact h.1 hr'
  · obtain ⟨Q', u', hr', hu⟩ := Read.strictView_reflect w hr
    rcases hu with hu | ⟨hu, hne⟩
    · subst hu
      exact h.2 hr'
    · rw [Value.strictView_eq_crl hne hu.symm] at hr'
      exact h.2 hr'

/-- A value whose cyclic nodes are cyclic nodes of `v` keeps the retained values of `v`. -/
theorem Value.CyclicContentsKept.of_cyclicSet {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : v'.cyclicSet ⊆ v.cyclicSet) : Value.CyclicContentsKept D Δ Γ v v' := by
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · obtain ⟨P, β, a, b, d, e, hr₀⟩ :=
      (Value.read_of_mem_cyclicSet v (h hr.cmb_mem_cyclicSet)).1 _ _ _ rfl
    exact ⟨P, β, a, b, d, e, _, hr₀, id⟩
  · obtain ⟨P, vis, β, f, ts, hr₀⟩ :=
      (Value.read_of_mem_cyclicSet v (h hr.crl_mem_cyclicSet)).2 _ _ _ _ rfl
    exact ⟨P, vis, β, f, ts, _, hr₀, id⟩

/-- Retargeting preserves the original WF mode and ordinary/shared borrow
    linkage. Exact materialization uses source and target validity in the same
    checking context; it does not depend on generic ending transport. -/
theorem BC.Subtype.retargetValue {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {τ τ' : BC.Value}
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') :
    ∀ {Ω : Env} {Λ : Finset LoanId} {v : Value},
      Env.WellFormedAndLive D Δ Γ Ω →
      (v.toBC = τ) →
      Value.AllValidLifetimes Γ v →
      Value.WellFormed D Δ Γ Α v allowDead →
      v.MutBorrowLinked D Δ Γ Ω →
      v.SharedBorrowLinked D Δ Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Value.AllValidLifetimes Γ τ' →
      D.WellFormed →
      Disjoint τ.lifetimes v.hiddenAdt → Disjoint τ'.lifetimes v.hiddenAdt →
      v.HiddenDistinct →
      ∃ target : Value,
        Subtype D Δ (.ext Γ) Α Λ v target ∧
        target.toBC = τ' ∧
        Value.AllValidLifetimes Γ target ∧
        Value.WellFormed D Δ Γ Α target allowDead ∧
        target.MutLoanLinked D Δ Γ ∧
        target.MutBorrowLinked D Δ Γ Ω ∧
        target.SharedBorrowLinked D Δ Γ Ω ∧
        Value.CyclicContentsKept D Δ Γ v target := by
  intro Ω Λ v hwf hto hal hwt hmutb hshared hvalid hal' hD hτh hτ'h hdist
  have hseq : subtypeSequence D Δ (.ext Γ) Α τ [τ'] :=
    ⟨by rw [BC.ExtLftCtx.seal_ext]; exact hsub.toExt, trivial⟩
  have htargets : ∀ σ ∈ [τ'], BC.Value.AllValidLifetimes Γ σ := by
    intro σ hσ
    simp only [List.mem_singleton] at hσ
    exact hσ ▸ hal'
  have hhidden : (∀ σ ∈ τ :: [τ'], Disjoint σ.lifetimes v.hiddenAdt) ∧ v.HiddenDistinct := by
    refine ⟨fun σ hσ => ?_, hdist⟩
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl
    · exact hτh
    · exact hτ'h
  obtain ⟨w, hsteps, he, hw, hl, hcount⟩ :=
    transportLiveSubtypeSequenceBackward hD (Finset.Subset.refl Λ) hvalid hwt hto hal htargets hseq
      hhidden.1 hhidden.2
  obtain ⟨u, hsu, heu, -, htail⟩ := hsteps
  change u = w at htail
  subst u
  have hkeep : Value.CyclicContentsKept D Δ Γ v w := by
    -- TODO(exadt-w3): the transported value keeps the retained values of the cyclic families
    -- (`Value.CyclicContentsKept v w`): `transportLiveSubtypeSequenceBackward` (via
    -- `transportSubtypeBackwardCoreH`) mirrors Subtype-CyclicMutableBorrow /
    -- -CyclicReservedLoan in place with an identity content step; it should record it.
    exact sorry
  cases allowDead with
  | true =>
      obtain ⟨hmb, hsb⟩ := hsu.linked hmutb hshared
      exact ⟨w, hsu, heu, hl, hw, hw.mutLoanLinked, hmb, hsb, hkeep⟩
  | false =>
      have hislands := hsu.strictIslands hD hwt.strictIslands
      obtain ⟨hstrict, hcleanup⟩ := w.strictify hD hw hl hislands
      have hcombined : Subtype D Δ (.ext Γ) Α Λ v w.strictView :=
        .transRule hsu (hcleanup (Λ ∪ v.loanSet))
      obtain ⟨hmb, hsb⟩ := hcombined.linked hmutb hshared
      exact ⟨w.strictView, hcombined, w.strictView_toBC.trans heu, Value.strictView_allLive hl,
        hstrict, hstrict.mutLoanLinked, hmb, hsb, hkeep.strictView⟩

end BorrowCheck.LLBCA

end
