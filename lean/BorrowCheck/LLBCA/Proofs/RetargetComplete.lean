/-
  BorrowCheck.LLBCA.Proofs.RetargetComplete — completeness of LLBCα value
  retargeting along BC subtyping.

  `BC.Subtype.retargetValue` shows that whenever `ToBC v τ` and `τ ⊑ τ'` in BC,
  the LLBCα value `v` can be retargeted to a `v'` with `Value.Retargets … v τ'`.

  **Design (post cut-elimination).**  The core `retargetValueAux` recurses on the
  *trans-free* mirror `BC.SubtypeTF` obtained from the incoming `BC.Subtype` by
  `Subtype.toTransFree` (cut elimination for `Subtype-Trans`, `BC/Proofs/
  TransFree.lean`). Dropping `Subtype-Trans` removes the case whose unbounded
  intermediate type sank every value/type-size measure, so termination reverts
  to the pre-`b9fde8b` lexicographic measure `(sizeOf targetTy, sizeOf v)`:
  target-shrinking rules (`box`, borrows, `…-Right`, ADT fields including
  `Subtype-Adt-Struct`) decrease the target; source-shrinking rules
  (`Subtype-*Loan-Dead-Left`) keep the target and decrease the value. At
  `Subtype-Adt-Struct` the field is retargeted along the composite
  `σ_k ⊑ 𝒟[T].fieldTypes 0 ᾱ τ̄ [k] ⊑ ῡ_k` (field `HasType` ∘ rule premise),
  normalised trans-free by `Subtype.toTransFree`, landing at the strict subterm
  `ῡ_k` of the target.
-/
module

public import BorrowCheck.BC.Proofs.Variance
public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.LLBCA.Proofs.Retarget
public import BorrowCheck.LLBCA.Proofs.Sim.TypeInversion
public import BorrowCheck.LLBCA.Proofs.Typing.WellFormedSubtype

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private structure Value.RetargetResult (Δ : TyVarCtx)
    (Γ : LftCtx) (Ω : Env)
    (Λ : Finset LoanId) (source : Value) (targetTy : BC.Value) where
  target : Value
  sub : Subtype D Δ Γ Λ source target
  toBC : ToBC target targetTy
  allLive : Value.AllValidLifetimes Γ target
  wellFormed : Value.WellFormed D Δ Γ target
  mutBorrowLinked : target.MutBorrowLinked D Δ Γ Ω
  sharedBorrowLinked : target.SharedBorrowLinked D Δ Γ Ω

private theorem Value.RetargetResult.toRetargets {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
    {source : Value} {targetTy : BC.Value}
    (h : Value.RetargetResult Δ Γ Ω Λ source targetTy) :
    Value.Retargets D Δ Γ Ω Λ source targetTy :=
  ⟨h.target, h.sub, h.toBC, h.allLive, h.wellFormed,
    h.wellFormed.mutLoanLinked, h.mutBorrowLinked,
    h.sharedBorrowLinked⟩

private theorem subtypeSequence.append_one {Δ : TyVarCtx}
    {Γ : LftCtx} {τ_f τ' : BC.Value} {τs : List BC.Value}
    (hseq : subtypeSequence D Δ Γ τ_f τs)
    (hsub : BC.Subtype D Δ.toBC Γ (latestFuture τ_f τs) τ') :
    subtypeSequence D Δ Γ τ_f (τs ++ [τ']) := by
  induction τs generalizing τ_f with
  | nil => exact ⟨hsub, trivial⟩
  | cons τ τs ih =>
      exact ⟨hseq.1, ih hseq.2 hsub⟩

private theorem BC.Value.sizeOf_lt_shrLoan
    {α : Option Lifetime} {τ : BC.Value} :
    sizeOf τ < sizeOf (BC.Value.shrLoan α τ) := by
  simp_wf
  omega

private theorem loanSet_get_subset_tuple (vs : List Value)
    (i : Nat) (hi : i < vs.length) :
    vs[i].loanSet ⊆ (Value.tuple vs).loanSet := by
  intro ℓ hℓ
  simp only [Value.loanSet, List.mem_toFinset] at hℓ ⊢
  exact Values.loans_of_getElem?_eq_some
    (List.getElem?_eq_getElem hi) hℓ

private theorem Values.AllValidLifetimes.of_get {Γ : LftCtx}
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      Value.AllValidLifetimes Γ vs[i]) :
    Values.AllValidLifetimes Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => by
        convert h (Nat.succ i)
          (by simpa using Nat.succ_lt_succ hi) using 1
        simp only [List.getElem_cons_succ])⟩

private theorem Values.WellFormed.of_get {Δ : TyVarCtx} {Γ : LftCtx}
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      Value.WellFormed D Δ Γ vs[i]) :
    Values.WellFormed D Δ Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => by
        convert h (Nat.succ i)
          (by simpa using Nat.succ_lt_succ hi) using 1
        simp only [List.getElem_cons_succ])⟩

private theorem BC.Values.AllValidLifetimes.getElem {Γ : LftCtx}
    {τs : List BC.Value} (h : BC.Values.AllValidLifetimes Γ τs)
    (i : Nat) (hi : i < τs.length) :
    BC.Value.AllValidLifetimes Γ τs[i] := by
  induction τs generalizing i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

@[simp] private theorem Nat.sub_one_lt_of_lt
    {m n : Nat} (h : m < n) : n - 1 < n :=
  Nat.sub_lt (Nat.zero_lt_of_lt h) (by omega)

/-- **A cyclic mutable loan at a dead lifetime retargets to any BC type below
    its image.**

    A cyclic mutable loan stores no value, so — exactly as for a concrete mutable
    loan (`hideMutLoanStep`) — the BC step is absorbed by appending the target
    type to the loan's own future chain and hiding the loan. This is the move
    that replaces the *refutation* used for a hidden concrete mutable loan: a
    hidden cyclic loan cannot be refuted, because its lifetime is optional and
    `BC.LftLiveOpt Γ none` is vacuously true. -/
private theorem retargets_of_cyclicMutLoan {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Λ : Finset LoanId} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {τ_f targetTy : BC.Value} {τs : List BC.Value}
    (hdead : BC.LftDead Γ α)
    (hwt : Value.WellFormed D Δ Γ (.cyclicMutLoan vis ℓ α τ_f τs))
    (hal : Value.AllValidLifetimes Γ (.cyclicMutLoan vis ℓ α τ_f τs))
    (hwfT : BC.Value.WellFormed D Δ.toBC targetTy)
    (halT : BC.Value.AllValidLifetimes Γ targetTy)
    (hsub : BC.Subtype D Δ.toBC Γ (latestFuture τ_f τs) targetTy) :
    Value.Retargets D Δ Γ Ω Λ (.cyclicMutLoan vis ℓ α τ_f τs) targetTy := by
  have hseq : subtypeSequence D Δ Γ τ_f (τs ++ [targetTy]) :=
    subtypeSequence.append_one hwt.2.1 hsub
  have hwfAll : ∀ σ ∈ τs ++ [targetTy], BC.Value.WellFormed D Δ.toBC σ := by
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hwt.2.2.2 σ hσ
    · simp only [List.mem_singleton] at hσ
      subst σ
      exact hwfT
  have hallAll : ∀ σ ∈ τs ++ [targetTy], σ.AllValidLifetimes Γ := by
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hal.2.2 σ hσ
    · simp only [List.mem_singleton] at hσ
      subst σ
      exact halT
  have hwt_out :
      Value.WellFormed D Δ Γ (.cyclicMutLoan false ℓ α τ_f (τs ++ [targetTy])) :=
    ⟨fun _ => hdead, hseq, hwt.2.2.1, hwfAll⟩
  refine ⟨.cyclicMutLoan false ℓ α τ_f (τs ++ [targetTy]),
    .cyclicMutLoan rfl rfl (BC.LftLe.refl rfl) ⟨[targetTy], rfl⟩ hseq
      (fun _ => hdead),
    .cyclicMutLoanHidden rfl (by simp [latestFuture_append, latestFuture]),
    ⟨hal.1, hal.2.1, hallAll⟩, hwt_out, hwt_out.mutLoanLinked, ?_, ?_⟩
  · intro Q k α₀ α' τ_p v_c hr
    cases hr <;> simp_all
  · intro Q k P α₀ τ₀ α' τ hr
    cases hr <;> simp_all

/-- The hidden-loan alternatives of the `ToBC` inversions: a hidden *concrete*
    mutable loan is refuted, a hidden *cyclic* one is re-hidden. -/
private theorem retargets_of_hidden {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Λ : Finset LoanId} {v : Value} {τ targetTy : BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hwt : Value.WellFormed D Δ Γ v)
    (hal : Value.AllValidLifetimes Γ v)
    (hwfT : BC.Value.WellFormed D Δ.toBC targetTy)
    (halT : BC.Value.AllValidLifetimes Γ targetTy)
    (hsub : BC.Subtype D Δ.toBC Γ τ targetTy)
    (h : v.HiddenMutLoan τ ∨ v.HiddenCyclicMutLoan τ) :
    Value.Retargets D Δ Γ Ω Λ v targetTy := by
  rcases h with hhid | hcyc
  · exact (hhid.absurd hΓ hwt hal).elim
  · obtain ⟨ℓ, α, τ_f, τs, rfl, rfl⟩ := hcyc
    exact retargets_of_cyclicMutLoan (hwt.1 rfl) hwt hal hwfT halT hsub

set_option maxHeartbeats 1000000 in
private theorem BC.Subtype.retargetValueAux {Δ : TyVarCtx}
    {Γ : LftCtx} {τ targetTy : BC.Value}
    {Ω : Env} {Λ : Finset LoanId} {v : Value}
    (rank sourceRank : Nat)
    (hD : D.WellFormed)
    (hrank : sizeOf targetTy < rank)
    (hsourceRank : sizeOf v < sourceRank)
    (hΓ : LftCtxWellFormed Γ) (hsub : BC.SubtypeTF D Δ.toBC Γ τ targetTy)
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hto : ToBC v τ)
    (hal : Value.AllValidLifetimes Γ v)
    (hwt : Value.WellFormed D Δ Γ v)
    (hmutb : v.MutBorrowLinked D Δ Γ Ω)
    (hshared : v.SharedBorrowLinked D Δ Γ Ω)
    (hvalid : v.loanSet ⊆ Λ)
    (hal' : BC.Value.AllValidLifetimes Γ targetTy) :
    Value.Retargets D Δ Γ Ω Λ v targetTy := by
  /- Both BC types are well formed: the source because it is the conversion of
     the well-formed value, the target because subtyping preserves it. -/
  have hwfτ : BC.Value.WellFormed D Δ.toBC τ := hto.toBC_eq ▸ hwt.toBC
  have hwfT : BC.Value.WellFormed D Δ.toBC targetTy :=
    (BC.Subtype.wellFormed_compat hD hsub.toSubtype).1.mp hwfτ
  have hsubOrig : BC.Subtype D Δ.toBC Γ τ targetTy := hsub.toSubtype
  cases hsub with
  | refl heq =>
      subst heq
      exact ⟨v, .refl rfl, hto, hal, hwt,
        hwt.mutLoanLinked, hmutb, hshared⟩
  | box hv ht hinner =>
      subst hv
      subst ht
      refine (toBC_box_inv hto).elim (fun hgood => ?_) (fun hrest =>
        retargets_of_hidden hΓ hwt hal hwfT hal' hsubOrig hrest)
      obtain ⟨v_inner, rfl, hto_inner⟩ := hgood
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
        hmutl_t, hmutb_t, hshared_t⟩ :=
        BC.Subtype.retargetValueAux (rank - 1) sourceRank hD (by simp_all; omega) (by simp_all; omega)
        hΓ hinner
        hwf hto_inner hal hwt
        (by
          intro Q ℓ α₀ α τ_p v_c hr
          exact hmutb (Read.derefBox rfl rfl hr))
        (by
          intro Q ℓ P α₀ τ₀ α τ hr
          exact hshared (Read.derefBox rfl rfl hr))
        hvalid hal'
      exact ⟨.box target, .box rfl rfl hsub_t,
        .box rfl hto_t rfl, hal_t, hwt_t,
        (by
          intro Q vis ℓ α₀ α τ_f τs hr
          cases hr with
          | derefBox hv _ hr =>
              injection hv with hv
              subst hv
              exact hmutl_t hr
          | _ => simp only [reduceCtorEq] at *), (by
            intro Q ℓ α₀ α τ_p v_c hr
            cases hr with
            | derefBox hv _ hr =>
                injection hv with hv
                subst hv
                exact hmutb_t hr
            | _ => simp only [reduceCtorEq] at *), (by
            intro Q ℓ P α₀ τ₀ α τ hr
            cases hr with
            | derefBox hv _ hr =>
                injection hv with hv
                subst hv
                exact hshared_t hr
            | _ => simp only [reduceCtorEq] at *)⟩
  | tuple hv ht hlen hcomponents =>
      subst hv
      subst ht
      rename_i sourceTypes targetTypes
      refine (toBC_tuple_inv hto).elim (fun hgood => ?_) (fun hrest =>
        retargets_of_hidden hΓ hwt hal hwfT hal' hsubOrig hrest)
      obtain ⟨vs, rfl, hlenTo, htos⟩ := hgood
      classical
      let Good := fun (outs : List Value) (i : Nat)
          (hi : i < vs.length) (hiTarget : i < targetTypes.length)
          (hiOut : i < outs.length) =>
        Subtype D Δ Γ
            ((Λ ∪
                (Value.tuple
                  (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
              (Value.tuple (outs.take i)).loanSet)
            vs[i] outs[i] ∧
          ToBC outs[i] targetTypes[i] ∧
          Value.AllValidLifetimes Γ outs[i] ∧
          Value.WellFormed D Δ Γ outs[i] ∧
          outs[i].MutLoanLinked D Δ Γ ∧
          outs[i].MutBorrowLinked D Δ Γ Ω ∧
          outs[i].SharedBorrowLinked D Δ Γ Ω
      have build : ∀ i (hi : i ≤ vs.length),
          ∃ outs : List Value,
            outs.length = i ∧
            ∀ j (hj : j < i)
              (hjSource : j < vs.length)
              (hjTarget : j < targetTypes.length)
              (hjOut : j < outs.length),
              Good outs j hjSource hjTarget hjOut := by
        intro i hi
        induction i with
        | zero =>
            exact ⟨[], rfl, fun _ hj => by omega⟩
        | succ i ihBuild =>
            have hiSource : i < vs.length := by omega
            have hiTarget : i < targetTypes.length := by omega
            obtain ⟨outs, hlenOut, hgood⟩ :=
              ihBuild (by omega)
            have hvalid_i : vs[i].loanSet ⊆
                (Λ ∪
                    (Value.tuple
                      (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
                  (Value.tuple (outs.take i)).loanSet := by
              intro ℓ hℓ
              exact Finset.mem_union.mpr (Or.inl
                (Finset.mem_union.mpr (Or.inl
                  (hvalid
                    (loanSet_get_subset_tuple vs i hiSource hℓ)))))
            obtain ⟨target, hsubTarget, htoTarget, halTarget,
                hwtTarget, hmutlTarget, hmutbTarget,
                hsharedTarget⟩ :=
              BC.Subtype.retargetValueAux (rank - 1) sourceRank hD
                (by
                  have hlt := BC.Value.getElem_size_lt targetTypes i hiTarget
                  omega)
                (by
                  have hlt := Value.getElem_size_lt vs i hiSource
                  omega)
                hΓ (hcomponents i (by omega))
                hwf
                (htos i hiSource (by omega))
                (Values.AllValidLifetimes.get hal i hiSource)
                (Values.WellFormed.get hwt i hiSource)
                (by
                  intro Q ℓ α₀ α τ_p v_c hr
                  exact hmutb
                    (Read.fieldTuple rfl
                      (List.getElem?_eq_getElem hiSource) rfl hr))
                (by
                  intro Q ℓ P α₀ τ₀ α τ hr
                  exact hshared
                    (Read.fieldTuple rfl
                      (List.getElem?_eq_getElem hiSource) rfl hr))
                hvalid_i
                (BC.Values.AllValidLifetimes.getElem hal' i hiTarget)
            refine ⟨outs ++ [target], by simp [hlenOut], ?_⟩
            intro j hj hjSource hjTarget hjOut
            by_cases hji : j < i
            · have hold :=
                hgood j hji hjSource hjTarget (by omega)
              simpa [Good,
                List.take_append_of_le_length (show j ≤ outs.length by
                  omega),
                List.getElem_append_left (show j < outs.length by
                  omega)] using hold
            · have hjiEq : j = i := by omega
              subst j
              have htakeOut : outs.take i = outs :=
                (List.take_eq_self_iff outs).mpr (by omega)
              simp only [Good]
              simpa [hlenOut, htakeOut,
                List.take_append_of_le_length
                  (show i ≤ outs.length by omega)] using
                And.intro hsubTarget
                  (And.intro htoTarget
                    (And.intro halTarget
                      (And.intro hwtTarget
                        (And.intro
                          (show target.MutLoanLinked D Δ Γ from
                            hmutlTarget)
                          (And.intro
                            (show target.MutBorrowLinked D Δ Γ Ω from
                              hmutbTarget)
                            (show target.SharedBorrowLinked D Δ Γ Ω from
                              hsharedTarget))))))
      obtain ⟨outs, hlenOut, hgood⟩ :=
        build vs.length (by omega)
      have hlenTarget : outs.length = targetTypes.length := by
        omega
      exact ⟨.tuple outs,
        .tuple rfl rfl hlenOut.symm (fun i hi =>
          (hgood i hi hi (by omega) (by omega)).1),
        .tuple rfl rfl hlenTarget (fun i hi =>
          (hgood i (by omega) (by omega) (by omega) hi).2.1),
        Values.AllValidLifetimes.of_get (fun i hi =>
          (hgood i (by omega) (by omega) (by omega) hi).2.2.1),
        Values.WellFormed.of_get (fun i hi =>
          (hgood i (by omega) (by omega) (by omega) hi).2.2.2.1),
        (by
          intro Q vis ℓ α₀ α τ_f τs hr
          cases hr with
          | fieldTuple hv hlookup _ hr =>
              injection hv
              subst_vars
              obtain ⟨hi, hget⟩ :=
                List.getElem?_eq_some_iff.mp hlookup
              have hgood_i :=
                hgood _ (by omega) (by omega) (by omega) hi
              rw [← hget] at hr
              exact hgood_i.2.2.2.2.1 hr
          | _ => simp only [reduceCtorEq] at *),
        (by
          intro Q ℓ α₀ α τ_p v_c hr
          cases hr with
          | fieldTuple hv hlookup _ hr =>
              injection hv
              subst_vars
              obtain ⟨hi, hget⟩ :=
                List.getElem?_eq_some_iff.mp hlookup
              have hgood_i :=
                hgood _ (by omega) (by omega) (by omega) hi
              rw [← hget] at hr
              exact hgood_i.2.2.2.2.2.1 hr
          | _ => simp only [reduceCtorEq] at *),
        (by
          intro Q ℓ P α₀ τ₀ α τ hr
          cases hr with
          | fieldTuple hv hlookup _ hr =>
              injection hv
              subst_vars
              obtain ⟨hi, hget⟩ :=
                List.getElem?_eq_some_iff.mp hlookup
              have hgood_i :=
                hgood _ (by omega) (by omega) (by omega) hi
              rw [← hget] at hr
              exact hgood_i.2.2.2.2.2.2 hr
          | _ => simp only [reduceCtorEq] at *)⟩
  | shrLoan hv ht hle hinner =>
      subst hv
      subst ht
      refine (toBC_shrLoan_inv hto).elim (fun hgood => ?_) (fun hrest =>
        retargets_of_hidden hΓ hwt hal hwfT hal' hsubOrig hrest)
      obtain ⟨ℓ, v_inner, rfl, hto_inner⟩ := hgood
      have hvalid_inner : v_inner.loanSet ⊆ insert ℓ Λ := by
        intro k hk
        exact Finset.mem_insert.mpr (Or.inr
          (hvalid (by simp [Value.loanSet_shrLoan, hk])))
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
        hmutl_t, hmutb_t, hshared_t⟩ :=
        BC.Subtype.retargetValueAux (rank - 1) sourceRank hD (by simp_all; omega) (by simp_all; omega)
        hΓ hinner
        (Λ := insert ℓ Λ)
          hwf
          hto_inner hal.2 hwt
          (by
            intro Q k α₀ α τ_p v_c hr
            exact hmutb (Read.shrLoan rfl rfl hr))
          (by
            intro Q k P α₀ τ₀ α τ hr
            exact hshared (Read.shrLoan rfl rfl hr))
          hvalid_inner hal'.2
      have hsub_out : Subtype D Δ Γ Λ
          (.shrLoan ℓ _ v_inner) (.shrLoan ℓ _ target) :=
        .shrLoan rfl rfl hle hsub_t
      have hwt_out := hwt.subtype hD hsub_out
      exact ⟨.shrLoan ℓ _ target, hsub_out,
        .shrLoan rfl hto_t rfl, ⟨hal'.1, hal_t⟩, hwt_out,
        hwt_out.mutLoanLinked, (by
          intro Q k α₀ α τ_p v_c hr
          cases hr with
          | shrLoan hv _ hr =>
              injection hv with _ _ hv
              subst hv
              exact hmutb_t hr
          | _ => simp only [reduceCtorEq] at *), (by
          intro Q k P α₀ τ₀ α τ hr
          cases hr with
          | shrLoan hv _ hr =>
              injection hv with _ _ hv
              subst hv
              exact hshared_t hr
          | _ => simp only [reduceCtorEq] at *)⟩
  | shrBorrow hv ht hle hinner =>
      rename_i α β τ τ'
      subst hv
      subst ht
      rcases toBC_shrBorrow_inv hto with
        ⟨ℓ, P, α₀, τ₀, rfl⟩ | ⟨v_inner, rfl⟩ | hhidden
      · have hsub_out : Subtype D Δ Γ Λ
          (.shrBorrow ℓ P α₀ τ₀ α τ)
          (.shrBorrow ℓ P α₀ τ₀ β τ') :=
          .shrBorrow rfl rfl hle hinner
        have hwt_out := hwt.subtype hD hsub_out
        have hshared_out : Value.SharedBorrowLinked D Δ Γ Ω
            (.shrBorrow ℓ P α₀ τ₀ β τ') := by
          intro Q k P' β₀ σ₀ β σ hr
          cases hr with
          | base hQ heq =>
              subst hQ
              injection heq with _ _ _ _ _ _
              subst_vars
              exact hshared (Read.base rfl rfl)
          | _ => simp only [reduceCtorEq] at *
        exact ⟨.shrBorrow ℓ P α₀ τ₀ β τ', hsub_out,
          .shrBorrow rfl rfl,
          ⟨hal.1, hal.2.1, hal'.1, hal'.2⟩, hwt_out,
          hwt_out.mutLoanLinked, (by
            intro Q k α₀ α τ_p v_c hr
            cases hr <;> simp_all), hshared_out⟩
      · cases v_inner with
        | none =>
            have hsub_out : Subtype D Δ Γ Λ
                (.deadShrBorrow α τ none)
                (.deadShrBorrow β τ' none) :=
              .deadShrBorrow rfl rfl hle hinner
            have hwt_out := hwt.subtype hD hsub_out
            exact ⟨.deadShrBorrow β τ' none, hsub_out,
              .deadShrBorrow rfl rfl,
              ⟨hal'.1, hal'.2⟩, hwt_out,
              hwt_out.mutLoanLinked, (by
                intro Q k α₀ α τ_p v_c hr
                cases hr <;> simp_all), (by
                intro Q k P α₀ τ₀ α τ hr
                cases hr <;> simp_all)⟩
        | some w =>
            have hsub_out : Subtype D Δ Γ Λ
                (.deadShrBorrow α τ (some w))
                (.deadShrBorrow β τ' (some w)) :=
              .deadShrBorrow rfl rfl hle hinner
            have hwt_out := hwt.subtype hD hsub_out
            exact ⟨.deadShrBorrow β τ' (some w), hsub_out,
              .deadShrBorrow rfl rfl,
              ⟨hal'.1, hal'.2, hal.2.2⟩, hwt_out,
              hwt_out.mutLoanLinked, (by
                intro Q k α₀ α τ_p v_c hr
                cases hr with
                | deadShrBorrow hv _ hr =>
                    injection hv with _ _ hw
                    injection hw with hw
                    subst hw
                    exact hmutb (Read.deadShrBorrow rfl rfl hr)
                | _ => simp only [reduceCtorEq] at *), (by
                intro Q k P α₀ τ₀ α τ hr
                cases hr with
                | deadShrBorrow hv _ hr =>
                    injection hv with _ _ hw
                    injection hw with hw
                    subst hw
                    exact hshared (Read.deadShrBorrow rfl rfl hr)
                | _ => simp only [reduceCtorEq] at *)⟩
      · exact retargets_of_hidden hΓ hwt hal hwfT hal' hsubOrig hhidden
  | mutBorrow hv ht hle hpromise hcurrent =>
      rename_i α β τ_p τ'_p τ_c τ'_c
      subst hv
      subst ht
      rcases toBC_mutBorrow_inv hto with
        ⟨ℓ, α₀, v_cur, rfl, hto_cur⟩ | ⟨v_inner, rfl⟩ | ⟨ℓ, v_c, rfl⟩ | hhidden
      · have hvalid_cur : v_cur.loanSet ⊆ insert ℓ Λ := by
          intro k hk
          exact Finset.mem_insert.mpr (Or.inr
            (hvalid (by simp [Value.loanSet_mutBorrow, hk])))
        obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
          hmutl_t, hmutb_t, hshared_t⟩ :=
          BC.Subtype.retargetValueAux (rank - 1) sourceRank hD (by simp_all; omega) (by simp_all; omega)
            hΓ hcurrent
            (Λ := insert ℓ Λ)
            hwf
            hto_cur hal.2.2.2 hwt.2.2.1
            (by
              intro Q k α₀' α' τ_p' v_c hr
              exact hmutb (Read.derefMutBorrow rfl rfl hr))
            (by
              intro Q k P α₀' τ₀ α' τ hr
              exact hshared (Read.derefMutBorrow rfl rfl hr))
            hvalid_cur hal'.2.2
        have hsub_out : Subtype D Δ Γ Λ
            (.mutBorrow ℓ α₀ α τ_p v_cur)
            (.mutBorrow ℓ α₀ β τ'_p target) :=
          .mutBorrow rfl rfl hle hpromise.toSubtype hsub_t
        have hwt_out := hwt.subtype hD hsub_out
        have hmutb_out : Value.MutBorrowLinked D Δ Γ Ω
            (.mutBorrow ℓ α₀ β τ'_p target) := by
          intro Q k α₀' α' σ_p v_c hr
          cases hr with
          | base hQ heq =>
              subst hQ
              injection heq with hk hα₀ hβ hσ hv
              subst_vars
              obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
                hloan, hrel⟩ := hmutb (Read.base rfl rfl)
              exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hloan,
                ⟨hrel.1, BC.Subtype.trans
                  hpromise.toSubtype hrel.2⟩⟩
          | derefMutBorrow hv _ hr =>
              injection hv with _ _ _ _ hv
              subst hv
              exact hmutb_t hr
          | _ => simp only [reduceCtorEq] at *
        exact ⟨.mutBorrow ℓ α₀ β τ'_p target, hsub_out,
          .mutBorrow rfl hto_t rfl,
          ⟨hal.1, hal'.1, hal'.2.1, hal_t⟩, hwt_out,
          hwt_out.mutLoanLinked, hmutb_out, (by
            intro Q k P α₀' τ₀ α' τ hr
            cases hr with
            | derefMutBorrow hv _ hr =>
                injection hv with _ _ _ _ hv
                subst hv
                exact hshared_t hr
            | _ => simp only [reduceCtorEq] at *)⟩
      · cases v_inner with
        | none =>
            have hsub_out : Subtype D Δ Γ Λ
                (.deadMutBorrow α τ_p τ_c none)
                (.deadMutBorrow β τ'_p τ'_c none) :=
              .deadMutBorrow rfl rfl hle hpromise.toSubtype hcurrent.toSubtype
            have hwt_out := hwt.subtype hD hsub_out
            exact ⟨.deadMutBorrow β τ'_p τ'_c none, hsub_out,
              .deadMutBorrow rfl rfl,
              ⟨hal'.1, hal'.2.1, hal'.2.2⟩, hwt_out,
              hwt_out.mutLoanLinked, (by
                intro Q k α₀ α τ_p v_c hr
                cases hr <;> simp_all), (by
                intro Q k P α₀ τ₀ α τ hr
                cases hr <;> simp_all)⟩
        | some w =>
            have hsub_out : Subtype D Δ Γ Λ
                (.deadMutBorrow α τ_p τ_c (some w))
                (.deadMutBorrow β τ'_p τ'_c (some w)) :=
              .deadMutBorrow rfl rfl hle hpromise.toSubtype hcurrent.toSubtype
            have hwt_out := hwt.subtype hD hsub_out
            exact ⟨.deadMutBorrow β τ'_p τ'_c (some w), hsub_out,
              .deadMutBorrow rfl rfl,
              ⟨hal'.1, hal'.2.1, hal'.2.2, hal.2.2.2⟩, hwt_out,
              hwt_out.mutLoanLinked, (by
                intro Q k α₀ α τ_p v_c hr
                cases hr with
                | deadMutBorrow hv _ hr =>
                    injection hv with _ _ _ hw
                    injection hw with hw
                    subst hw
                    exact hmutb (Read.deadMutBorrow rfl rfl hr)
                | _ => simp only [reduceCtorEq] at *), (by
                intro Q k P α₀ τ₀ α τ hr
                cases hr with
                | deadMutBorrow hv _ hr =>
                    injection hv with _ _ _ hw
                    injection hw with hw
                    subst hw
                    exact hshared (Read.deadMutBorrow rfl rfl hr)
                | _ => simp only [reduceCtorEq] at *)⟩
      · /- `Subtype-CyclicMutableBorrow` retargets the borrow in place: the
           promise moves contravariantly and the current type covariantly, and
           the retained value is left untouched. -/
        have hsub_out : Subtype D Δ Γ Λ
            (.cyclicMutBorrow ℓ α τ_p τ_c v_c)
            (.cyclicMutBorrow ℓ β τ'_p τ'_c v_c) :=
          .cyclicMutBorrow rfl rfl hle hpromise.toSubtype hcurrent.toSubtype
        have hwt_out := hwt.subtype hD hsub_out
        exact ⟨.cyclicMutBorrow ℓ β τ'_p τ'_c v_c, hsub_out,
          .cyclicMutBorrow rfl rfl,
          ⟨hal'.1, hal'.2.1, hal'.2.2, hal.2.2.2⟩, hwt_out,
          hwt_out.mutLoanLinked, (by
            intro Q k α₀ α'' σ_p v_cc hr
            cases hr with
            | cyclicMutBorrow hv _ hr =>
                injection hv with _ _ _ _ hw
                subst hw
                exact hmutb (Read.cyclicMutBorrow rfl rfl hr)
            | _ => simp only [reduceCtorEq] at *), (by
            intro Q k P α₀ τ₀ α'' σ hr
            cases hr with
            | cyclicMutBorrow hv _ hr =>
                injection hv with _ _ _ _ hw
                subst hw
                exact hshared (Read.cyclicMutBorrow rfl rfl hr)
            | _ => simp only [reduceCtorEq] at *)⟩
      · exact retargets_of_hidden hΓ hwt hal hwfT hal' hsubOrig hhidden
  | bot hv ht hforget hc =>
      subst hv
      subst ht
      have hforget' := Forgettable.of_toBC hD hwt hto hforget
      have hcompat : CompatType D v _ :=
        ⟨_, hto, BC.Compat.symm hc⟩
      have hsub_out : Subtype D Δ Γ Λ v (.bot (some v) _) :=
        .bot rfl rfl (.refl rfl) hforget' hcompat
      have hwt_out : Value.WellFormed D Δ Γ (.bot (some v) _) :=
        ⟨hforget', hcompat, hwt, BC.Value.WellFormed.bot_iff.mp hwfT⟩
      exact ⟨.bot (some v) _, hsub_out, .bot rfl rfl,
        hal, hwt_out, hwt_out.mutLoanLinked, (by
          intro Q k α₀ α τ_p v_c hr
          cases hr with
          | bot hv _ hr =>
              injection hv with hv _
              injection hv with hv
              subst hv
              exact hmutb hr
          | _ => simp only [reduceCtorEq] at *), (by
          intro Q k P α₀ τ₀ α τ hr
          cases hr with
          | bot hv _ hr =>
              injection hv with hv _
              injection hv with hv
              subst hv
              exact hshared hr
          | _ => simp only [reduceCtorEq] at *)⟩
  | mutLoanRight hv ht hinner hforget =>
      rename_i α τ τ'
      subst hv
      subst ht
      cases α with
      | none =>
          obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
            hmutl_t, hmutb_t, hshared_t⟩ :=
            BC.Subtype.retargetValueAux (rank - 1) sourceRank hD (by simp_all; omega) (by simp_all)
              hΓ hinner
              hwf hto hal hwt hmutb hshared hvalid hal'.2
          have hsub_out : Subtype D Δ Γ Λ v (.fakeMutLoan none target) :=
            .fakeMutLoanRight rfl rfl hsub_t
          have hwt_out := hwt.subtype hD hsub_out
          exact ⟨.fakeMutLoan none target, hsub_out,
            .fakeMutLoan rfl hto_t rfl,
            ⟨trivial, hal_t⟩, hwt_out, hwt_out.mutLoanLinked,
            (by
              intro Q k α₀ α τ_p v_c hr
              cases hr with
              | fakeMutLoan hv _ hr =>
                  injection hv with _ hv
                  subst hv
                  exact hmutb_t hr
              | _ => simp only [reduceCtorEq] at *), (by
              intro Q k P α₀ τ₀ α τ hr
              cases hr with
              | fakeMutLoan hv _ hr =>
                  injection hv with _ hv
                  subst hv
                  exact hshared_t hr
              | _ => simp only [reduceCtorEq] at *)⟩
      | some α =>
          have hforget' :=
            Forgettable.of_toBC hD hwt hto hforget
          have hsub_out : Subtype D Δ Γ Λ v
              (.virtualMutLoan α α v τ' []) :=
            .virtualMutLoanRight rfl rfl hal'.1 (.refl rfl)
              hforget' hto hinner.toSubtype trivial
          have hwt_out : Value.WellFormed D Δ Γ
              (.virtualMutLoan α α v τ' []) :=
            ⟨hwt, .refl rfl, ⟨_, hto, hinner.toSubtype⟩, trivial, hforget',
              BC.Value.WellFormed.mutLoan_iff.mp hwfT, by simp⟩
          exact ⟨.virtualMutLoan α α v τ' [], hsub_out,
            .virtualMutLoan rfl rfl,
            ⟨hal'.1, hal'.1, hal, hal'.2, by simp⟩,
            hwt_out, hwt_out.mutLoanLinked, (by
              intro Q k α₀ α' τ_p v_c hr
              cases hr with
              | virtualMutLoan hv _ hr =>
                  injection hv with _ _ hv _ _
                  subst hv
                  exact hmutb hr
              | _ => simp only [reduceCtorEq] at *), (by
              intro Q k P α₀ τ₀ α' τ hr
              cases hr with
              | virtualMutLoan hv _ hr =>
                  injection hv with _ _ hv _ _
                  subst hv
                  exact hshared hr
              | _ => simp only [reduceCtorEq] at *)⟩
  | mutLoanSame hv ht hinner =>
      rename_i α τ τ'
      subst hv
      subst ht
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
        hmutl_t, hmutb_t, hshared_t⟩ :=
        BC.Subtype.retargetValueAux (rank - 1) sourceRank hD (by simp_all; omega) (by simp_all)
          hΓ hinner
          hwf hto hal hwt hmutb hshared
          hvalid hal'.2
      have hsub_out : Subtype D Δ Γ Λ v (.fakeMutLoan α target) :=
        .fakeMutLoanRight rfl rfl hsub_t
      have hwt_out := hwt.subtype hD hsub_out
      exact ⟨.fakeMutLoan α target, hsub_out,
        .fakeMutLoan rfl hto_t rfl,
        ⟨hal'.1, hal_t⟩, hwt_out, hwt_out.mutLoanLinked,
        (by
          intro Q k α₀ α' τ_p v_c hr
          cases hr with
          | fakeMutLoan hv _ hr =>
              injection hv with _ hv
              subst hv
              exact hmutb_t hr
          | _ => simp only [reduceCtorEq] at *), (by
          intro Q k P α₀ τ₀ α' τ hr
          cases hr with
          | fakeMutLoan hv _ hr =>
              injection hv with _ hv
              subst hv
              exact hshared_t hr
          | _ => simp only [reduceCtorEq] at *)⟩
  | shrLoanRight hv ht hinner =>
      rename_i α τ τ'
      subst hv
      subst ht
      obtain ⟨ℓ, hℓ⟩ := exists_freshLoanSet Λ
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
        hmutl_t, hmutb_t, hshared_t⟩ :=
        BC.Subtype.retargetValueAux (rank - 1) sourceRank hD (by simp_all; omega) (by simp_all)
          hΓ hinner
          (Λ := insert ℓ Λ)
          hwf hto hal hwt hmutb hshared
          (Finset.Subset.trans hvalid
            (Finset.subset_insert _ _)) hal'.2
      have hsub_out : Subtype D Δ Γ Λ v (.shrLoan ℓ α target) :=
        .shrLoanRight rfl rfl hℓ
          (fun hmem => hℓ (hvalid hmem)) hsub_t
      have hwt_out := hwt.subtype hD hsub_out
      exact ⟨.shrLoan ℓ α target, hsub_out,
        .shrLoan rfl hto_t rfl, ⟨hal'.1, hal_t⟩,
        hwt_out, hwt_out.mutLoanLinked, (by
          intro Q k α₀ α' τ_p v_c hr
          cases hr with
          | shrLoan hv _ hr =>
              injection hv with _ _ hv
              subst hv
              exact hmutb_t hr
          | _ => simp only [reduceCtorEq] at *), (by
          intro Q k P α₀ τ₀ α' τ hr
          cases hr with
          | shrLoan hv _ hr =>
              injection hv with _ _ hv
              subst hv
              exact hshared_t hr
          | _ => simp only [reduceCtorEq] at *)⟩
  | mutLoan hv ht hle hinner =>
      rename_i α β τ τ'
      subst hv
      subst ht
      rcases toBC_mutLoan_inv hto with
        ⟨ℓ, α₀, α', τ_f, τs, rfl, hα, hlatest⟩ |
        ⟨ℓ, α', τ_f, τs, rfl, hα, hlatest⟩ |
        ⟨α₀, α', v_inner, τ_f, τs, rfl, hα, hlatest⟩ |
        ⟨v_inner, rfl, hto_inner⟩ | hhidden
      · subst hα
        cases β with
        | none =>
            exact (hΓ.not_le_none hal.2.1 hle).elim
        | some β =>
            have hseq := subtypeSequence.append_one hwt.2.2.1
              (hlatest ▸ hinner.toSubtype)
            /- Subtype-MutableLoan keeps the loan visible: its current lifetime
               `β` is live here, so the trailing deadness premise is discharged
               vacuously. -/
            have hsub_out : Subtype D Δ Γ Λ
                (.mutLoan true ℓ α₀ α' τ_f τs)
                (.mutLoan true ℓ α₀ β τ_f (τs ++ [τ'])) :=
              .mutLoan rfl rfl hle ⟨[τ'], rfl⟩ hseq (by simp)
            have hwt_out := hwt.subtype hD hsub_out
            exact ⟨.mutLoan true ℓ α₀ β τ_f (τs ++ [τ']),
              hsub_out, .mutLoanVisible rfl (by
                simp [latestFuture_append, latestFuture]),
              ⟨hal.1, hal'.1, hal.2.2.1, by
                intro σ hσ
                simp at hσ
                rcases hσ with hσ | rfl
                · exact hal.2.2.2 σ hσ
                · exact hal'.2⟩,
              hwt_out, hwt_out.mutLoanLinked, (by
                intro Q k α₀ α τ_p v_c hr
                cases hr <;> simp_all), (by
                intro Q k P α₀ τ₀ α τ hr
                cases hr <;> simp_all)⟩
      · /- `Subtype-CyclicMutableLoan`: the same move, but a cyclic loan's
           lifetime is optional, so no `cases β` is needed. -/
        subst hα
        have hseq := subtypeSequence.append_one hwt.2.1
          (hlatest ▸ hinner.toSubtype)
        have hsub_out : Subtype D Δ Γ Λ
            (.cyclicMutLoan true ℓ α τ_f τs)
            (.cyclicMutLoan true ℓ β τ_f (τs ++ [τ'])) :=
          .cyclicMutLoan rfl rfl hle ⟨[τ'], rfl⟩ hseq (by simp)
        have hwt_out := hwt.subtype hD hsub_out
        exact ⟨.cyclicMutLoan true ℓ β τ_f (τs ++ [τ']),
          hsub_out, .cyclicMutLoanVisible rfl (by
            simp [latestFuture_append, latestFuture]),
          ⟨hal'.1, hal.2.1, by
            intro σ hσ
            simp at hσ
            rcases hσ with hσ | rfl
            · exact hal.2.2 σ hσ
            · exact hal'.2⟩,
          hwt_out, hwt_out.mutLoanLinked, (by
            intro Q k α₀ α τ_p v_c hr
            cases hr <;> simp_all), (by
            intro Q k P α₀ τ₀ α τ hr
            cases hr <;> simp_all)⟩
      · subst hα
        cases β with
        | none =>
            exact (hΓ.not_le_none hal.2.1 hle).elim
        | some β =>
            have hseq := subtypeSequence.append_one hwt.2.2.2.1
              (hlatest ▸ hinner.toSubtype)
            obtain ⟨τ_v, hto_v, hbase⟩ := hwt.2.2.1
            have hsub_out : Subtype D Δ Γ Λ
                (.virtualMutLoan α₀ α' v_inner τ_f τs)
                (.virtualMutLoan α₀ β v_inner τ_f (τs ++ [τ'])) :=
              .virtualMutLoan rfl rfl hle ⟨[τ'], rfl⟩
                (.refl rfl) hseq hto_v hbase hwt.2.2.2.2.1
            have hwt_out := hwt.subtype hD hsub_out
            exact ⟨.virtualMutLoan α₀ β v_inner τ_f (τs ++ [τ']),
              hsub_out, .virtualMutLoan rfl (by
                simp [latestFuture_append, latestFuture]),
              ⟨hal.1, hal'.1, hal.2.2.1, hal.2.2.2.1, by
                intro σ hσ
                simp at hσ
                rcases hσ with hσ | rfl
                · exact hal.2.2.2.2 σ hσ
                · exact hal'.2⟩,
              hwt_out, hwt_out.mutLoanLinked, (by
                intro Q k α_b₀ α_b τ_p v_c hr
                cases hr with
                | virtualMutLoan hv _ hr =>
                    injection hv with _ _ hv _ _
                    subst hv
                    exact hmutb
                      (Read.virtualMutLoan rfl rfl hr)
                | _ => simp only [reduceCtorEq] at *), (by
                intro Q k P α_b₀ τ₀ α_b τ_b hr
                cases hr with
                | virtualMutLoan hv _ hr =>
                    injection hv with _ _ hv _ _
                    subst hv
                    exact hshared
                      (Read.virtualMutLoan rfl rfl hr)
                | _ => simp only [reduceCtorEq] at *)⟩
      · obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
          hmutl_t, hmutb_t, hshared_t⟩ :=
          BC.Subtype.retargetValueAux (rank - 1) sourceRank hD (by simp_all; omega) (by simp_all; omega)
            hΓ hinner
            hwf
            hto_inner hal.2 hwt
            (by
              intro Q k α₀ α τ_p v_c hr
              exact hmutb (Read.fakeMutLoan rfl rfl hr))
            (by
              intro Q k P α₀ τ₀ α τ hr
              exact hshared (Read.fakeMutLoan rfl rfl hr))
            hvalid hal'.2
        have hsub_out : Subtype D Δ Γ Λ
            (.fakeMutLoan α v_inner) (.fakeMutLoan β target) :=
          .fakeMutLoan rfl rfl hle hsub_t
        have hwt_out := hwt.subtype hD hsub_out
        exact ⟨.fakeMutLoan β target, hsub_out,
          .fakeMutLoan rfl hto_t rfl, ⟨hal'.1, hal_t⟩,
          hwt_out, hwt_out.mutLoanLinked, (by
            intro Q k α₀ α τ_p v_c hr
            cases hr with
            | fakeMutLoan hv _ hr =>
                injection hv with _ hv
                subst hv
                exact hmutb_t hr
            | _ => simp only [reduceCtorEq] at *), (by
            intro Q k P α₀ τ₀ α τ hr
            cases hr with
            | fakeMutLoan hv _ hr =>
                injection hv with _ hv
                subst hv
                exact hshared_t hr
            | _ => simp only [reduceCtorEq] at *)⟩
      · exact retargets_of_hidden hΓ hwt hal hwfT hal' hsubOrig hhidden
  | mutLoanDeadLeft hv ht hdead hinner =>
      rename_i α τ τ'
      subst hv
      subst ht
      rcases toBC_mutLoan_inv hto with
        ⟨ℓ, α₀, α', τ_f, τs, rfl, hα, hlatest⟩ |
        ⟨ℓ, α', τ_f, τs, rfl, hα, hlatest⟩ |
        ⟨α₀, α', v_inner, τ_f, τs, rfl, hα, hlatest⟩ |
        ⟨v_inner, rfl, hto_inner⟩ | hhidden
      · subst hα
        exact (hΓ.not_live_of_dead hdead hal.2.1).elim
      · /- A *cyclic* mutable loan cannot be refuted here: its lifetime is
           optional, so it may be dead and valid at once (namely `∅`). The BC
           step is absorbed into the loan's own future chain instead. -/
        subst hα
        exact retargets_of_cyclicMutLoan hdead hwt hal hwfT hal'
          (hlatest ▸ hinner.toSubtype)
      · subst hα
        exact (hΓ.not_live_of_dead hdead hal.2.1).elim
      · obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
          hmutl_t, hmutb_t, hshared_t⟩ :=
          BC.Subtype.retargetValueAux rank (sourceRank - 1) hD (by simp_all) (by simp_all; omega)
            hΓ hinner
            hwf
            hto_inner hal.2 hwt
            (by
              intro Q k α₀ α τ_p v_c hr
              exact hmutb (Read.fakeMutLoan rfl rfl hr))
            (by
              intro Q k P α₀ τ₀ α τ hr
              exact hshared (Read.fakeMutLoan rfl rfl hr))
            hvalid hal'
        exact ⟨target,
          .fakeMutLoanDeadLeft rfl hdead hsub_t,
          hto_t, hal_t, hwt_t, hmutl_t, hmutb_t, hshared_t⟩
      · exact retargets_of_hidden hΓ hwt hal hwfT hal' hsubOrig hhidden
  | shrLoanDeadLeft hv ht hdead hinner =>
      rename_i α τ τ'
      subst hv
      subst ht
      refine (toBC_shrLoan_inv hto).elim (fun hgood => ?_) (fun hrest =>
        retargets_of_hidden hΓ hwt hal hwfT hal' hsubOrig hrest)
      obtain ⟨ℓ, v_inner, rfl, hto_inner⟩ := hgood
      cases α with
      | some α =>
          exact (hΓ.not_live_of_dead hdead hal.1).elim
      | none =>
          obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
            hmutl_t, hmutb_t, hshared_t⟩ :=
            BC.Subtype.retargetValueAux rank (sourceRank - 1) hD (by simp_all) (by simp_all; omega)
              hΓ hinner
              (Λ := insert ℓ Λ)
              hwf
              hto_inner hal.2 hwt
              (by
                intro Q k α₀ α τ_p v_c hr
                exact hmutb (Read.shrLoan rfl rfl hr))
              (by
                intro Q k P α₀ τ₀ α τ hr
                exact hshared (Read.shrLoan rfl rfl hr))
              (by
                intro k hk
                exact Finset.mem_insert.mpr (Or.inr
                  (hvalid (by simp [Value.loanSet_shrLoan, hk]))))
              hal'
          exact ⟨target,
            .shrLoanDeadLeft rfl hdead hsub_t,
            hto_t, hal_t, hwt_t, hmutl_t, hmutb_t, hshared_t⟩
  | mutBorrowDeadRight ht hdead hforget hpc hcompat =>
      subst ht
      have hforget' := Forgettable.of_toBC hD hwt hto hforget
      have hcompat' : CompatType D v (.mutBorrow _ _ _) :=
        ⟨_, hto, hcompat⟩
      have hsub_out : Subtype D Δ Γ Λ v
          (.deadMutBorrow _ _ _ (some v)) :=
        .mutBorrowDeadRight rfl hdead hforget' hpc hcompat'
      have hwt_out := hwt.subtype hD hsub_out
      exact ⟨.deadMutBorrow _ _ _ (some v), hsub_out,
        .deadMutBorrow rfl rfl,
        ⟨hal'.1, hal'.2.1, hal'.2.2, hal⟩,
        hwt_out, hwt_out.mutLoanLinked, (by
          intro Q k α₀ α τ_p v_c hr
          cases hr with
          | deadMutBorrow hv _ hr =>
              injection hv with _ _ _ hv
              injection hv with hv
              subst hv
              exact hmutb hr
          | _ => simp only [reduceCtorEq] at *), (by
          intro Q k P α₀ τ₀ α τ hr
          cases hr with
          | deadMutBorrow hv _ hr =>
              injection hv with _ _ _ hv
              injection hv with hv
              subst hv
              exact hshared hr
          | _ => simp only [reduceCtorEq] at *)⟩
  | shrBorrowDeadRight ht hdead hforget hcompat =>
      subst ht
      have hforget' := Forgettable.of_toBC hD hwt hto hforget
      have hcompat' : CompatType D v (.shrBorrow _ _) :=
        ⟨_, hto, hcompat⟩
      have hsub_out : Subtype D Δ Γ Λ v
          (.deadShrBorrow _ _ (some v)) :=
        .shrBorrowDeadRight rfl hdead hforget' hcompat'
      have hwt_out := hwt.subtype hD hsub_out
      exact ⟨.deadShrBorrow _ _ (some v), hsub_out,
        .deadShrBorrow rfl rfl, ⟨hal'.1, hal'.2, hal⟩,
        hwt_out, hwt_out.mutLoanLinked, (by
          intro Q k α₀ α τ_p v_c hr
          cases hr with
          | deadShrBorrow hv _ hr =>
              injection hv with _ _ hv
              injection hv with hv
              subst hv
              exact hmutb hr
          | _ => simp only [reduceCtorEq] at *), (by
          intro Q k P α₀ τ₀ α τ hr
          cases hr with
          | deadShrBorrow hv _ hr =>
              injection hv with _ _ hv
              injection hv with hv
              subst hv
              exact hshared hr
          | _ => simp only [reduceCtorEq] at *)⟩
  | adt hv ht hlenα hlft hlenτ hargs =>
      rename_i T as as' ts ts'
      subst hv; subst ht
      cases hto with
      | adt hvv hττ =>
          rename_i Tv n? vas vts υs
          injection hττ with hT hα hτ
          subst hT; subst hα; subst hτ
          subst hvv
          have hmutLoan :
              Value.MutLoanLinked D Δ Γ (.adt T n? false as ts υs) :=
            hwt.mutLoanLinked
          obtain ⟨⟨hmem, hlenαs, hlenτs, nn, hnn, hnnlt, hmatch⟩, hwfυs⟩ := hwt
          have hbcsub : BC.Subtype D Δ.toBC Γ (.adt T as ts) (.adt T as' ts') :=
            .adt rfl rfl hlenα hlft hlenτ (fun j hj => (hargs j hj).toSubtypeV)
          -- reading into the retargeted value is reading into the original one:
          -- only the type arguments changed, never the field values
          have hreadConv : ∀ {Q : PathElems} {r : Value},
              Read (.adt T n? false as' ts' υs) Q r →
              Read (.adt T n? false as ts υs) Q r ∨
                r = .adt T n? false as' ts' υs := by
            intro Q r hr
            cases hr with
            | base hP hv => exact Or.inr hv
            | fieldAdt hv hlookup hP hinner =>
                injection hv with _ _ _ _ _ hυ
                subst hυ
                exact Or.inl (.fieldAdt rfl hlookup hP hinner)
            | _ => simp only [reduceCtorEq] at *
          have hfsub : ∀ (m : Nat) k
              (hk : k < ((D.lookup T).fieldTypes m as ts).length),
              BC.Subtype D Δ.toBC Γ ((D.lookup T).fieldTypes m as ts)[k]
                (((D.lookup T).fieldTypes m as' ts')[k]'(by
                  simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk)) :=
            fun m => BC.TypeDecl.fieldTypes_subtype (hD.consistent T)
              (hD.wfVarianceCond T) (hD.wellFormedCtors T)
              (⟨hD, hlenτs.symm, hlenτs.symm.trans hlenτ,
                (BC.Value.WellFormed.adt_iff.mp hwfτ).2,
                (BC.Value.WellFormed.adt_iff.mp hwfT).2,
                List.ext_getElem (by simp [hlenτ]) (fun i h₀ h₁ => by
                  simp only [List.length_map] at h₀ h₁
                  simp only [List.getElem_map]
                  exact (hargs i h₀).toSubtypeV.toShape)⟩)
              hlenα hlft hlenτ (fun j hj => (hargs j hj).toSubtypeV)
          have hlenf : ∀ m : Nat,
              ((D.lookup T).fieldTypes m as ts).length =
                ((D.lookup T).fieldTypes m as' ts').length := by
            intro m; simp [BC.TypeDecl.fieldTypes]
          have hwff : ∀ (m : Nat) k
              (hk : k < ((D.lookup T).fieldTypes m as ts).length),
              BC.Value.WellFormed D Δ.toBC
                ((D.lookup T).fieldTypes m as ts)[k] :=
            fun m => BC.TypeDecl.fieldTypes_wellFormed hD hwfτ
          have hallts' : ∀ τ ∈ ts', τ.AllValidLifetimes Γ := by
            intro τ hτ
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
            exact BC.Values.AllValidLifetimes.getElem hal'.2 j hj
          have hhasType : ∀ (n : Nat), n? = some n →
              ∀ k (hk : k < υs.length)
                (hk' : k < ((D.lookup T).fieldTypes n as' ts').length),
                HasType D Δ Γ υs[k] ((D.lookup T).fieldTypes n as' ts')[k] := by
            intro n hn k hk hk'
            obtain rfl : n = nn := Option.some.inj (hn.symm.trans hnn)
            obtain ⟨hlenυf, _, hhas⟩ := hmatch _ rfl
            obtain ⟨μ, hμ, hsubμ⟩ := hhas rfl k hk (by omega)
            exact ⟨μ, hμ, BC.Subtype.trans
              hsubμ (hfsub n k (by omega))⟩
          refine ⟨.adt T n? false as' ts' υs,
            .adt rfl rfl hbcsub rfl (fun k _ => .refl rfl) ?_ (by simp),
            .adt rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
          /- `Subtype-Adt` moves the value's arguments to the subtyping target
             `(ᾱ', τ̄')` and leaves the field values `ῡ` untouched, so no field
             needs retargeting -- the fields only need re-typing, which is what
             `hfsub` supplies.

             The six goals left are, in order:
              1. the `HasType` clause of `Subtype-Adt`: from the `some n` branch
                 of `hmatch` (`HasType D Δ Γ υs[k] (fieldTypes n as ts)[k]`)
                 composed with `hfsub n k` via `BC.Subtype.trans`;
              2. `Value.AllValidLifetimes` of the target: `hal'` for the new
                 arguments, `hal` for the fields;
              3. `Value.WellFormed` of the target: `hmem`; the arities by `omega`
                 from `hlenαs`/`hlenτs` and `hlenα`/`hlenτ`; and the `match n?`
                 clause by `hlenf`, `hfsub` (`.toCompat` for the `CompatType`
                 part, `BC.Subtype.trans` for the `HasType` part);
              4/5/6. `MutLoanLinked` / `MutBorrowLinked` / `SharedBorrowLinked`:
                 `hreadConv` turns a read of the target into a read of the
                 original value (its `Or.inr` branch is discharged because the
                 read result is a borrow or a loan, never an ADT), so these
                 follow from `hwt.mutLoanLinked`, `hmutb` and `hshared`. -/
          case _ =>
              intro n _ hn
              refine ⟨?_, ?_⟩
              · obtain rfl : n = nn := Option.some.inj (hn.symm.trans hnn)
                exact hnnlt
              · intro τf hτf k hk hk'
                subst hτf
                exact hhasType n hn k hk hk'
          case _ =>
              exact ⟨hal'.1, hallts', hal.2.2⟩
          case _ =>
              refine ⟨⟨hmem, by omega, by omega,
                nn, hnn, hnnlt, ?_⟩,
                hwfυs.1, hwfT⟩
              rintro τf rfl
              obtain ⟨hlenυf, hcompat, _⟩ := hmatch _ rfl
              refine ⟨by rw [hlenυf]; exact hlenf nn, fun k hk hk' => ?_,
                fun _ k hk hk' => hhasType nn hnn k hk hk'⟩
              obtain ⟨μ, hμ, hcμ⟩ := hcompat k hk (by omega)
              exact ⟨μ, hμ, BC.Compat.trans hcμ
                ((hfsub nn k (by omega)).toCompat hD
                  (hwff nn k (by omega)))⟩
          case _ =>
              intro Q vis ℓ α₀ α τ_f τs hr
              rcases hreadConv hr with hr' | hr'
              · exact hmutLoan hr'
              · exact absurd hr' (by simp)
          case _ =>
              intro Q ℓ α_b₀ α_b τ_p v_c hr
              rcases hreadConv hr with hr' | hr'
              · exact hmutb hr'
              · exact absurd hr' (by simp)
          case _ =>
              intro Q ℓ P α₀ τ₀ α τ hr
              rcases hreadConv hr with hr' | hr'
              · exact hshared hr'
              · exact absurd hr' (by simp)
      | mutLoanHidden hvv hττ =>
          /- ToBc-MutLoan-Hidden: the loan vanishes from the BC view, so its BC
             image is an arbitrary value and can match this BC shape. Such a
             loan's current lifetime is dead by well-formedness and live by
             `Value.AllValidLifetimes`, both in `Γ`, so this source cannot occur
             here. -/
          subst hvv
          exact (hΓ.not_live_of_dead (hwt.2.1 rfl) hal.2.1).elim
      | cyclicMutLoanHidden hvv hττ =>
          /- ToBc-CyclicMutLoan-Hidden is a second source of every BC shape and,
             unlike the concrete case, cannot be refuted: a cyclic loan's
             lifetime is optional, so it may be dead and valid at once. The BC
             step is absorbed into the loan's own future chain instead. -/
          subst hvv
          exact retargets_of_cyclicMutLoan (hwt.1 rfl) hwt hal hwfT hal'
            (hττ ▸ hsubOrig)
      | _ => simp only [reduceCtorEq, BC.Literal.Val.toType] at *
  | cons hv ht hargs hlenυ hfields =>
      -- `Subtype-Cons` keeps the value unfolded, so the field values really are
      -- retargeted one by one, exactly as in the `tuple` case above.
      rename_i T n as as' ts ts' υbcs υbcs'
      subst hv; subst ht
      cases hto with
      | cons hvv hlenbc htos hττ =>
          injection hττ with hT hn hα hτ hυ
          subst hT; subst hn; subst hα; subst hτ; subst hυ
          subst hvv
          rename_i υs
          classical
          obtain ⟨⟨hmem, hlenαs, hlenτs, nn, hnn, hnnlt, hmatch⟩, hwfυs⟩ := hwt
          obtain rfl : n = nn := Option.some.inj hnn
          have hn' := hnnlt
          have hfieldsMatch := hmatch
          obtain ⟨_, hlenα', hlenτ'⟩ := hargs.toSubtype.adt_arity
          obtain ⟨hlenαv, hlenτv, hlft, hargsV⟩ := hargs.toSubtype.adt_inv
          have hfsub : ∀ (m : Nat) k
              (hk : k < ((D.lookup T).fieldTypes m as ts).length),
              BC.Subtype D Δ.toBC Γ ((D.lookup T).fieldTypes m as ts)[k]
                (((D.lookup T).fieldTypes m as' ts')[k]'(by
                  simpa only [BC.TypeDecl.fieldTypes,
                    List.length_map] using hk)) :=
            fun m => BC.TypeDecl.fieldTypes_subtype (hD.consistent T)
              (hD.wfVarianceCond T) (hD.wellFormedCtors T)
              (⟨hD, hlenτs.symm, hlenτs.symm.trans hlenτv,
                (BC.Value.WellFormed.adt_iff.mp
                  (BC.Value.WellFormed.cons_iff.mp hwfτ).1).2,
                (BC.Value.WellFormed.adt_iff.mp
                  (BC.Value.WellFormed.cons_iff.mp hwfT).1).2,
                List.ext_getElem (by simp [hlenτv]) (fun i h₀ h₁ => by
                  simp only [List.length_map] at h₀ h₁
                  simp only [List.getElem_map]
                  exact (hargsV i h₀ (by omega)).toShape)⟩)
              hlenαv
              (fun i hi => hlft i hi (by omega)) hlenτv
              (fun j hj => hargsV j hj (by omega))
          have hlenf : ∀ m : Nat,
              ((D.lookup T).fieldTypes m as ts).length =
                ((D.lookup T).fieldTypes m as' ts').length := by
            intro m; simp [BC.TypeDecl.fieldTypes]
          obtain ⟨hlenυf, hcompatυs, _⟩ := hfieldsMatch _ rfl
          let Good := fun (outs : List Value) (i : Nat)
              (hi : i < υs.length) (hiTarget : i < υbcs'.length)
              (hiOut : i < outs.length) =>
            Subtype D Δ Γ
                ((Λ ∪
                    (Value.tuple
                      (υs.take i ++ υs.drop (i + 1))).loanSet) ∪
                  (Value.tuple (outs.take i)).loanSet)
                υs[i] outs[i] ∧
              ToBC outs[i] υbcs'[i] ∧
              Value.AllValidLifetimes Γ outs[i] ∧
              Value.WellFormed D Δ Γ outs[i] ∧
              outs[i].MutLoanLinked D Δ Γ ∧
              outs[i].MutBorrowLinked D Δ Γ Ω ∧
              outs[i].SharedBorrowLinked D Δ Γ Ω
          have build : ∀ i (hi : i ≤ υs.length),
              ∃ outs : List Value,
                outs.length = i ∧
                ∀ j (hj : j < i)
                  (hjSource : j < υs.length)
                  (hjTarget : j < υbcs'.length)
                  (hjOut : j < outs.length),
                  Good outs j hjSource hjTarget hjOut := by
            intro i hi
            induction i with
            | zero => exact ⟨[], rfl, fun _ hj => by omega⟩
            | succ i ihBuild =>
                have hiSource : i < υs.length := by omega
                have hiTarget : i < υbcs'.length := by omega
                obtain ⟨outs, hlenOut, hgood⟩ := ihBuild (by omega)
                have hvalid_i : υs[i].loanSet ⊆
                    (Λ ∪
                        (Value.tuple
                          (υs.take i ++ υs.drop (i + 1))).loanSet) ∪
                      (Value.tuple (outs.take i)).loanSet := by
                  intro ℓ hℓ
                  exact Finset.mem_union.mpr (Or.inl
                    (Finset.mem_union.mpr (Or.inl
                      (hvalid
                        (loanSet_get_subset_tuple υs i hiSource hℓ)))))
                obtain ⟨target, hsubTarget, htoTarget, halTarget,
                    hwtTarget, hmutlTarget, hmutbTarget,
                    hsharedTarget⟩ :=
                  BC.Subtype.retargetValueAux (rank - 1) sourceRank hD
                    (by
                      have hlt := BC.Values.getElem_sizeOf_lt υbcs' i hiTarget
                      simp only [BC.Value.cons.sizeOf_spec] at hrank
                      omega)
                    (by
                      have hlt := Value.getElem_size_lt υs i hiSource
                      simp only [Value.tuple.sizeOf_spec] at hlt
                      simp only [Value.adt.sizeOf_spec] at hsourceRank
                      omega)
                    hΓ (hfields i (by omega))
                    hwf
                    (htos i hiSource)
                    (Values.AllValidLifetimes.get hal.2.2 i hiSource)
                    (Values.WellFormed.get hwfυs.1 i hiSource)
                    (by
                      intro Q ℓ α₀ α τ_p v_c hr
                      exact hmutb
                        (Read.fieldAdt rfl
                          (List.getElem?_eq_getElem hiSource) rfl hr))
                    (by
                      intro Q ℓ P α₀ τ₀ α τ hr
                      exact hshared
                        (Read.fieldAdt rfl
                          (List.getElem?_eq_getElem hiSource) rfl hr))
                    hvalid_i
                    (BC.Values.AllValidLifetimes.getElem hal'.2.2 i hiTarget)
                refine ⟨outs ++ [target], by simp [hlenOut], ?_⟩
                intro j hj hjSource hjTarget hjOut
                by_cases hji : j < i
                · have hold := hgood j hji hjSource hjTarget (by omega)
                  simpa [Good,
                    List.take_append_of_le_length (show j ≤ outs.length by
                      omega),
                    List.getElem_append_left (show j < outs.length by
                      omega)] using hold
                · have hjiEq : j = i := by omega
                  subst j
                  have htakeOut : outs.take i = outs :=
                    (List.take_eq_self_iff outs).mpr (by omega)
                  simp only [Good]
                  simpa [hlenOut, htakeOut,
                    List.take_append_of_le_length
                      (show i ≤ outs.length by omega)] using
                    And.intro hsubTarget
                      (And.intro htoTarget
                        (And.intro halTarget
                          (And.intro hwtTarget
                            (And.intro
                              (show target.MutLoanLinked D Δ Γ from
                                hmutlTarget)
                              (And.intro
                                (show target.MutBorrowLinked D Δ Γ Ω from
                                  hmutbTarget)
                                (show target.SharedBorrowLinked D Δ Γ Ω from
                                  hsharedTarget))))))
          obtain ⟨outs, hlenOut, hgood⟩ := build υs.length (by omega)
          have hallts' : ∀ τ ∈ ts', τ.AllValidLifetimes Γ := by
            intro τ hτ
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
            exact BC.Values.AllValidLifetimes.getElem hal'.2.1 j hj
          have hcompatOut : ∀ k (hk : k < outs.length)
              (hk' : k < ((D.lookup T).fieldTypes n as' ts').length),
              CompatType D outs[k] ((D.lookup T).fieldTypes n as' ts')[k] := by
            intro k hk hk'
            have hkv : k < υs.length := by omega
            obtain ⟨μ, hμ, hμc⟩ :=
              hcompatυs k hkv (by rw [hlenf n]; exact hk')
            rw [← hμ.toBC_eq] at hμc
            have hgood_k := hgood k (by omega) hkv (by omega) hk
            refine ⟨outs[k].toBC, ToBC.total
              (Value.WellFormed.consIndexed _ hgood_k.2.2.2.1), ?_⟩
            have hshapeOut : outs[k].toBC.shape = υs[k].toBC.shape :=
              (hgood_k.1.toBC_shape).symm
            exact BC.Compat.trans
              (BC.Compat.ofShape hgood_k.2.2.2.1.toBC
                (Values.WellFormed.get hwfυs.1 k hkv).toBC hshapeOut)
              (BC.Compat.trans hμc
                ((hfsub n k (by rw [hlenf n]; exact hk')).toCompat hD
                  (BC.TypeDecl.fieldTypes_wellFormed hD
                    (BC.Value.WellFormed.cons_iff.mp hwfτ).1 k
                    (by rw [hlenf n]; exact hk'))))
          refine ⟨.adt T (some n) true as' ts' outs,
            .adt rfl rfl hargs.toSubtype (by omega)
              (fun k hk => (hgood k hk hk (by omega) (by omega)).1)
              (by simp) (by simp),
            .cons rfl (by omega)
              (fun k hk => (hgood k (by omega) (by omega) (by omega)
                (by omega)).2.1) rfl,
            ⟨hal'.1, hallts',
              Values.AllValidLifetimes.of_get (fun k hk =>
                (hgood k (by omega) (by omega) (by omega) hk).2.2.1)⟩,
            ?_, ?_, ?_, ?_⟩
          · refine ⟨⟨hmem, by omega, by omega,
              _, hnn, hn', ?_⟩,
              Values.WellFormed.of_get (fun k hk =>
                (hgood k (by omega) (by omega) (by omega) hk).2.2.2.1),
              (BC.Value.WellFormed.cons_iff.mp hwfT).1⟩
            rintro τf rfl
            exact ⟨by rw [hlenOut, hlenυf, hlenf n], hcompatOut, by simp⟩
          · intro Q vis ℓ α₀ α τ_f τs hr
            cases hr with
            | fieldAdt hv hlookup _ hr =>
                injection hv with _ _ _ _ _ hυ
                subst hυ
                obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
                have hgood_i := hgood _ (by omega) (by omega) (by omega) hi
                rw [← hget] at hr
                exact hgood_i.2.2.2.2.1 hr
            | _ => simp only [reduceCtorEq] at *
          · intro Q ℓ α₀ α τ_p v_c hr
            cases hr with
            | fieldAdt hv hlookup _ hr =>
                injection hv with _ _ _ _ _ hυ
                subst hυ
                obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
                have hgood_i := hgood _ (by omega) (by omega) (by omega) hi
                rw [← hget] at hr
                exact hgood_i.2.2.2.2.2.1 hr
            | _ => simp only [reduceCtorEq] at *
          · intro Q ℓ P α₀ τ₀ α τ hr
            cases hr with
            | fieldAdt hv hlookup _ hr =>
                injection hv with _ _ _ _ _ hυ
                subst hυ
                obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
                have hgood_i := hgood _ (by omega) (by omega) (by omega) hi
                rw [← hget] at hr
                exact hgood_i.2.2.2.2.2.2 hr
            | _ => simp only [reduceCtorEq] at *
      | mutLoanHidden hvv hττ =>
          /- ToBc-MutLoan-Hidden: the loan vanishes from the BC view, so its BC
             image is an arbitrary value and can match this BC shape. Such a
             loan's current lifetime is dead by well-formedness and live by
             `Value.AllValidLifetimes`, both in `Γ`, so this source cannot occur
             here. -/
          subst hvv
          exact (hΓ.not_live_of_dead (hwt.2.1 rfl) hal.2.1).elim
      | cyclicMutLoanHidden hvv hττ =>
          /- ToBc-CyclicMutLoan-Hidden is a second source of every BC shape and,
             unlike the concrete case, cannot be refuted: a cyclic loan's
             lifetime is optional, so it may be dead and valid at once. The BC
             step is absorbed into the loan's own future chain instead. -/
          subst hvv
          exact retargets_of_cyclicMutLoan (hwt.1 rfl) hwt hal hwfT hal'
            (hττ ▸ hsubOrig)
      | _ => simp only [reduceCtorEq, BC.Literal.Val.toType] at *
  | consAdt hv ht hargs hnidx hfieldTypes hlenυ hfields =>
      -- `Subtype-Cons-Adt` *folds* the value: the BC target is the folded ADT,
      -- so the retargeted LLBCα value is the same one with `cons := false` and
      -- its arguments moved to the target arguments. The field values stay
      -- untouched; the `HasType` clause that folding switches on is exactly the
      -- rule's own field premise composed with the fields' conversions.
      rename_i T n as as' ts ts' υbcs τf
      subst hv; subst ht
      subst hfieldTypes
      cases hto with
      | cons hvv hlenbc htos hττ =>
          injection hττ with hT hn hα hτ hυ
          subst hT; subst hn; subst hα; subst hτ; subst hυ
          subst hvv
          rename_i υs
          have hmutLoan :
              Value.MutLoanLinked D Δ Γ (.adt T (some n) true as ts υs) :=
            hwt.mutLoanLinked
          obtain ⟨⟨hmem, hlenαs, hlenτs, nn, hnn, hnnlt, hmatch⟩, hwfυs⟩ := hwt
          obtain rfl : n = nn := Option.some.inj hnn
          have hn' := hnnlt
          have hreadConv : ∀ {Q : PathElems} {r : Value},
              Read (.adt T (some n) false as' ts' υs) Q r →
              Read (.adt T (some n) true as ts υs) Q r ∨
                r = .adt T (some n) false as' ts' υs := by
            intro Q r hr
            cases hr with
            | base hP hv => exact Or.inr hv
            | fieldAdt hv hlookup hP hinner =>
                injection hv with _ _ _ _ _ hυ
                subst hυ
                exact Or.inl (.fieldAdt rfl hlookup hP hinner)
            | _ => simp only [reduceCtorEq] at *
          have hallts' : ∀ τ ∈ ts', τ.AllValidLifetimes Γ := by
            intro τ hτ
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
            exact BC.Values.AllValidLifetimes.getElem hal'.2 j hj
          have hhas : ∀ k (hk : k < υs.length)
              (hk' : k < ((D.lookup T).fieldTypes n as' ts').length),
              HasType D Δ Γ υs[k] ((D.lookup T).fieldTypes n as' ts')[k] :=
            fun k hk hk' => ⟨υbcs[k]'(by omega), htos k hk,
              (hfields k (by omega)).toSubtype⟩
          obtain ⟨_, hlenα', hlenτ'⟩ := hargs.toSubtype.adt_arity
          refine ⟨.adt T (some n) false as' ts' υs,
            .adt rfl rfl hargs.toSubtype rfl (fun k _ => .refl rfl)
              (fun m _ hm => by
                injection hm with hm; subst hm
                exact ⟨hn', fun τf hτf k hk hk' => by
                  subst hτf
                  exact hhas k hk hk'⟩) (by simp),
            .adt rfl rfl,
            ⟨hal'.1, hallts', hal.2.2⟩, ?_, ?_, ?_, ?_⟩
          · refine ⟨⟨hmem, by omega, by omega,
              _, hnn, hn', ?_⟩,
              hwfυs.1, hwfT⟩
            rintro τf rfl
            refine ⟨by omega, fun k hk hk' => ?_,
              fun _ k hk hk' => hhas k hk hk'⟩
            exact ⟨υbcs[k]'(by omega), htos k hk,
              ((hfields k (by omega)).toSubtype.toCompat hD
                ((htos k (by omega)).toBC_eq ▸
                  (Values.WellFormed.get hwfυs.1 k (by omega)).toBC))⟩
          · intro Q vis ℓ α₀ α τ_f τs hr
            rcases hreadConv hr with hr' | hr'
            · exact hmutLoan hr'
            · exact absurd hr' (by simp)
          · intro Q ℓ α_b₀ α_b τ_p v_c hr
            rcases hreadConv hr with hr' | hr'
            · exact hmutb hr'
            · exact absurd hr' (by simp)
          · intro Q ℓ P α₀ τ₀ α τ hr
            rcases hreadConv hr with hr' | hr'
            · exact hshared hr'
            · exact absurd hr' (by simp)
      | mutLoanHidden hvv hττ =>
          /- ToBc-MutLoan-Hidden: the loan vanishes from the BC view, so its BC
             image is an arbitrary value and can match this BC shape. Such a
             loan's current lifetime is dead by well-formedness and live by
             `Value.AllValidLifetimes`, both in `Γ`, so this source cannot occur
             here. -/
          subst hvv
          exact (hΓ.not_live_of_dead (hwt.2.1 rfl) hal.2.1).elim
      | cyclicMutLoanHidden hvv hττ =>
          /- ToBc-CyclicMutLoan-Hidden is a second source of every BC shape and,
             unlike the concrete case, cannot be refuted: a cyclic loan's
             lifetime is optional, so it may be dead and valid at once. The BC
             step is absorbed into the loan's own future chain instead. -/
          subst hvv
          exact retargets_of_cyclicMutLoan (hwt.1 rfl) hwt hal hwfT hal'
            (hττ ▸ hsubOrig)
      | _ => simp only [reduceCtorEq, BC.Literal.Val.toType] at *
  | adtStruct hv ht hone hargs hfieldTypes hlenυ hfields =>
      /- `Subtype-Adt-Struct` *unfolds* the value: the retargeted value switches
         to `cons := true` and its fields are retargeted to `ῡ`, the BC subtyping
         fed to each recursive call being the composite
           υs[k].toBC = σ_k ⊑ (𝒟[T].fieldTypes 0 ᾱ τ̄)[k] ⊑ ῡ_k.
         The first leg is the field's `HasType` derivation (from the value's
         well-formedness), the second the rule's field premise; both start at the
         *source* arguments, so they compose by `Subtype-Trans` and the composite
         is normalised trans-free by `Subtype.toTransFree` before the field
         recursion, which descends at a strict subterm `ῡ_k` of the target
         (rank-primary decrease). -/
      rename_i T as as' ts ts' υbcs τf
      subst hv; subst ht
      subst hfieldTypes
      cases hto with
      | @adt _ _ _ n? vas vts υs hvv hττ =>
          injection hττ with hT hα hτ
          subst hT; subst hα; subst hτ
          subst hvv
          classical
          obtain ⟨⟨hmem, hlenαs, hlenτs, nn, hnn, hnnlt, hmatch⟩, hwfυs⟩ := hwt
          obtain rfl : nn = 0 := by omega
          subst hnn
          have hn' := hnnlt
          obtain ⟨hlenυf, hcompatυs, hhasυs⟩ := hmatch _ rfl
          obtain ⟨_, hlenα', hlenτ'⟩ := hargs.toSubtype.adt_arity
          obtain ⟨hlenαv, hlenτv, hlft, hargsV⟩ := hargs.toSubtype.adt_inv
          have hfsub : ∀ (m : Nat) k
              (hk : k < ((D.lookup T).fieldTypes m as ts).length),
              BC.Subtype D Δ.toBC Γ ((D.lookup T).fieldTypes m as ts)[k]
                (((D.lookup T).fieldTypes m as' ts')[k]'(by
                  simpa only [BC.TypeDecl.fieldTypes,
                    List.length_map] using hk)) :=
            fun m => BC.TypeDecl.fieldTypes_subtype (hD.consistent T)
              (hD.wfVarianceCond T) (hD.wellFormedCtors T)
              (⟨hD, hlenτs.symm, hlenτs.symm.trans hlenτv,
                (BC.Value.WellFormed.adt_iff.mp hwfτ).2,
                (BC.Value.WellFormed.adt_iff.mp
                  (BC.Value.WellFormed.cons_iff.mp hwfT).1).2,
                List.ext_getElem (by simp [hlenτv]) (fun i h₀ h₁ => by
                  simp only [List.length_map] at h₀ h₁
                  simp only [List.getElem_map]
                  exact (hargsV i h₀ (by omega)).toShape)⟩)
              hlenαv
              (fun i hi => hlft i hi (by omega)) hlenτv
              (fun j hj => hargsV j hj (by omega))
          have hlenf : ∀ m : Nat,
              ((D.lookup T).fieldTypes m as ts).length =
                ((D.lookup T).fieldTypes m as' ts').length := by
            intro m; simp [BC.TypeDecl.fieldTypes]
          have hlenυs : υs.length = υbcs.length := by
            rw [hlenυf]; exact hlenυ
          have hfieldSub : ∀ k (hk : k < υs.length),
              ∃ σ, ToBC υs[k] σ ∧
                BC.Subtype D Δ.toBC Γ σ (υbcs[k]'(by omega)) := by
            intro k hk
            obtain ⟨σ, hσ, hσsub⟩ := hhasυs rfl k hk (by omega)
            exact ⟨σ, hσ,
              BC.Subtype.trans hσsub (hfields k (by omega)).toSubtype⟩
          let Good := fun (outs : List Value) (i : Nat)
              (hi : i < υs.length) (hiTarget : i < υbcs.length)
              (hiOut : i < outs.length) =>
            Subtype D Δ Γ
                ((Λ ∪
                    (Value.tuple
                      (υs.take i ++ υs.drop (i + 1))).loanSet) ∪
                  (Value.tuple (outs.take i)).loanSet)
                υs[i] outs[i] ∧
              ToBC outs[i] υbcs[i] ∧
              Value.AllValidLifetimes Γ outs[i] ∧
              Value.WellFormed D Δ Γ outs[i] ∧
              outs[i].MutLoanLinked D Δ Γ ∧
              outs[i].MutBorrowLinked D Δ Γ Ω ∧
              outs[i].SharedBorrowLinked D Δ Γ Ω
          have build : ∀ i (hi : i ≤ υs.length),
              ∃ outs : List Value,
                outs.length = i ∧
                ∀ j (hj : j < i)
                  (hjSource : j < υs.length)
                  (hjTarget : j < υbcs.length)
                  (hjOut : j < outs.length),
                  Good outs j hjSource hjTarget hjOut := by
            intro i hi
            induction i with
            | zero => exact ⟨[], rfl, fun _ hj => by omega⟩
            | succ i ihBuild =>
                have hiSource : i < υs.length := by omega
                have hiTarget : i < υbcs.length := by omega
                obtain ⟨outs, hlenOut, hgood⟩ := ihBuild (by omega)
                have hvalid_i : υs[i].loanSet ⊆
                    (Λ ∪
                        (Value.tuple
                          (υs.take i ++ υs.drop (i + 1))).loanSet) ∪
                      (Value.tuple (outs.take i)).loanSet := by
                  intro ℓ hℓ
                  exact Finset.mem_union.mpr (Or.inl
                    (Finset.mem_union.mpr (Or.inl
                      (hvalid
                        (loanSet_get_subset_tuple υs i hiSource hℓ)))))
                obtain ⟨σ, hσ, hσsub⟩ := hfieldSub i hiSource
                have hσwf : BC.Value.WellFormed D Δ.toBC σ :=
                  hσ.toBC_eq ▸ (Values.WellFormed.get hwfυs.1 i hiSource).toBC
                obtain ⟨target, hsubTarget, htoTarget, halTarget,
                    hwtTarget, hmutlTarget, hmutbTarget,
                    hsharedTarget⟩ :=
                  BC.Subtype.retargetValueAux (rank - 1) sourceRank hD
                    (by
                      have hlt :=
                        BC.Values.getElem_sizeOf_lt υbcs i hiTarget
                      simp only [BC.Value.cons.sizeOf_spec] at hrank
                      omega)
                    (by
                      have hlt := Value.getElem_size_lt υs i hiSource
                      simp only [Value.tuple.sizeOf_spec] at hlt
                      simp only [Value.adt.sizeOf_spec] at hsourceRank
                      omega)
                    hΓ (hσsub.toTransFree hD hσwf)
                    hwf
                    hσ
                    (Values.AllValidLifetimes.get hal.2.2 i hiSource)
                    (Values.WellFormed.get hwfυs.1 i hiSource)
                    (by
                      intro Q ℓ α₀ α τ_p v_c hr
                      exact hmutb
                        (Read.fieldAdt rfl
                          (List.getElem?_eq_getElem hiSource) rfl hr))
                    (by
                      intro Q ℓ P α₀ τ₀ α τ hr
                      exact hshared
                        (Read.fieldAdt rfl
                          (List.getElem?_eq_getElem hiSource) rfl hr))
                    hvalid_i
                    (BC.Values.AllValidLifetimes.getElem hal'.2.2 i hiTarget)
                refine ⟨outs ++ [target], by simp [hlenOut], ?_⟩
                intro j hj hjSource hjTarget hjOut
                by_cases hji : j < i
                · have hold := hgood j hji hjSource hjTarget (by omega)
                  simpa [Good,
                    List.take_append_of_le_length (show j ≤ outs.length by
                      omega),
                    List.getElem_append_left (show j < outs.length by
                      omega)] using hold
                · have hjiEq : j = i := by omega
                  subst j
                  have htakeOut : outs.take i = outs :=
                    (List.take_eq_self_iff outs).mpr (by omega)
                  simp only [Good]
                  simpa [hlenOut, htakeOut,
                    List.take_append_of_le_length
                      (show i ≤ outs.length by omega)] using
                    And.intro hsubTarget
                      (And.intro htoTarget
                        (And.intro halTarget
                          (And.intro hwtTarget
                            (And.intro
                              (show target.MutLoanLinked D Δ Γ from
                                hmutlTarget)
                              (And.intro
                                (show target.MutBorrowLinked D Δ Γ Ω from
                                  hmutbTarget)
                                (show target.SharedBorrowLinked D Δ Γ Ω from
                                  hsharedTarget))))))
          obtain ⟨outs, hlenOut, hgood⟩ := build υs.length (by omega)
          have hallts' : ∀ τ ∈ ts', τ.AllValidLifetimes Γ := by
            intro τ hτ
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
            exact BC.Values.AllValidLifetimes.getElem hal'.2.1 j hj
          have hcompatOut : ∀ k (hk : k < outs.length)
              (hk' : k < ((D.lookup T).fieldTypes 0 as' ts').length),
              CompatType D outs[k] ((D.lookup T).fieldTypes 0 as' ts')[k] := by
            intro k hk hk'
            have hkv : k < υs.length := by omega
            obtain ⟨μ, hμ, hμc⟩ :=
              hcompatυs k hkv (by rw [hlenf 0]; exact hk')
            rw [← hμ.toBC_eq] at hμc
            have hgood_k := hgood k (by omega) hkv (by omega) hk
            refine ⟨outs[k].toBC, ToBC.total
              (Value.WellFormed.consIndexed _ hgood_k.2.2.2.1), ?_⟩
            have hshapeOut : outs[k].toBC.shape = υs[k].toBC.shape :=
              (hgood_k.1.toBC_shape).symm
            exact BC.Compat.trans
              (BC.Compat.ofShape hgood_k.2.2.2.1.toBC
                (Values.WellFormed.get hwfυs.1 k hkv).toBC hshapeOut)
              (BC.Compat.trans hμc
                ((hfsub 0 k (by rw [hlenf 0]; exact hk')).toCompat hD
                  (BC.TypeDecl.fieldTypes_wellFormed hD hwfτ k
                    (by rw [hlenf 0]; exact hk'))))
          refine ⟨.adt T (some 0) true as' ts' outs,
            .adt rfl rfl hargs.toSubtype (by omega)
              (fun k hk => (hgood k hk hk (by omega) (by omega)).1)
              (by simp) (by simp),
            .cons rfl (by omega)
              (fun k hk => (hgood k (by omega) (by omega) (by omega)
                (by omega)).2.1) rfl,
            ⟨hal'.1, hallts',
              Values.AllValidLifetimes.of_get (fun k hk =>
                (hgood k (by omega) (by omega) (by omega) hk).2.2.1)⟩,
            ?_, ?_, ?_, ?_⟩
          · refine ⟨⟨hmem, by omega, by omega,
              0, rfl, hn', ?_⟩,
              Values.WellFormed.of_get (fun k hk =>
                (hgood k (by omega) (by omega) (by omega) hk).2.2.2.1),
              (BC.Value.WellFormed.cons_iff.mp hwfT).1⟩
            rintro τf' rfl
            exact ⟨by rw [hlenOut, hlenυf, hlenf 0], hcompatOut, by simp⟩
          · intro Q vis ℓ α₀ α τ_f τs hr
            cases hr with
            | fieldAdt hv hlookup _ hr =>
                injection hv with _ _ _ _ _ hυ
                subst hυ
                obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
                have hgood_i := hgood _ (by omega) (by omega) (by omega) hi
                rw [← hget] at hr
                exact hgood_i.2.2.2.2.1 hr
            | _ => simp only [reduceCtorEq] at *
          · intro Q ℓ α₀ α τ_p v_c hr
            cases hr with
            | fieldAdt hv hlookup _ hr =>
                injection hv with _ _ _ _ _ hυ
                subst hυ
                obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
                have hgood_i := hgood _ (by omega) (by omega) (by omega) hi
                rw [← hget] at hr
                exact hgood_i.2.2.2.2.2.1 hr
            | _ => simp only [reduceCtorEq] at *
          · intro Q ℓ P α₀ τ₀ α τ hr
            cases hr with
            | fieldAdt hv hlookup _ hr =>
                injection hv with _ _ _ _ _ hυ
                subst hυ
                obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
                have hgood_i := hgood _ (by omega) (by omega) (by omega) hi
                rw [← hget] at hr
                exact hgood_i.2.2.2.2.2.2 hr
            | _ => simp only [reduceCtorEq] at *
      | mutLoanHidden hvv hττ =>
          /- ToBc-MutLoan-Hidden: the loan vanishes from the BC view, so its BC
             image is an arbitrary value and can match this BC shape. Such a
             loan's current lifetime is dead by well-formedness and live by
             `Value.AllValidLifetimes`, both in `Γ`, so this source cannot occur
             here. -/
          subst hvv
          exact (hΓ.not_live_of_dead (hwt.2.1 rfl) hal.2.1).elim
      | cyclicMutLoanHidden hvv hττ =>
          /- ToBc-CyclicMutLoan-Hidden is a second source of every BC shape and,
             unlike the concrete case, cannot be refuted: a cyclic loan's
             lifetime is optional, so it may be dead and valid at once. The BC
             step is absorbed into the loan's own future chain instead. -/
          subst hvv
          exact retargets_of_cyclicMutLoan (hwt.1 rfl) hwt hal hwfT hal'
            (hττ ▸ hsubOrig)
      | _ => simp only [reduceCtorEq, BC.Literal.Val.toType] at *
termination_by (rank, sourceRank)
decreasing_by
  all_goals
    first
      | exact Prod.Lex.left _ _ (Nat.sub_one_lt_of_lt hrank)
      | exact Prod.Lex.right _ (Nat.sub_one_lt_of_lt hsourceRank)

theorem BC.Subtype.retargetValue {Δ : TyVarCtx}
    {Γ : LftCtx} {τ τ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ) (hsub : BC.Subtype D Δ.toBC Γ τ τ') :
    ∀ {Ω : Env} {Λ : Finset LoanId} {v : Value},
      Env.WellFormedAndLive D Δ Γ Ω →
      ToBC v τ →
      Value.AllValidLifetimes Γ v →
      Value.WellFormed D Δ Γ v →
      v.MutBorrowLinked D Δ Γ Ω →
      v.SharedBorrowLinked D Δ Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Value.AllValidLifetimes Γ τ' →
      D.WellFormed →
      Value.Retargets D Δ Γ Ω Λ v τ' := by
  intro Ω Λ v hwf hto hal hwt hmutb hshared hvalid hal' hD
  have hwfτ : BC.Value.WellFormed D Δ.toBC τ := hto.toBC_eq ▸ hwt.toBC
  exact BC.Subtype.retargetValueAux (sizeOf τ' + 1) (sizeOf v + 1) hD
    (Nat.lt_succ_self _) (Nat.lt_succ_self _) hΓ (hsub.toTransFree hD hwfτ)
    hwf hto hal hwt hmutb hshared
    hvalid hal'

end BorrowCheck.LLBCA

end
