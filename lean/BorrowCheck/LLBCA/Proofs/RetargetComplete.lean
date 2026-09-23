/-
  BorrowCheck.LLBCA.Proofs.RetargetComplete — completeness of LLBCα value
  retargeting along BC subtyping.

  `BC.Subtype.retargetValue` shows that whenever `v.toBC = τ` and `τ ⊑ τ'` in BC,
  the LLBCα value `v` can be retargeted to a `v'` with `Value.Retargets … v τ'`.

  The core `retargetValueAux` recurses on the enriched *trans-free* relation
  `BC.SubtypeTF` obtained from the incoming `BC.Subtype` by the proved
  `Subtype.toTransFree` in `BC/Proofs/TransFree.lean`.
  Dropping `Subtype-Trans` removes the case whose unbounded
  intermediate type sank every value/type-size measure, so termination reverts
  to the pre-`b9fde8b` lexicographic measure `(sizeOf targetTy, sizeOf v)`:
  target-shrinking rules (`box`, borrows, `…-Right`, ADT fields including
  `Subtype-Adt-Struct`) decrease the target; source-shrinking rules
  (`Subtype-*Loan-Dead-Left`) keep the target and decrease the value. At
  `Subtype-Adt-Struct` the field is retargeted along the composite
  `σ_k ⊑ 𝒟[T].fieldTypes 0 ᾱ τ̄ [k] ⊑ ῡ_k` (field `HasType` ∘ rule premise),
  normalised trans-free by `Subtype.toTransFree`, landing at the strict subterm
  `ῡ_k` of the target. The folded structural comparison instead retypes unchanged
  runtime fields, using the unique-constructor premise to identify tag zero;
  it does not recurse on expanded declaration fields.
-/
module

public import BorrowCheck.BC.Proofs.Variance
public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.LLBCA.Proofs.Retarget
public import BorrowCheck.LLBCA.Proofs.Sim.Core.TypeInversion
public import BorrowCheck.LLBCA.Proofs.Typing.WellFormedSubtype

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private structure Value.RetargetResult (Δ : TyVarCtx)
    (Γ : LftCtx) (Α : BC.LftSet) (Ω : Env) (allowDead : Bool)
    (Λ : Finset LoanId) (source : Value) (targetTy : BC.Value) where
  target : Value
  sub : Subtype D Δ Γ Α Λ source target
  toBC : (target.toBC = targetTy)
  allLive : Value.AllValidLifetimes Γ target
  wellFormed : Value.WellFormed D Δ Γ Α target allowDead
  mutBorrowLinked : target.MutBorrowLinked D Δ Γ Ω
  sharedBorrowLinked : target.SharedBorrowLinked D Δ Γ Ω

private theorem Value.RetargetResult.toRetargets {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Ω : Env} {Λ : Finset LoanId}
    {source : Value} {targetTy : BC.Value} {allowDead : Bool}
    (h : Value.RetargetResult Δ Γ Α Ω allowDead Λ source targetTy) :
    Value.Retargets D Δ Γ Α Ω Λ source targetTy allowDead :=
  ⟨h.target, h.sub, h.toBC, h.allLive, h.wellFormed,
    h.wellFormed.mutLoanLinked, h.mutBorrowLinked,
    h.sharedBorrowLinked⟩

private theorem subtypeSequence.append_one {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {τ_f τ' : BC.Value} {τs : List BC.Value}
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    (hsub : BC.Subtype D Δ.toBC Γ Α (latestFuture τ_f τs) τ') :
    subtypeSequence D Δ Γ Α τ_f (τs ++ [τ']) := by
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
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      Value.WellFormed D Δ Γ Α vs[i] allowDead) :
    Values.WellFormed D Δ Γ Α vs allowDead := by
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
    {Α : BC.LftSet} {allowDead : Bool}
    {Ω : Env} {Λ : Finset LoanId} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {τ_f targetTy : BC.Value} {τs : List BC.Value}
    (hdead : BC.LftDead Γ α)
    (hwt : Value.WellFormed D Δ Γ Α (.cyclicMutLoan vis ℓ α τ_f τs) allowDead)
    (hal : Value.AllValidLifetimes Γ (.cyclicMutLoan vis ℓ α τ_f τs))
    (hwfT : BC.Value.WellFormed D Δ.toBC targetTy)
    (halT : BC.Value.AllValidLifetimes Γ targetTy)
    (hsub : BC.Subtype D Δ.toBC Γ Α (latestFuture τ_f τs) targetTy) :
    Value.Retargets D Δ Γ Α Ω Λ (.cyclicMutLoan vis ℓ α τ_f τs) targetTy allowDead := by
  have hseq : subtypeSequence D Δ Γ Α τ_f (τs ++ [targetTy]) :=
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
      Value.WellFormed D Δ Γ Α (.cyclicMutLoan false ℓ α τ_f (τs ++ [targetTy]))
        allowDead :=
    ⟨fun _ => hdead, hseq, hwt.2.2.1, hwfAll⟩
  refine ⟨.cyclicMutLoan false ℓ α τ_f (τs ++ [targetTy]),
    .cyclicMutLoan rfl rfl (BC.LftLe.refl rfl) ⟨[targetTy], rfl⟩ hseq
      (fun _ => hdead),
    (by simp [Value.toBC, latestFuture_append, latestFuture]),
    ⟨hal.1, hal.2.1, hallAll⟩, hwt_out, hwt_out.mutLoanLinked, ?_, ?_⟩
  · intro Q k α₀ α' τ_p v_c hr
    cases hr with
    | base => simp_all
    | var => simp_all
    | derefBox => simp_all
    | derefMutBorrow => simp_all
    | deadMutBorrow => simp_all
    | deadShrBorrow => simp_all
    | cyclicMutBorrow => simp_all
    | virtualMutLoan => simp_all
    | fakeMutLoan => simp_all
    | bot => simp_all
    | shrLoan => simp_all
    | fieldTuple => simp_all
    | fieldAdt => simp_all
  · intro Q k P α₀ τ₀ α' τ hr
    cases hr with
    | base => simp_all
    | var => simp_all
    | derefBox => simp_all
    | derefMutBorrow => simp_all
    | deadMutBorrow => simp_all
    | deadShrBorrow => simp_all
    | cyclicMutBorrow => simp_all
    | virtualMutLoan => simp_all
    | fakeMutLoan => simp_all
    | bot => simp_all
    | shrLoan => simp_all
    | fieldTuple => simp_all
    | fieldAdt => simp_all

/-- The hidden-loan alternatives of the `ToBC` inversions: a hidden *concrete*
    mutable loan is refuted, a hidden *cyclic* one is re-hidden. -/
private theorem retargets_of_hidden {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool}
    {Ω : Env} {Λ : Finset LoanId} {v : Value} {τ targetTy : BC.Value}
    (hwt : Value.WellFormed D Δ Γ Α v allowDead)
    (hal : Value.AllValidLifetimes Γ v)
    (hwfT : BC.Value.WellFormed D Δ.toBC targetTy)
    (halT : BC.Value.AllValidLifetimes Γ targetTy)
    (hsub : BC.Subtype D Δ.toBC Γ Α τ targetTy)
    (h : v.HiddenMutLoan τ ∨ v.HiddenCyclicMutLoan τ) :
    Value.Retargets D Δ Γ Α Ω Λ v targetTy allowDead := by
  rcases h with hhid | hcyc
  · exact (hhid.absurd hwt hal).elim
  · obtain ⟨ℓ, α, τ_f, τs, rfl, rfl⟩ := hcyc
    exact retargets_of_cyclicMutLoan (hwt.1 rfl) hwt hal hwfT halT hsub

/- Core folded-header variance inversion is false after metadata-erasing
   unfold/refold. Constructor cases below use pointwise annotation Compat
   and the target's structural WF, not a folded-header ordering. -/
set_option maxHeartbeats 1000000 in
private theorem BC.Subtype.retargetValueAux {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {τ targetTy : BC.Value}
    {Ω : Env} {Λ : Finset LoanId} {v : Value}
    (rank sourceRank : Nat)
    (hD : D.WellFormed)
    (hrank : sizeOf targetTy < rank)
    (hsourceRank : sizeOf v < sourceRank)
    (hsub : BC.SubtypeTF D Δ.toBC Γ Α τ targetTy)
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hto : (v.toBC = τ))
    (hal : Value.AllValidLifetimes Γ v)
    (hwt : Value.WellFormed D Δ Γ Α v allowDead)
    (hmutb : v.MutBorrowLinked D Δ Γ Ω)
    (hshared : v.SharedBorrowLinked D Δ Γ Ω)
    (hvalid : v.loanSet ⊆ Λ)
    (hal' : BC.Value.AllValidLifetimes Γ targetTy) :
    Value.Retargets D Δ Γ Α Ω Λ v targetTy allowDead := by
  /- Both BC types are well formed: the source because it is the conversion of
     the well-formed value, the target because subtyping preserves it. -/
  have hwfτ : BC.Value.WellFormed D Δ.toBC τ := hto ▸ hwt.toBC
  have hwfT : BC.Value.WellFormed D Δ.toBC targetTy :=
    (BC.Subtype.wellFormed_compat hD hsub.toSubtype).1.mp hwfτ
  have hsubOrig : BC.Subtype D Δ.toBC Γ Α τ targetTy := hsub.toSubtype
  /- The three hidden-loan alternatives carried by every `ToBC` inversion.

     A hidden *concrete* mutable loan is refuted and a hidden *cyclic* one is
     re-hidden, exactly as `retargets_of_hidden` does. A hidden *shared* loan is
     neither: `toBC`'s hidden-SL case erases the wrapper, so BC sees only the
     payload — a strict subterm converting to the very same source type. It is
     retargeted recursively and the loan is then put back, still hidden and at
     the same lifetime, which `Subtype-SharedLoan` allows because the source's
     own subsumption justification is unchanged. This is stated before
     `cases hsub` so that each branch specialises `τ` to its own BC head. -/
  have hiddenRetarget :
      (v.HiddenMutLoan τ ∨ v.HiddenCyclicMutLoan τ ∨ v.HiddenShrLoan τ) →
      Value.Retargets D Δ Γ Α Ω Λ v targetTy allowDead := by
    rintro (hhid | hcyc | hshr)
    · exact (hhid.absurd hwt hal).elim
    · exact retargets_of_hidden hwt hal hwfT hal' hsubOrig (Or.inr hcyc)
    · obtain ⟨ℓ, β, w, rfl, htoInner⟩ := hshr
      have hwtInner : w.WellFormed D Δ Γ Α allowDead := hwt.2
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
        hmutl_t, hmutb_t, hshared_t⟩ :=
        BC.Subtype.retargetValueAux rank (sourceRank - 1) hD (by simp_all)
          (by simp_all; omega)
          hsub
          (Λ := insert ℓ Λ)
          hwf htoInner hal.2 hwtInner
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
      have hjust : BC.LftDead Γ β ∨ ∃ γ ∈ Α, BC.LftLe Γ β γ :=
        (hwt.1 rfl).imp And.right (fun ⟨γ, hγ, hle, _⟩ => ⟨γ, hγ, hle⟩)
      have hwt_out : Value.WellFormed D Δ Γ Α (.shrLoan false ℓ β target) allowDead :=
        ⟨fun _ => hwt.1 rfl, hwt_t⟩
      exact ⟨.shrLoan false ℓ β target,
        .shrLoan rfl rfl (BC.LftLe.refl rfl) (fun _ => hjust) hsub_t,
        (by simpa only [Value.toBC] using hto_t), ⟨hal.1, hal_t⟩,
        hwt_out, hwt_out.mutLoanLinked, (by
          intro Q k α₀ α τ_p v_c hr
          cases hr with
          | shrLoan hv _ hr =>
              injection hv with _ _ _ hv
              subst hv
              exact hmutb_t hr
          | _ => simp only [reduceCtorEq] at *), (by
          intro Q k P α₀ τ₀ α τ hr
          cases hr with
          | shrLoan hv _ hr =>
              injection hv with _ _ _ hv
              subst hv
              exact hshared_t hr
          | _ => simp only [reduceCtorEq] at *)⟩
  cases hsub with
  | refl heq =>
      subst heq
      exact ⟨v, .refl rfl, hto, hal, hwt,
        hwt.mutLoanLinked, hmutb, hshared⟩
  | box hv ht hinner =>
      subst hv
      subst ht
      refine (toBC_box_inv hto).elim (fun hgood => ?_) (fun hrest =>
        hiddenRetarget hrest)
      obtain ⟨v_inner, rfl, hto_inner⟩ := hgood
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
        hmutl_t, hmutb_t, hshared_t⟩ :=
        BC.Subtype.retargetValueAux (rank - 1) sourceRank hD (by simp_all; omega) (by simp_all; omega)
        hinner
        hwf hto_inner hal hwt
        (by
          intro Q ℓ α₀ α τ_p v_c hr
          exact hmutb (Read.derefBox rfl rfl hr))
        (by
          intro Q ℓ P α₀ τ₀ α τ hr
          exact hshared (Read.derefBox rfl rfl hr))
        hvalid hal'
      exact ⟨.box target, .box rfl rfl hsub_t,
        (by simp only [Value.toBC, hto_t]), hal_t, hwt_t,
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
        hiddenRetarget hrest)
      obtain ⟨vs, rfl, hlenTo, htos⟩ := hgood
      classical
      let Good := fun (outs : List Value) (i : Nat)
          (hi : i < vs.length) (hiTarget : i < targetTypes.length)
          (hiOut : i < outs.length) =>
        Subtype D Δ Γ Α
            ((Λ ∪
                (Value.tuple
                  (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
              (Value.tuple (outs.take i)).loanSet)
            vs[i] outs[i] ∧
          (outs[i].toBC = targetTypes[i]) ∧
          Value.AllValidLifetimes Γ outs[i] ∧
          Value.WellFormed D Δ Γ Α outs[i] allowDead ∧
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
                (hcomponents i (by omega))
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
        (by
          simp only [Value.toBC]
          exact congrArg BC.Value.tuple
            (Values.toBC_map_eq hlenTarget (fun i hi =>
              (hgood i (by omega) (by omega) (by omega) hi).2.1))),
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
        hiddenRetarget hrest)
      obtain ⟨ℓ, v_inner, rfl, hto_inner⟩ := hgood
      have hvalid_inner : v_inner.loanSet ⊆ insert ℓ Λ := by
        intro k hk
        exact Finset.mem_insert.mpr (Or.inr
          (hvalid (by simp [Value.loanSet_shrLoan, hk])))
      /- The source loan is visible, so its payload's index is `insert α Α`,
         while `Subtype-SharedLoan`'s premise runs at the *target*'s
         `insert β Α`. `hle : α ≤ β` is exactly what moves it. -/
      have hwt_inner : v_inner.WellFormed D Δ Γ (insert _ Α) allowDead :=
        hwt.2.relax_alpha (fun γ hγ => by
          rcases Finset.mem_insert.mp hγ with rfl | hγ
          · exact ⟨_, Finset.mem_insert_self _ _, hle⟩
          · exact ⟨γ, Finset.mem_insert_of_mem hγ, BC.LftLe.refl rfl⟩)
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
        hmutl_t, hmutb_t, hshared_t⟩ :=
        BC.Subtype.retargetValueAux (rank - 1) sourceRank hD (by simp_all; omega) (by simp_all; omega)
        hinner
        (Λ := insert ℓ Λ)
          hwf
          hto_inner hal.2 hwt_inner
          (by
            intro Q k α₀ α τ_p v_c hr
            exact hmutb (Read.shrLoan rfl rfl hr))
          (by
            intro Q k P α₀ τ₀ α τ hr
            exact hshared (Read.shrLoan rfl rfl hr))
          hvalid_inner hal'.2
      have hsub_out : Subtype D Δ Γ Α Λ
          (.shrLoan true ℓ _ v_inner) (.shrLoan true ℓ _ target) :=
        .shrLoan rfl rfl hle (by simp) hsub_t
      have hwt_out : Value.WellFormed D Δ Γ Α (.shrLoan true ℓ _ target) allowDead :=
        ⟨by simp, hwt_t⟩
      exact ⟨.shrLoan true ℓ _ target, hsub_out,
        (by simp only [Value.toBC, hto_t]), ⟨hal'.1, hal_t⟩, hwt_out,
        hwt_out.mutLoanLinked, (by
          intro Q k α₀ α τ_p v_c hr
          cases hr with
          | shrLoan hv _ hr =>
              injection hv with _ _ _ hv
              subst hv
              exact hmutb_t hr
          | _ => simp only [reduceCtorEq] at *), (by
          intro Q k P α₀ τ₀ α τ hr
          cases hr with
          | shrLoan hv _ hr =>
              injection hv with _ _ _ hv
              subst hv
              exact hshared_t hr
          | _ => simp only [reduceCtorEq] at *)⟩
  | shrLoanSubsumed hv ht hmem hle hinner =>
      rename_i α β τ τ'
      subst hv
      subst ht
      refine (toBC_shrLoan_inv hto).elim (fun hgood => ?_) (fun hrest =>
        hiddenRetarget hrest)
      obtain ⟨ℓ, v_inner, rfl, hto_inner⟩ := hgood
      /- BC *drops* the subsumed loan, but LLBCα cannot: the loan is a real
         value with a real identifier. It is *hidden* instead, which
         `toBC`'s hidden-SL case erases from the BC view, and
         `Subtype-SharedLoan`'s side condition at `vis' = false` is exactly the
         subsumption `β ∈ Α`, `α ≤ β` that the BC rule already supplies. The
         payload's index moves from the source's `insert α Α` down to `Α` for
         the same reason. -/
      have hwt_inner : v_inner.WellFormed D Δ Γ Α allowDead :=
        hwt.2.change_alpha (fun γ hγ => by
          rcases Finset.mem_insert.mp hγ with rfl | hγ
          · exact Or.inr ⟨β, hmem, hle⟩
          · exact Or.inr ⟨γ, hγ, BC.LftLe.refl rfl⟩)
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
        hmutl_t, hmutb_t, hshared_t⟩ :=
        BC.Subtype.retargetValueAux rank (sourceRank - 1) hD (by simp_all)
          (by simp_all; omega)
          hinner
          (Λ := insert ℓ Λ)
          hwf hto_inner hal.2 hwt_inner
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
      /- Hiding needs a **live** justifier. `β ∈ Α` need not be live — a dead
         *visible* shared loan is legal and grows `Α` — and `α ≤ β` then makes
         `α` dead too. In that case the loan is dropped outright with
         `Subtype-SharedLoan-Dead-Left`, which has exactly the same BC image;
         otherwise `α` is live, `β` with it, and hiding is justified. -/
      by_cases hdeadα : BC.LftDead Γ α
      · exact ⟨target, .shrLoanDeadLeft rfl hdeadα hsub_t, hto_t, hal_t,
          hwt_t, hmutl_t, hmutb_t, hshared_t⟩
      have hjust : ∃ γ ∈ Α, BC.LftLe Γ α γ ∧ ¬ BC.LftDead Γ γ :=
        (hiddenJustifyLive ⟨β, hmem, hle⟩).elim
          (fun hd => absurd hd hdeadα) id
      have hwt_out :
          Value.WellFormed D Δ Γ Α (.shrLoan false ℓ α target) allowDead :=
        ⟨fun _ => Or.inr hjust, hwt_t⟩
      exact ⟨.shrLoan false ℓ α target,
        .shrLoan rfl rfl (BC.LftLe.refl rfl)
          (fun _ => Or.inr ⟨β, hmem, hle⟩) hsub_t,
        (by simpa only [Value.toBC] using hto_t), ⟨hal.1, hal_t⟩,
        hwt_out, hwt_out.mutLoanLinked, (by
          intro Q k α₀ α' τ_p v_c hr
          cases hr with
          | shrLoan hv _ hr =>
              injection hv with _ _ _ hv
              subst hv
              exact hmutb_t hr
          | _ => simp only [reduceCtorEq] at *), (by
          intro Q k P α₀ τ₀ α' τ hr
          cases hr with
          | shrLoan hv _ hr =>
              injection hv with _ _ _ hv
              subst hv
              exact hshared_t hr
          | _ => simp only [reduceCtorEq] at *)⟩
  | shrBorrow hv ht hle hinner =>
      rename_i α β τ τ'
      subst hv
      subst ht
      rcases toBC_shrBorrow_inv hto with
        ⟨ℓ, P, α₀, τ₀, rfl⟩ | ⟨v_inner, rfl⟩ | hhidden
      · have hsub_out : Subtype D Δ Γ Α Λ
          (.shrBorrow ℓ P α₀ τ₀ α τ)
          (.shrBorrow ℓ P α₀ τ₀ β τ') :=
          .shrBorrow rfl rfl hle hinner
        have hwt_out : Value.WellFormed D Δ Γ Α
            (.shrBorrow ℓ P α₀ τ₀ β τ') allowDead :=
          hwt.subtype hD hsub_out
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
          (by simp only [Value.toBC]),
          ⟨hal.1, hal.2.1, hal'.1, hal'.2⟩, hwt_out,
          hwt_out.mutLoanLinked, (by
            intro Q k α₀ α τ_p v_c hr
            cases hr with
            | base => simp_all
            | var => simp_all
            | derefBox => simp_all
            | derefMutBorrow => simp_all
            | deadMutBorrow => simp_all
            | deadShrBorrow => simp_all
            | cyclicMutBorrow => simp_all
            | virtualMutLoan => simp_all
            | fakeMutLoan => simp_all
            | bot => simp_all
            | shrLoan => simp_all
            | fieldTuple => simp_all
            | fieldAdt => simp_all), hshared_out⟩
      · cases v_inner with
        | none =>
            have hsub_out : Subtype D Δ Γ Α Λ
                (.deadShrBorrow α τ none)
                (.deadShrBorrow β τ' none) :=
              .deadShrBorrow rfl rfl hle hinner
            have hwt_out : Value.WellFormed D Δ Γ Α
                (.deadShrBorrow β τ' none) allowDead :=
              hwt.subtype hD hsub_out
            exact ⟨.deadShrBorrow β τ' none, hsub_out,
              (by simp only [Value.toBC]),
              ⟨hal'.1, hal'.2⟩, hwt_out,
              hwt_out.mutLoanLinked, (by
                intro Q k α₀ α τ_p v_c hr
                cases hr with
                | base => simp_all
                | var => simp_all
                | derefBox => simp_all
                | derefMutBorrow => simp_all
                | deadMutBorrow => simp_all
                | deadShrBorrow => simp_all
                | cyclicMutBorrow => simp_all
                | virtualMutLoan => simp_all
                | fakeMutLoan => simp_all
                | bot => simp_all
                | shrLoan => simp_all
                | fieldTuple => simp_all
                | fieldAdt => simp_all), (by
                intro Q k P α₀ τ₀ α τ hr
                cases hr with
                | base => simp_all
                | var => simp_all
                | derefBox => simp_all
                | derefMutBorrow => simp_all
                | deadMutBorrow => simp_all
                | deadShrBorrow => simp_all
                | cyclicMutBorrow => simp_all
                | virtualMutLoan => simp_all
                | fakeMutLoan => simp_all
                | bot => simp_all
                | shrLoan => simp_all
                | fieldTuple => simp_all
                | fieldAdt => simp_all)⟩
        | some w =>
            have hsub_out : Subtype D Δ Γ Α Λ
                (.deadShrBorrow α τ (some w))
                (.deadShrBorrow β τ' (some w)) :=
              .deadShrBorrow rfl rfl hle hinner
            have hwt_outT := hwt.subtype hD hsub_out
            have hwt_out : Value.WellFormed D Δ Γ Α
                (.deadShrBorrow β τ' (some w)) allowDead :=
              ⟨hwt_outT.1, hwt_outT.2.1, hwt_outT.2.2.1, hwt.2.2.2.1,
                hwt_outT.2.2.2.2⟩
            exact ⟨.deadShrBorrow β τ' (some w), hsub_out,
              (by simp only [Value.toBC]),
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
      · exact hiddenRetarget hhidden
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
            hcurrent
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
        have hsub_out : Subtype D Δ Γ Α Λ
            (.mutBorrow ℓ α₀ α τ_p v_cur)
            (.mutBorrow ℓ α₀ β τ'_p target) :=
          .mutBorrow rfl rfl hle hpromise.toSubtype hsub_t
        have hwt_outT := hwt.subtype hD hsub_out
        have hwt_out : Value.WellFormed D Δ Γ Α
            (.mutBorrow ℓ α₀ β τ'_p target) allowDead :=
          ⟨hwt_outT.1, hwt_outT.2.1, hwt_t, hwt_outT.2.2.2⟩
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
          (by simp only [Value.toBC, hto_t]),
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
            have hsub_out : Subtype D Δ Γ Α Λ
                (.deadMutBorrow α τ_p τ_c none)
                (.deadMutBorrow β τ'_p τ'_c none) :=
              .deadMutBorrow rfl rfl hle hpromise.toSubtype hcurrent.toSubtype
            have hwt_out : Value.WellFormed D Δ Γ Α
                (.deadMutBorrow β τ'_p τ'_c none) allowDead :=
              hwt.subtype hD hsub_out
            exact ⟨.deadMutBorrow β τ'_p τ'_c none, hsub_out,
              (by simp only [Value.toBC]),
              ⟨hal'.1, hal'.2.1, hal'.2.2⟩, hwt_out,
              hwt_out.mutLoanLinked, (by
                intro Q k α₀ α τ_p v_c hr
                cases hr with
                | base => simp_all
                | var => simp_all
                | derefBox => simp_all
                | derefMutBorrow => simp_all
                | deadMutBorrow => simp_all
                | deadShrBorrow => simp_all
                | cyclicMutBorrow => simp_all
                | virtualMutLoan => simp_all
                | fakeMutLoan => simp_all
                | bot => simp_all
                | shrLoan => simp_all
                | fieldTuple => simp_all
                | fieldAdt => simp_all), (by
                intro Q k P α₀ τ₀ α τ hr
                cases hr with
                | base => simp_all
                | var => simp_all
                | derefBox => simp_all
                | derefMutBorrow => simp_all
                | deadMutBorrow => simp_all
                | deadShrBorrow => simp_all
                | cyclicMutBorrow => simp_all
                | virtualMutLoan => simp_all
                | fakeMutLoan => simp_all
                | bot => simp_all
                | shrLoan => simp_all
                | fieldTuple => simp_all
                | fieldAdt => simp_all)⟩
        | some w =>
            have hsub_out : Subtype D Δ Γ Α Λ
                (.deadMutBorrow α τ_p τ_c (some w))
                (.deadMutBorrow β τ'_p τ'_c (some w)) :=
              .deadMutBorrow rfl rfl hle hpromise.toSubtype hcurrent.toSubtype
            have hwt_outT := hwt.subtype hD hsub_out
            have hwt_out : Value.WellFormed D Δ Γ Α
                (.deadMutBorrow β τ'_p τ'_c (some w)) allowDead :=
              ⟨hwt_outT.1, hwt_outT.2.1, hwt_outT.2.2.1, hwt_outT.2.2.2.1,
                hwt.2.2.2.2.1, hwt_outT.2.2.2.2.2.1, hwt_outT.2.2.2.2.2.2⟩
            exact ⟨.deadMutBorrow β τ'_p τ'_c (some w), hsub_out,
              (by simp only [Value.toBC]),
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
        have hsub_out : Subtype D Δ Γ Α Λ
            (.cyclicMutBorrow ℓ α τ_p τ_c v_c)
            (.cyclicMutBorrow ℓ β τ'_p τ'_c v_c) :=
          .cyclicMutBorrow rfl rfl hle hpromise.toSubtype hcurrent.toSubtype
        have hwt_outT := hwt.subtype hD hsub_out
        have hwt_out : Value.WellFormed D Δ Γ Α
            (.cyclicMutBorrow ℓ β τ'_p τ'_c v_c) allowDead :=
          ⟨hwt_outT.1, hwt_outT.2.1, hwt_outT.2.2.1, hwt.2.2.2.1,
            hwt_outT.2.2.2.2.1, hwt_outT.2.2.2.2.2⟩
        exact ⟨.cyclicMutBorrow ℓ β τ'_p τ'_c v_c, hsub_out,
          (by simp only [Value.toBC]),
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
      · exact hiddenRetarget hhidden
  | bot hv ht hforget hc =>
      subst hv
      subst ht
      rename_i τ_b
      have hforget' := Forgettable.of_toBC hD hwt hto hforget
      have hcompat : CompatType D v τ_b := by
        simpa only [CompatType, hto] using BC.Compat.symm hc
      have hsub_out : Subtype D Δ Γ Α Λ v (.bot (some v) _) :=
        .bot rfl rfl (.refl rfl) hforget' hcompat
      have hwt_out : Value.WellFormed D Δ Γ Α (.bot (some v) _) allowDead :=
        ⟨hforget', hcompat, hwt, BC.Value.WellFormed.bot_iff.mp hwfT⟩
      exact ⟨.bot (some v) _, hsub_out, (by simp only [Value.toBC]),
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
              hinner
              hwf hto hal hwt hmutb hshared hvalid hal'.2
          have hsub_out : Subtype D Δ Γ Α Λ v (.fakeMutLoan none target) :=
            .fakeMutLoanRight rfl rfl hsub_t
          have hwt_out : Value.WellFormed D Δ Γ Α
              (.fakeMutLoan none target) allowDead := hwt_t
          exact ⟨.fakeMutLoan none target, hsub_out,
            (by simp only [Value.toBC, hto_t]),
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
          have hsub_out : Subtype D Δ Γ Α Λ v
              (.virtualMutLoan α α v τ' []) :=
            .virtualMutLoanRight rfl rfl hal'.1 (.refl rfl)
              hforget' (by simpa only [hto] using hinner.toSubtype) trivial
          have hwt_out : Value.WellFormed D Δ Γ Α
              (.virtualMutLoan α α v τ' []) allowDead :=
            ⟨hwt, .refl rfl, (by simpa only [HasType, hto] using hinner.toSubtype), trivial,
              hforget'.change_alpha (fun _ _ => Or.inl rfl),
              BC.Value.WellFormed.mutLoan_iff.mp hwfT, by simp⟩
          exact ⟨.virtualMutLoan α α v τ' [], hsub_out,
            (by simp only [Value.toBC, latestFuture]),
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
          hinner
          hwf hto hal hwt hmutb hshared
          hvalid hal'.2
      have hsub_out : Subtype D Δ Γ Α Λ v (.fakeMutLoan α target) :=
        .fakeMutLoanRight rfl rfl hsub_t
      have hwt_out : Value.WellFormed D Δ Γ Α
          (.fakeMutLoan α target) allowDead := hwt_t
      exact ⟨.fakeMutLoan α target, hsub_out,
        (by simp only [Value.toBC, hto_t]),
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
      /- The introduced loan is visible, so `Subtype-SharedLoan-Right`'s premise
         and the payload's well-formedness both live at `insert α Α`, which the
         source reaches by monotonicity. -/
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
        hmutl_t, hmutb_t, hshared_t⟩ :=
        BC.Subtype.retargetValueAux (rank - 1) sourceRank hD (by simp_all; omega) (by simp_all)
          hinner
          (Λ := insert ℓ Λ)
          hwf hto hal (hwt.mono_alpha (Finset.subset_insert _ _)) hmutb hshared
          (Finset.Subset.trans hvalid
            (Finset.subset_insert _ _)) hal'.2
      have hsub_out : Subtype D Δ Γ Α Λ v (.shrLoan true ℓ α target) :=
        .shrLoanRight rfl rfl hℓ
          (fun hmem => hℓ (hvalid hmem)) (by simp) hsub_t
      have hwt_out : Value.WellFormed D Δ Γ Α (.shrLoan true ℓ α target) allowDead :=
        ⟨by simp, hwt_t⟩
      exact ⟨.shrLoan true ℓ α target, hsub_out,
        (by simp only [Value.toBC, hto_t]), ⟨hal'.1, hal_t⟩,
        hwt_out, hwt_out.mutLoanLinked, (by
          intro Q k α₀ α' τ_p v_c hr
          cases hr with
          | shrLoan hv _ hr =>
              injection hv with _ _ _ hv
              subst hv
              exact hmutb_t hr
          | _ => simp only [reduceCtorEq] at *), (by
          intro Q k P α₀ τ₀ α' τ hr
          cases hr with
          | shrLoan hv _ hr =>
              injection hv with _ _ _ hv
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
            exact (hle.not_le_none hal.2.1).elim
        | some β =>
            have hseq := subtypeSequence.append_one hwt.2.2.1
              (hlatest ▸ hinner.toSubtype)
            /- Subtype-MutableLoan keeps the loan visible: its current lifetime
               `β` is live here, so the trailing deadness premise is discharged
               vacuously. -/
            have hsub_out : Subtype D Δ Γ Α Λ
                (.mutLoan true ℓ α₀ α' τ_f τs)
                (.mutLoan true ℓ α₀ β τ_f (τs ++ [τ'])) :=
              .mutLoan rfl rfl hle ⟨[τ'], rfl⟩ hseq (by simp)
            have hwt_out : Value.WellFormed D Δ Γ Α
                (.mutLoan true ℓ α₀ β τ_f (τs ++ [τ'])) allowDead :=
              hwt.subtype hD hsub_out
            exact ⟨.mutLoan true ℓ α₀ β τ_f (τs ++ [τ']),
              hsub_out, (by simp [Value.toBC, latestFuture_append, latestFuture]),
              ⟨hal.1, hal'.1, hal.2.2.1, by
                intro σ hσ
                simp at hσ
                rcases hσ with hσ | rfl
                · exact hal.2.2.2 σ hσ
                · exact hal'.2⟩,
              hwt_out, hwt_out.mutLoanLinked, (by
                intro Q k α₀ α τ_p v_c hr
                cases hr with
                | base => simp_all
                | var => simp_all
                | derefBox => simp_all
                | derefMutBorrow => simp_all
                | deadMutBorrow => simp_all
                | deadShrBorrow => simp_all
                | cyclicMutBorrow => simp_all
                | virtualMutLoan => simp_all
                | fakeMutLoan => simp_all
                | bot => simp_all
                | shrLoan => simp_all
                | fieldTuple => simp_all
                | fieldAdt => simp_all), (by
                intro Q k P α₀ τ₀ α τ hr
                cases hr with
                | base => simp_all
                | var => simp_all
                | derefBox => simp_all
                | derefMutBorrow => simp_all
                | deadMutBorrow => simp_all
                | deadShrBorrow => simp_all
                | cyclicMutBorrow => simp_all
                | virtualMutLoan => simp_all
                | fakeMutLoan => simp_all
                | bot => simp_all
                | shrLoan => simp_all
                | fieldTuple => simp_all
                | fieldAdt => simp_all)⟩
      · /- `Subtype-CyclicMutableLoan`: the same move, but a cyclic loan's
           lifetime is optional, so no `cases β` is needed. -/
        subst hα
        have hseq := subtypeSequence.append_one hwt.2.1
          (hlatest ▸ hinner.toSubtype)
        have hsub_out : Subtype D Δ Γ Α Λ
            (.cyclicMutLoan true ℓ α τ_f τs)
            (.cyclicMutLoan true ℓ β τ_f (τs ++ [τ'])) :=
          .cyclicMutLoan rfl rfl hle ⟨[τ'], rfl⟩ hseq (by simp)
        have hwt_out : Value.WellFormed D Δ Γ Α
            (.cyclicMutLoan true ℓ β τ_f (τs ++ [τ'])) allowDead :=
          hwt.subtype hD hsub_out
        exact ⟨.cyclicMutLoan true ℓ β τ_f (τs ++ [τ']),
          hsub_out, (by simp [Value.toBC, latestFuture_append, latestFuture]),
          ⟨hal'.1, hal.2.1, by
            intro σ hσ
            simp at hσ
            rcases hσ with hσ | rfl
            · exact hal.2.2 σ hσ
            · exact hal'.2⟩,
          hwt_out, hwt_out.mutLoanLinked, (by
            intro Q k α₀ α τ_p v_c hr
            cases hr with
            | base => simp_all
            | var => simp_all
            | derefBox => simp_all
            | derefMutBorrow => simp_all
            | deadMutBorrow => simp_all
            | deadShrBorrow => simp_all
            | cyclicMutBorrow => simp_all
            | virtualMutLoan => simp_all
            | fakeMutLoan => simp_all
            | bot => simp_all
            | shrLoan => simp_all
            | fieldTuple => simp_all
            | fieldAdt => simp_all), (by
            intro Q k P α₀ τ₀ α τ hr
            cases hr with
            | base => simp_all
            | var => simp_all
            | derefBox => simp_all
            | derefMutBorrow => simp_all
            | deadMutBorrow => simp_all
            | deadShrBorrow => simp_all
            | cyclicMutBorrow => simp_all
            | virtualMutLoan => simp_all
            | fakeMutLoan => simp_all
            | bot => simp_all
            | shrLoan => simp_all
            | fieldTuple => simp_all
            | fieldAdt => simp_all)⟩
      · subst hα
        cases β with
        | none =>
            exact (hle.not_le_none hal.2.1).elim
        | some β =>
            have hseq := subtypeSequence.append_one hwt.2.2.2.1
              (hlatest ▸ hinner.toSubtype)
            have hbase := hwt.2.2.1
            have hsub_out : Subtype D Δ Γ Α Λ
                (.virtualMutLoan α₀ α' v_inner τ_f τs)
                (.virtualMutLoan α₀ β v_inner τ_f (τs ++ [τ'])) :=
              .virtualMutLoan rfl rfl hle ⟨[τ'], rfl⟩
                (.refl rfl) hseq hbase
                hwt.2.2.2.2.1.of_empty_alpha
            have hwt_outT := hwt.subtype hD hsub_out
            have hwt_out : Value.WellFormed D Δ Γ Α
                (.virtualMutLoan α₀ β v_inner τ_f (τs ++ [τ'])) allowDead :=
              ⟨hwt.1, hwt_outT.2.1, hwt_outT.2.2.1, hwt_outT.2.2.2.1,
                hwt_outT.2.2.2.2.1, hwt_outT.2.2.2.2.2.1,
                hwt_outT.2.2.2.2.2.2⟩
            exact ⟨.virtualMutLoan α₀ β v_inner τ_f (τs ++ [τ']),
              hsub_out, (by simp [Value.toBC, latestFuture_append, latestFuture]),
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
            hinner
            hwf
            hto_inner hal.2 hwt
            (by
              intro Q k α₀ α τ_p v_c hr
              exact hmutb (Read.fakeMutLoan rfl rfl hr))
            (by
              intro Q k P α₀ τ₀ α τ hr
              exact hshared (Read.fakeMutLoan rfl rfl hr))
            hvalid hal'.2
        have hsub_out : Subtype D Δ Γ Α Λ
            (.fakeMutLoan α v_inner) (.fakeMutLoan β target) :=
          .fakeMutLoan rfl rfl hle hsub_t
        have hwt_out : Value.WellFormed D Δ Γ Α
            (.fakeMutLoan β target) allowDead := hwt_t
        exact ⟨.fakeMutLoan β target, hsub_out,
          (by simp only [Value.toBC, hto_t]), ⟨hal'.1, hal_t⟩,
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
      · exact hiddenRetarget hhidden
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
        exact (hdead.not_live hal.2.1).elim
      · /- A *cyclic* mutable loan cannot be refuted here: its lifetime is
           optional, so it may be dead and valid at once (namely `∅`). The BC
           step is absorbed into the loan's own future chain instead. -/
        subst hα
        exact retargets_of_cyclicMutLoan hdead hwt hal hwfT hal'
          (hlatest ▸ hinner.toSubtype)
      · subst hα
        exact (hdead.not_live hal.2.1).elim
      · obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
          hmutl_t, hmutb_t, hshared_t⟩ :=
          BC.Subtype.retargetValueAux rank (sourceRank - 1) hD (by simp_all) (by simp_all; omega)
            hinner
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
      · exact hiddenRetarget hhidden
  | shrLoanDeadLeft hv ht hdead hinner =>
      rename_i α τ τ'
      subst hv
      subst ht
      refine (toBC_shrLoan_inv hto).elim (fun hgood => ?_) (fun hrest =>
        hiddenRetarget hrest)
      obtain ⟨ℓ, v_inner, rfl, hto_inner⟩ := hgood
      cases α with
      | some α =>
          exact (hdead.not_live hal.1).elim
      | none =>
          obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
            hmutl_t, hmutb_t, hshared_t⟩ :=
            BC.Subtype.retargetValueAux rank (sourceRank - 1) hD (by simp_all) (by simp_all; omega)
              hinner
              (Λ := insert ℓ Λ)
              hwf
              hto_inner hal.2
              /- The dropped loan carries the *empty* lifetime, which is dead
                 outright (`Lft-Empty-Dead`) and therefore below **every**
                 lifetime (`Lft-Dead-Le`). So as soon as `Α` is nonempty — i.e.
                 whenever this value still sits under a visible shared loan —
                 the `∃ γ ∈ Α` disjunct closes the goal at the *default* mode,
                 and only the `Α = ∅` case needs `allowDead`. That single case
                 is the whole reason this theorem is pinned at `true`; see the
                 wave report. -/
              (hwt.2.change_alpha (fun γ hγ => by
                rcases Finset.mem_insert.mp hγ with rfl | hγ
                · exact Or.inl BC.LftDead.empty
                · exact Or.inr ⟨γ, hγ, BC.LftLe.refl rfl⟩))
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
      rename_i α τ_p τ_c
      have hforget' := Forgettable.of_toBC hD hwt hto hforget
      have hcompat' : CompatType D v (.mutBorrow α τ_p τ_c) := by
        simpa only [CompatType, hto] using hcompat
      have hsub_out : Subtype D Δ Γ Α Λ v
          (.deadMutBorrow _ _ _ (some v)) :=
        .mutBorrowDeadRight rfl hdead hforget' hpc hcompat'
      have hwt_outT := hwt.subtype hD hsub_out
      exact ⟨.deadMutBorrow _ _ _ (some v), hsub_out,
        (by simp only [Value.toBC]),
        ⟨hal'.1, hal'.2.1, hal'.2.2, hal⟩,
        ⟨hwt_outT.1, hwt_outT.2.1, hwt_outT.2.2.1, hwt_outT.2.2.2.1,
          hwt.to_allowDead,
          hwt_outT.2.2.2.2.2.1, hwt_outT.2.2.2.2.2.2⟩,
        hwt_outT.mutLoanLinked, (by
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
      rename_i α τ_b
      have hforget' := Forgettable.of_toBC hD hwt hto hforget
      have hcompat' : CompatType D v (.shrBorrow α τ_b) := by
        simpa only [CompatType, hto] using hcompat
      have hsub_out : Subtype D Δ Γ Α Λ v
          (.deadShrBorrow _ _ (some v)) :=
        .shrBorrowDeadRight rfl hdead hforget' hcompat'
      have hwt_outT := hwt.subtype hD hsub_out
      exact ⟨.deadShrBorrow _ _ (some v), hsub_out,
        (by simp only [Value.toBC]), ⟨hal'.1, hal'.2, hal⟩,
        ⟨hwt_outT.1, hwt_outT.2.1, hwt_outT.2.2.1, hwt.to_allowDead,
          hwt_outT.2.2.2.2⟩,
        hwt_outT.mutLoanLinked, (by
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
  | adt hv ht hdB hlenα hlft hlenτ hargs =>
      rename_i T _ as as' ts ts'
      subst hv; subst ht
      apply Value.toBC_cases hto
      case adt =>
          intros
          rename_i hvv hττ
          rename_i Tv nn vas vts υs
          subst hvv
          have hsome : ∃ lfts, vas = some lfts := by
            cases vas with
            | none =>
                obtain ⟨Td, hd, hshape, _⟩ := hwt.1
                simp at hshape
            | some lfts => exact ⟨lfts, rfl⟩
          obtain ⟨lfts, rfl⟩ := hsome
          simp only [Option.getD_some] at hττ
          injection hττ with hT hα hτ
          subst Tv; subst lfts; subst vts
          have hmutLoan :
              Value.MutLoanLinked D Δ Γ (.adt T nn false as ts υs) :=
            hwt.mutLoanLinked
          obtain ⟨⟨T_d, hd, hshape, hlenαs, hlenτs, hnnlt, hmatch⟩, hwfυs⟩ := hwt
          simp only [Option.getD_some] at hmatch
          obtain rfl := hd.unique hdB
          have hlenαs' : as'.length = T_d.lifetimes.length := by
            have := hlenαs as rfl
            omega
          have hcompArgs : ∀ j (hj : j < ts.length), BC.Compat D ts[j] ts'[j] := by
            intro j hj
            exact BC.Compat.ofShape
              ((BC.Value.WellFormed.adt_iff.mp hwfτ).2 _ (List.getElem_mem hj))
              ((BC.Value.WellFormed.adt_iff.mp hwfT).2 _ (List.getElem_mem (by omega)))
              (hargs j hj).toSubtypeV.toShape
          have hbcsub : BC.Subtype D Δ.toBC Γ Α (.adt T as ts) (.adt T as' ts') :=
            .adt rfl rfl hd hlenα hlft hlenτ (fun j hj => (hargs j hj).toSubtypeV)
          -- reading into the retargeted value is reading into the original one:
          -- only the type arguments changed, never the field values
          have hreadConv : ∀ {Q : PathElems} {r : Value},
              Read (.adt T nn false as' ts' υs) Q r →
              Read (.adt T nn false as ts υs) Q r ∨
                r = .adt T nn false as' ts' υs := by
            intro Q r hr
            cases hr with
            | base hP hv => exact Or.inr hv
            | fieldAdt hv hlookup hP hinner =>
                injection hv with _ _ _ _ _ hυ
                subst hυ
                exact Or.inl (.fieldAdt rfl hlookup hP hinner)
            | _ => simp only [reduceCtorEq] at *
          have hfsub : ∀ (m : Nat) k
              (hk : k < (T_d.fieldTypes m as ts).length),
              BC.Subtype D Δ.toBC Γ Α (T_d.fieldTypes m as ts)[k]
                ((T_d.fieldTypes m as' ts')[k]'(by
                  simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk)) :=
            fun m => BC.TypeDecl.fieldTypes_subtype (hD.consistent hd)
              (hD.wfVarianceCond hd) (hD.wellFormedCtors hd)
              (⟨hD, hlenτs.symm, hlenτs.symm.trans hlenτ,
                (BC.Value.WellFormed.adt_iff.mp hwfτ).2,
                (BC.Value.WellFormed.adt_iff.mp hwfT).2,
                List.ext_getElem (by simp [hlenτ]) (fun i h₀ h₁ => by
                  simp only [List.length_map] at h₀ h₁
                  simp only [List.getElem_map]
                  exact (hargs i h₀).toSubtypeV.toShape)⟩)
              hlenα hlft hlenτ (fun j hj => (hargs j hj).toSubtypeV)
          have hlenf : ∀ m : Nat,
              (T_d.fieldTypes m as ts).length =
                (T_d.fieldTypes m as' ts').length := by
            intro m; simp [BC.TypeDecl.fieldTypes]
          have hwff : ∀ (m : Nat) k
              (hk : k < (T_d.fieldTypes m as ts).length),
              BC.Value.WellFormed D Δ.toBC
                (T_d.fieldTypes m as ts)[k] :=
            fun m => BC.TypeDecl.fieldTypes_wellFormed hD hd hwfτ
          have hallts' : ∀ τ ∈ ts', τ.AllValidLifetimes Γ := by
            intro τ hτ
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
            exact BC.Values.AllValidLifetimes.getElem hal'.2 j hj
          have hhasType : ∀ k (hk : k < υs.length)
                (hk' : k < (T_d.fieldTypes nn as' ts').length),
                HasType D Δ Γ Α υs[k] (T_d.fieldTypes nn as' ts')[k] := by
            intro k hk hk'
            obtain ⟨hlenυf, _, hhas⟩ := hmatch _ rfl
            exact BC.Subtype.trans
              (hhas trivial k hk (by omega)) (hfsub nn k (by omega))
          refine ⟨.adt T nn false as' ts' υs,
            .adt rfl rfl (by simp) (by simp) hlenτ hcompArgs
              (fun xs ys hx hy => by
                cases Option.some.inj hx
                cases Option.some.inj hy
                exact hbcsub)
              rfl (fun k _ => .refl rfl) ?_,
            (by simp only [Value.toBC]), ?_, ?_, ?_, ?_, ?_⟩
          /- `Subtype-Adt` moves the value's arguments to the subtyping target
             `(ᾱ', τ̄')` and leaves the field values `ῡ` untouched, so no field
             needs retargeting -- the fields only need re-typing, which is what
             `hfsub` supplies.

             The six goals left are, in order:
              1. the `HasType` clause of `Subtype-Adt`: from the stored-index
                 clause of `hmatch` (`HasType D Δ Γ υs[k] (fieldTypes n as ts)[k]`)
                 composed with `hfsub n k` via `BC.Subtype.trans`;
              2. `Value.AllValidLifetimes` of the target: `hal'` for the new
                 arguments, `hal` for the fields;
              3. `Value.WellFormed` of the target: `hmem`; the arities by `omega`
                 from `hlenαs`/`hlenτs` and `hlenα`/`hlenτ`; and the field
                 clause by `hlenf`, `hfsub` (`.toCompat` for the `CompatType`
                 part, `BC.Subtype.trans` for the `HasType` part);
              4/5/6. `MutLoanLinked` / `MutBorrowLinked` / `SharedBorrowLinked`:
                 `hreadConv` turns a read of the target into a read of the
                 original value (its `Or.inr` branch is discharged because the
                 read result is a borrow or a loan, never an ADT), so these
                 follow from `hwt.mutLoanLinked`, `hmutb` and `hshared`. -/
          case _ =>
              intro _
              refine ⟨T_d, as', rfl, hd, hlenαs', hnnlt, ?_⟩
              intro τf hτf k hk hk'
              subst hτf
              exact hhasType k hk hk'
          case _ =>
              exact ⟨hal'.1, hallts', hal.2.2⟩
          case _ =>
              refine ⟨⟨T_d, hd, by simp,
                (by intro xs hx; cases Option.some.inj hx; exact hlenαs'), by omega,
                hnnlt, ?_⟩,
                hwfυs.1, (BC.Value.WellFormed.adt_iff.mp hwfT).2⟩
              dsimp only
              rintro τf rfl
              simp only [Option.getD_some]
              obtain ⟨hlenυf, hcompat, _⟩ := hmatch _ rfl
              refine ⟨by rw [hlenυf]; exact hlenf nn, fun k hk hk' => ?_,
                fun _ k hk hk' => hhasType k hk hk'⟩
              exact BC.Compat.trans (hcompat k hk (by omega))
                ((hfsub nn k (by omega)).toCompat hD
                  (hwff nn k (by omega)))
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
      case mutLoanHidden =>
          intros
          rename_i hvv hττ
          /- `toBC`'s hidden-ML case: the loan vanishes from the BC view, so its BC
             image is an arbitrary value and can match this BC shape. Such a
             loan's current lifetime is dead by well-formedness and live by
             `Value.AllValidLifetimes`, both in `Γ`, so this source cannot occur
             here. -/
          subst hvv
          exact ((hwt.2.1 rfl).not_live hal.2.1).elim
      case cyclicMutLoanHidden =>
          intros
          rename_i hvv hττ
          /- `toBC`'s hidden-CML case is a second source of every BC shape and,
             unlike the concrete case, cannot be refuted: a cyclic loan's
             lifetime is optional, so it may be dead and valid at once. The BC
             step is absorbed into the loan's own future chain instead. -/
          subst hvv
          exact retargets_of_cyclicMutLoan (hwt.1 rfl) hwt hal hwfT hal'
            (hττ ▸ hsubOrig)
      case shrLoanHidden =>
          intros
          rename_i hvv hinner hττ
          /- `toBC`'s hidden-SL case erases the wrapper, so a hidden shared loan
             is a third source of every BC shape; `hiddenRetarget` peels it. -/
          subst hvv
          exact hiddenRetarget (Or.inr (Or.inr ⟨_, _, _, rfl, hinner.trans hττ.symm⟩))
      case lit | var | tuple | mutLoanVisible | mutBorrow | cons | deadMutBorrow | virtualMutLoan
          | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan | shrLoanVisible
          | shrBorrow | deadShrBorrow | box | bot =>
          intros
          simp only [reduceCtorEq, BC.Literal.Val.toType] at *
  | adtStructAdt hv ht hdB hone hlenα hlenα' hlenτ hcompArgs hfields =>
      rename_i T T_d as as' ts ts'
      subst hv; subst ht
      apply Value.toBC_cases hto
      case adt =>
          intros
          rename_i Tv nn vas vts υs hvv hττ
          subst hvv
          have hsome : ∃ lfts, vas = some lfts := by
            cases vas with
            | none =>
                obtain ⟨Td, hd, hshape, _⟩ := hwt.1
                simp at hshape
            | some lfts => exact ⟨lfts, rfl⟩
          obtain ⟨lfts, rfl⟩ := hsome
          simp only [Option.getD_some] at hττ
          injection hττ with hT hα hτ
          subst Tv; subst lfts; subst vts
          have hmutLoan : Value.MutLoanLinked D Δ Γ (.adt T nn false as ts υs) :=
            hwt.mutLoanLinked
          obtain ⟨⟨Td, hd, hshape, hlenαs, hlenτs, hnnlt, hmatch⟩, hwfυs⟩ := hwt
          obtain rfl := hd.unique hdB
          have hn0 : nn = 0 := by omega
          subst nn
          simp only [Option.getD_some] at hmatch
          have hlenf : (Td.fieldTypes 0 as ts).length = (Td.fieldTypes 0 as' ts').length := by
            simp only [BC.TypeDecl.fieldTypes, List.length_map]
          have hhasType : ∀ k (hk : k < υs.length)
              (hk' : k < (Td.fieldTypes 0 as' ts').length),
              HasType D Δ Γ Α υs[k] (Td.fieldTypes 0 as' ts')[k] := by
            intro k hk hk'
            obtain ⟨hlenυf, _, hhas⟩ := hmatch _ rfl
            exact BC.Subtype.trans (hhas trivial k hk (by omega))
              (hfields k (by omega)).toSubtype
          have hreadConv : ∀ {Q : PathElems} {r : Value},
              Read (.adt T 0 false as' ts' υs) Q r →
              Read (.adt T 0 false as ts υs) Q r ∨ r = .adt T 0 false as' ts' υs := by
            intro Q r hr
            cases hr with
            | base hP hv => exact Or.inr hv
            | fieldAdt hv hlookup hP hinner =>
                injection hv with _ _ _ _ _ hυ
                subst hυ
                exact Or.inl (.fieldAdt rfl hlookup hP hinner)
            | _ => simp only [reduceCtorEq] at *
          refine ⟨.adt T 0 false as' ts' υs,
            .adt rfl rfl (by simp) (by simp) hlenτ hcompArgs
              (fun xs ys hx hy => by
                cases Option.some.inj hx
                cases Option.some.inj hy
                exact hsubOrig)
              rfl (fun k _ => .refl rfl) ?_,
            (by simp only [Value.toBC]), ?_, ?_, ?_, ?_, ?_⟩
          · intro _
            exact ⟨Td, as', rfl, hd, hlenα', hnnlt, fun τf hτf k hk hk' => by
              subst hτf
              exact hhasType k hk hk'⟩
          · refine ⟨hal'.1, ?_, hal.2.2⟩
            intro τ hτ
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
            exact BC.Values.AllValidLifetimes.getElem hal'.2 j hj
          · refine ⟨⟨Td, hd, by simp,
              (by intro xs hx; cases Option.some.inj hx; exact hlenα'), by omega,
              hnnlt, ?_⟩, hwfυs.1, (BC.Value.WellFormed.adt_iff.mp hwfT).2⟩
            dsimp only
            rintro τf rfl
            simp only [Option.getD_some]
            obtain ⟨hlenυf, hcompat, _⟩ := hmatch _ rfl
            refine ⟨by omega, ?_, fun _ k hk hk' => hhasType k hk hk'⟩
            intro k hk hk'
            exact (hcompat k hk (by omega)).trans
              ((hfields k (by omega)).toSubtype.toCompat hD
                (BC.TypeDecl.fieldTypes_wellFormed hD hd hwfτ k (by omega)))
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
      case mutLoanHidden =>
          intros
          rename_i hvv hττ
          subst hvv
          exact ((hwt.2.1 rfl).not_live hal.2.1).elim
      case cyclicMutLoanHidden =>
          intros
          rename_i hvv hττ
          subst hvv
          exact retargets_of_cyclicMutLoan (hwt.1 rfl) hwt hal hwfT hal'
            (hττ ▸ hsubOrig)
      case shrLoanHidden =>
          intros
          rename_i hvv hinner hττ
          subst hvv
          exact hiddenRetarget (Or.inr (Or.inr ⟨_, _, _, rfl, hinner.trans hττ.symm⟩))
      case lit | var | tuple | mutLoanVisible | mutBorrow | cons | deadMutBorrow | virtualMutLoan
          | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan | shrLoanVisible
          | shrBorrow | deadShrBorrow | box | bot =>
          intros
          simp only [reduceCtorEq, BC.Literal.Val.toType] at *
  | cons hv ht hlenτ hargs hlenυ hfields =>
      -- `Subtype-Cons` keeps the value unfolded, so the field values really are
      -- retargeted one by one, exactly as in the `tuple` case above.
      rename_i T n ts ts' υbcs υbcs'
      subst hv; subst ht
      apply Value.toBC_cases hto
      case cons =>
          intros
          rename_i hvv hlenbc htos hττ
          rename_i Tv nn vas vts υs fields
          injection hττ with hT hn hτ hυ
          subst Tv; subst nn; subst vts; subst fields
          subst hvv
          classical
          obtain ⟨⟨T_d, hd, hshape, hlenαs, hlenτs, hnnlt, hmatch⟩, hwfυs⟩ := hwt
          have hnone := hshape.mp rfl
          subst vas
          have hn' := hnnlt
          let Good := fun (outs : List Value) (i : Nat)
              (hi : i < υs.length) (hiTarget : i < υbcs'.length)
              (hiOut : i < outs.length) =>
            Subtype D Δ Γ Α
                ((Λ ∪
                    (Value.tuple
                      (υs.take i ++ υs.drop (i + 1))).loanSet) ∪
                  (Value.tuple (outs.take i)).loanSet)
                υs[i] outs[i] ∧
              (outs[i].toBC = υbcs'[i]) ∧
              Value.AllValidLifetimes Γ outs[i] ∧
              Value.WellFormed D Δ Γ Α outs[i] allowDead ∧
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
                    (hfields i (by omega))
                    hwf
                    (htos i hiSource)
                    (Values.AllValidLifetimes.get hal i hiSource)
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
                    (BC.Values.AllValidLifetimes.getElem hal' i hiTarget)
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
          have hcompatOut : ∀ k (hk : k < outs.length)
              (hk' : k < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) ts').length),
              CompatType D outs[k] (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) ts')[k] := by
            intro k hk hk'
            obtain ⟨_, ⟨_, hd', _, _, hlenf, hc⟩, _⟩ := BC.Value.WellFormed.cons_iff.mp hwfT
            obtain rfl := hd.unique hd'
            have htoOut := (hgood k (by omega) (by omega) (by omega) hk).2.1
            simpa only [CompatType, htoOut] using (hc k hk' (by omega)).symm
          refine ⟨.adt T n true none ts' outs,
            .adt rfl rfl (by simp) (by simp) hlenτ hargs (by simp) (by omega)
              (fun k hk => (hgood k hk hk (by omega) (by omega)).1)
              (by simp),
            (by
              simp only [Value.toBC]
              exact congrArg (BC.Value.cons T n ts')
                (Values.toBC_map_eq (by omega)
                  (fun k hk => (hgood k (by omega) (by omega) (by omega)
                    (by omega)).2.1))),
            Values.AllValidLifetimes.of_get (fun k hk =>
              (hgood k (by omega) (by omega) (by omega) hk).2.2.1),
            ?_, ?_, ?_, ?_⟩
          · refine ⟨⟨T_d, hd, by simp, by simp, by omega,
              hn', ?_⟩,
              Values.WellFormed.of_get (fun k hk =>
                (hgood k (by omega) (by omega) (by omega) hk).2.2.2.1),
              (BC.Value.WellFormed.cons_iff.mp hwfT).1⟩
            dsimp only
            rintro τf rfl
            simp only [Option.getD_none]
            obtain ⟨_, ⟨_, hd', _, _, hlenf, _⟩, _⟩ := BC.Value.WellFormed.cons_iff.mp hwfT
            obtain rfl := hd.unique hd'
            exact ⟨by omega, hcompatOut, by simp⟩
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
      case mutLoanHidden =>
          intros
          rename_i hvv hττ
          /- `toBC`'s hidden-ML case: the loan vanishes from the BC view, so its BC
             image is an arbitrary value and can match this BC shape. Such a
             loan's current lifetime is dead by well-formedness and live by
             `Value.AllValidLifetimes`, both in `Γ`, so this source cannot occur
             here. -/
          subst hvv
          exact ((hwt.2.1 rfl).not_live hal.2.1).elim
      case cyclicMutLoanHidden =>
          intros
          rename_i hvv hττ
          /- `toBC`'s hidden-CML case is a second source of every BC shape and,
             unlike the concrete case, cannot be refuted: a cyclic loan's
             lifetime is optional, so it may be dead and valid at once. The BC
             step is absorbed into the loan's own future chain instead. -/
          subst hvv
          exact retargets_of_cyclicMutLoan (hwt.1 rfl) hwt hal hwfT hal'
            (hττ ▸ hsubOrig)
      case shrLoanHidden =>
          intros
          rename_i hvv hinner hττ
          /- `toBC`'s hidden-SL case erases the wrapper, so a hidden shared loan
             is a third source of every BC shape; `hiddenRetarget` peels it. -/
          subst hvv
          exact hiddenRetarget (Or.inr (Or.inr ⟨_, _, _, rfl, hinner.trans hττ.symm⟩))
      case lit | var | tuple | mutLoanVisible | mutBorrow | adt | deadMutBorrow | virtualMutLoan
          | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan | shrLoanVisible
          | shrBorrow | deadShrBorrow | box | bot =>
          intros
          simp only [reduceCtorEq, BC.Literal.Val.toType] at *
  | consAdt hv ht hdB hlenα' hlenτ' hargs hnidx hfieldTypes hlenυ hfields =>
      -- `Subtype-Cons-Adt` *folds* the value: the BC target is the folded ADT,
      -- so the retargeted LLBCα value is the same one with `cons := false` and
      -- its arguments moved to the target arguments. The field values stay
      -- untouched; the `HasType` clause that folding switches on is exactly the
      -- rule's own field premise composed with the fields' conversions.
      rename_i T _ n as' ts ts' υbcs τf
      subst hv; subst ht
      subst hfieldTypes
      apply Value.toBC_cases hto
      case cons =>
          intros
          rename_i hvv hlenbc htos hττ
          rename_i Tv nn vas vts υs fields
          injection hττ with hT hn hτ hυ
          subst Tv; subst nn; subst vts; subst fields
          subst hvv
          have hnone : vas = none := by
            obtain ⟨Td, hd, hshape, _⟩ := hwt.1
            exact hshape.mp rfl
          subst vas
          have hmutLoan :
              Value.MutLoanLinked D Δ Γ (.adt T n true none ts υs) :=
            hwt.mutLoanLinked
          obtain ⟨⟨T_d, hd, hshape, hlenαs, hlenτs, hnnlt, hmatch⟩, hwfυs⟩ := hwt
          obtain rfl := hd.unique hdB
          have hn' := hnnlt
          have hreadConv : ∀ {Q : PathElems} {r : Value},
              Read (.adt T n false as' ts' υs) Q r →
              Read (.adt T n true none ts υs) Q r ∨
                r = .adt T n false as' ts' υs := by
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
              (hk' : k < (T_d.fieldTypes n as' ts').length),
              HasType D Δ Γ Α υs[k] (T_d.fieldTypes n as' ts')[k] :=
            fun k hk hk' => by
              simpa only [HasType, htos k hk] using (hfields k (by omega)).toSubtype
          refine ⟨.adt T n false as' ts' υs,
            .adt rfl rfl (by simp) (by simp) hlenτ' hargs (by simp)
              rfl (fun k _ => .refl rfl)
              (fun _ => by
                exact ⟨T_d, as', rfl, hd, hlenα', hn', fun τf hτf k hk hk' => by
                  subst hτf
                  exact hhas k hk hk'⟩),
            (by simp only [Value.toBC]),
            ⟨hal'.1, hallts', hal⟩, ?_, ?_, ?_, ?_⟩
          · refine ⟨⟨T_d, hd, by simp,
              (by intro xs hx; cases Option.some.inj hx; exact hlenα'), by omega,
              hn', ?_⟩,
              hwfυs.1, (BC.Value.WellFormed.adt_iff.mp hwfT).2⟩
            dsimp only
            rintro τf rfl
            simp only [Option.getD_some]
            refine ⟨by omega, fun k hk hk' => ?_,
              fun _ k hk hk' => hhas k hk hk'⟩
            exact BC.Subtype.toCompat hD (hhas k hk hk')
              (Values.WellFormed.get hwfυs.1 k hk).toBC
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
      case mutLoanHidden =>
          intros
          rename_i hvv hττ
          /- `toBC`'s hidden-ML case: the loan vanishes from the BC view, so its BC
             image is an arbitrary value and can match this BC shape. Such a
             loan's current lifetime is dead by well-formedness and live by
             `Value.AllValidLifetimes`, both in `Γ`, so this source cannot occur
             here. -/
          subst hvv
          exact ((hwt.2.1 rfl).not_live hal.2.1).elim
      case cyclicMutLoanHidden =>
          intros
          rename_i hvv hττ
          /- `toBC`'s hidden-CML case is a second source of every BC shape and,
             unlike the concrete case, cannot be refuted: a cyclic loan's
             lifetime is optional, so it may be dead and valid at once. The BC
             step is absorbed into the loan's own future chain instead. -/
          subst hvv
          exact retargets_of_cyclicMutLoan (hwt.1 rfl) hwt hal hwfT hal'
            (hττ ▸ hsubOrig)
      case shrLoanHidden =>
          intros
          rename_i hvv hinner hττ
          /- `toBC`'s hidden-SL case erases the wrapper, so a hidden shared loan
             is a third source of every BC shape; `hiddenRetarget` peels it. -/
          subst hvv
          exact hiddenRetarget (Or.inr (Or.inr ⟨_, _, _, rfl, hinner.trans hττ.symm⟩))
      case lit | var | tuple | mutLoanVisible | mutBorrow | adt | deadMutBorrow | virtualMutLoan
          | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan | shrLoanVisible
          | shrBorrow | deadShrBorrow | box | bot =>
          intros
          simp only [reduceCtorEq, BC.Literal.Val.toType] at *
  | adtStruct hv ht hdB hlenαB hone hlenτ hargs hfieldTypes hlenυ hfields =>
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
      rename_i T _ as ts ts' υbcs τf
      subst hv; subst ht
      subst hfieldTypes
      apply Value.toBC_cases hto
      case adt =>
          intros
          rename_i Tv nn vas vts υs hvv hττ
          subst hvv
          have hsome : ∃ lfts, vas = some lfts := by
            cases vas with
            | none =>
                obtain ⟨Td, hd, hshape, _⟩ := hwt.1
                simp at hshape
            | some lfts => exact ⟨lfts, rfl⟩
          obtain ⟨lfts, rfl⟩ := hsome
          simp only [Option.getD_some] at hττ
          injection hττ with hT hα hτ
          subst Tv; subst lfts; subst vts
          classical
          obtain ⟨⟨T_d, hd, hshape, hlenαs, hlenτs, hnnlt, hmatch⟩, hwfυs⟩ := hwt
          simp only [Option.getD_some] at hmatch
          obtain rfl := hd.unique hdB
          obtain rfl : nn = 0 := by omega
          have hn' := hnnlt
          obtain ⟨hlenυf, hcompatυs, hhasυs⟩ := hmatch _ rfl
          have hlenυs : υs.length = υbcs.length := by
            rw [hlenυf]; exact hlenυ
          have hfieldSub : ∀ k (hk : k < υs.length),
              BC.Subtype D Δ.toBC Γ Α υs[k].toBC (υbcs[k]'(by omega)) := by
            intro k hk
            exact BC.Subtype.trans (hhasυs trivial k hk (by omega))
              (hfields k (by omega)).toSubtype
          let Good := fun (outs : List Value) (i : Nat)
              (hi : i < υs.length) (hiTarget : i < υbcs.length)
              (hiOut : i < outs.length) =>
            Subtype D Δ Γ Α
                ((Λ ∪
                    (Value.tuple
                      (υs.take i ++ υs.drop (i + 1))).loanSet) ∪
                  (Value.tuple (outs.take i)).loanSet)
                υs[i] outs[i] ∧
              (outs[i].toBC = υbcs[i]) ∧
              Value.AllValidLifetimes Γ outs[i] ∧
              Value.WellFormed D Δ Γ Α outs[i] allowDead ∧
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
                have hσsub := hfieldSub i hiSource
                have hσwf : BC.Value.WellFormed D Δ.toBC υs[i].toBC :=
                  (Values.WellFormed.get hwfυs.1 i hiSource).toBC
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
                    (hσsub.toTransFree hD hσwf)
                    hwf
                    rfl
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
                    (BC.Values.AllValidLifetimes.getElem hal' i hiTarget)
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
          have hcompatOut : ∀ k (hk : k < outs.length)
              (hk' : k < (T_d.fieldTypes 0 (List.replicate T_d.lifetimes.length none) ts').length),
              CompatType D outs[k] (T_d.fieldTypes 0 (List.replicate T_d.lifetimes.length none) ts')[k] := by
            intro k hk hk'
            obtain ⟨_, ⟨_, hd', _, _, hlenf, hc⟩, _⟩ := BC.Value.WellFormed.cons_iff.mp hwfT
            obtain rfl := hd.unique hd'
            have htoOut := (hgood k (by omega) (by omega) (by omega) hk).2.1
            simpa only [CompatType, htoOut] using (hc k hk' (by omega)).symm
          refine ⟨.adt T 0 true none ts' outs,
            .adt rfl rfl (by simp) (by simp) hlenτ hargs (by simp) (by omega)
              (fun k hk => (hgood k hk hk (by omega) (by omega)).1)
              (by simp),
            (by
              simp only [Value.toBC]
              exact congrArg (BC.Value.cons T 0 ts')
                (Values.toBC_map_eq (by omega)
                  (fun k hk => (hgood k (by omega) (by omega) (by omega)
                    (by omega)).2.1))),
            Values.AllValidLifetimes.of_get (fun k hk =>
              (hgood k (by omega) (by omega) (by omega) hk).2.2.1),
            ?_, ?_, ?_, ?_⟩
          · refine ⟨⟨T_d, hd, by simp, by simp, by omega,
              hn', ?_⟩,
              Values.WellFormed.of_get (fun k hk =>
                (hgood k (by omega) (by omega) (by omega) hk).2.2.2.1),
              (BC.Value.WellFormed.cons_iff.mp hwfT).1⟩
            dsimp only
            rintro τf' rfl
            simp only [Option.getD_none]
            obtain ⟨_, ⟨_, hd', _, _, hlenf, _⟩, _⟩ := BC.Value.WellFormed.cons_iff.mp hwfT
            obtain rfl := hd.unique hd'
            exact ⟨by omega, hcompatOut, by simp⟩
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
      case mutLoanHidden =>
          intros
          rename_i hvv hττ
          /- `toBC`'s hidden-ML case: the loan vanishes from the BC view, so its BC
             image is an arbitrary value and can match this BC shape. Such a
             loan's current lifetime is dead by well-formedness and live by
             `Value.AllValidLifetimes`, both in `Γ`, so this source cannot occur
             here. -/
          subst hvv
          exact ((hwt.2.1 rfl).not_live hal.2.1).elim
      case cyclicMutLoanHidden =>
          intros
          rename_i hvv hττ
          /- `toBC`'s hidden-CML case is a second source of every BC shape and,
             unlike the concrete case, cannot be refuted: a cyclic loan's
             lifetime is optional, so it may be dead and valid at once. The BC
             step is absorbed into the loan's own future chain instead. -/
          subst hvv
          exact retargets_of_cyclicMutLoan (hwt.1 rfl) hwt hal hwfT hal'
            (hττ ▸ hsubOrig)
      case shrLoanHidden =>
          intros
          rename_i hvv hinner hττ
          /- `toBC`'s hidden-SL case erases the wrapper, so a hidden shared loan
             is a third source of every BC shape; `hiddenRetarget` peels it. -/
          subst hvv
          exact hiddenRetarget (Or.inr (Or.inr ⟨_, _, _, rfl, hinner.trans hττ.symm⟩))
      case lit | var | tuple | mutLoanVisible | mutBorrow | cons | deadMutBorrow | virtualMutLoan
          | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan | shrLoanVisible
          | shrBorrow | deadShrBorrow | box | bot =>
          intros
          simp only [reduceCtorEq, BC.Literal.Val.toType] at *
termination_by (rank, sourceRank)
decreasing_by
  all_goals
    first
      | exact Prod.Lex.left _ _ (Nat.sub_one_lt_of_lt hrank)
      | exact Prod.Lex.right _ (Nat.sub_one_lt_of_lt hsourceRank)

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
      Value.Retargets D Δ Γ Α Ω Λ v τ' allowDead := by
  intro Ω Λ v hwf hto hal hwt hmutb hshared hvalid hal' hD
  have hwfτ : BC.Value.WellFormed D Δ.toBC τ := hto ▸ hwt.toBC
  exact BC.Subtype.retargetValueAux (sizeOf τ' + 1) (sizeOf v + 1) hD
    (Nat.lt_succ_self _) (Nat.lt_succ_self _) (hsub.toTransFree hD hwfτ)
    hwf hto hal hwt hmutb hshared
    hvalid hal'

end BorrowCheck.LLBCA

end
