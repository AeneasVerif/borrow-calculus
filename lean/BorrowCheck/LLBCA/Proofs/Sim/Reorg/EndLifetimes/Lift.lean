module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Basic
public import BorrowCheck.LLBCA.Proofs.Typing.HasTypeEndLifetimes

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Value.EndLifetimes.exists
    (Alpha : Finset Lifetime) :
    ∀ v : Value, ∃ v', v.EndLifetimes D Alpha v' := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit l =>
        exact ⟨.lit l, .lit rfl rfl⟩
    | var name v =>
        obtain ⟨v', hv'⟩ := ih (sizeOf v) (by
          simp only [Value.var.sizeOf_spec] at hsize
          omega) (v := v) rfl
        exact ⟨.var name v', .var rfl rfl hv'⟩
    | tuple vs =>
        have hsmall : ∀ w ∈ vs, sizeOf w < n := by
          intro w hw
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
          have hlt := Value.getElem_size_lt vs i hi
          omega
        have key : ∀ xs : List Value,
            (∀ w ∈ xs, sizeOf w < n) →
            ∃ ys, List.Forall₂
              (Value.EndLifetimes D Alpha) xs ys := by
          intro xs hall
          induction xs with
          | nil => exact ⟨[], .nil⟩
          | cons w ws ihList =>
              obtain ⟨w', hw'⟩ :=
                ih (sizeOf w) (hall w (by simp)) (v := w) rfl
              obtain ⟨ys, hys⟩ :=
                ihList (fun x hx => hall x (by simp [hx]))
              exact ⟨w' :: ys, .cons hw' hys⟩
        obtain ⟨vs', hvs⟩ := key vs hsmall
        exact ⟨.tuple vs', .tuple rfl rfl hvs.length_eq
          (fun i hi => by
            have hi' : i < vs'.length := by
              rw [← hvs.length_eq]
              exact hi
            have hcomponent := hvs.get hi hi'
            simpa only [List.get_eq_getElem] using hcomponent)⟩
    | adt T n? cons αs τs vs =>
        have hsmall : ∀ w ∈ vs, sizeOf w < n := by
          intro w hw
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
          have hlt := Values.getElem_sizeOf_lt vs i hi
          simp only [Value.adt.sizeOf_spec] at hsize
          omega
        have key : ∀ xs : List Value,
            (∀ w ∈ xs, sizeOf w < n) →
            ∃ ys, List.Forall₂
              (Value.EndLifetimes D Alpha) xs ys := by
          intro xs hall
          induction xs with
          | nil => exact ⟨[], .nil⟩
          | cons w ws ihList =>
              obtain ⟨w', hw'⟩ :=
                ih (sizeOf w) (hall w (by simp)) (v := w) rfl
              obtain ⟨ys, hys⟩ :=
                ihList (fun x hx => hall x (by simp [hx]))
              exact ⟨w' :: ys, .cons hw' hys⟩
        have keyBC : ∀ xs : List BC.Value,
            ∃ ys, List.Forall₂
              (BC.Value.EndLifetimes D Alpha) xs ys := by
          intro xs
          induction xs with
          | nil => exact ⟨[], .nil⟩
          | cons τ xs ihList =>
              obtain ⟨τ', hτ⟩ :=
                BC.Value.existsEndLifetimes Alpha τ
              obtain ⟨ys, hys⟩ := ihList
              exact ⟨τ' :: ys, .cons hτ hys⟩
        obtain ⟨vs', hvs⟩ := key vs hsmall
        obtain ⟨ρs, hρs⟩ := keyBC τs
        refine ⟨.adt T n? cons (BC.endLftArgs Alpha αs) ρs vs',
          .adt rfl rfl hρs.length_eq (fun j hj => ?_)
            hvs.length_eq (fun k hk => ?_)⟩
        · have hj' : j < ρs.length := by rw [← hρs.length_eq]; exact hj
          simpa only [List.get_eq_getElem] using hρs.get hj hj'
        · have hk' : k < vs'.length := by rw [← hvs.length_eq]; exact hk
          simpa only [List.get_eq_getElem] using hvs.get hk hk'
    | mutLoan vis ℓ α₀ α τ_f τs =>
        obtain ⟨τ'_f, hf⟩ :=
          BC.Value.existsEndLifetimes Alpha τ_f
        have key : ∀ xs : List BC.Value,
            ∃ ys, List.Forall₂
              (BC.Value.EndLifetimes D Alpha) xs ys := by
          intro xs
          induction xs with
          | nil => exact ⟨[], .nil⟩
          | cons τ xs ihList =>
              obtain ⟨τ', hτ⟩ :=
                BC.Value.existsEndLifetimes Alpha τ
              obtain ⟨ys, hys⟩ := ihList
              exact ⟨τ' :: ys, .cons hτ hys⟩
        obtain ⟨τs', hs⟩ := key τs
        exact ⟨.mutLoan vis ℓ α₀ α τ'_f τs',
          .mutLoan rfl rfl hf hs.length_eq (fun i hi => by
            have hi' : i < τs'.length := by
              rw [← hs.length_eq]
              exact hi
            have hcomponent := hs.get hi hi'
            simpa only [List.get_eq_getElem] using hcomponent)⟩
    | mutBorrow ℓ α₀ α τ_p current =>
        obtain ⟨τ'_p, hp⟩ :=
          BC.Value.existsEndLifetimes Alpha τ_p
        obtain ⟨current', hcurrent⟩ :=
          ih (sizeOf current) (by
            simp at hsize ⊢
            omega) (v := current) rfl
        exact ⟨.mutBorrow ℓ α₀ α τ'_p current',
          .mutBorrow rfl rfl hp hcurrent⟩
    | deadMutBorrow α τ_p τ_c inner =>
        obtain ⟨τ'_p, hp⟩ :=
          BC.Value.existsEndLifetimes Alpha τ_p
        obtain ⟨τ'_c, hc⟩ :=
          BC.Value.existsEndLifetimes Alpha τ_c
        cases inner with
        | none =>
            exact ⟨.deadMutBorrow α τ'_p τ'_c none,
              .deadMutBorrowNone rfl rfl hp hc⟩
        | some current =>
            obtain ⟨current', hcurrent⟩ :=
              ih (sizeOf current) (by
                simp at hsize ⊢
                omega) (v := current) rfl
            exact ⟨.deadMutBorrow α τ'_p τ'_c (some current'),
              .deadMutBorrowSome rfl rfl hp hc hcurrent⟩
    | cyclicMutLoan vis ℓ α τ_f τs =>
        obtain ⟨τ'_f, hf⟩ :=
          BC.Value.existsEndLifetimes Alpha τ_f
        have key : ∀ xs : List BC.Value,
            ∃ ys, List.Forall₂
              (BC.Value.EndLifetimes D Alpha) xs ys := by
          intro xs
          induction xs with
          | nil => exact ⟨[], .nil⟩
          | cons τ xs ihList =>
              obtain ⟨τ', hτ⟩ :=
                BC.Value.existsEndLifetimes Alpha τ
              obtain ⟨ys, hys⟩ := ihList
              exact ⟨τ' :: ys, .cons hτ hys⟩
        obtain ⟨τs', hs⟩ := key τs
        exact ⟨.cyclicMutLoan vis ℓ α τ'_f τs',
          .cyclicMutLoan rfl rfl hf hs.length_eq (fun i hi => by
            have hi' : i < τs'.length := by
              rw [← hs.length_eq]
              exact hi
            have hcomponent := hs.get hi hi'
            simpa only [List.get_eq_getElem] using hcomponent)⟩
    | cyclicMutBorrow ℓ β τ_p τ_c current =>
        obtain ⟨τ'_p, hp⟩ :=
          BC.Value.existsEndLifetimes Alpha τ_p
        obtain ⟨τ'_c, hc⟩ :=
          BC.Value.existsEndLifetimes Alpha τ_c
        obtain ⟨current', hcurrent⟩ :=
          ih (sizeOf current) (by
            simp at hsize ⊢
            omega) (v := current) rfl
        exact ⟨.cyclicMutBorrow ℓ β τ'_p τ'_c current',
          .cyclicMutBorrow rfl rfl hp hc hcurrent⟩
    | virtualMutLoan α₀ α current τ_f τs =>
        obtain ⟨current', hcurrent⟩ :=
          ih (sizeOf current) (by
            simp at hsize ⊢
            omega) (v := current) rfl
        obtain ⟨τ'_f, hf⟩ :=
          BC.Value.existsEndLifetimes Alpha τ_f
        have key : ∀ xs : List BC.Value,
            ∃ ys, List.Forall₂
              (BC.Value.EndLifetimes D Alpha) xs ys := by
          intro xs
          induction xs with
          | nil => exact ⟨[], .nil⟩
          | cons τ xs ihList =>
              obtain ⟨τ', hτ⟩ :=
                BC.Value.existsEndLifetimes Alpha τ
              obtain ⟨ys, hys⟩ := ihList
              exact ⟨τ' :: ys, .cons hτ hys⟩
        obtain ⟨τs', hs⟩ := key τs
        exact ⟨.virtualMutLoan α₀ α current' τ'_f τs',
          .virtualMutLoan rfl rfl hcurrent hf hs.length_eq
            (fun i hi => by
              have hi' : i < τs'.length := by
                rw [← hs.length_eq]
                exact hi
              have hcomponent := hs.get hi hi'
              simpa only [List.get_eq_getElem] using hcomponent)⟩
    | fakeMutLoan α current =>
        obtain ⟨current', hcurrent⟩ :=
          ih (sizeOf current) (by
            simp at hsize ⊢
            omega) (v := current) rfl
        exact ⟨.fakeMutLoan α current',
          .fakeMutLoan rfl rfl hcurrent⟩
    | shrLoan vis ℓ α current =>
        obtain ⟨current', hcurrent⟩ :=
          ih (sizeOf current) (by
            simp at hsize ⊢
            omega) (v := current) rfl
        exact ⟨.shrLoan vis ℓ α current',
          .shrLoan rfl rfl hcurrent⟩
    | shrBorrow ℓ P α₀ τ₀ α τ =>
        obtain ⟨τ'₀, h₀⟩ :=
          BC.Value.existsEndLifetimes Alpha τ₀
        obtain ⟨τ', hτ⟩ :=
          BC.Value.existsEndLifetimes Alpha τ
        exact ⟨.shrBorrow ℓ P α₀ τ'₀ α τ',
          .shrBorrow rfl rfl h₀ hτ⟩
    | deadShrBorrow α τ inner =>
        obtain ⟨τ', hτ⟩ :=
          BC.Value.existsEndLifetimes Alpha τ
        cases inner with
        | none =>
            exact ⟨.deadShrBorrow α τ' none,
              .deadShrBorrowNone rfl rfl hτ⟩
        | some current =>
            obtain ⟨current', hcurrent⟩ :=
              ih (sizeOf current) (by
                simp at hsize ⊢
                omega) (v := current) rfl
            exact ⟨.deadShrBorrow α τ' (some current'),
              .deadShrBorrowSome rfl rfl hτ hcurrent⟩
    | box current =>
        obtain ⟨current', hcurrent⟩ :=
          ih (sizeOf current) (by
            simp at hsize ⊢
            omega) (v := current) rfl
        exact ⟨.box current', .box rfl rfl hcurrent⟩
    | bot inner τ =>
        cases inner with
        | none =>
            exact ⟨.bot none τ, .botNone rfl rfl (BC.Compat.refl rfl)⟩
        | some current =>
            obtain ⟨current', hcurrent⟩ :=
              ih (sizeOf current) (by
                simp at hsize ⊢
                omega) (v := current) rfl
            exact ⟨.bot (some current') τ,
              .botSome rfl rfl hcurrent (BC.Compat.refl rfl)⟩

private theorem Values.noLifetimeFor_get
    {Alpha : Finset Lifetime} {vs : List Value}
    (h : Values.noLifetimeFor Alpha vs) (i : Nat)
    (hi : i < vs.length) :
    vs[i].noLifetimeFor Alpha := by
  simp only [Values.noLifetimeFor] at h
  exact h vs[i] (List.getElem_mem hi)

private theorem Value.EndLifetimes.toBCAux
    {Alpha : Finset Lifetime} {v v' : Value}
    (hend : v.EndLifetimes D Alpha v')
    (hnone : v.noLifetimeFor Alpha) :
    BC.Value.EndLifetimes D Alpha v.toBC v'.toBC := by
  induction hend with
  | lit hsource htarget =>
      subst_vars
      simp only [Value.toBC]
      exact .lit rfl rfl
  | var hsource htarget hinner ih =>
      subst_vars
      simp only [Value.toBC]
      exact .var rfl rfl
  | tuple hsource htarget hlen hends ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i
          (by simpa only [List.length_map] using hi)
          (Values.noLifetimeFor_get hnone i
            (by simpa only [List.length_map] using hi))
        simpa only [List.getElem_map] using hcomponent)
  | @mutLoan _ _ vis ℓ α₀ α τ_f τ'_f τs τs' hsource htarget hf hlen hs =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hlatest := latestFuture.endLifetimes hf hlen hs
      cases vis with
      | true =>
          /- ToBc-MutLoan-Visible: both images keep the BC mutable-loan wrapper,
             and its current lifetime survives because it is not being ended. -/
          simp only [Value.toBC]
          exact .mutLoanLive rfl rfl hnone.2 hlatest
      | false =>
          /- ToBc-MutLoan-Hidden: both images are the latest future view itself,
             so the wrapper never appears. -/
          simp only [Value.toBC]
          exact hlatest
  | mutBorrow hsource htarget hp hcurrent ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .mutBorrowLive rfl rfl hnone.2.1 hp
        (ih hnone.2.2)
  | deadMutBorrowNone hsource htarget hp hc =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .mutBorrowLive rfl rfl hnone hp hc
  | deadMutBorrowSome hsource htarget hp hc hcurrent ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .mutBorrowLive rfl rfl hnone.1 hp hc
  | @cyclicMutLoan _ _ vis ℓ α τ_f τ'_f τs τs' hsource htarget hf hlen hs =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hlatest := latestFuture.endLifetimes hf hlen hs
      cases vis with
      | true =>
          simp only [Value.toBC]
          exact .mutLoanLive rfl rfl hnone hlatest
      | false =>
          simp only [Value.toBC]
          exact hlatest
  | cyclicMutBorrow hsource htarget hp hc hcurrent ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .mutBorrowLive rfl rfl hnone.1 hp hc
  | virtualMutLoan hsource htarget hcurrent hf hlen hs ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hlatest := latestFuture.endLifetimes hf hlen hs
      simp only [Value.toBC]
      exact .mutLoanLive rfl rfl
        (by simpa [BC.LftMem] using hnone.2.1) hlatest
  | fakeMutLoan hsource htarget hcurrent ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .mutLoanLive rfl rfl hnone.1 (ih hnone.2)
  | @shrLoan _ _ _ _ vis ℓ α hsource htarget hcurrent ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      cases vis with
      | true =>
          /- ToBc-SharedLoan-Visible: both images keep the BC shared-loan
             wrapper, and its lifetime survives because it is not being ended. -/
          simp only [Value.toBC]
          exact .shrLoanLive rfl rfl hnone.1 (ih hnone.2)
      | false =>
          /- ToBc-SharedLoan-Hidden: BC does not see the loan on either side,
             so the images are those of the inner values. -/
          simp only [Value.toBC]
          exact ih hnone.2
  | shrBorrow hsource htarget h₀ hτ =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .shrBorrowLive rfl rfl hnone.2 hτ
  | deadShrBorrowNone hsource htarget hτ =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .shrBorrowLive rfl rfl hnone hτ
  | deadShrBorrowSome hsource htarget hτ hcurrent ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .shrBorrowLive rfl rfl hnone.1 hτ
  | box hsource htarget hcurrent ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .box rfl rfl (ih hnone)
  | botNone hsource htarget hc =>
      subst_vars
      simp only [Value.toBC]
      exact .bot rfl rfl hc
  | botSome hsource htarget hcurrent hc ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .bot rfl rfl hc
  | adt hsource htarget hlenτ hendsτ hlenυ hendsυ ih =>
      rename_i T n? cons αs τs ρs υs υs'
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      match hn : n?, hc : cons with
      | some n, true =>
          subst hn; subst hc
          simp only [Value.toBC]
          exact .cons rfl rfl hlenτ hendsτ (by simpa using hlenυ)
            (fun k hk => by
              simp only [List.length_map] at hk
              have hcomp := ih k hk
                (Values.noLifetimeFor_get hnone k hk)
              simpa only [List.getElem_map] using hcomp)
      | some n, false =>
          subst hn; subst hc
          simp only [Value.toBC]
          exact .adt rfl rfl hlenτ hendsτ
      | none, _ =>
          subst hn
          simp only [Value.toBC]
          exact .adt rfl rfl hlenτ hendsτ

private theorem List.EndLifetimes.liftLatest
    (Alpha : Finset Lifetime) :
    ∀ (τ_f : BC.Value) (τs : List BC.Value) (τ' : BC.Value),
      BC.Value.EndLifetimes D Alpha
        (latestFuture τ_f τs) τ' →
      ∃ τ'_f τs',
        BC.Value.EndLifetimes D Alpha τ_f τ'_f ∧
        List.Forall₂ (BC.Value.EndLifetimes D Alpha) τs τs' ∧
        latestFuture τ'_f τs' = τ' := by
  intro τ_f τs
  induction τs generalizing τ_f with
  | nil =>
      intro τ' hend
      exact ⟨τ', [], hend, .nil, rfl⟩
  | cons τ τs ih =>
      intro τ' hend
      obtain ⟨τ'', τs', hτ, hs, hlatest⟩ :=
        ih τ τ' hend
      obtain ⟨τ'_f, hf⟩ :=
        BC.Value.existsEndLifetimes Alpha τ_f
      exact ⟨τ'_f, τ'' :: τs', hf, .cons hτ hs,
        hlatest⟩

private theorem Values.EndLifetimes.existsList
    (Alpha : Finset Lifetime) :
    ∀ xs : List Value,
      ∃ ys, List.Forall₂ (Value.EndLifetimes D Alpha) xs ys := by
  intro xs
  induction xs with
  | nil => exact ⟨[], .nil⟩
  | cons w ws ih =>
      obtain ⟨w', hw'⟩ := Value.EndLifetimes.exists Alpha w
      obtain ⟨ys, hys⟩ := ih
      exact ⟨w' :: ys, .cons hw' hys⟩

set_option maxHeartbeats 1000000 in
/-- A *directed* version of `Value.EndLifetimes.exists`: given a BC ending
    `τ'` of `v.toBC`, build an LLBCα ending of `v` that converts to exactly
    `τ'`.

    `End-Bottom` and the `EndValue-Bottom` rules may replace a bottom
    annotation by any compatible type, so lifetime ending is not deterministic
    and an arbitrary LLBCα ending need not convert to the given `τ'`. The
    construction is still available — the bottom rules let the LLBCα ending
    store exactly the annotation the BC ending chose — but it has to be
    directed by `τ'`. -/
private theorem Value.EndLifetimes.existsToBC
    (Alpha : Finset Lifetime) :
    ∀ (v : Value) (τ' : BC.Value),
      v.noLifetimeFor Alpha →
      BC.Value.EndLifetimes D Alpha v.toBC τ' →
      ∃ v', v.EndLifetimes D Alpha v' ∧ v'.toBC = τ' := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    have keyVals : ∀ (xs : List Value) (ys : List BC.Value),
        (∀ w ∈ xs, sizeOf w < n) →
        (∀ w ∈ xs, w.noLifetimeFor Alpha) →
        xs.length = ys.length →
        (∀ i (hi : i < xs.length) (hi' : i < ys.length),
          BC.Value.EndLifetimes D Alpha xs[i].toBC ys[i]) →
        ∃ zs : List Value, xs.length = zs.length ∧
          (∀ i (hi : i < xs.length) (hi' : i < zs.length),
            Value.EndLifetimes D Alpha xs[i] zs[i]) ∧
          zs.map Value.toBC = ys := by
      intro xs
      induction xs with
      | nil =>
          intro ys _ _ hlen _
          cases ys with
          | nil => exact ⟨[], rfl, (fun i hi _ => absurd hi (by simp)), rfl⟩
          | cons => simp at hlen
      | cons w ws ihList =>
          intro ys hsmall hnones hlen hends
          cases ys with
          | nil => simp at hlen
          | cons σ σs =>
              simp only [List.length_cons, Nat.succ.injEq] at hlen
              obtain ⟨w', hw', hweq⟩ :=
                ih (sizeOf w) (hsmall w (by simp)) (v := w) rfl σ
                  (hnones w (by simp)) (hends 0 (by simp) (by simp))
              obtain ⟨zs, hzslen, hzs, hzseq⟩ :=
                ihList σs (fun x hx => hsmall x (by simp [hx]))
                  (fun x hx => hnones x (by simp [hx])) hlen
                  (fun i hi hi' =>
                    hends (i + 1) (by simpa using hi) (by simpa using hi'))
              refine ⟨w' :: zs, by simp [hzslen], ?_,
                by simp [hweq, hzseq]⟩
              intro i hi hi'
              cases i with
              | zero => exact hw'
              | succ i =>
                  exact hzs i (by simpa using hi) (by simpa using hi')
    intro τ' hnone hend
    cases v with
    | lit lv =>
        simp only [Value.toBC, BC.Literal.Val.toType] at hend
        subst_vars
        exact ⟨.lit lv, .lit rfl rfl,
          by simp [Value.toBC, BC.Literal.Val.toType,
            BC.Value.EndLifetimes.lit_inv hend]⟩
    | var name inner =>
        simp only [Value.toBC] at hend
        obtain ⟨w, hw⟩ := Value.EndLifetimes.exists Alpha inner
        exact ⟨.var name w, .var rfl rfl hw,
          by simp [Value.toBC, BC.Value.EndLifetimes.var_inv hend]⟩
    | tuple vs =>
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.toBC] at hend
        obtain ⟨τe, hout, hlen, hends⟩ :=
          BC.Value.EndLifetimes.tuple_inv hend
        subst hout
        obtain ⟨zs, hzslen, hzs, hzseq⟩ :=
          keyVals vs τe
            (fun w hw => by
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
              have hlt := Value.getElem_size_lt vs i hi
              omega)
            hnone (by simpa using hlen)
            (fun i hi hi' => by
              have := hends i (by simpa using hi)
              simpa only [List.getElem_map] using this)
        exact ⟨.tuple zs,
          .tuple rfl rfl hzslen (fun i hi => hzs i hi (by omega)),
          by simp [Value.toBC, hzseq]⟩
    | mutLoan vis ℓ α₀ α τ_f τs =>
        simp only [Value.noLifetimeFor] at hnone
        cases vis with
        | true =>
            /- ToBc-MutLoan-Visible: the BC image is the loan wrapper, so the BC
               ending is inverted through the BC mutable-loan rule first. -/
            simp only [Value.toBC] at hend
            obtain ⟨σ', hout, hinner⟩ :=
              BC.Value.EndLifetimes.mutLoan_inv hend
            rw [show BC.endLifetime Alpha (some α) = some α by
              simp [BC.endLifetime, BC.LftMem, hnone.2]] at hout
            subst hout
            obtain ⟨τ'_f, τs', hf, hs2, hlatest⟩ :=
              List.EndLifetimes.liftLatest Alpha τ_f τs σ' hinner
            refine ⟨.mutLoan true ℓ α₀ α τ'_f τs',
              .mutLoan rfl rfl hf hs2.length_eq (fun i hi => ?_),
              by simp [Value.toBC, hlatest]⟩
            have hi' : i < τs'.length := by
              rw [← hs2.length_eq]; exact hi
            simpa only [List.get_eq_getElem] using hs2.get hi hi'
        | false =>
            /- ToBc-MutLoan-Hidden: the BC image is the latest future view itself,
               so the given BC ending already is an ending of that view. -/
            simp only [Value.toBC] at hend
            obtain ⟨τ'_f, τs', hf, hs2, hlatest⟩ :=
              List.EndLifetimes.liftLatest Alpha τ_f τs τ' hend
            refine ⟨.mutLoan false ℓ α₀ α τ'_f τs',
              .mutLoan rfl rfl hf hs2.length_eq (fun i hi => ?_),
              by simp [Value.toBC, hlatest]⟩
            have hi' : i < τs'.length := by
              rw [← hs2.length_eq]; exact hi
            simpa only [List.get_eq_getElem] using hs2.get hi hi'
    | mutBorrow ℓ α₀ α τ_p current =>
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.toBC] at hend
        obtain ⟨τ'_p, τ'_c, hout, hp, hc⟩ :=
          BC.Value.EndLifetimes.mutBorrow_inv hend
        rw [show BC.endLifetime Alpha α = α by
          simp [BC.endLifetime, hnone.2.1]] at hout
        subst hout
        obtain ⟨w, hw, hweq⟩ :=
          ih (sizeOf current) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) (v := current) rfl τ'_c hnone.2.2 hc
        exact ⟨.mutBorrow ℓ α₀ α τ'_p w,
          .mutBorrow rfl rfl hp hw,
          by simp [Value.toBC, hweq]⟩
    | deadMutBorrow α τ_p τ_c inner =>
        simp only [Value.toBC] at hend
        obtain ⟨τ'_p, τ'_c, hout, hp, hc⟩ :=
          BC.Value.EndLifetimes.mutBorrow_inv hend
        have hα : BC.endLifetime Alpha α = α := by
          cases inner with
          | none =>
              simp only [Value.noLifetimeFor] at hnone
              simp [BC.endLifetime, hnone]
          | some current =>
              simp only [Value.noLifetimeFor] at hnone
              simp [BC.endLifetime, hnone.1]
        rw [hα] at hout
        subst hout
        cases inner with
        | none =>
            exact ⟨.deadMutBorrow α τ'_p τ'_c none,
              .deadMutBorrowNone rfl rfl hp hc,
              by simp [Value.toBC]⟩
        | some current =>
            obtain ⟨w, hw⟩ :=
              Value.EndLifetimes.exists Alpha current
            exact ⟨.deadMutBorrow α τ'_p τ'_c (some w),
              .deadMutBorrowSome rfl rfl hp hc hw,
              by simp [Value.toBC]⟩
    | cyclicMutLoan vis ℓ α τ_f τs =>
        simp only [Value.noLifetimeFor] at hnone
        cases vis with
        | true =>
            simp only [Value.toBC] at hend
            obtain ⟨σ', hout, hinner⟩ :=
              BC.Value.EndLifetimes.mutLoan_inv hend
            rw [show BC.endLifetime Alpha α = α by
              simp [BC.endLifetime, hnone]] at hout
            subst hout
            obtain ⟨τ'_f, τs', hf, hs2, hlatest⟩ :=
              List.EndLifetimes.liftLatest Alpha τ_f τs σ' hinner
            refine ⟨.cyclicMutLoan true ℓ α τ'_f τs',
              .cyclicMutLoan rfl rfl hf hs2.length_eq (fun i hi => ?_),
              by simp [Value.toBC, hlatest]⟩
            have hi' : i < τs'.length := by
              rw [← hs2.length_eq]; exact hi
            simpa only [List.get_eq_getElem] using hs2.get hi hi'
        | false =>
            simp only [Value.toBC] at hend
            obtain ⟨τ'_f, τs', hf, hs2, hlatest⟩ :=
              List.EndLifetimes.liftLatest Alpha τ_f τs τ' hend
            refine ⟨.cyclicMutLoan false ℓ α τ'_f τs',
              .cyclicMutLoan rfl rfl hf hs2.length_eq (fun i hi => ?_),
              by simp [Value.toBC, hlatest]⟩
            have hi' : i < τs'.length := by
              rw [← hs2.length_eq]; exact hi
            simpa only [List.get_eq_getElem] using hs2.get hi hi'
    | cyclicMutBorrow ℓ β τ_p τ_c current =>
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.toBC] at hend
        obtain ⟨τ'_p, τ'_c, hout, hp, hc⟩ :=
          BC.Value.EndLifetimes.mutBorrow_inv hend
        rw [show BC.endLifetime Alpha β = β by
          simp [BC.endLifetime, hnone.1]] at hout
        subst hout
        obtain ⟨w, hw⟩ := Value.EndLifetimes.exists Alpha current
        exact ⟨.cyclicMutBorrow ℓ β τ'_p τ'_c w,
          .cyclicMutBorrow rfl rfl hp hc hw,
          by simp [Value.toBC]⟩
    | virtualMutLoan α₀ α current τ_f τs =>
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.toBC] at hend
        obtain ⟨σ', hout, hinner⟩ :=
          BC.Value.EndLifetimes.mutLoan_inv hend
        rw [show BC.endLifetime Alpha (some α) = some α by
          simp [BC.endLifetime, hnone.2.1]] at hout
        subst hout
        obtain ⟨τ'_f, τs', hf, hs2, hlatest⟩ :=
          List.EndLifetimes.liftLatest Alpha τ_f τs σ' hinner
        obtain ⟨w, hw⟩ := Value.EndLifetimes.exists Alpha current
        refine ⟨.virtualMutLoan α₀ α w τ'_f τs',
          .virtualMutLoan rfl rfl hw hf hs2.length_eq
            (fun i hi => ?_),
          by simp [Value.toBC, hlatest]⟩
        have hi' : i < τs'.length := by
          rw [← hs2.length_eq]; exact hi
        simpa only [List.get_eq_getElem] using hs2.get hi hi'
    | fakeMutLoan α current =>
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.toBC] at hend
        obtain ⟨σ', hout, hinner⟩ :=
          BC.Value.EndLifetimes.mutLoan_inv hend
        rw [show BC.endLifetime Alpha α = α by
          simp [BC.endLifetime, hnone.1]] at hout
        subst hout
        obtain ⟨w, hw, hweq⟩ :=
          ih (sizeOf current) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) (v := current) rfl σ' hnone.2 hinner
        exact ⟨.fakeMutLoan α w, .fakeMutLoan rfl rfl hw,
          by simp [Value.toBC, hweq]⟩
    | shrLoan vis ℓ α current =>
        simp only [Value.noLifetimeFor] at hnone
        have hsz : sizeOf current < n := by
          simp only [Value.shrLoan.sizeOf_spec] at hsize
          omega
        cases vis with
        | true =>
            /- ToBc-SharedLoan-Visible: BC sees the loan wrapper, so the given BC
               ending must itself be a shared-loan ending. -/
            simp only [Value.toBC] at hend
            obtain ⟨σ', hout, hinner⟩ :=
              BC.Value.EndLifetimes.shrLoan_inv hend
            rw [show BC.endLifetime Alpha α = α by
              simp [BC.endLifetime, hnone.1]] at hout
            subst hout
            obtain ⟨w, hw, hweq⟩ :=
              ih (sizeOf current) hsz (v := current) rfl σ' hnone.2 hinner
            exact ⟨.shrLoan true ℓ α w, .shrLoan rfl rfl hw,
              by simp [Value.toBC, hweq]⟩
        | false =>
            /- ToBc-SharedLoan-Hidden: BC does not see the loan at all, so the
               given BC ending is already an ending of the inner value's image. -/
            simp only [Value.toBC] at hend
            obtain ⟨w, hw, hweq⟩ :=
              ih (sizeOf current) hsz (v := current) rfl τ' hnone.2 hend
            exact ⟨.shrLoan false ℓ α w, .shrLoan rfl rfl hw,
              by simp [Value.toBC, hweq]⟩
    | shrBorrow ℓ P α₀ τ₀ α τ =>
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.toBC] at hend
        obtain ⟨σ', hout, hinner⟩ :=
          BC.Value.EndLifetimes.shrBorrow_inv hend
        rw [show BC.endLifetime Alpha α = α by
          simp [BC.endLifetime, hnone.2]] at hout
        subst hout
        obtain ⟨τ'₀, h₀⟩ :=
          BC.Value.existsEndLifetimes Alpha τ₀
        exact ⟨.shrBorrow ℓ P α₀ τ'₀ α σ',
          .shrBorrow rfl rfl h₀ hinner,
          by simp [Value.toBC]⟩
    | deadShrBorrow α τ inner =>
        simp only [Value.toBC] at hend
        obtain ⟨σ', hout, hinner⟩ :=
          BC.Value.EndLifetimes.shrBorrow_inv hend
        have hα : BC.endLifetime Alpha α = α := by
          cases inner with
          | none =>
              simp only [Value.noLifetimeFor] at hnone
              simp [BC.endLifetime, hnone]
          | some current =>
              simp only [Value.noLifetimeFor] at hnone
              simp [BC.endLifetime, hnone.1]
        rw [hα] at hout
        subst hout
        cases inner with
        | none =>
            exact ⟨.deadShrBorrow α σ' none,
              .deadShrBorrowNone rfl rfl hinner,
              by simp [Value.toBC]⟩
        | some current =>
            obtain ⟨w, hw⟩ :=
              Value.EndLifetimes.exists Alpha current
            exact ⟨.deadShrBorrow α σ' (some w),
              .deadShrBorrowSome rfl rfl hinner hw,
              by simp [Value.toBC]⟩
    | box current =>
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.toBC] at hend
        obtain ⟨σ', hout, hinner⟩ :=
          BC.Value.EndLifetimes.box_inv hend
        subst hout
        obtain ⟨w, hw, hweq⟩ :=
          ih (sizeOf current) (by
            simp only [Value.box.sizeOf_spec] at hsize
            omega) (v := current) rfl σ' hnone hinner
        exact ⟨.box w, .box rfl rfl hw,
          by simp [Value.toBC, hweq]⟩
    | bot inner τ =>
        simp only [Value.toBC] at hend
        obtain ⟨τ'₀, hout, hcompat⟩ :=
          BC.Value.EndLifetimes.bot_inv hend
        subst hout
        cases inner with
        | none =>
            exact ⟨.bot none τ'₀, .botNone rfl rfl hcompat,
              by simp [Value.toBC]⟩
        | some current =>
            obtain ⟨w, hw⟩ :=
              Value.EndLifetimes.exists Alpha current
            exact ⟨.bot (some w) τ'₀,
              .botSome rfl rfl hw hcompat,
              by simp [Value.toBC]⟩
    | adt T n? cons αs τs vs =>
        simp only [Value.noLifetimeFor] at hnone
        have hsmall : ∀ w ∈ vs, sizeOf w < n := by
          intro w hw
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
          have hlt := Values.getElem_sizeOf_lt vs i hi
          simp only [Value.adt.sizeOf_spec] at hsize
          omega
        cases n? with
        | some m =>
          cases cons with
          | true =>
            simp only [Value.toBC] at hend
            obtain ⟨τe, υe, hout, hlenτ, hlenυ, hendsτ, hendsυ⟩ :=
              BC.Value.EndLifetimes.cons_inv hend
            subst hout
            obtain ⟨zs, hzslen, hzs, hzseq⟩ :=
              keyVals vs υe hsmall hnone (by simpa using hlenυ)
                (fun i hi hi' => by
                  have := hendsυ i (by simpa using hi)
                  simpa only [List.getElem_map] using this)
            exact ⟨.adt T (some m) true
              (BC.endLftArgs Alpha αs) τe zs,
              .adt rfl rfl hlenτ hendsτ hzslen
                (fun k hk => hzs k hk (by omega)),
              by simp [Value.toBC, hzseq]⟩
          | false =>
            simp only [Value.toBC] at hend
            obtain ⟨τe, hout, hlenτ, hendsτ⟩ :=
              BC.Value.EndLifetimes.adt_inv hend
            subst hout
            obtain ⟨zs, hzs⟩ :=
              Values.EndLifetimes.existsList Alpha vs
            exact ⟨.adt T (some m) false
              (BC.endLftArgs Alpha αs) τe zs,
              .adt rfl rfl hlenτ hendsτ hzs.length_eq (fun k hk => by
                  have hk' : k < zs.length := by
                    rw [← hzs.length_eq]; exact hk
                  simpa only [List.get_eq_getElem] using hzs.get hk hk'),
              by simp [Value.toBC]⟩
        | none =>
            simp only [Value.toBC] at hend
            obtain ⟨τe, hout, hlenτ, hendsτ⟩ :=
              BC.Value.EndLifetimes.adt_inv hend
            subst hout
            obtain ⟨zs, hzs⟩ :=
              Values.EndLifetimes.existsList Alpha vs
            exact ⟨.adt T none cons
              (BC.endLftArgs Alpha αs) τe zs,
              .adt rfl rfl hlenτ hendsτ hzs.length_eq (fun k hk => by
                  have hk' : k < zs.length := by
                    rw [← hzs.length_eq]; exact hk
                  simpa only [List.get_eq_getElem] using hzs.get hk hk'),
              by simp [Value.toBC]⟩

private theorem Value.endLifetimes_lift
    (Alpha : Finset Lifetime) :
    ∀ (v : Value) (τ' : BC.Value),
      v.ConsIndexed →
      v.noLifetimeFor Alpha →
      v.toBC.EndLifetimes D Alpha τ' →
      ∃ v', v.EndLifetimes D Alpha v' ∧ ToBC v' τ' := by
  intro v τ' hcons hnone hend
  obtain ⟨v', hendv, heq⟩ :=
    Value.EndLifetimes.existsToBC Alpha v τ' hnone hend
  have hto := ToBC.total (hendv.consIndexed hcons)
  rw [heq] at hto
  exact ⟨v', hendv, hto⟩

/-- Every environment has *some* lifetime-ending image: frames are preserved and
    each binding is sent to an arbitrary image of its type and value. Used for the
    bindings outside the current frame, which BC does not see. -/
private theorem Env.endLifetimes_exists (Alpha : Finset Lifetime) :
    ∀ el : List EnvElem,
      ∃ el', Env.EndLifetimes D Alpha (Env.mk el) (Env.mk el') := by
  intro el
  induction el with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons e rest ih =>
      obtain ⟨rest', hrest⟩ := ih
      cases e with
      | frame =>
          exact ⟨.frame :: rest',
            congrArg (fun l => true :: l) hrest.1, hrest.2⟩
      | binding b v =>
          obtain ⟨ty', hty⟩ := BC.Value.existsEndLifetimes Alpha b.ty
          obtain ⟨v', hv'⟩ := Value.EndLifetimes.exists Alpha v
          exact ⟨.binding ⟨b.binder, ty'⟩ v' :: rest',
            congrArg (fun l => false :: l) hrest.1,
            .cons ⟨rfl, hty, hv'⟩ hrest.2⟩

theorem Env.endLifetimes_lift
    {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hnone : Ω.noLifetimeFor Alpha)
    (hcons : ∀ p ∈ Ω.bindings, p.2.ConsIndexed)
    (hend : BC.Env.EndLifetimes D Alpha Ω.toBC Ω'_r) :
    ∃ Ω', Env.EndLifetimes D Alpha Ω Ω' ∧
      Ω'.toBC = Ω'_r := by
  cases Ω with
  | mk elems =>
      cases Ω'_r with
      | mk bindings_r =>
        unfold Env.noLifetimeFor at hnone
        have key : ∃ elems',
            Env.EndLifetimes D Alpha (Env.mk elems) (Env.mk elems') ∧
            bindingsToBC (Env.mk elems').curFrame.bindings = bindings_r := by
          induction elems generalizing bindings_r with
          | nil =>
              change List.Forall₂ _ [] bindings_r at hend
              cases hend
              exact ⟨[], ⟨rfl, .nil⟩, rfl⟩
          | cons e rest ih =>
              cases e with
              | frame =>
                  change List.Forall₂ _ [] bindings_r at hend
                  cases hend
                  obtain ⟨rest', hrest⟩ :=
                    Env.endLifetimes_exists (D := D) Alpha rest
                  exact ⟨.frame :: rest',
                    ⟨congrArg (fun l => true :: l) hrest.1, hrest.2⟩, rfl⟩
              | binding b v =>
                  have hv : v.noLifetimeFor Alpha :=
                    hnone (b, v) (by simp)
                  have hps : ∀ p ∈ (Env.mk rest).bindings,
                      p.2.noLifetimeFor Alpha := by
                    intro p hp
                    exact hnone p (by simp [hp])
                  have hvCons : v.ConsIndexed := hcons (b, v) (by simp)
                  have hpsCons : ∀ p ∈ (Env.mk rest).bindings,
                      p.2.ConsIndexed := by
                    intro p hp
                    exact hcons p (by simp [hp])
                  cases b with
                  | mk binder ty =>
                      cases binder with
                      | anon =>
                          have hend' : BC.Env.EndLifetimes D Alpha
                              (Env.mk rest).toBC ⟨bindings_r⟩ := by
                            simpa [Env.toBC, bindingsToBC] using hend
                          obtain ⟨rest', hrest, hto⟩ :=
                            ih hps hpsCons bindings_r hend'
                          obtain ⟨ty', hty⟩ :=
                            BC.Value.existsEndLifetimes Alpha ty
                          obtain ⟨v', hv'⟩ :=
                            Value.EndLifetimes.exists Alpha v
                          refine ⟨.binding ⟨.anon, ty'⟩ v' :: rest',
                            ?_, ?_⟩
                          · exact ⟨congrArg (fun l => false :: l) hrest.1,
                              .cons ⟨rfl, hty, hv'⟩ hrest.2⟩
                          · simpa [bindingsToBC] using hto
                      | named x =>
                          change List.Forall₂ _
                            ((x, v.toBC) ::
                              bindingsToBC (Env.mk rest).curFrame.bindings)
                            bindings_r at hend
                          cases hend with
                          | cons hhead htail =>
                              rename_i p_r bindings_r'
                              obtain ⟨x', τ'⟩ := p_r
                              obtain ⟨hx, hvalue⟩ := hhead
                              have hx' : x = x' := by simpa using hx
                              subst x'
                              obtain ⟨v', hv', hto_v'⟩ :=
                                Value.endLifetimes_lift
                                  Alpha v τ' hvCons hv hvalue
                              obtain ⟨ty', hty⟩ :=
                                BC.Value.existsEndLifetimes Alpha ty
                              obtain ⟨rest', hrest, hto⟩ :=
                                ih hps hpsCons bindings_r' htail
                              refine ⟨.binding ⟨.named x, ty'⟩ v' :: rest',
                                ?_, ?_⟩
                              · exact ⟨congrArg (fun l => false :: l) hrest.1,
                                  .cons ⟨rfl, hty, hv'⟩ hrest.2⟩
                              · simp only [Env.curFrame_cons_binding,
                                  Env.bindings_cons_binding, bindingsToBC,
                                  List.filterMap_cons]
                                rw [hto_v'.toBC_eq]
                                exact congrArg
                                  (fun tail => (x, τ') :: tail) hto
        obtain ⟨elems', hbindings, hto⟩ := key
        exact ⟨⟨elems'⟩, hbindings,
          congrArg BC.Env.mk hto⟩

end BorrowCheck.LLBCA

end
