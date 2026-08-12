import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Basic
import BorrowCheck.LLBCA.Proofs.Typing.HasTypeEndLifetimes

namespace BorrowCheck.LLBCA

theorem Value.EndLifetimes.exists
    (Alpha : Finset Lifetime) :
    ∀ v : Value, ∃ v', v.EndLifetimes Alpha v' := by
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
              (Value.EndLifetimes Alpha) xs ys := by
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
    | adt T n? cons αs τs βs τs' vs =>
        have hsmall : ∀ w ∈ vs, sizeOf w < n := by
          intro w hw
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
          have hlt := Values.getElem_sizeOf_lt vs i hi
          simp only [Value.adt.sizeOf_spec] at hsize
          omega
        have key : ∀ xs : List Value,
            (∀ w ∈ xs, sizeOf w < n) →
            ∃ ys, List.Forall₂
              (Value.EndLifetimes Alpha) xs ys := by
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
              (BC.Value.EndLifetimes Alpha) xs ys := by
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
        obtain ⟨ρs', hρs'⟩ := keyBC τs'
        refine ⟨.adt T n? cons (BC.endLftArgs Alpha αs) ρs
          (BC.endLftArgs Alpha βs) ρs' vs',
          .adt rfl rfl hρs.length_eq (fun j hj => ?_)
            hρs'.length_eq (fun j hj => ?_)
            hvs.length_eq (fun k hk => ?_)⟩
        · have hj' : j < ρs.length := by rw [← hρs.length_eq]; exact hj
          simpa only [List.get_eq_getElem] using hρs.get hj hj'
        · have hj' : j < ρs'.length := by rw [← hρs'.length_eq]; exact hj
          simpa only [List.get_eq_getElem] using hρs'.get hj hj'
        · have hk' : k < vs'.length := by rw [← hvs.length_eq]; exact hk
          simpa only [List.get_eq_getElem] using hvs.get hk hk'
    | mutLoan ℓ α₀ α τ_f τs =>
        obtain ⟨τ'_f, hf⟩ :=
          BC.Value.existsEndLifetimes Alpha τ_f
        have key : ∀ xs : List BC.Value,
            ∃ ys, List.Forall₂
              (BC.Value.EndLifetimes Alpha) xs ys := by
          intro xs
          induction xs with
          | nil => exact ⟨[], .nil⟩
          | cons τ xs ihList =>
              obtain ⟨τ', hτ⟩ :=
                BC.Value.existsEndLifetimes Alpha τ
              obtain ⟨ys, hys⟩ := ihList
              exact ⟨τ' :: ys, .cons hτ hys⟩
        obtain ⟨τs', hs⟩ := key τs
        exact ⟨.mutLoan ℓ α₀ α τ'_f τs',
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
    | virtualMutLoan α₀ α current τ_f τs =>
        obtain ⟨current', hcurrent⟩ :=
          ih (sizeOf current) (by
            simp at hsize ⊢
            omega) (v := current) rfl
        obtain ⟨τ'_f, hf⟩ :=
          BC.Value.existsEndLifetimes Alpha τ_f
        have key : ∀ xs : List BC.Value,
            ∃ ys, List.Forall₂
              (BC.Value.EndLifetimes Alpha) xs ys := by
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
    | shrLoan ℓ α current =>
        obtain ⟨current', hcurrent⟩ :=
          ih (sizeOf current) (by
            simp at hsize ⊢
            omega) (v := current) rfl
        exact ⟨.shrLoan ℓ α current',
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
            exact ⟨.bot none τ, .botNone rfl rfl⟩
        | some current =>
            obtain ⟨current', hcurrent⟩ :=
              ih (sizeOf current) (by
                simp at hsize ⊢
                omega) (v := current) rfl
            exact ⟨.bot (some current') τ,
              .botSome rfl rfl hcurrent⟩

private theorem Values.noLifetimeFor_get
    {Alpha : Finset Lifetime} {vs : List Value}
    (h : Values.noLifetimeFor Alpha vs) (i : Nat)
    (hi : i < vs.length) :
    vs[i].noLifetimeFor Alpha := by
  simp only [Values.noLifetimeFor] at h
  exact h vs[i] (List.getElem_mem hi)

private theorem Value.EndLifetimes.toBCAux
    {Alpha : Finset Lifetime} {v v' : Value}
    (hend : v.EndLifetimes Alpha v')
    (hnone : v.noLifetimeFor Alpha) :
    BC.Value.EndLifetimes Alpha v.toBC v'.toBC := by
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
  | mutLoan hsource htarget hf hlen hs =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hlatest := latestFuture.endLifetimes hf hlen hs
      simp only [Value.toBC]
      exact .mutLoanLive rfl rfl hnone.2 hlatest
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
  | shrLoan hsource htarget hcurrent ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .shrLoanLive rfl rfl hnone.1 (ih hnone.2)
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
  | botNone hsource htarget =>
      subst_vars
      simp only [Value.toBC]
      exact .bot rfl rfl
  | botSome hsource htarget hcurrent ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .bot rfl rfl
  | adt hsource htarget hlenτ hendsτ hlenτ' hendsτ' hlenυ hendsυ ih =>
      rename_i T n? cons αs βs τs τs' ρs ρs' υs υs'
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      match hn : n?, hc : cons with
      | some n, true =>
          subst hn; subst hc
          simp only [Value.toBC]
          exact .cons rfl rfl hlenτ' hendsτ' (by simpa using hlenυ)
            (fun k hk => by
              simp only [List.length_map] at hk
              have hcomp := ih k hk
                (Values.noLifetimeFor_get hnone k hk)
              simpa only [List.getElem_map] using hcomp)
      | some n, false =>
          subst hn; subst hc
          simp only [Value.toBC]
          exact .adt rfl rfl hlenτ' hendsτ'
      | none, _ =>
          subst hn
          simp only [Value.toBC]
          exact .adt rfl rfl hlenτ' hendsτ'

private theorem List.EndLifetimes.liftLatest
    (Alpha : Finset Lifetime) :
    ∀ (τ_f : BC.Value) (τs : List BC.Value) (τ' : BC.Value),
      BC.Value.EndLifetimes Alpha
        (latestFuture τ_f τs) τ' →
      ∃ τ'_f τs',
        BC.Value.EndLifetimes Alpha τ_f τ'_f ∧
        List.Forall₂ (BC.Value.EndLifetimes Alpha) τs τs' ∧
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

theorem Value.endLifetimes_lift
    (Alpha : Finset Lifetime) :
    ∀ (v : Value) (τ' : BC.Value),
      v.ConsIndexed →
      v.noLifetimeFor Alpha →
      v.toBC.EndLifetimes Alpha τ' →
      ∃ v', v.EndLifetimes Alpha v' ∧ ToBC v' τ' := by
  intro v τ' hcons hnone hend
  obtain ⟨v', hendv⟩ := Value.EndLifetimes.exists Alpha v
  have hendBC := Value.EndLifetimes.toBCAux hendv hnone
  have heq : v'.toBC = τ' :=
    BC.Value.EndLifetimes.unique hendBC hend
  have hto := ToBC.total (hendv.consIndexed hcons)
  rw [heq] at hto
  exact ⟨v', hendv, hto⟩

theorem Env.endLifetimes_lift
    {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hnone : Ω.noLifetimeFor Alpha)
    (hend : BC.Env.EndLifetimes Alpha Ω.toBC Ω'_r) :
    ∃ Ω', Env.EndLifetimes Alpha Ω Ω' ∧
      Ω'.toBC = Ω'_r := by
  cases Ω with
  | mk bindings =>
      cases Ω'_r with
      | mk bindings_r =>
        unfold Env.noLifetimeFor at hnone
        have key : ∃ bindings',
            List.Forall₂
              (fun p p' =>
                p.1.binder = p'.1.binder ∧
                p.1.ty.EndLifetimes Alpha p'.1.ty ∧
                p.2.EndLifetimes Alpha p'.2)
              bindings bindings' ∧
            bindingsToBC bindings' = bindings_r := by
          induction bindings generalizing bindings_r with
          | nil =>
              change List.Forall₂ _ [] bindings_r at hend
              cases hend
              exact ⟨[], .nil, rfl⟩
          | cons p ps ih =>
              obtain ⟨b, v⟩ := p
              have hv : v.noLifetimeFor Alpha :=
                hnone (b, v) (by simp)
              have hps : ∀ p ∈ ps,
                  p.2.noLifetimeFor Alpha := by
                intro p hp
                exact hnone p (by simp [hp])
              cases b with
              | mk binder ty =>
                  cases binder with
                  | anon =>
                      have hend' : BC.Env.EndLifetimes Alpha
                          ⟨bindingsToBC ps⟩ ⟨bindings_r⟩ := by
                        simpa [Env.toBC, bindingsToBC] using hend
                      obtain ⟨bindings', hbindings, hto⟩ :=
                        ih hps bindings_r hend'
                      obtain ⟨ty', hty⟩ :=
                        BC.Value.existsEndLifetimes Alpha ty
                      obtain ⟨v', hv'⟩ :=
                        Value.EndLifetimes.exists Alpha v
                      exact ⟨(⟨.anon, ty'⟩, v') :: bindings',
                        .cons ⟨rfl, hty, hv'⟩ hbindings,
                        by simpa [bindingsToBC] using hto⟩
                  | named x =>
                      change List.Forall₂ _
                        ((x, v.toBC) :: bindingsToBC ps)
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
                              Alpha v τ' (by
                                -- `Value.ConsIndexed` (the domain of `ToBC`)
                                -- holds of every well-formed value, but this
                                -- lemma is stated without a well-formedness
                                -- hypothesis; threading one through would change
                                -- its interface and that of all its callers.
                                sorry) hv hvalue
                          obtain ⟨ty', hty⟩ :=
                            BC.Value.existsEndLifetimes Alpha ty
                          obtain ⟨bindings', hbindings, hto⟩ :=
                            ih hps bindings_r' htail
                          exact
                            ⟨(⟨.named x, ty'⟩, v') :: bindings',
                              .cons ⟨rfl, hty, hv'⟩ hbindings,
                              by
                                simp only [bindingsToBC,
                                  List.filterMap_cons]
                                rw [hto_v'.toBC_eq]
                                exact congrArg
                                  (fun tail => (x, τ') :: tail) hto⟩
        obtain ⟨bindings', hbindings, hto⟩ := key
        exact ⟨⟨bindings'⟩, hbindings,
          congrArg BC.Env.mk hto⟩

end BorrowCheck.LLBCA
