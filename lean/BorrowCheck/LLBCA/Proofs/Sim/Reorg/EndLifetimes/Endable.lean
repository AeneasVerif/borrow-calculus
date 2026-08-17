import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Basic

namespace BorrowCheck.LLBCA

private theorem Values.Endable.get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {hidden : Bool}
    {vs : List Value} (h : Values.Endable D Δ Γ Alpha hidden vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].Endable D Δ Γ Alpha hidden := by
  simp only [Values.Endable] at h
  exact h vs[i] (List.getElem_mem hi)

private theorem Values.Endable.of_get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {hidden : Bool}
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      vs[i].Endable D Δ Γ Alpha hidden) :
    Values.Endable D Δ Γ Alpha hidden vs := by
  simp only [Values.Endable]
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact h i hi

private theorem Values.Frozen.get
    {Γ : BC.LftCtx} {vs : List Value}
    (h : Values.Frozen Γ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].Frozen Γ := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

private theorem latestFuture_allFrozenDeep
    {Γ : BC.LftCtx} {τ_f : BC.Value} {τs : List BC.Value}
    (hbase : BCValueAllFrozenDeep Γ τ_f)
    (hrest : ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil => exact hbase
  | cons τ τs ih =>
      exact ih (hrest τ (by simp))
        (fun τ' hmem => hrest τ' (by simp [hmem]))

private theorem BCValueAllFrozenDeep.endable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hfrozen : BCValueAllFrozenDeep Γ τ) :
    τ.Endable D Δ.toBC Γ Alpha := by
  have hnotPending : ∀ {α : Option Lifetime},
      BC.LftFrozenOpt Γ α →
      ¬ (α = none ∨ BC.LftMem α Alpha) := by
    intro α hα hpending
    cases α with
    | none => exact hα
    | some α =>
        rcases hpending with hnone | hmem
        · simp at hnone
        · exact hgroup.2.1 α hmem hα
  induction τ using BC.Value.induct with
  | lit => simp only [BC.Value.Endable]
  | var => simp only [BC.Value.Endable]
  | tuple τs ihs =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.Endable]
      exact BC.Values.EndableAll.of_mem (fun τ hmem => ihs τ hmem (hfrozen τ hmem))
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.Endable, hnotPending hfrozen.1]
      exact ihc hfrozen.2.2
  | shrBorrow =>
      simp only [BC.Value.Endable]
  | mutLoan α τ ih =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.Endable]
      exact ih hfrozen.2
  | shrLoan α τ ih =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.Endable]
      exact ih hfrozen.2
  | box τ ih =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.Endable]
      exact ih hfrozen
  | bot =>
      simp only [BC.Value.Endable]
  | adt T αs τs ihs =>
      -- `AdtLftOk` only constrains a declared constraint whose *longer*
      -- lifetime is pending.  Every lifetime argument of a frozen ADT is
      -- frozen, hence never pending, so the condition holds vacuously.
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.Endable, BC.AdtLftOk]
      -- no lifetime argument of a frozen ADT is pending
      have hnoPending : ¬ BC.AdtLftPending Alpha αs := by
        rintro ⟨i, hi, hpending⟩
        exact hnotPending (hfrozen.1 αs[i] (List.getElem_mem hi)) hpending
      exact ⟨fun hpending => absurd hpending hnoPending,
        BC.Values.EndableSel.of_mem (fun τ hmem =>
          ihs τ hmem (hfrozen.2 τ hmem)),
        fun hpending => absurd hpending hnoPending⟩
  | cons T n αs τs υs ihτ ihυ =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.Endable]
      exact BC.Values.EndableAll.of_mem (fun υ hmem =>
        ihυ υ hmem (hfrozen.2.2 υ hmem))

theorem Value.Endable.hidden {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} :
    ∀ {v : Value}, v.Endable D Δ Γ Alpha true := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
      cases v with
      | lit =>
          simp [Value.Endable]
      | var name v =>
          simp only [Value.Endable]
          exact ih (sizeOf v) (by
            simp only [Value.var.sizeOf_spec] at hsize
            omega) rfl
      | tuple vs =>
          simp only [Value.Endable]
          exact Values.Endable.of_get (fun i hi =>
            ih (sizeOf vs[i]) (by
              have hlt := Value.getElem_size_lt vs i hi
              omega) rfl)
      | adt T n? cons αs τs βs τs' vs =>
          simp only [Value.Endable]
          exact Values.Endable.of_get (fun i hi =>
            ih (sizeOf vs[i]) (by
              have hlt := Values.getElem_sizeOf_lt vs i hi
              simp only [Value.adt.sizeOf_spec] at hsize
              omega) rfl)
      | mutLoan =>
          simp [Value.Endable]
      | mutBorrow =>
          simp [Value.Endable]
      | deadMutBorrow α τ_p τ_c inner =>
          cases inner with
          | none =>
              simp [Value.Endable]
          | some value =>
              simp only [Value.Endable]
              exact ih (sizeOf value) (by
                simp at hsize ⊢
                omega) (v := value) rfl
      | virtualMutLoan α₀ α value τ_f τs =>
          simp only [Value.Endable]
          exact ⟨ih (sizeOf value) (by
                simp at hsize ⊢
                omega) rfl,
            by simp⟩
      | fakeMutLoan α value =>
          simp only [Value.Endable]
          exact ih (sizeOf value) (by
            simp at hsize ⊢
            omega) (v := value) rfl
      | shrLoan ℓ α value =>
          simp only [Value.Endable]
          exact ih (sizeOf value) (by
            simp at hsize ⊢
            omega) (v := value) rfl
      | shrBorrow =>
          simp [Value.Endable]
      | deadShrBorrow α τ inner =>
          cases inner with
          | none =>
              simp [Value.Endable]
          | some value =>
              simp only [Value.Endable]
              exact ih (sizeOf value) (by
                simp at hsize ⊢
                omega) (v := value) rfl
      | box value =>
          simp only [Value.Endable]
          exact ih (sizeOf value) (by
            simp at hsize ⊢
            omega) (v := value) rfl
      | bot inner τ =>
          cases inner with
          | none =>
              simp [Value.Endable]
          | some value =>
              simp only [Value.Endable]
              exact ih (sizeOf value) (by
                simp at hsize ⊢
                omega) (v := value) rfl

/-- A well-formed value containing only concrete frozen lifetimes is visible-endable. -/
theorem Value.Endable.of_wellFormed_frozen {Δ : TyVarCtx}
    {Γ Γwf : BC.LftCtx} {Alpha : Finset Lifetime} {v : Value}
    (hFrozenSubset : Γwf.frozen ⊆ Γ.frozen)
    (hwf : v.WellFormed D Δ Γwf) (hfrozen : v.Frozen Γwf)
    (hgroup : BC.IsEndableLftGroup Γ Alpha) :
    v.Endable D Δ Γ Alpha false := by
  have hfrozenTarget : v.Frozen Γ :=
    hfrozen.mono hFrozenSubset
  have key : ∀ n, ∀ {v : Value}, sizeOf v < n →
      v.WellFormed D Δ Γwf → v.Frozen Γ →
      v.Endable D Δ Γ Alpha false := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize hwf hfrozen
        cases v with
        | lit _ =>
            simp only [Value.Endable]
        | var name v =>
            simp only [Value.WellFormed] at hwf
            obtain ⟨_, _, hwfInner, _, _⟩ := hwf
            simp only [Value.Endable]
            apply ih ?_ hwfInner hfrozen
            have hvBound :
                sizeOf v + 1 ≤ sizeOf (Value.var name v) := by
              simp only [Value.var.sizeOf_spec]
              omega
            omega
        | adt T n? cons αs τs βs τs' vs =>
            simp only [Value.WellFormed] at hwf
            simp only [Value.Frozen] at hfrozen
            simp only [Value.Endable]
            intro v hmem
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
            refine ih ?_ (Values.WellFormed.get hwf.2.1 i hi)
              (Values.Frozen.get hfrozen.2.2.2.2 i hi)
            have hchild := Values.getElem_sizeOf_lt vs i hi
            simp only [Value.adt.sizeOf_spec] at hsize
            omega
        | tuple vs =>
            simp only [Value.Endable]
            intro v hmem
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
            exact ih (by
                have hchild := Value.getElem_size_lt vs i hi
                omega)
              (Values.WellFormed.get hwf i hi)
              (Values.Frozen.get hfrozen i hi)
        | mutLoan _ _ _ τ_f τs =>
            simp only [Value.Endable]
            exact fun _ =>
              BCValueAllFrozenDeep.endable hgroup
                (latestFuture_allFrozenDeep hfrozen.2.2.1
                  hfrozen.2.2.2)
        | mutBorrow _ _ α _ v =>
            have hpending :
                ¬ (α = none ∨ BC.LftMem α Alpha) := by
              intro hpending
              cases α with
              | none => exact hfrozen.2.1
              | some α =>
                  rcases hpending with hnone | hmem
                  · simp at hnone
                  · exact hgroup.2.1 α hmem hfrozen.2.1
            simp only [Value.Endable, hpending]
            exact ih (by simp_all; omega) hwf.2.2.1 hfrozen.2.2.2
        | deadMutBorrow _ _ _ inner =>
            cases inner with
            | none => simp only [Value.Endable]
            | some _ =>
                simp only [Value.Endable]
                exact Value.Endable.hidden
        | virtualMutLoan _ _ _ τ_f τs =>
            simp only [Value.Endable]
            exact ⟨Value.Endable.hidden,
              fun _ =>
                BCValueAllFrozenDeep.endable hgroup
                  (latestFuture_allFrozenDeep hfrozen.2.2.2.1
                    hfrozen.2.2.2.2)⟩
        | fakeMutLoan α v =>
            simp only [Value.Endable]
            change v.WellFormed D Δ Γwf at hwf
            apply ih ?_ hwf hfrozen.2
            have hvBound :
                sizeOf v + 1 ≤ sizeOf (Value.fakeMutLoan α v) := by
              simp only [Value.fakeMutLoan.sizeOf_spec]
              omega
            omega
        | shrLoan ℓ α v =>
            simp only [Value.Endable]
            change v.WellFormed D Δ Γwf at hwf
            change BC.LftFrozenOpt Γ α ∧ v.Frozen Γ at hfrozen
            apply ih ?_ hwf hfrozen.2
            have hvBound :
                sizeOf v + 1 ≤ sizeOf (Value.shrLoan ℓ α v) := by
              simp only [Value.shrLoan.sizeOf_spec]
              omega
            omega
        | shrBorrow =>
            simp only [Value.Endable]
        | deadShrBorrow _ _ inner =>
            cases inner with
            | none => simp only [Value.Endable]
            | some _ =>
                simp only [Value.Endable]
                exact Value.Endable.hidden
        | box v =>
            simp only [Value.Endable]
            change v.WellFormed D Δ Γwf at hwf
            change v.Frozen Γ at hfrozen
            apply ih ?_ hwf hfrozen
            have hvBound : sizeOf v + 1 ≤ sizeOf (Value.box v) := by
              simp only [Value.box.sizeOf_spec]
              omega
            omega
        | bot inner _ =>
            cases inner with
            | none => simp only [Value.Endable]
            | some _ =>
                simp only [Value.Endable]
                exact Value.Endable.hidden
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hwf hfrozenTarget

theorem Value.Endable.of_toBC {Δ : TyVarCtx}
    {Γ Γwf : BC.LftCtx} {Alpha : Finset Lifetime}
    {v : Value} {τ : BC.Value}
    (hto : ToBC v τ)
    (hFrozenSubset : Γwf.frozen ⊆ Γ.frozen)
    (hwf : v.WellFormed D Δ Γwf)
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hend : τ.Endable D Δ.toBC Γ Alpha) :
    v.Endable D Δ Γ Alpha false := by
  revert hwf
  induction hto with
  | lit hv hτ =>
      intro hwf
      subst_vars
      simp [Value.Endable]
  | var hv hτ =>
      intro hwf
      rename_i name inner
      subst_vars
      obtain ⟨_, _, hwfInner, _, hfrozen, _⟩ := hwf
      simp only [Value.Endable]
      exact Value.Endable.of_wellFormed_frozen
        hFrozenSubset hwfInner hfrozen hgroup
  | tuple hv hτ hlen htos ih =>
      intro hwf
      subst_vars
      simp only [Value.Endable]
      simp only [BC.Value.Endable] at hend
      exact Values.Endable.of_get (fun i hi =>
        ih i hi (BC.Values.EndableAll.get hend i (by grind))
          (Values.WellFormed.get hwf i hi))
  | adt hv hτ =>
      intro hwf
      subst_vars
      simp only [Value.Endable]
      simp only [BC.Value.Endable] at hend
      simp only [Value.WellFormed] at hwf
      intro w hmem
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
      exact Value.Endable.of_wellFormed_frozen hFrozenSubset
        (Values.WellFormed.get hwf.2.1 i hi)
        (by
          /- **REMAINING WORK.**  `ToBC-Adt` converts a *folded* ADT, so there
             is no induction hypothesis for the field values here, and the field
             values of a well-formed ADT need not be frozen — so
             `of_wellFormed_frozen` cannot supply this premise.

             The route that would work goes through the declared field types:
             `cons = false` here, so well-formedness gives
             `HasType D Δ Γwf vs[k] τf[k]` for `τf = fieldTypes n βs τs'`, and it
             would suffice to know `Endable τf[k]` and transport endability
             backwards along `HasType`.

             The first step is now available: `TypeDecl.fieldTypes_endable`
             (`BC/Proofs/EndableSubst.lean`) is proved, and all three of its
             non-trivial premises are exactly the three conjuncts of
             `BC.Value.Endable`'s ADT case, so a use site that knows the folded
             ADT is endable can supply them (as the `consAdt` case of
             `BCValueEndableSource_childSources` in
             `Sim/Reorg/EndLifetimes/Schedule.lean` now does).

             What blocks this position is the *shape of the goal*: it is
             `BC.Value.AllFrozen`, not `BC.Value.Endable`, because the
             surrounding proof reaches the field through
             `Value.Endable.of_wellFormed_frozen`.  Endability of `τf[k]` does
             not discharge frozenness of `vs[k]`.  Closing it means
             restructuring this branch to consume endability of the declared
             field type directly, and then transporting it backwards along the
             `HasType` that well-formedness provides — that backwards transport
             does not exist yet. -/
          sorry)
        hgroup
  | cons hv hlen htos hτ ih =>
      intro hwf
      subst_vars
      simp only [Value.Endable]
      simp only [BC.Value.Endable] at hend
      simp only [Value.WellFormed] at hwf
      refine Values.Endable.of_get (fun i hi => ?_)
      refine ih i hi ?_ (Values.WellFormed.get hwf.2.1 i hi)
      exact BC.Values.EndableAll.get hend i (by omega)
  | mutLoan hv hτ =>
      intro hwf
      subst_vars
      simp only [Value.Endable]
      simp only [BC.Value.Endable] at hend
      exact fun _ => hend
  | mutBorrow hv htoInner hτ ih =>
      intro hwf
      subst_vars
      rename_i α τ_p v_c τ_c
      by_cases hpending : α = none ∨ BC.LftMem α Alpha
      · simp [BC.Value.Endable, Value.Endable,
          hpending] at hend ⊢
        exact ⟨τ_c, htoInner, hend⟩
      · simp [BC.Value.Endable, Value.Endable,
          hpending] at hend ⊢
        exact ih hend hwf.2.2.1
  | deadMutBorrow hv hτ =>
      intro hwf
      subst_vars
      rename_i inner
      cases inner with
      | none =>
          simp [Value.Endable]
      | some v =>
          simp only [Value.Endable]
          exact Value.Endable.hidden
  | virtualMutLoan hv hτ =>
      intro hwf
      subst_vars
      simp only [Value.Endable]
      simp only [BC.Value.Endable] at hend
      exact ⟨Value.Endable.hidden, fun _ => hend⟩
  | fakeMutLoan hv htoInner hτ ih =>
      intro hwf
      subst_vars
      simp only [Value.Endable]
      simp only [BC.Value.Endable] at hend
      exact ih hend hwf
  | shrLoan hv htoInner hτ ih =>
      intro hwf
      subst_vars
      simp only [Value.Endable]
      simp only [BC.Value.Endable] at hend
      exact ih hend hwf
  | shrBorrow hv hτ =>
      intro hwf
      subst_vars
      simp [Value.Endable]
  | deadShrBorrow hv hτ =>
      intro hwf
      subst_vars
      rename_i inner
      cases inner with
      | none =>
          simp [Value.Endable]
      | some v =>
          simp only [Value.Endable]
          exact Value.Endable.hidden
  | box hv htoInner hτ ih =>
      intro hwf
      subst_vars
      simp only [Value.Endable]
      simp only [BC.Value.Endable] at hend
      exact ih hend hwf
  | bot hv hτ =>
      intro hwf
      subst_vars
      rename_i inner τ_inner
      cases inner with
      | none =>
          simp [Value.Endable]
      | some v =>
          simp only [Value.Endable]
          exact Value.Endable.hidden

theorem Value.Endable.read {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {hidden : Bool} {v r : Value} {P : BC.PathElems}
    (hend : v.Endable D Δ Γ Alpha hidden)
    (hread : Read v P r) :
    ∃ hidden', r.Endable D Δ Γ Alpha hidden' := by
  induction hread generalizing hidden with
  | base hP hr =>
      subst_vars
      exact ⟨hidden, hend⟩
  | var hv hP hinner ih =>
      subst_vars
      simp only [Value.Endable] at hend
      exact ih hend
  | derefBox hv hP hinner ih =>
      subst_vars
      simp only [Value.Endable] at hend
      exact ih hend
  | @derefMutBorrow source target ℓ α₀ α τ_p current
      projs Pi hv hP hinner ih =>
      subst source
      subst projs
      cases hidden with
      | true =>
          exact ⟨true, Value.Endable.hidden⟩
      | false =>
          by_cases hpending : α = none ∨ BC.LftMem α Alpha
          · exact ⟨true, Value.Endable.hidden⟩
          · simp [Value.Endable, hpending] at hend
            exact ih hend
  | deadMutBorrow hv hP hinner ih =>
      subst_vars
      simp only [Value.Endable] at hend
      exact ih hend
  | deadShrBorrow hv hP hinner ih =>
      subst_vars
      simp only [Value.Endable] at hend
      exact ih hend
  | virtualMutLoan hv hP hinner ih =>
      subst_vars
      simp only [Value.Endable] at hend
      exact ih hend.1
  | fakeMutLoan hv hP hinner ih =>
      subst_vars
      simp only [Value.Endable] at hend
      exact ih hend
  | bot hv hP hinner ih =>
      subst_vars
      simp only [Value.Endable] at hend
      exact ih hend
  | shrLoan hv hP hinner ih =>
      subst_vars
      simp only [Value.Endable] at hend
      exact ih hend
  | fieldTuple hv hlookup hP hinner ih =>
      subst_vars
      simp only [Value.Endable] at hend
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      apply ih
      rw [← hget]
      exact Values.Endable.get hend _ hi

  | fieldAdt hv hlookup hP hinner ih =>
      subst_vars
      simp only [Value.Endable] at hend
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      apply ih
      rw [← hget]
      exact Values.Endable.get hend _ hi

theorem Endable.read {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env}
    (hend : Endable D Δ Γ Alpha Ω)
    {π : BC.Path} {v : Value}
    (hread : EnvRead Ω π v) :
    ∃ hidden, v.Endable D Δ Γ Alpha hidden := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨p, hp, hroot⟩ :=
        Option.map_eq_some_iff.mp hlook
      subst hroot
      have hrootEndable :=
        hend p (List.mem_of_getElem? hp)
      exact hrootEndable.read hinner

theorem Env.ReorgInvariant.read_endable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : BC.Path} {v : Value}
    (hread : EnvRead Ω π v) :
    ∃ hidden, v.Endable D Δ Γ Alpha hidden :=
  hinv.2.2.1.read hread

theorem Value.Endable.hide {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {v : Value}
    (_ : v.Endable D Δ Γ Alpha false) :
    v.Endable D Δ Γ Alpha true :=
  Value.Endable.hidden

end BorrowCheck.LLBCA
