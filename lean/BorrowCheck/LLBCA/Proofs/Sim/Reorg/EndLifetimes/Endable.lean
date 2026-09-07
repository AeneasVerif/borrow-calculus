module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Basic
public import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Values.Endable.get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {vs : List Value} (h : Values.Endable D Δ Γ Alpha vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].Endable D Δ Γ Alpha := by
  simp only [Values.Endable] at h
  exact h vs[i] (List.getElem_mem hi)

private theorem Values.Endable.of_get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      vs[i].Endable D Δ Γ Alpha) :
    Values.Endable D Δ Γ Alpha vs := by
  simp only [Values.Endable]
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact h i hi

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

/-- A frozen BC type is endable. The ADT clauses of `BC.Value.Endable` read the
    declaration of every ADT they reach, so the type has to be declared
    throughout: that is what `hwf` supplies. -/
private theorem BCValueAllFrozenDeep.endable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hwf : τ.WellFormed D Δ.toBC)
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
      simp only [BC.Value.WellFormed.tuple_iff] at hwf
      simp only [BC.Value.Endable]
      exact BC.Values.EndableAll.of_mem
        (fun τ hmem => ihs τ hmem (hwf τ hmem) (hfrozen τ hmem))
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.WellFormed.mutBorrow_iff] at hwf
      simp only [BC.Value.Endable]
      exact ⟨fun hpending => absurd hpending (hnotPending hfrozen.1),
        ihc hwf.2.2 hfrozen.2.2⟩
  | shrBorrow =>
      simp only [BC.Value.Endable]
  | mutLoan α τ ih =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.WellFormed.mutLoan_iff] at hwf
      simp only [BC.Value.Endable]
      exact ih hwf hfrozen.2
  | shrLoan α τ ih =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.WellFormed.shrLoan_iff] at hwf
      simp only [BC.Value.Endable]
      exact ih hwf hfrozen.2
  | box τ ih =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.WellFormed.box_iff] at hwf
      simp only [BC.Value.Endable]
      exact ih hwf hfrozen
  | bot =>
      simp only [BC.Value.Endable]
  | adt T αs τs ihs =>
      -- `AdtLftOk` only constrains a declared constraint whose *longer*
      -- lifetime is pending. Every lifetime argument of a frozen ADT is
      -- frozen, hence never pending, so the condition holds vacuously.
      simp only [BCValueAllFrozenDeep] at hfrozen
      obtain ⟨⟨T_d, hd, _, _⟩, hwfτs⟩ := BC.Value.WellFormed.adt_iff.mp hwf
      simp only [BC.Value.Endable, BC.AdtLftOk]
      -- no lifetime argument of a frozen ADT is pending
      have hnoPending : ¬ BC.AdtLftPending Alpha αs := by
        rintro ⟨i, hi, hpending⟩
        exact hnotPending (hfrozen.1 αs[i] (List.getElem_mem hi)) hpending
      exact ⟨⟨T_d, hd, fun hpending => absurd hpending hnoPending⟩,
        T_d, hd,
        BC.Values.EndableSel.of_mem (fun τ hmem =>
          ihs τ hmem (hwfτs τ hmem) (hfrozen.2 τ hmem)),
        fun hpending => absurd hpending hnoPending⟩
  | cons T n αs τs υs ihτ ihυ =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      obtain ⟨_, _, hwfυs⟩ := BC.Value.WellFormed.cons_iff.mp hwf
      simp only [BC.Value.Endable]
      exact BC.Values.EndableAll.of_mem (fun υ hmem =>
        ihυ υ hmem (hwfυs υ hmem) (hfrozen.2.2 υ hmem))

/-! ### Endability -/

/-- A well-formed value containing only concrete frozen lifetimes is endable. -/
theorem Value.Endable.of_wellFormed_frozen {Δ : TyVarCtx} {allowDead : Bool}
    {Γ Γwf : BC.LftCtx} {Α : BC.LftSet} {Alpha : Finset Lifetime} {v : Value}
    (hFrozenSubset : Γwf.frozen ⊆ Γ.frozen)
    (hwf : v.WellFormed D Δ Γwf Α allowDead) (hfrozen : v.Frozen Γwf)
    (hgroup : BC.IsEndableLftGroup Γ Alpha) :
    v.Endable D Δ Γ Alpha := by
  have hfrozenTarget : v.Frozen Γ :=
    hfrozen.mono hFrozenSubset
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet} {allowDead : Bool},
      sizeOf v < n →
      v.WellFormed D Δ Γwf Α allowDead → v.Frozen Γ →
      v.Endable D Δ Γ Alpha := by
    intro n
    induction n with
    | zero =>
        intro v Α allowDead hsize
        omega
    | succ n ih =>
        intro v Α allowDead hsize hwf hfrozen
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
        | adt T n? cons αs τs vs =>
            simp only [Value.WellFormed] at hwf
            simp only [Value.Frozen] at hfrozen
            cases cons with
            | false =>
                simp only [Value.Endable]
                refine BCValueAllFrozenDeep.endable hgroup hwf.2.2 ?_
                simp only [BCValueAllFrozenDeep]
                exact ⟨hfrozen.1, hfrozen.2.1⟩
            | true =>
                simp only [Value.Endable]
                intro v hmem
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
                refine ih ?_ (Values.WellFormed.get hwf.2.1 i hi)
                  (Values.Frozen.get hfrozen.2.2 i hi)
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
        | mutLoan _ _ _ _ τ_f τs =>
            simp only [Value.Endable]
            exact BCValueAllFrozenDeep.endable hgroup
              (BC.Value.WellFormed.latestFuture hwf.2.2.2.1 hwf.2.2.2.2)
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
            simp only [Value.Endable]
            exact ⟨fun hp => absurd hp hpending,
              ih (by simp_all; omega) hwf.2.2.1 hfrozen.2.2.2⟩
        | deadMutBorrow _ _ _ inner =>
            /- As for the cyclic case: `Value.Endable` is the BC endability of
               the projection `mut_borrow α τ_p τ_c`, all of whose components
               are frozen. -/
            simp only [Value.Endable]
            refine BCValueAllFrozenDeep.endable hgroup
              (BC.Value.WellFormed.mutBorrow_iff.mpr (deadMutBorrow_wf_inv hwf)) ?_
            simp only [BCValueAllFrozenDeep]
            cases inner with
            | none => exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2⟩
            | some _ => exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2.1⟩
        | cyclicMutLoan _ _ _ τ_f τs =>
            -- `Value.Frozen` of a cyclic mutable loan is `False`.
            exact hfrozen.elim
        | cyclicMutBorrow _ β τ_p τ_c v =>
            /- `Value.Endable` of a cyclic mutable borrow is the BC endability
               of its projection `mut_borrow β τ_p τ_c`, and all three of its
               components are frozen. -/
            simp only [Value.Endable]
            refine BCValueAllFrozenDeep.endable hgroup
              (BC.Value.WellFormed.mutBorrow_iff.mpr
                ⟨hwf.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩) ?_
            simp only [BCValueAllFrozenDeep]
            exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2.1⟩
        | virtualMutLoan _ _ _ τ_f τs =>
            simp only [Value.Endable]
            exact BCValueAllFrozenDeep.endable hgroup
              (BC.Value.WellFormed.latestFuture hwf.2.2.2.2.2.1
                hwf.2.2.2.2.2.2)
              (latestFuture_allFrozenDeep hfrozen.2.2.2.1
                hfrozen.2.2.2.2)
        | fakeMutLoan α v =>
            simp only [Value.Endable]
            change v.WellFormed D Δ Γwf Α allowDead at hwf
            apply ih ?_ hwf hfrozen.2
            have hvBound :
                sizeOf v + 1 ≤ sizeOf (Value.fakeMutLoan α v) := by
              simp only [Value.fakeMutLoan.sizeOf_spec]
              omega
            omega
        | shrLoan vis ℓ α v =>
            simp only [Value.Endable]
            change (vis = false → _) ∧
              v.WellFormed D Δ Γwf (if vis then insert α Α else Α)
                allowDead at hwf
            change BC.LftFrozenOpt Γ α ∧ v.Frozen Γ at hfrozen
            apply ih ?_ hwf.2 hfrozen.2
            have hvBound :
                sizeOf v + 1 ≤ sizeOf (Value.shrLoan vis ℓ α v) := by
              simp only [Value.shrLoan.sizeOf_spec]
              omega
            omega
        | shrBorrow =>
            simp only [Value.Endable]
        | deadShrBorrow _ _ inner =>
            cases inner with
            | none => simp only [Value.Endable]
            | some _ => simp only [Value.Endable]
        | box v =>
            simp only [Value.Endable]
            change v.WellFormed D Δ Γwf Α allowDead at hwf
            change v.Frozen Γ at hfrozen
            apply ih ?_ hwf hfrozen
            have hvBound : sizeOf v + 1 ≤ sizeOf (Value.box v) := by
              simp only [Value.box.sizeOf_spec]
              omega
            omega
        | bot inner _ =>
            cases inner with
            | none => simp only [Value.Endable]
            | some _ => simp only [Value.Endable]
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hwf hfrozenTarget

theorem Value.Endable.of_toBC {Δ : TyVarCtx} {allowDead : Bool}
    {Γ Γwf : BC.LftCtx} {Α : BC.LftSet} {Alpha : Finset Lifetime}
    {v : Value} {τ : BC.Value}
    (hto : ToBC v τ)
    (hFrozenSubset : Γwf.frozen ⊆ Γ.frozen)
    (hwf : v.WellFormed D Δ Γwf Α allowDead)
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hend : τ.Endable D Δ.toBC Γ Alpha) :
    v.Endable D Δ Γ Alpha := by
  revert hwf
  induction hto generalizing Α with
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
      exact hend
  | cons hv hlen htos hτ ih =>
      intro hwf
      subst_vars
      simp only [Value.Endable]
      simp only [BC.Value.Endable] at hend
      simp only [Value.WellFormed] at hwf
      refine Values.Endable.of_get (fun i hi => ?_)
      refine ih i hi ?_ (Values.WellFormed.get hwf.2.1 i hi)
      exact BC.Values.EndableAll.get hend i (by omega)
  | mutLoanVisible hv hτ =>
      /- ToBc-MutLoan-Visible: BC sees the loan wrapper, whose endability is
         exactly that of the latest future view. -/
      intro hwf
      subst_vars
      simp only [Value.Endable]
      simp only [BC.Value.Endable] at hend
      exact hend
  | mutLoanHidden hv hτ =>
      /- ToBc-MutLoan-Hidden: the loan vanishes from the BC view, so the BC image
         is already the latest future view. -/
      intro hwf
      subst_vars
      simp only [Value.Endable]
      exact hend
  | cyclicMutLoanVisible hv hτ =>
      intro hwf
      subst_vars
      simp only [Value.Endable]
      simp only [BC.Value.Endable] at hend
      exact hend
  | cyclicMutLoanHidden hv hτ =>
      intro hwf
      subst_vars
      simp only [Value.Endable]
      exact hend
  | cyclicMutBorrow hv hτ =>
      /- ToBc-CyclicMutBorrow hides the retained value, and `Value.Endable` of a
         cyclic mutable borrow is *defined* as the BC endability of its
         projection, so the BC hypothesis is the goal. -/
      intro hwf
      subst_vars
      simp only [Value.Endable]
      exact hend
  | mutBorrow hv htoInner hτ ih =>
      intro hwf
      subst_vars
      rename_i α τ_p v_c τ_c
      simp only [BC.Value.Endable] at hend
      simp only [Value.Endable]
      exact ⟨fun hpending => ⟨τ_c, htoInner, hend.1 hpending⟩,
        ih hend.2 hwf.2.2.1⟩
  | deadMutBorrow hv hτ =>
      intro hwf
      subst_vars
      /- `ToBc-DeadMutBorrow` erases the hidden value, so the projection is
         exactly the type `Value.Endable` now asks about. -/
      simp only [Value.Endable]
      exact hend
  | virtualMutLoan hv hτ =>
      intro hwf
      subst_vars
      simp only [Value.Endable]
      simp only [BC.Value.Endable] at hend
      exact hend
  | fakeMutLoan hv htoInner hτ ih =>
      intro hwf
      subst_vars
      simp only [Value.Endable]
      simp only [BC.Value.Endable] at hend
      exact ih hend hwf
  | shrLoanVisible hv htoInner hτ ih =>
      intro hwf
      subst_vars
      simp only [Value.Endable]
      simp only [BC.Value.Endable] at hend
      exact ih hend hwf.2
  | shrLoanHidden hv htoInner hτ ih =>
      /- ToBc-SharedLoan-Hidden: BC does not see the loan at all, so the BC
         hypothesis is already about the inner value's projection. -/
      intro hwf
      subst_vars
      simp only [Value.Endable]
      exact ih hend hwf.2
  | shrBorrow hv hτ =>
      intro hwf
      subst_vars
      simp [Value.Endable]
  | deadShrBorrow hv hτ =>
      intro hwf
      subst_vars
      rename_i inner
      cases inner with
      | none => simp [Value.Endable]
      | some _ => simp only [Value.Endable]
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
      | none => simp [Value.Endable]
      | some _ => simp only [Value.Endable]

/-- **The BC projection of an endable LLBCα value is endable**, the converse of
    `Value.Endable.of_toBC`.

    Every clause of `Value.Endable` either repeats BC's clause on the projection
    (`mutBorrow`, `tuple`, the loans, `box`, a constructor application) or *is*
    BC's clause on the projection (`deadMutBorrow`, `cyclicMutBorrow`, a folded
    ADT). Well-formedness is needed only to know that an ADT value really
    carries a constructor index, which is what decides whether its projection is
    the constructor application or the folded ADT. -/
theorem Value.Endable.toBC {Δ : TyVarCtx} {Γ Γwf : BC.LftCtx}
    {Α : BC.LftSet} {Alpha : Finset Lifetime} {allowDead : Bool} {v : Value}
    (hwf : v.WellFormed D Δ Γwf Α allowDead) (hend : v.Endable D Δ Γ Alpha) :
    BC.Value.Endable D Δ.toBC Γ Alpha v.toBC := by
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet}, sizeOf v < n →
      v.WellFormed D Δ Γwf Α allowDead → v.Endable D Δ Γ Alpha →
      BC.Value.Endable D Δ.toBC Γ Alpha v.toBC := by
    intro n
    induction n with
    | zero =>
        intro v Α hsize
        omega
    | succ n ih =>
        intro v Α hsize hwf hend
        cases v with
        | lit lv =>
            cases lv <;> simp [Value.toBC, BC.Literal.Val.toType, BC.Value.Endable]
        | var name w =>
            simp [Value.toBC, BC.Value.Endable]
        | tuple vs =>
            simp only [Value.Endable] at hend
            simp only [Value.toBC]
            refine BC.Values.EndableAll.of_mem (fun σ hmem => ?_)
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hmem
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
            exact ih (by
                have hchild := Value.getElem_size_lt vs i hi
                omega)
              (Values.WellFormed.get hwf i hi)
              (hend _ (List.getElem_mem hi))
        | mutLoan vis ℓ α₀ α τ_f τs =>
            simp only [Value.Endable] at hend
            cases vis with
            | false => simpa only [Value.toBC] using hend
            | true => simpa only [Value.toBC, BC.Value.Endable] using hend
        | mutBorrow ℓ α₀ α τ_p v_c =>
            simp only [Value.Endable] at hend
            simp only [Value.toBC, BC.Value.Endable]
            have hinner : BC.Value.Endable D Δ.toBC Γ Alpha v_c.toBC :=
              ih (by
                  simp only [Value.mutBorrow.sizeOf_spec] at hsize
                  omega)
                hwf.2.2.1 hend.2
            refine ⟨fun hp => ?_, hinner⟩
            obtain ⟨σ, hto, hsub⟩ := hend.1 hp
            rwa [hto.toBC_eq]
        | deadMutBorrow α τ_p τ_c inner =>
            simpa only [Value.toBC, Value.Endable] using hend
        | cyclicMutLoan vis ℓ α τ_f τs =>
            simp only [Value.Endable] at hend
            cases vis with
            | false => simpa only [Value.toBC] using hend
            | true => simpa only [Value.toBC, BC.Value.Endable] using hend
        | cyclicMutBorrow ℓ β τ_p τ_c w =>
            simpa only [Value.toBC, Value.Endable] using hend
        | virtualMutLoan α₀ α w τ_f τs =>
            simpa only [Value.toBC, Value.Endable, BC.Value.Endable] using hend
        | fakeMutLoan α w =>
            simp only [Value.Endable] at hend
            simp only [Value.toBC, BC.Value.Endable]
            change w.WellFormed D Δ Γwf Α allowDead at hwf
            exact ih (by
                simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                omega) hwf hend
        | shrLoan vis ℓ α w =>
            simp only [Value.Endable] at hend
            change (vis = false → _) ∧
              w.WellFormed D Δ Γwf (if vis then insert α Α else Α)
                allowDead at hwf
            have hsz : sizeOf w < n := by
              simp only [Value.shrLoan.sizeOf_spec] at hsize
              omega
            cases vis with
            | false =>
                simp only [Value.toBC]
                exact ih hsz hwf.2 hend
            | true =>
                simp only [Value.toBC, BC.Value.Endable]
                exact ih hsz hwf.2 hend
        | shrBorrow ℓ P α₀ τ₀ α τ =>
            simp [Value.toBC, BC.Value.Endable]
        | deadShrBorrow α τ inner =>
            simp [Value.toBC, BC.Value.Endable]
        | box w =>
            simp only [Value.Endable] at hend
            simp only [Value.toBC, BC.Value.Endable]
            exact ih (by
                simp only [Value.box.sizeOf_spec] at hsize
                omega) hwf hend
        | adt T n? cons αs τs vs =>
            obtain ⟨⟨_, _, _, _, n, hn, _⟩, hvs, _⟩ := hwf
            subst hn
            cases cons with
            | false =>
                simpa [Value.Endable, Value.toBC] using hend
            | true =>
                simp only [Value.Endable] at hend
                simp only [Value.toBC]
                refine BC.Values.EndableAll.of_mem (fun σ hmem => ?_)
                obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hmem
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
                exact ih (by
                    have hchild := Values.getElem_sizeOf_lt vs i hi
                    simp only [Value.adt.sizeOf_spec] at hsize
                    omega)
                  (Values.WellFormed.get hvs i hi)
                  (hend _ (List.getElem_mem hi))
        | bot inner τ =>
            simp [Value.toBC, BC.Value.Endable]
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hwf hend

end BorrowCheck.LLBCA

end
