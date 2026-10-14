module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Basic
public import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Values.Endable.get {Δ : TyVarCtx}
    {Γ : BC.LftCtx}
    {vs : List Value} (h : Values.Endable D Δ Γ vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].Endable D Δ Γ := by
  simp only [Values.Endable] at h
  exact h vs[i] (List.getElem_mem hi)

private theorem Values.Endable.of_get {Δ : TyVarCtx}
    {Γ : BC.LftCtx}
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      vs[i].Endable D Δ Γ) :
    Values.Endable D Δ Γ vs := by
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
    (hgroup : BC.EndableLifetimeCtx Γ Alpha)
    (hwf : τ.WellFormedRec D Δ.toBC)
    (hfrozen : BCValueAllFrozenDeep Γ τ) :
    τ.Endable D Δ.toBC (Γ.killSet Alpha) := by
  have hnotPending : ∀ {α : Option BC.LftVar},
      LftFrozenOrBound Γ α →
      ¬ BC.LftDead (Γ.killSet Alpha) α := by
    intro α hα hpending
    rcases α with _ | ⟨α⟩ | b
    · exact hα
    · exact hpending.not_live (hgroup.frozen_live hα)
    · cases hpending
  induction τ using BC.Value.induct with
  | lit => simp only [BC.Value.Endable]
  | symbolic => simp only [BC.Value.Endable]
  | fnPtr => simp only [BC.Value.Endable]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.WellFormedRec.ifThenElse_iff] at hwf
      simp only [BC.Value.Endable]
      exact ⟨ih₀ hwf.2.1 hfrozen.1, ih₁ hwf.2.2 hfrozen.2⟩
  | var => simp only [BC.Value.Endable]
  | tuple τs ihs =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.WellFormedRec.tuple_iff] at hwf
      simp only [BC.Value.Endable]
      exact BC.Values.EndableAll.of_mem
        (fun τ hmem => ihs τ hmem (hwf τ hmem) (hfrozen τ hmem))
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.WellFormedRec.mutBorrow_iff] at hwf
      simp only [BC.Value.Endable]
      exact ⟨fun hpending => absurd hpending (hnotPending hfrozen.1),
        ihc hwf.2.2 hfrozen.2.2⟩
  | shrBorrow =>
      simp only [BC.Value.Endable]
  | mutLoan α τ ih =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.WellFormedRec.mutLoan_iff] at hwf
      simp only [BC.Value.Endable]
      exact ih hwf hfrozen.2
  | shrLoan α τ ih =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.WellFormedRec.shrLoan_iff] at hwf
      simp only [BC.Value.Endable]
      exact ih hwf hfrozen.2
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.WellFormedRec.resLoan_iff] at hwf
      exact ⟨ihc hwf.2.2.2.1 hfrozen.2.2.2.1,
        ihf hwf.2.2.2.2 hfrozen.2.2.2.2,
        fun hd => (hnotPending hfrozen.1 hd).elim⟩
  | resBorrow α p β f ihp ihf =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.WellFormedRec.resBorrow_iff] at hwf
      exact ⟨ihp hwf.2.1 hfrozen.2.2.1, fun hd => (hnotPending hfrozen.2.1 hd).elim⟩
  | box τ ih =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.WellFormedRec.box_iff] at hwf
      simp only [BC.Value.Endable]
      exact ih hwf hfrozen
  | bot =>
      simp only [BC.Value.Endable]
  | adt T αs τs ihs =>
      /- Every lifetime argument of a frozen ADT survives in the target,
         so its pending-argument obligations hold vacuously. -/
      simp only [BCValueAllFrozenDeep] at hfrozen
      obtain ⟨⟨T_d, hd, _, _⟩, hwfτs⟩ := BC.Value.WellFormedRec.adt_iff.mp hwf
      simp only [BC.Value.Endable]
      -- no lifetime argument of a frozen ADT is pending
      have hnoPending : ¬ BC.AdtLftPending (Γ.killSet Alpha) αs := by
        rintro ⟨i, hi, hpending⟩
        exact hnotPending (hfrozen.1 αs[i] (List.getElem_mem hi)) hpending
      refine ⟨T_d, hd, ?_⟩
      rw [if_neg hnoPending]
      exact BC.Values.EndableSel.of_mem (fun τ hmem =>
        ihs τ hmem (hwfτs τ hmem) (hfrozen.2 τ hmem))
  | cons T n τs υs ihτ ihυ =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      obtain ⟨_, _, hwfυs⟩ := BC.Value.WellFormedRec.cons_iff.mp hwf
      simp only [BC.Value.Endable]
      exact BC.Values.EndableAll.of_mem (fun υ hmem =>
        ihυ υ hmem (hwfυs υ hmem) (hfrozen υ hmem))

/-! ### Endability -/

/-- A well-formed value containing only concrete frozen lifetimes is endable. -/
theorem Value.Endable.of_wellFormed_frozen {Δ : TyVarCtx} {allowDead : Bool}
    {Γ Γwf : BC.LftCtx} {Α : BC.LftSet} {Alpha : Finset Lifetime} {v : Value}
    (hFrozenSubset : Γwf.frozen ⊆ Γ.frozen)
    (hwf : v.WellFormed D Δ Γwf Α allowDead) (hfrozen : v.Frozen Γwf)
    (hgroup : BC.EndableLifetimeCtx Γ Alpha) :
    v.Endable D Δ (Γ.killSet Alpha) := by
  have hfrozenTarget : v.Frozen Γ :=
    hfrozen.mono hFrozenSubset
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet} {allowDead : Bool},
      sizeOf v < n →
      v.WellFormed D Δ Γwf Α allowDead → v.Frozen Γ →
      v.Endable D Δ (Γ.killSet Alpha) := by
    intro n
    induction n with
    | zero =>
        intro v Α allowDead hsize
        omega
    | succ n ih =>
        intro v Α allowDead hsize hwf hfrozen
        cases v with
        | lit =>
            simp only [Value.Endable]
        | fnPtr =>
            simp only [Value.Endable]
        | ifThenElse s b inner τ_i_0 τ =>
            simp only [Value.Endable]
            exact ⟨ih (by simp only [Value.ifThenElse.sizeOf_spec] at hsize; omega)
              hwf.1 hfrozen.1, BCValueAllFrozenDeep.endable hgroup hwf.2.1 hfrozen.2.2⟩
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
                obtain ⟨lfts, he, hlfts, htypes⟩ := hfrozen.2 rfl
                subst αs
                obtain ⟨Td, hd, hshape, hα, ht, _⟩ := hwf.1
                have hheader : BC.Value.WellFormedRec D Δ.toBC (.adt T lfts τs) :=
                  BC.Value.WellFormedRec.adt_iff.mpr
                    ⟨⟨Td, hd, by simpa using (hα lfts rfl).symm, ht.symm⟩, hwf.2.2⟩
                simp only [Value.Endable]
                exact ⟨lfts, rfl, BCValueAllFrozenDeep.endable hgroup hheader
                  (by
                    simp only [BCValueAllFrozenDeep]
                    refine ⟨?_, htypes⟩
                    intro α hα'
                    simp only [List.bind_eq_flatMap] at hα'
                    simp only [List.mem_flatMap, List.mem_pure] at hα'
                    obtain ⟨a, ha, rfl⟩ := hα'
                    have h := (lftFrozenOrBound_coe a).mpr (hlfts a ha)
                    simpa only [BC.LftVar.monadLift_eq_ofOpt] using h)⟩
            | true =>
                simp only [Value.Endable]
                intro v hmem
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
                refine ih ?_ (Values.WellFormed.get hwf.2.1 i hi)
                  (Values.Frozen.get hfrozen.1 i hi)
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
              (BC.Value.WellFormedRec.latestFuture hwf.2.2.2.1 hwf.2.2.2.2)
              (latestFuture_allFrozenDeep hfrozen.2.2.1
                hfrozen.2.2.2)
        | mutBorrow _ _ α _ _ v =>
            have hpending :
                ¬ BC.LftDead (Γ.killSet Alpha) α := by
              intro hpending
              cases α with
              | none => exact hfrozen.2.1
              | some α => exact hpending.not_live (hgroup.frozen_live hfrozen.2.1)
            simp only [Value.Endable]
            exact ⟨fun hp => absurd hp hpending,
              ih (by simp_all; omega) hwf.2.2.2.1 hfrozen.2.2.2.2⟩
        | deadMutBorrow _ _ _ _ _ =>
            /- As for the cyclic case: `Value.Endable` is the BC endability of
               the projection `mut_borrow α τ_p τ_c`, all of whose components
               are frozen. -/
            simp only [Value.Endable]
            refine BCValueAllFrozenDeep.endable hgroup
              (BC.Value.WellFormedRec.mutBorrow_iff.mpr (deadMutBorrow_wf_inv hwf)) ?_
            simp only [BCValueAllFrozenDeep]
            exact ⟨(lftFrozenOrBound_coe _).mpr hfrozen.1, hfrozen.2.2.1, hfrozen.2.2.2.2⟩
        | cyclicMutLoan _ _ _ _ τ_f τs =>
            -- `Value.Frozen` of a cyclic mutable loan is `False`.
            exact hfrozen.elim
        | cyclicMutBorrow _ _ β τ_p_0 τ_p τ_c_0 τ_c v =>
            /- `Value.Endable` of a cyclic mutable borrow is the BC endability
               of its projection `mut_borrow β τ_p τ_c`, and all three of its
               components are frozen. -/
            simp only [Value.Endable]
            refine BCValueAllFrozenDeep.endable hgroup
              (BC.Value.WellFormedRec.mutBorrow_iff.mpr
                ⟨hwf.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1⟩) ?_
            simp only [BCValueAllFrozenDeep]
            exact ⟨(lftFrozenOrBound_coe _).mpr hfrozen.1, hfrozen.2.2.1, hfrozen.2.2.2.2.1⟩
        | virtualMutLoan _ _ _ τ_f τs =>
            simp only [Value.Endable]
            exact BCValueAllFrozenDeep.endable hgroup
              (BC.Value.WellFormedRec.latestFuture hwf.2.2.2.2.2.1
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
              v.WellFormed D Δ Γwf (if vis then insert (BC.LftVar.ofOpt α) Α else Α)
                allowDead at hwf
            change (vis = false ∨ BC.LftFrozenOpt Γ α) ∧ v.Frozen Γ at hfrozen
            apply ih ?_ hwf.2 hfrozen.2
            have hvBound :
                sizeOf v + 1 ≤ sizeOf (Value.shrLoan vis ℓ α v) := by
              simp only [Value.shrLoan.sizeOf_spec]
              omega
            omega
        | shrBorrow =>
            simp only [Value.Endable]
        | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
            simp only [Value.Endable]
            have hf := latestFuture_allFrozenDeep hfrozen.2.2.2.2.2.2.1 hfrozen.2.2.2.2.2.2.2
            have hwfF := BC.Value.WellFormedRec.latestFuture hwf.2.2.2.2.2.2.2.2.2.2.1
              hwf.2.2.2.2.2.2.2.2.2.2.2
            refine ⟨BCValueAllFrozenDeep.endable hgroup hwfF hf, fun hv => ⟨?_, ?_⟩⟩
            · exact ih (by simp at hsize; omega) hwf.2.2.2.1 hfrozen.2.2.2.2.1
            · intro hd
              cases α with
              | none => exact hfrozen.2.1.elim
              | some a => exact (hd.not_live (hgroup.frozen_live hfrozen.2.1)).elim
        | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
            simp only [Value.Endable]
            have hf := latestFuture_allFrozenDeep hfrozen.2.2.2.2.1 hfrozen.2.2.2.2.2.2.2
            have hwfP := BC.Value.WellFormedRec.latestFuture hwf.2.2.2.2.2.2.2.1
              hwf.2.2.2.2.2.2.2.2.2
            refine ⟨BCValueAllFrozenDeep.endable hgroup hwfP hf, ?_⟩
            intro hd
            cases β with
            | none => exact hfrozen.2.2.2.1.elim
            | some b => exact (hd.not_live (hgroup.frozen_live hfrozen.2.2.2.1)).elim
        | activatedResLoan =>
            simp only [Value.Endable]
            exact BCValueAllFrozenDeep.endable hgroup hwf.2.1
              (by simp only [BCValueAllFrozenDeep]; exact ⟨(lftFrozenOrBound_coe _).mpr hfrozen.1,
                (lftFrozenOrBound_coe _).mpr hfrozen.2.1, hfrozen.2.2.2⟩)
        | activatedResBorrow =>
            simp only [Value.Endable]
            exact BCValueAllFrozenDeep.endable hgroup hwf.1
              (by simp only [BCValueAllFrozenDeep]; exact ⟨(lftFrozenOrBound_coe _).mpr hfrozen.1,
                (lftFrozenOrBound_coe _).mpr hfrozen.2.1, hfrozen.2.2.2⟩)
        | cyclicResLoan =>
            simp only [Value.Endable]
            exact BCValueAllFrozenDeep.endable hgroup
              (BC.Value.WellFormedRec.latestFuture hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2)
              (latestFuture_allFrozenDeep hfrozen.2.2.2.1 hfrozen.2.2.2.2)
        | cyclicResBorrow =>
            simp only [Value.Endable]
            have hbc := hwf.toBC
            simp only [Value.toBC] at hbc
            exact BCValueAllFrozenDeep.endable hgroup hbc
              (by simp only [BCValueAllFrozenDeep]
                  exact ⟨(lftFrozenOrBound_coe _).mpr hfrozen.2.1,
                    hfrozen.2.2.2.1,
                    latestFuture_allFrozenDeep hfrozen.2.2.2.2.1 hfrozen.2.2.2.2.2⟩)
        | deadShrBorrow _ _ _ => simp only [Value.Endable]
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
    (hto : v.toBC = τ)
    (hFrozenSubset : Γwf.frozen ⊆ Γ.frozen)
    (hwf : v.WellFormed D Δ Γwf Α allowDead)
    (hgroup : BC.EndableLifetimeCtx Γ Alpha)
    (hend : τ.Endable D Δ.toBC (Γ.killSet Alpha)) :
    v.Endable D Δ (Γ.killSet Alpha) := by
  subst τ
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v Α with
  | h n ih =>
      cases v with
      | lit => simp only [Value.Endable]
      | fnPtr => simp only [Value.Endable]
      | ifThenElse s b inner τ_i_0 τ =>
          simp only [Value.Endable]
          have hsz : sizeOf inner < n := by
            simp only [Value.ifThenElse.sizeOf_spec] at hsize
            omega
          cases b with
          | true =>
              simp only [Value.toBC, ↓reduceIte, BC.Value.Endable] at hend
              exact ⟨ih (sizeOf inner) hsz hwf.1 hend.1 rfl, hend.2⟩
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.Endable] at hend
              exact ⟨ih (sizeOf inner) hsz hwf.1 hend.2 rfl, hend.1⟩
      | var name inner =>
          obtain ⟨_, _, hwfInner, _, hfrozen, _⟩ := hwf
          simp only [Value.Endable]
          exact Value.Endable.of_wellFormed_frozen hFrozenSubset hwfInner hfrozen hgroup
      | tuple vs =>
          simp only [Value.Endable]
          simp only [Value.toBC, BC.Value.Endable] at hend
          apply Values.Endable.of_get
          intro i hi
          have hi' : i < (vs.map Value.toBC).length := by
            simpa only [List.length_map] using hi
          apply ih (sizeOf vs[i]) ?_ (Values.WellFormed.get hwf i hi) ?_ rfl
          · have hlt := Value.getElem_size_lt vs i hi
            omega
          · exact (List.getElem_map Value.toBC (h := hi')) ▸
              BC.Values.EndableAll.get hend i hi'
      | mutLoan vis ℓ α₀ α τ_f τs =>
          cases vis with
          | false => simpa only [Value.Endable, Value.toBC] using hend
          | true => simpa only [Value.Endable, Value.toBC, BC.Value.Endable] using hend
      | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
          simp only [Value.toBC, BC.Value.Endable] at hend
          simp only [Value.Endable]
          refine ⟨hend.1, ?_⟩
          exact ih (sizeOf inner) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) hwf.2.2.2.1 hend.2 rfl
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
          simpa only [Value.Endable, Value.toBC] using hend
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          cases vis with
          | false => simpa only [Value.Endable, Value.toBC] using hend
          | true => simpa only [Value.Endable, Value.toBC, BC.Value.Endable] using hend
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
          simpa only [Value.Endable, Value.toBC] using hend
      | virtualMutLoan α₀ α inner τ_f τs =>
          simpa only [Value.Endable, Value.toBC, BC.Value.Endable] using hend
      | fakeMutLoan α inner =>
          simp only [Value.Endable]
          simp only [Value.toBC, BC.Value.Endable] at hend
          exact ih (sizeOf inner) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) hwf hend rfl
      | shrLoan vis ℓ α inner =>
          have hinner : inner.toBC.Endable D Δ.toBC (Γ.killSet Alpha) := by
            cases vis with
            | false => simpa only [Value.toBC] using hend
            | true => simpa only [Value.toBC, BC.Value.Endable] using hend
          simp only [Value.Endable]
          exact ih (sizeOf inner) (by
            simp only [Value.shrLoan.sizeOf_spec] at hsize
            omega) hwf.2 hinner rfl
      | shrBorrow ℓ α₀ τ₀ α τ => simp only [Value.Endable]
      | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
          simp only [Value.Endable]
          cases res with
          | false =>
              refine ⟨?_, by simp⟩
              cases vis with
              | false => simpa only [Value.toBC] using hend
              | true => simpa only [Value.toBC, BC.Value.Endable] using hend
          | true =>
              simp only [Value.toBC, BC.Value.Endable] at hend
              exact ⟨hend.2.1, fun _ =>
                ⟨ih (sizeOf c) (by simp at hsize; omega) (v := c) hwf.2.2.2.1 hend.1 rfl,
                  hend.2.2⟩⟩
      | resBorrow res =>
          cases res with
          | false =>
              simp only [Value.toBC, Value.Endable, BC.Value.Endable] at hend ⊢
              exact hend.symm
          | true =>
              simpa only [Value.toBC, Value.Endable, BC.Value.Endable] using hend
      | activatedResLoan | activatedResBorrow | cyclicResBorrow =>
          simpa only [Value.toBC, Value.Endable, BC.Value.Endable] using hend
      | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
          cases vis with
          | false => simpa only [Value.toBC, Value.Endable] using hend
          | true => simpa only [Value.toBC, Value.Endable, BC.Value.Endable] using hend
      | deadShrBorrow α τ₀ τ => simp only [Value.Endable]
      | box inner =>
          simp only [Value.Endable]
          simp only [Value.toBC, BC.Value.Endable] at hend
          exact ih (sizeOf inner) (by
            simp only [Value.box.sizeOf_spec] at hsize
            omega) hwf hend rfl
      | adt T index flag αs τs vs =>
          cases flag with
          | false =>
              cases αs with
              | none =>
                  obtain ⟨Td, hd, hshape, _⟩ := hwf.1
                  simp at hshape
              | some αs =>
                  simp only [Value.Endable]
                  exact ⟨αs, rfl, by simpa only [Value.toBC] using hend⟩
          | true =>
              simp only [Value.Endable]
              simp only [Value.toBC, BC.Value.Endable] at hend
              apply Values.Endable.of_get
              intro i hi
              have hi' : i < (vs.map Value.toBC).length := by
                simpa only [List.length_map] using hi
              apply ih (sizeOf vs[i]) ?_ (Values.WellFormed.get hwf.2.1 i hi) ?_ rfl
              · have hlt := Values.getElem_sizeOf_lt vs i hi
                simp only [Value.adt.sizeOf_spec] at hsize
                omega
              · exact (List.getElem_map Value.toBC (h := hi')) ▸
                  BC.Values.EndableAll.get hend i hi'
      | bot inner τ =>
          cases inner with
          | none => simp only [Value.Endable]
          | some inner => simp only [Value.Endable]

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
    (hwf : v.WellFormed D Δ Γwf Α allowDead) (hend : v.Endable D Δ (Γ.killSet Alpha)) :
    BC.Value.Endable D Δ.toBC (Γ.killSet Alpha) v.toBC := by
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet}, sizeOf v < n →
      v.WellFormed D Δ Γwf Α allowDead → v.Endable D Δ (Γ.killSet Alpha) →
      BC.Value.Endable D Δ.toBC (Γ.killSet Alpha) v.toBC := by
    intro n
    induction n with
    | zero =>
        intro v Α hsize
        omega
    | succ n ih =>
        intro v Α hsize hwf hend
        cases v with
        | fnPtr f τs τ_fn =>
            obtain ⟨n, C, τs', τ', rfl⟩ := hwf.fnPtr_shape
            simp only [Value.toBC, BC.Value.Endable]
        | lit q lv =>
            cases q with
            | none => simp only [Value.toBC, BC.Value.Endable]
            | some tag =>
                rcases tag with ⟨s, vis⟩
                cases vis with
                | false => simp only [Value.toBC, BC.Value.Endable]
                | true => simp only [Value.toBC, BC.Value.Endable]
        | ifThenElse s b inner τ_i_0 τ =>
            simp only [Value.Endable] at hend
            have hi := ih (by simp only [Value.ifThenElse.sizeOf_spec] at hsize; omega)
              hwf.1 hend.1
            cases b with
            | true =>
                simp only [Value.toBC, ↓reduceIte, BC.Value.Endable]
                exact ⟨hi, hend.2⟩
            | false =>
                simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.Endable]
                exact ⟨hend.2, hi⟩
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
        | mutBorrow ℓ α₀ α τ_p_0 τ_p v_c =>
            simp only [Value.Endable] at hend
            simp only [Value.toBC, BC.Value.Endable]
            have hinner : BC.Value.Endable D Δ.toBC (Γ.killSet Alpha) v_c.toBC :=
              ih (by
                  simp only [Value.mutBorrow.sizeOf_spec] at hsize
                  omega)
                hwf.2.2.2.1 hend.2
            refine ⟨fun hp => ?_, hinner⟩
            exact hend.1 hp
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
            simpa only [Value.toBC, Value.Endable] using hend
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            simp only [Value.Endable] at hend
            cases vis with
            | false => simpa only [Value.toBC] using hend
            | true => simpa only [Value.toBC, BC.Value.Endable] using hend
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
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
              w.WellFormed D Δ Γwf (if vis then insert (BC.LftVar.ofOpt α) Α else Α)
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
        | shrBorrow ℓ α₀ τ₀ α τ =>
            simp [Value.toBC, BC.Value.Endable]
        | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
            simp only [Value.Endable] at hend
            cases res with
            | false =>
                cases vis with
                | false => simpa only [Value.toBC] using hend.1
                | true => simpa only [Value.toBC, BC.Value.Endable] using hend.1
            | true =>
                simp only [Value.toBC, BC.Value.Endable]
                exact ⟨ih (by simp at hsize; omega) hwf.2.2.2.1 (hend.2 rfl).1,
                  hend.1, (hend.2 rfl).2⟩
        | resBorrow res =>
            cases res with
            | false =>
                simp only [Value.toBC, Value.Endable, BC.Value.Endable] at hend ⊢
                exact hend.symm
            | true =>
                simpa only [Value.toBC, Value.Endable, BC.Value.Endable] using hend
        | activatedResLoan | activatedResBorrow | cyclicResBorrow =>
            simpa only [Value.toBC, Value.Endable, BC.Value.Endable] using hend
        | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
            cases vis with
            | false => simpa only [Value.toBC, Value.Endable] using hend
            | true => simpa only [Value.toBC, Value.Endable, BC.Value.Endable] using hend
        | deadShrBorrow α τ₀ τ =>
            simp [Value.toBC, BC.Value.Endable]
        | box w =>
            simp only [Value.Endable] at hend
            simp only [Value.toBC, BC.Value.Endable]
            exact ih (by
                simp only [Value.box.sizeOf_spec] at hsize
                omega) hwf hend
        | adt T index cons αs τs vs =>
            obtain ⟨_, hvs, _⟩ := hwf
            cases cons with
            | false =>
                simp only [Value.Endable] at hend
                obtain ⟨lfts, he, hheader⟩ := hend
                subst αs
                simpa only [Value.toBC] using hheader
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
