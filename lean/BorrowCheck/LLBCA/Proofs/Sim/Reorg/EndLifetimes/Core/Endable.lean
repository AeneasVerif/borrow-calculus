module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Basic
public import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture
public import BorrowCheck.BC.Proofs.EndableInv
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarPayloads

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
    {Γ : BC.LftCtx} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hbase : BCValueAllFrozenDeep Γ τ_f)
    (hrest : ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil => exact hbase
  | cons τ τs ih =>
      exact ih (hrest τ (by simp))
        (fun τ' hmem => hrest τ' (by simp [hmem]))

private theorem frozen_ofOpt {Γ : BC.LftCtx} {α : Option BC.LftVar}
    (h : BC.LftFrozenOpt Γ (BC.LftVar.toFree? α)) :
    α = BC.LftVar.ofOpt (BC.LftVar.toFree? α) := by
  rcases α with _ | ⟨a⟩ | b
  · exact h.elim
  · rfl
  · exact h.elim

/-- A frozen BC type is endable. The ADT clauses of `BC.Ty.Endable` read the
    declaration of every ADT they reach, so the type has to be declared
    throughout: that is what `hwf` supplies. -/
private theorem BCValueAllFrozenDeep.endable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Ty}
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hwf : τ.WellFormedL D Δ.toBC)
    (hfrozen : BCValueAllFrozenDeep Γ τ) :
    τ.Endable D Δ.toBC (Γ.kill Alpha) := by
  have hnotPending : ∀ {a : Option Lifetime}, BC.LftFrozenOpt Γ a →
      ¬ BC.LftDead (Γ.kill Alpha) a := by
    intro a ha hpending
    cases a with
    | none => exact ha
    | some a => exact hpending.not_live (hgroup.frozen_live ha)
  induction τ using BC.Ty.induct with
  | lit => exact .lit rfl
  | symbolic => exact .symbolic rfl
  | fnPtr => exact .fnPtr rfl
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Ty.WellFormedL.ifThenElse_iff] at hwf
      exact .ifThenElse rfl (ih₀ hwf.2.1 hfrozen.1) (ih₁ hwf.2.2 hfrozen.2)
  | var => exact .var rfl
  | tuple τs ihs =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Ty.WellFormedL.tuple_iff] at hwf
      exact BC.Ty.Endable_tuple.mpr
        (fun τ hmem => ihs τ hmem (hwf τ hmem) (hfrozen τ hmem))
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Ty.WellFormedL.mutBorrow_iff] at hwf
      rw [frozen_ofOpt hfrozen.1]
      exact BC.Ty.Endable_mutBorrow.mpr
        ⟨fun hpending => absurd hpending (hnotPending hfrozen.1), ihc hwf.2.2 hfrozen.2.2⟩
  | shrBorrow α τ =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      rw [frozen_ofOpt hfrozen.1]
      exact BC.Ty.Endable_shrBorrow.mpr trivial
  | mutLoan α τ ih =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Ty.WellFormedL.mutLoan_iff] at hwf
      rw [frozen_ofOpt hfrozen.1]
      exact BC.Ty.Endable_mutLoan.mpr (ih hwf hfrozen.2)
  | shrLoan α τ ih =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Ty.WellFormedL.shrLoan_iff] at hwf
      rw [frozen_ofOpt hfrozen.1]
      exact BC.Ty.Endable_shrLoan.mpr (ih hwf hfrozen.2)
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Ty.WellFormedL.resLoan_iff] at hwf
      rw [frozen_ofOpt hfrozen.1, frozen_ofOpt hfrozen.2.1]
      exact BC.Ty.Endable_resLoan.mpr ⟨ihc hwf.2.2.2.1 hfrozen.2.2.2.1,
        ihf hwf.2.2.2.2 hfrozen.2.2.2.2,
        fun hd => (hnotPending hfrozen.1 hd).elim⟩
  | resBorrow α p β f ihp ihf =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Ty.WellFormedL.resBorrow_iff] at hwf
      rw [frozen_ofOpt hfrozen.1, frozen_ofOpt hfrozen.2.1]
      exact BC.Ty.Endable_resBorrow.mpr ⟨ihp hwf.2.1 hfrozen.2.2.1,
        fun hd => (hnotPending hfrozen.2.1 hd).elim⟩
  | box τ ih =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Ty.WellFormedL.box_iff] at hwf
      exact BC.Ty.Endable_box.mpr (ih hwf hfrozen)
  | bot => exact .bot rfl
  | adt T αs τs ihs =>
      /- Every lifetime argument of a frozen ADT survives in the target,
         so its pending-argument obligations hold vacuously. -/
      simp only [BCValueAllFrozenDeep] at hfrozen
      obtain ⟨⟨T_d, hd, _, _⟩, hwfτs⟩ := BC.Ty.WellFormedL.adt_iff.mp hwf
      have hcl : ∀ α ∈ αs, BC.LftVar.Closed α := fun α hα => by
        rw [frozen_ofOpt (hfrozen.1 α hα)]
        exact BC.LftVar.closed_ofOpt _
      -- no lifetime argument of a frozen ADT is pending
      have hnoPending : ¬ BC.AdtLftPending (Γ.kill Alpha) (αs.map BC.LftVar.toFree?) := by
        rintro ⟨i, hi, hpending⟩
        rw [List.length_map] at hi
        rw [List.getElem_map] at hpending
        exact hnotPending (hfrozen.1 αs[i] (List.getElem_mem hi)) hpending
      rw [← BC.LftVar.map_ofOpt_toFree?_of_closed hcl]
      refine BC.Ty.Endable_adt.mpr ⟨T_d, hd, ?_⟩
      rw [if_neg hnoPending]
      exact fun j hj _ => ihs τs[j] (List.getElem_mem hj) (hwfτs _ (List.getElem_mem hj))
        (hfrozen.2 _ (List.getElem_mem hj))
  | cons T n τs υs ihτ ihυ =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      obtain ⟨_, _, hwfυs⟩ := BC.Ty.WellFormedL.cons_iff.mp hwf
      exact BC.Ty.Endable_cons.mpr (fun υ hmem =>
        ihυ υ hmem (hwfυs υ hmem) (hfrozen υ hmem))
  | variants T τs V _ ihV =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      have hwV := (BC.Ty.WellFormedL.variants_iff.mp hwf).2.2
      exact .variants rfl fun n υs hn k hk =>
        ihV υs (BC.Variants.lookup_mem hn) _ (List.getElem_mem hk)
          (hwV υs (BC.Variants.lookup_mem hn) _ (List.getElem_mem hk))
          (hfrozen υs (BC.Variants.lookup_mem hn) _ (List.getElem_mem hk))

/-! ### Endability -/

/-- A well-formed value containing only concrete frozen lifetimes is endable. -/
theorem Value.Endable.of_wellFormed_frozenTarget {Δ : TyVarCtx} {allowDead : Bool}
    {Γ Γwf : BC.LftCtx} {Α : BC.LftSet} {Alpha : Finset Lifetime} {v : Value}
    (hwf : v.WellFormed D Δ Γwf Α allowDead) (hfrozenTarget : v.Frozen Γ)
    (hgroup : BC.NoOutliveFrozen Γ Alpha) :
    v.Endable D Δ (Γ.kill Alpha) := by
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet} {allowDead : Bool},
      sizeOf v < n →
      v.WellFormed D Δ Γwf Α allowDead → v.Frozen Γ →
      v.Endable D Δ (Γ.kill Alpha) := by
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
              hwf.1 hfrozen.1, BCValueAllFrozenDeep.endable hgroup hwf.2.1.toL hfrozen.2.2⟩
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
                obtain ⟨lfts, θ₀, he, hlfts, htypes, -⟩ := hfrozen.2 rfl
                subst αs
                have hargs := Value.WellFormed.adt_args hwf
                obtain ⟨Td, hd, hshape, hα, ht, _⟩ := hwf
                have hheader : BC.Ty.WellFormedL D Δ.toBC (.adt T lfts τs) :=
                  BC.Ty.WellFormedL.adt_iff.mpr
                    ⟨⟨Td, hd, by simpa using (hα lfts θ₀ rfl).1.symm, ht.symm⟩,
                      fun τ hτ => (hargs τ hτ).toL⟩
                simp only [Value.Endable]
                exact ⟨lfts, θ₀, rfl, BCValueAllFrozenDeep.endable hgroup hheader
                  (by
                    simp only [BCValueAllFrozenDeep]
                    refine ⟨?_, htypes⟩
                    intro α hα'
                    simp only [List.bind_eq_flatMap] at hα'
                    simp only [List.mem_flatMap, List.mem_pure] at hα'
                    obtain ⟨a, ha, rfl⟩ := hα'
                    simpa only [BC.LftVar.toFree?_ofOpt] using hlfts a ha)⟩
            | true =>
                simp only [Value.Endable]
                intro v hmem
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
                refine ih ?_ (Values.WellFormed.get (Value.WellFormed.adt_values hwf) i hi)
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
        | variants T n τs vs V =>
            simp only [Value.WellFormed] at hwf
            simp only [Value.Frozen] at hfrozen
            simp only [Value.Endable]
            refine ⟨fun v hmem => ?_, fun m ws _ hm k hk => ?_⟩
            · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
              refine ih ?_ (Values.WellFormed.get hwf.2.2 i hi)
                (Values.Frozen.get hfrozen.1 i hi)
              have hchild := Values.getElem_sizeOf_lt vs i hi
              simp only [Value.variants.sizeOf_spec] at hsize
              omega
            · have hfd := hfrozen.2
              simp only [BCValueAllFrozenDeep] at hfd
              obtain ⟨hnone, ⟨T_d, -, -, hV, -⟩, -⟩ := hwf
              have hwV := (BC.Ty.WellFormedL.variants_iff.mp hV.toL).2.2
              exact BCValueAllFrozenDeep.endable hgroup
                (hwV ws (BC.Variants.mem_set_of_lookup_none hnone (BC.Variants.lookup_mem hm)) _
                  (List.getElem_mem hk))
                (hfd ws (BC.Variants.lookup_mem hm) _ (List.getElem_mem hk))
        | mutLoan _ _ _ _ τ_f τs =>
            simp only [Value.Endable]
            exact BCValueAllFrozenDeep.endable hgroup
              ((BC.Ty.WellFormed.latestFuture hwf.2.2.2.1 hwf.2.2.2.2).toL)
              (latestFuture_allFrozenDeep hfrozen.2.2.1
                hfrozen.2.2.2)
        | mutBorrow _ _ α _ _ v =>
            have hpending :
                ¬ BC.LftDead (Γ.kill Alpha) α := by
              intro hpending
              cases α with
              | none => exact hfrozen.2.1
              | some α => exact hpending.not_live (hgroup.frozen_live hfrozen.2.1)
            simp only [Value.Endable]
            exact ⟨fun hp => absurd hp hpending,
              ih (by simp_all; omega) hwf.2.2.2.1 hfrozen.2.2.2.2⟩
        | deadMutBorrow _ _ _ _ _ ov =>
            /- As for the cyclic case: `Value.Endable` is the BC endability of
               the projection `mut_borrow α τ_p τ_c`, all of whose components
               are frozen. -/
            simp only [Value.Endable]
            refine BCValueAllFrozenDeep.endable hgroup
              (BC.Ty.WellFormedL.mutBorrow_iff.mpr (deadMutBorrow_wf_inv hwf)) ?_
            simp only [BCValueAllFrozenDeep]
            cases ov with
            | none =>
                exact ⟨(by simpa only [BC.LftVar.toFree?_monadLift,
                    BC.LftVar.toFree?_ofOpt] using hfrozen.1), hfrozen.2.2.1, hfrozen.2.2.2.2⟩
            | some w =>
                exact ⟨(by simpa only [BC.LftVar.toFree?_monadLift,
                    BC.LftVar.toFree?_ofOpt] using hfrozen.1), hfrozen.2.2.1,
                  hfrozen.2.2.2.2.1⟩
        | cyclicMutLoan _ _ _ _ τ_f τs =>
            -- `Value.Frozen` of a cyclic mutable loan is `False`.
            exact hfrozen.elim
        | cyclicMutBorrow _ _ β τ_p_0 τ_p τ_c_0 τ_c v =>
            /- `Value.Endable` of a cyclic mutable borrow is the BC endability
               of its projection `mut_borrow β τ_p τ_c`, and all three of its
               components are frozen. -/
            simp only [Value.Endable]
            refine BCValueAllFrozenDeep.endable hgroup
              (BC.Ty.WellFormedL.mutBorrow_iff.mpr
                ⟨hwf.1, hwf.2.2.2.2.1.toL, hwf.2.2.2.2.2.1.toL⟩) ?_
            simp only [BCValueAllFrozenDeep]
            exact ⟨(by simpa only [BC.LftVar.toFree?_monadLift,
                BC.LftVar.toFree?_ofOpt] using hfrozen.1), hfrozen.2.2.1, hfrozen.2.2.2.2.1⟩
        | pinnedMutBorrow _ _ _ _ _ _ _ =>
            /- A pinned mutable borrow is never frozen: `Value.Frozen` reads the empty
               view. -/
            exact absurd hfrozen.1 (by simp [BC.LftFrozenOpt])
        | virtualMutLoan _ _ _ τ_f τs =>
            simp only [Value.Endable]
            exact BCValueAllFrozenDeep.endable hgroup
              ((BC.Ty.WellFormed.latestFuture hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2).toL)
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
            have hwfF := (BC.Ty.WellFormed.latestFuture hwf.2.2.2.2.2.2.2.2.2.2.1 hwf.2.2.2.2.2.2.2.2.2.2.2).toL
            refine ⟨BCValueAllFrozenDeep.endable hgroup hwfF hf, fun hv => ⟨?_, ?_⟩⟩
            · exact ih (by simp at hsize; omega) hwf.2.2.2.1 hfrozen.2.2.2.2.1
            · intro hd
              cases α with
              | none => exact hfrozen.2.1.elim
              | some a => exact (hd.not_live (hgroup.frozen_live hfrozen.2.1)).elim
        | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
            simp only [Value.Endable]
            have hf := latestFuture_allFrozenDeep hfrozen.2.2.2.2.1 hfrozen.2.2.2.2.2.2.2
            have hwfP := (BC.Ty.WellFormed.latestFuture hwf.2.2.2.2.2.2.2.1 hwf.2.2.2.2.2.2.2.2.2).toL
            refine ⟨BCValueAllFrozenDeep.endable hgroup hwfP hf, ?_⟩
            intro hd
            cases β with
            | none => exact hfrozen.2.2.2.1.elim
            | some b => exact (hd.not_live (hgroup.frozen_live hfrozen.2.2.2.1)).elim
        | activatedResLoan =>
            simp only [Value.Endable]
            exact BCValueAllFrozenDeep.endable hgroup hwf.2.1.toL
              (by simp only [BCValueAllFrozenDeep]; exact ⟨(by simpa only [BC.LftVar.toFree?_monadLift, BC.LftVar.toFree?_ofOpt] using hfrozen.1),
                (by simpa only [BC.LftVar.toFree?_monadLift,
                    BC.LftVar.toFree?_ofOpt] using hfrozen.2.1), hfrozen.2.2.2⟩)
        | activatedResBorrow =>
            simp only [Value.Endable]
            exact BCValueAllFrozenDeep.endable hgroup hwf.1.toL
              (by simp only [BCValueAllFrozenDeep]; exact ⟨(by simpa only [BC.LftVar.toFree?_monadLift, BC.LftVar.toFree?_ofOpt] using hfrozen.1),
                (by simpa only [BC.LftVar.toFree?_monadLift,
                    BC.LftVar.toFree?_ofOpt] using hfrozen.2.1), hfrozen.2.2.2⟩)
        | cyclicResLoan =>
            simp only [Value.Endable]
            exact BCValueAllFrozenDeep.endable hgroup
              ((BC.Ty.WellFormed.latestFuture hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2).toL)
              (latestFuture_allFrozenDeep hfrozen.2.2.2.1 hfrozen.2.2.2.2)
        | cyclicResBorrow =>
            simp only [Value.Endable]
            have hbc := hwf.toBC
            simp only [Value.toBC] at hbc
            exact BCValueAllFrozenDeep.endable hgroup hbc
              (by simp only [BCValueAllFrozenDeep]
                  exact ⟨(by simpa only [BC.LftVar.toFree?_monadLift,
                      BC.LftVar.toFree?_ofOpt] using hfrozen.2.1),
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

private theorem bcEndable_variants_inv {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {T : String}
    {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    (h : BC.Ty.Endable D Δ Γ (.variants T τs V)) :
    ∀ n υs, BC.Variants.lookup V n = some υs → ∀ k (hk : k < υs.length),
      BC.Ty.Endable D Δ Γ υs[k] := by
  cases h with
  | variants heq h =>
      cases heq
      exact h
  | _ => cases ‹_ = _›

/-- `Value.Endable.of_wellFormed_frozenTarget`, with the frozen lifetimes of the well-formedness
    context frozen in `Γ`. -/
theorem Value.Endable.of_wellFormed_frozen {Δ : TyVarCtx} {allowDead : Bool}
    {Γ Γwf : BC.LftCtx} {Α : BC.LftSet} {Alpha : Finset Lifetime} {v : Value}
    (hFrozenSubset : Γwf.frozen ⊆ Γ.frozen)
    (hwf : v.WellFormed D Δ Γwf Α allowDead) (hfrozen : v.Frozen Γwf)
    (hgroup : BC.NoOutliveFrozen Γ Alpha) :
    v.Endable D Δ (Γ.kill Alpha) :=
  Value.Endable.of_wellFormed_frozenTarget hwf (hfrozen.mono hFrozenSubset) hgroup

theorem Value.Endable.of_toBC_vars {Δ : TyVarCtx} {allowDead : Bool}
    {Γ Γwf : BC.LftCtx} {Α : BC.LftSet} {Alpha : Finset Lifetime}
    {v : Value} {τ : BC.Ty}
    (hto : v.toBC = τ)
    (hvar : ∀ w ∈ Call.varPayloads v, w.Frozen Γwf → w.Frozen Γ)
    (hwf : v.WellFormed D Δ Γwf Α allowDead)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hend : τ.Endable D Δ.toBC (Γ.kill Alpha)) :
    v.Endable D Δ (Γ.kill Alpha) := by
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
              simp only [Value.toBC, ↓reduceIte, BC.Ty.Endable_ifThenElse] at hend
              exact ⟨ih (hvar := fun w hw => hvar w (by simpa only [Call.varPayloads] using hw)) (sizeOf inner) hsz hwf.1 hend.1 rfl, hend.2⟩
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte,
                  BC.Ty.Endable_ifThenElse] at hend
              exact ⟨ih (hvar := fun w hw => hvar w (by simpa only [Call.varPayloads] using hw)) (sizeOf inner) hsz hwf.1 hend.2 rfl, hend.1⟩
      | var name inner =>
          obtain ⟨_, _, hwfInner, _, hfrozen, _⟩ := hwf
          simp only [Value.Endable]
          exact Value.Endable.of_wellFormed_frozenTarget hwfInner
            (hvar inner (by simp [Call.varPayloads]) hfrozen) hgroup
      | tuple vs =>
          simp only [Value.Endable]
          simp only [Value.toBC, BC.Ty.Endable_tuple] at hend
          apply Values.Endable.of_get
          intro i hi
          have hi' : i < (vs.map Value.toBC).length := by
            simpa only [List.length_map] using hi
          apply ih (hvar := fun w hw => hvar w (by
            simp only [Call.varPayloads]; exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, hw⟩)) (sizeOf vs[i]) ?_ (Values.WellFormed.get hwf i hi) ?_ rfl
          · have hlt := Value.getElem_size_lt vs i hi
            omega
          · exact (List.getElem_map Value.toBC (h := hi')) ▸
              hend _ (List.getElem_mem hi')
      | mutLoan vis ℓ α₀ α τ_f τs =>
          cases vis with
          | false => simpa only [Value.Endable, Value.toBC] using hend
          | true => simpa only [Value.Endable, Value.toBC, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.ofOpt_some, BC.Ty.Endable_mutLoan] using hend
      | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
          simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.Ty.Endable_mutBorrow] at hend
          simp only [Value.Endable]
          refine ⟨hend.1, ?_⟩
          exact ih (hvar := fun w hw => hvar w (by simpa only [Call.varPayloads] using hw)) (sizeOf inner) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) hwf.2.2.2.1 hend.2 rfl
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
          simpa only [Value.Endable, Value.toBC] using hend
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          cases vis with
          | false => simpa only [Value.Endable, Value.toBC] using hend
          | true => simpa only [Value.Endable, Value.toBC, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.ofOpt_some, BC.Ty.Endable_mutLoan] using hend
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
          simpa only [Value.Endable, Value.toBC] using hend
      | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c inner =>
          simpa only [Value.Endable, Value.toBC] using hend
      | virtualMutLoan α₀ α inner τ_f τs =>
          simpa only [Value.Endable, Value.toBC, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.ofOpt_some, BC.Ty.Endable_mutLoan] using hend
      | fakeMutLoan α inner =>
          simp only [Value.Endable]
          simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.Ty.Endable_mutLoan] at hend
          exact ih (hvar := fun w hw => hvar w (by simpa only [Call.varPayloads] using hw)) (sizeOf inner) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) hwf hend rfl
      | shrLoan vis ℓ α inner =>
          have hinner : inner.toBC.Endable D Δ.toBC (Γ.kill Alpha) := by
            cases vis with
            | false => simpa only [Value.toBC] using hend
            | true => simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt,
                ← BC.LftVar.ofOpt_some, BC.Ty.Endable_shrLoan] using hend
          simp only [Value.Endable]
          exact ih (hvar := fun w hw => hvar w (by simpa only [Call.varPayloads] using hw)) (sizeOf inner) (by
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
              | true => simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt,
                  ← BC.LftVar.ofOpt_some, BC.Ty.Endable_mutLoan] using hend
          | true =>
              simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.Ty.Endable_resLoan] at hend
              exact ⟨hend.2.1, fun _ =>
                ⟨ih (hvar := fun w hw => hvar w (by simpa only [Call.varPayloads] using hw)) (sizeOf c) (by simp at hsize; omega) (v := c) hwf.2.2.2.1 hend.1 rfl,
                  by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hend.2.2⟩⟩
      | resBorrow res =>
          cases res with
          | false =>
              simp only [Value.toBC, Value.Endable, BC.LftVar.monadLift_eq_ofOpt,
                  BC.Ty.Endable_mutBorrow] at hend ⊢
              exact hend.symm
          | true =>
              simpa only [Value.toBC, Value.Endable, BC.LftVar.monadLift_eq_ofOpt,
                  ← BC.LftVar.ofOpt_some, BC.Ty.Endable_resBorrow] using hend
      | activatedResLoan | activatedResBorrow | cyclicResBorrow =>
          simpa only [Value.toBC, Value.Endable, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.ofOpt_some, BC.Ty.Endable_resLoan, BC.Ty.Endable_resBorrow, BC.Ty.Endable_mutBorrow] using hend
      | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
          cases vis with
          | false => simpa only [Value.toBC, Value.Endable] using hend
          | true => simpa only [Value.toBC, Value.Endable, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.ofOpt_some, BC.Ty.Endable_mutLoan] using hend
      | deadShrBorrow α τ₀ τ => simp only [Value.Endable]
      | box inner =>
          simp only [Value.Endable]
          simp only [Value.toBC, BC.Ty.Endable_box] at hend
          exact ih (hvar := fun w hw => hvar w (by simpa only [Call.varPayloads] using hw)) (sizeOf inner) (by
            simp only [Value.box.sizeOf_spec] at hsize
            omega) hwf hend rfl
      | adt T index flag αs τs vs =>
          cases flag with
          | false =>
              cases αs with
              | none =>
                  obtain ⟨Td, hd, hshape, _⟩ := hwf
                  simp at hshape
              | some hdr =>
                  obtain ⟨αs, θ₀⟩ := hdr
                  simp only [Value.Endable]
                  exact ⟨αs, θ₀, rfl, by simpa only [Value.toBC] using hend⟩
          | true =>
              simp only [Value.Endable]
              simp only [Value.toBC, BC.Ty.Endable_cons] at hend
              apply Values.Endable.of_get
              intro i hi
              have hi' : i < (vs.map Value.toBC).length := by
                simpa only [List.length_map] using hi
              apply ih (hvar := fun w hw => hvar w (by
            simp only [Call.varPayloads]; exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, hw⟩)) (sizeOf vs[i]) ?_ (Values.WellFormed.get hwf.adt_values i hi) ?_ rfl
              · have hlt := Values.getElem_sizeOf_lt vs i hi
                simp only [Value.adt.sizeOf_spec] at hsize
                omega
              · exact (List.getElem_map Value.toBC (h := hi')) ▸
                  hend _ (List.getElem_mem hi')
      | variants T index τs vs V =>
          simp only [Value.toBC] at hend
          have hinv := bcEndable_variants_inv hend
          obtain ⟨T_d, hd, hn, hV, -⟩ := hwf.2.1
          obtain ⟨-, ⟨T_d', hd', -, hlenV, -⟩, -⟩ :=
            BC.Ty.WellFormedL.variants_iff.mp hV.toL
          obtain rfl := hd.unique hd'
          rw [List.length_set] at hlenV
          have hlk : BC.Variants.lookup (V.set index (some (vs.map Value.toBC))) index =
              some (vs.map Value.toBC) := BC.Variants.lookup_set_self (by omega)
          simp only [Value.Endable]
          refine ⟨fun w hw => ?_, fun m ws hm hlkm k hk =>
            hinv m ws (by rw [BC.Variants.lookup_set_ne hm]; exact hlkm) k hk⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
          have hi' : i < (vs.map Value.toBC).length := by
            simpa only [List.length_map] using hi
          apply ih (hvar := fun w hw => hvar w (by
            simp only [Call.varPayloads]; exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, hw⟩))
            (sizeOf vs[i]) ?_ (Values.WellFormed.get hwf.2.2 i hi) ?_ rfl
          · have hlt := Values.getElem_sizeOf_lt vs i hi
            simp only [Value.variants.sizeOf_spec] at hsize
            omega
          · exact (List.getElem_map Value.toBC (h := hi')) ▸ hinv index _ hlk i hi'
      | bot inner τ =>
          cases inner with
          | none => simp only [Value.Endable]
          | some inner => simp only [Value.Endable]

/-- `Value.Endable.of_toBC_vars`, with the frozen lifetimes of the well-formedness context frozen
    in `Γ`. -/
theorem Value.Endable.of_toBC {Δ : TyVarCtx} {allowDead : Bool}
    {Γ Γwf : BC.LftCtx} {Α : BC.LftSet} {Alpha : Finset Lifetime}
    {v : Value} {τ : BC.Ty}
    (hto : v.toBC = τ)
    (hFrozenSubset : Γwf.frozen ⊆ Γ.frozen)
    (hwf : v.WellFormed D Δ Γwf Α allowDead)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hend : τ.Endable D Δ.toBC (Γ.kill Alpha)) :
    v.Endable D Δ (Γ.kill Alpha) :=
  Value.Endable.of_toBC_vars hto (fun _ _ h => h.mono hFrozenSubset) hwf hgroup hend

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
    (hwf : v.WellFormed D Δ Γwf Α allowDead) (hend : v.Endable D Δ (Γ.kill Alpha)) :
    BC.Ty.Endable D Δ.toBC (Γ.kill Alpha) v.toBC := by
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet}, sizeOf v < n →
      v.WellFormed D Δ Γwf Α allowDead → v.Endable D Δ (Γ.kill Alpha) →
      BC.Ty.Endable D Δ.toBC (Γ.kill Alpha) v.toBC := by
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
            simp only [Value.toBC]
            exact .fnPtr rfl
        | lit q lv =>
            cases q with
            | none => simp only [Value.toBC]; exact .lit rfl
            | some tag =>
                rcases tag with ⟨s, vis⟩
                cases vis with
                | false => simp only [Value.toBC]; exact .lit rfl
                | true => simp only [Value.toBC]; exact .symbolic rfl
        | ifThenElse s b inner τ_i_0 τ =>
            simp only [Value.Endable] at hend
            have hi := ih (by simp only [Value.ifThenElse.sizeOf_spec] at hsize; omega)
              hwf.1 hend.1
            cases b with
            | true =>
                simp only [Value.toBC, ↓reduceIte, BC.Ty.Endable_ifThenElse]
                exact ⟨hi, hend.2⟩
            | false =>
                simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.Endable_ifThenElse]
                exact ⟨hend.2, hi⟩
        | var name w =>
            simp [Value.toBC]
        | tuple vs =>
            simp only [Value.Endable] at hend
            simp only [Value.toBC]
            refine BC.Ty.Endable_tuple.mpr (fun σ hmem => ?_)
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
            | true => simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt,
                ← BC.LftVar.ofOpt_some, BC.Ty.Endable_mutLoan] using hend
        | mutBorrow ℓ α₀ α τ_p_0 τ_p v_c =>
            simp only [Value.Endable] at hend
            simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.Ty.Endable_mutBorrow]
            have hinner : BC.Ty.Endable D Δ.toBC (Γ.kill Alpha) v_c.toBC :=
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
            | true => simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt,
                ← BC.LftVar.ofOpt_some, BC.Ty.Endable_mutLoan] using hend
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
            simpa only [Value.toBC, Value.Endable] using hend
        | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c w =>
            simpa only [Value.toBC, Value.Endable] using hend
        | virtualMutLoan α₀ α w τ_f τs =>
            simpa only [Value.toBC, Value.Endable, BC.LftVar.monadLift_eq_ofOpt,
                ← BC.LftVar.ofOpt_some, BC.Ty.Endable_mutLoan] using hend
        | fakeMutLoan α w =>
            simp only [Value.Endable] at hend
            simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.Ty.Endable_mutLoan]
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
                simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.Ty.Endable_shrLoan]
                exact ih hsz hwf.2 hend
        | shrBorrow ℓ α₀ τ₀ α τ =>
            simp [Value.toBC]
        | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
            simp only [Value.Endable] at hend
            cases res with
            | false =>
                cases vis with
                | false => simpa only [Value.toBC] using hend.1
                | true => simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt,
                    ← BC.LftVar.ofOpt_some, BC.Ty.Endable_mutLoan] using hend.1
            | true =>
                simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.Ty.Endable_resLoan]
                exact ⟨ih (by simp at hsize; omega) hwf.2.2.2.1 (hend.2 rfl).1,
                  hend.1, by simpa only [BC.LftVar.monadLift_eq_ofOpt] using (hend.2 rfl).2⟩
        | resBorrow res =>
            cases res with
            | false =>
                simp only [Value.toBC, Value.Endable, BC.LftVar.monadLift_eq_ofOpt,
                    BC.Ty.Endable_mutBorrow] at hend ⊢
                exact hend.symm
            | true =>
                simpa only [Value.toBC, Value.Endable, BC.LftVar.monadLift_eq_ofOpt,
                    ← BC.LftVar.ofOpt_some, BC.Ty.Endable_resBorrow] using hend
        | activatedResLoan | activatedResBorrow | cyclicResBorrow =>
            simpa only [Value.toBC, Value.Endable, BC.LftVar.monadLift_eq_ofOpt,
                ← BC.LftVar.ofOpt_some, BC.Ty.Endable_resLoan, BC.Ty.Endable_resBorrow, BC.Ty.Endable_mutBorrow] using hend
        | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
            cases vis with
            | false => simpa only [Value.toBC, Value.Endable] using hend
            | true => simpa only [Value.toBC, Value.Endable, BC.LftVar.monadLift_eq_ofOpt,
                ← BC.LftVar.ofOpt_some, BC.Ty.Endable_mutLoan] using hend
        | deadShrBorrow α τ₀ τ =>
            simp [Value.toBC]
        | box w =>
            simp only [Value.Endable] at hend
            simp only [Value.toBC, BC.Ty.Endable_box]
            exact ih (by
                simp only [Value.box.sizeOf_spec] at hsize
                omega) hwf hend
        | adt T index cons αs τs vs =>
            have hvs := hwf.adt_values
            cases cons with
            | false =>
                simp only [Value.Endable] at hend
                obtain ⟨lfts, θ₀, he, hheader⟩ := hend
                subst αs
                simpa only [Value.toBC] using hheader
            | true =>
                simp only [Value.Endable] at hend
                simp only [Value.toBC]
                refine BC.Ty.Endable_cons.mpr (fun σ hmem => ?_)
                obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hmem
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
                exact ih (by
                    have hchild := Values.getElem_sizeOf_lt vs i hi
                    simp only [Value.adt.sizeOf_spec] at hsize
                    omega)
                  (Values.WellFormed.get hvs i hi)
                  (hend _ (List.getElem_mem hi))
        | variants T index τs vs V =>
            obtain ⟨T_d, hd, hn, hV, -⟩ := hwf.2.1
            obtain ⟨-, ⟨T_d', hd', -, hlenV, -⟩, -⟩ :=
              BC.Ty.WellFormedL.variants_iff.mp hV.toL
            obtain rfl := hd.unique hd'
            rw [List.length_set] at hlenV
            simp only [Value.Endable] at hend
            obtain ⟨hfields, hothers⟩ := hend
            simp only [Value.toBC]
            refine .variants rfl fun m υs hm k hk => ?_
            by_cases hmi : m = index
            · subst hmi
              rw [BC.Variants.lookup_set_self (by omega)] at hm
              cases hm
              have hk' : k < vs.length := by simpa only [List.length_map] using hk
              rw [List.getElem_map]
              exact ih (by
                  have hchild := Values.getElem_sizeOf_lt vs k hk'
                  simp only [Value.variants.sizeOf_spec] at hsize
                  omega)
                (Values.WellFormed.get hwf.2.2 k hk')
                (hfields _ (List.getElem_mem hk'))
            · rw [BC.Variants.lookup_set_ne hmi] at hm
              exact hothers m υs hmi hm k hk
        | bot inner τ =>
            simp [Value.toBC]
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hwf hend

end BorrowCheck.LLBCA

end
