module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.RuntimeFraming
public import BorrowCheck.BC.Proofs.EndContext
import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Metadata ending has an identity choice on every already-valid BC value,
including a bottom with a nonlive layout annotation. -/
theorem bc_ending_refl_of_valid {D : BC.DeclCtx} {Γ : BC.LftCtx}
    (τ : BC.Value) (h : τ.AllValidLifetimes Γ) : BC.Value.EndLifetimes D Γ τ τ := by
  induction τ using BC.Value.induct with
  | lit l => exact .lit rfl rfl
  | var a => exact .var rfl rfl
  | tuple τs ih =>
      exact .tuple rfl rfl rfl
        (fun i hi => ih _ (List.getElem_mem hi) (BC.Values.AllValidLifetimes.get h i hi))
  | mutBorrow α τ_p τ_c ihp ihc =>
      cases α with
      | none => exact .mutBorrowDead rfl rfl .empty (ihp h.2.1) (ihc h.2.2)
      | some α => exact .mutBorrowLive rfl rfl h.1 (ihp h.2.1) (ihc h.2.2)
  | shrBorrow α τ ih =>
      cases α with
      | none => exact .shrBorrowDead rfl rfl .empty (ih h.2)
      | some α => exact .shrBorrowLive rfl rfl h.1 (ih h.2)
  | mutLoan α τ ih =>
      cases α with
      | none => exact .mutLoanDead rfl rfl .empty (ih h.2)
      | some α => exact .mutLoanLive rfl rfl h.1 (ih h.2)
  | shrLoan α τ ih =>
      cases α with
      | none => exact .shrLoanDead rfl rfl .empty (ih h.2)
      | some α => exact .shrLoanLive rfl rfl h.1 (ih h.2)
  | box τ ih => exact .box rfl rfl (ih h)
  | adt T αs τs ih =>
      refine .adt rfl ?_ rfl
        (fun i hi => ih _ (List.getElem_mem hi) (BC.Values.AllValidLifetimes.get h.2 i hi))
      rw [BC.endLftArgs_eq_self h.1]
  | cons T n αs τs υs iht ihv =>
      refine .cons rfl ?_ rfl
        (fun i hi => iht _ (List.getElem_mem hi) (BC.Values.AllValidLifetimes.get h.2.1 i hi))
        rfl (fun i hi => ihv _ (List.getElem_mem hi) (BC.Values.AllValidLifetimes.get h.2.2 i hi))
      rw [BC.endLftArgs_eq_self h.1]
  | bot τ ih => exact .bot rfl rfl (.refl rfl)

/-- Select identity metadata ending for an arbitrary runtime caller value.
No literal-only, loan-free or shallow-layout restriction is imposed. -/
theorem runtime_ending_refl_of_valid {D : BC.DeclCtx} {Γ : BC.LftCtx}
    (v : Value) (h : v.AllValidLifetimes Γ) : Value.EndLifetimes D Γ v v := by
  cases v with
  | lit l => exact .lit rfl rfl
  | var name v =>
      simp only [Value.AllValidLifetimes] at h
      exact .var rfl rfl (runtime_ending_refl_of_valid v h)
  | tuple vs =>
      exact .tuple rfl rfl rfl
        (fun i hi => runtime_ending_refl_of_valid _ (Values.AllValidLifetimes.get h i hi))
  | mutLoan vis ℓ α₀ α τ_f τs =>
      exact .mutLoan rfl rfl (bc_ending_refl_of_valid τ_f h.2.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2 _ (List.getElem_mem hi)))
  | mutBorrow ℓ α₀ α τ_p v =>
      exact .mutBorrow rfl rfl (bc_ending_refl_of_valid τ_p h.2.2.1)
        (runtime_ending_refl_of_valid v h.2.2.2)
  | deadMutBorrow α τ_p τ_c v =>
      cases v with
      | none =>
          exact .deadMutBorrowNone rfl rfl (bc_ending_refl_of_valid τ_p h.2.1)
            (bc_ending_refl_of_valid τ_c h.2.2)
      | some v =>
          exact .deadMutBorrowSome rfl rfl (bc_ending_refl_of_valid τ_p h.2.1)
            (bc_ending_refl_of_valid τ_c h.2.2.1) (runtime_ending_refl_of_valid v h.2.2.2)
  | cyclicMutLoan vis ℓ α τ_f τs =>
      exact .cyclicMutLoan rfl rfl (bc_ending_refl_of_valid τ_f h.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2 _ (List.getElem_mem hi)))
  | cyclicMutBorrow ℓ β τ_p τ_c v =>
      exact .cyclicMutBorrow rfl rfl (bc_ending_refl_of_valid τ_p h.2.1)
        (bc_ending_refl_of_valid τ_c h.2.2.1) (runtime_ending_refl_of_valid v h.2.2.2)
  | virtualMutLoan α₀ α v τ_f τs =>
      exact .virtualMutLoan rfl rfl (runtime_ending_refl_of_valid v h.2.2.1)
        (bc_ending_refl_of_valid τ_f h.2.2.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2.2 _ (List.getElem_mem hi)))
  | fakeMutLoan α v =>
      exact .fakeMutLoan rfl rfl (runtime_ending_refl_of_valid v h.2)
  | shrLoan vis ℓ α v =>
      exact .shrLoan rfl rfl (runtime_ending_refl_of_valid v h.2)
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      exact .shrBorrow rfl rfl (bc_ending_refl_of_valid τ₀ h.2.1)
        (bc_ending_refl_of_valid τ h.2.2.2)
  | deadShrBorrow α τ v =>
      cases v with
      | none => exact .deadShrBorrowNone rfl rfl (bc_ending_refl_of_valid τ h.2)
      | some v =>
          exact .deadShrBorrowSome rfl rfl (bc_ending_refl_of_valid τ h.2.1)
            (runtime_ending_refl_of_valid v h.2.2)
  | box v =>
      simp only [Value.AllValidLifetimes] at h
      exact .box rfl rfl (runtime_ending_refl_of_valid v h)
  | adt T n cons αs τs vs =>
      refine .adt rfl ?_ rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.1 _ (List.getElem_mem hi)))
        rfl (fun i hi =>
          runtime_ending_refl_of_valid _ (Values.AllValidLifetimes.get h.2.2 i hi))
      rw [BC.endLftArgs_eq_self h.1]
  | bot v τ =>
      cases v with
      | none => exact .botNone rfl rfl (.refl rfl)
      | some v =>
          simp only [Value.AllValidLifetimes] at h
          exact .botSome rfl rfl (runtime_ending_refl_of_valid v h) (.refl rfl)
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    first
      | decreasing_tactic
      | have hs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        simp only [Value.tuple.sizeOf_spec, Value.adt.sizeOf_spec]
        omega

theorem env_ending_refl_of_valid {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.AllValidLifetimes Γ Ω) : Env.EndLifetimes D Γ Ω Ω := by
  refine ⟨rfl, List.forall₂_same.mpr ?_⟩
  intro p hp
  exact ⟨rfl, runtime_ending_refl_of_valid p.2 (h p hp)⟩

/-- Identity on the saved caller can be combined with any actual metadata
ending of the callee. This constructs a legal frame-preserving ending choice. -/
theorem metadata_ending_pushCallFrame {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {Ω_c Ω'_c Ω : Env} (hc : Env.EndLifetimes D Γ Ω_c Ω'_c)
    (hcaller : Env.AllValidLifetimes Γ Ω) :
    Env.EndLifetimes D Γ (Ω_c.pushCallFrame Ω) (Ω'_c.pushCallFrame Ω) := by
  have ht := env_ending_refl_of_valid (D := D) hcaller
  refine ⟨?_, ?_⟩
  · simp only [Env.frames, Env.pushCallFrame, List.map_append, List.map_cons]
    exact congrArg (fun es => es ++ true :: Ω.frames) hc.1
  · simp only [Env.pushCallFrame, Env.bindings, List.filterMap_append, List.filterMap_cons]
    exact List.rel_append hc.2 ht.2

end BorrowCheck.LLBCA.Call

end
