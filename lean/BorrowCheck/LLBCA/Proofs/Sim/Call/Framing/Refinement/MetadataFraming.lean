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
  | cons T n τs υs iht ihv =>
      exact .cons rfl rfl rfl (fun i hi => .refl rfl)
        rfl (fun i hi => ihv _ (List.getElem_mem hi) (BC.Values.AllValidLifetimes.get h i hi))
  | bot τ ih => exact .bot rfl rfl (.refl rfl)

/-- Source validity permits identity ending whenever an actual ending witness
establishes the runtime ADT shapes. No shallow-layout restriction is imposed. -/
theorem runtime_ending_refl_of_valid {D : BC.DeclCtx} {Γ : BC.LftCtx}
    (v : Value) {w : Value} (h : v.AllValidLifetimes Γ)
    (he : Value.EndLifetimes D Γ v w) : Value.EndLifetimes D Γ v v := by
  induction he with
  | lit hs ht => subst_vars; exact .lit rfl rfl
  | var hs ht hc ih =>
      subst_vars
      simp only [Value.AllValidLifetimes] at h
      exact .var rfl rfl (ih h)
  | tuple hs ht hlen hc ih =>
      subst_vars
      exact .tuple rfl rfl rfl (fun i hi => ih i hi (Values.AllValidLifetimes.get h i hi))
  | mutLoan hs ht hf hlen hc =>
      subst_vars
      exact .mutLoan rfl rfl (bc_ending_refl_of_valid _ h.2.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2 _ (List.getElem_mem hi)))
  | mutBorrow hs ht hp hc ih =>
      subst_vars
      exact .mutBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.2.1) (ih h.2.2.2)
  | deadMutBorrowNone hs ht hp hc =>
      subst_vars
      exact .deadMutBorrowNone rfl rfl (bc_ending_refl_of_valid _ h.2.1)
        (bc_ending_refl_of_valid _ h.2.2)
  | deadMutBorrowSome hs ht hp hc hv ih =>
      subst_vars
      exact .deadMutBorrowSome rfl rfl (bc_ending_refl_of_valid _ h.2.1)
        (bc_ending_refl_of_valid _ h.2.2.1) (ih h.2.2.2)
  | cyclicMutLoan hs ht hf hlen hc =>
      subst_vars
      exact .cyclicMutLoan rfl rfl (bc_ending_refl_of_valid _ h.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2 _ (List.getElem_mem hi)))
  | cyclicMutBorrow hs ht hp hc hv ih =>
      subst_vars
      exact .cyclicMutBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.1)
        (bc_ending_refl_of_valid _ h.2.2.1) (ih h.2.2.2)
  | virtualMutLoan hs ht hv hf hlen hc ih =>
      subst_vars
      exact .virtualMutLoan rfl rfl (ih h.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2.2 _ (List.getElem_mem hi)))
  | fakeMutLoan hs ht hv ih =>
      subst_vars
      exact .fakeMutLoan rfl rfl (ih h.2)
  | shrLoan hs ht hv ih =>
      subst_vars
      exact .shrLoan rfl rfl (ih h.2)
  | shrBorrow hs ht hi hc =>
      subst_vars
      exact .shrBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2)
  | deadShrBorrowNone hs ht hc =>
      subst_vars
      exact .deadShrBorrowNone rfl rfl (bc_ending_refl_of_valid _ h.2)
  | deadShrBorrowSome hs ht hc hv ih =>
      subst_vars
      exact .deadShrBorrowSome rfl rfl (bc_ending_refl_of_valid _ h.2.1) (ih h.2.2)
  | box hs ht hv ih =>
      subst_vars
      simp only [Value.AllValidLifetimes] at h
      exact .box rfl rfl (ih h)
  | adt hs ht hlτ hτ hlv hv ih =>
      subst_vars
      refine .adt rfl ?_ rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.1 _ (List.getElem_mem hi)))
        rfl (fun i hi => ih i hi (Values.AllValidLifetimes.get h.2.2 i hi))
      rw [BC.endLftArgs_eq_self h.1]
  | cons hs ht hlτ hτ hlv hv ih =>
      subst_vars
      exact .cons rfl rfl rfl (fun i hi => .refl rfl) rfl
        (fun i hi => ih i hi (Values.AllValidLifetimes.get h i hi))
  | botNone hs ht hc => subst_vars; exact .botNone rfl rfl (.refl rfl)
  | botSome hs ht hv hc ih =>
      subst_vars
      simp only [Value.AllValidLifetimes] at h
      exact .botSome rfl rfl (ih h) (.refl rfl)

theorem env_ending_refl_of_valid {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.AllValidLifetimes Γ Ω) (he : Env.EndLifetimes D Γ Ω Ω') :
    Env.EndLifetimes D Γ Ω Ω := by
  refine ⟨rfl, ?_⟩
  have hh := he.2
  change ∀ p ∈ Ω.bindings, p.2.AllValidLifetimes Γ at h
  generalize Ω.bindings = bs at h hh ⊢
  generalize Ω'.bindings = bs' at hh
  induction hh with
  | nil => exact .nil
  | @cons p q ps qs hp ht ih =>
      exact .cons ⟨rfl, runtime_ending_refl_of_valid p.2 (h p (List.mem_cons_self ..)) hp.2⟩
        (ih (fun p hp => h p (List.mem_cons_of_mem _ hp)))

/-- Identity on the saved caller can be combined with any actual metadata
ending of the callee. This constructs a legal frame-preserving ending choice. -/
theorem metadata_ending_pushCallFrame {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {Ω_c Ω'_c Ω Ω₁ : Env} (hc : Env.EndLifetimes D Γ Ω_c Ω'_c)
    (hcaller : Env.AllValidLifetimes Γ Ω) (he : Env.EndLifetimes D Γ Ω Ω₁) :
    Env.EndLifetimes D Γ (Ω_c.pushCallFrame Ω) (Ω'_c.pushCallFrame Ω) := by
  have ht := env_ending_refl_of_valid hcaller he
  refine ⟨?_, ?_⟩
  · simp only [Env.frames, Env.pushCallFrame, List.map_append, List.map_cons]
    exact congrArg (fun es => es ++ true :: Ω.frames) hc.1
  · simp only [Env.pushCallFrame, Env.bindings, List.filterMap_append, List.filterMap_cons]
    exact List.rel_append hc.2 ht.2

end BorrowCheck.LLBCA.Call

end
