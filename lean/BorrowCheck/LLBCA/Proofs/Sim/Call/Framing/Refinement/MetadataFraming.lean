module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.RuntimeFraming
public import BorrowCheck.BC.Proofs.EndContext
import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem endLftArgsFree_eq_self {Γ : BC.LftCtx} {αs : List (Option Lifetime)}
    (h : ∀ α ∈ αs, BC.LftLiveOpt Γ ((α : Option Lifetime) : Option BC.LftVar)) :
    BC.endLftArgsFree Γ αs = αs := by
  conv_rhs => rw [← List.map_id αs]
  refine List.map_congr_left (fun α hα => ?_)
  rcases α with _ | a
  · exact ite_self none
  · exact if_neg (fun hd => hd.not_live (h _ hα))

/-- Metadata ending has an identity choice on every already-valid BC value,
including a bottom with a nonlive layout annotation. -/
theorem bc_ending_refl_of_valid {D : BC.DeclCtx} {Γ : BC.LftCtx}
    (τ : BC.Value) {A : List Nat} (h : τ.AllValidLifetimes Γ A) :
    BC.Value.EndLifetimes D Γ τ τ := by
  induction τ using BC.Value.induct generalizing A with
  | lit l => exact .lit rfl rfl
  | symbolic s l => exact .symbolic rfl rfl
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => exact .ifThenElse rfl rfl (ih₀ h.1) (ih₁ h.2)
  | var a => exact .var rfl rfl
  | tuple τs ih =>
      exact .tuple rfl rfl rfl
        (fun i hi => ih _ (List.getElem_mem hi) (BC.Values.AllValidLifetimes.get h i hi))
  | mutBorrow α τ_p τ_c ihp ihc =>
      cases α with
      | none => exact .mutBorrowDead rfl rfl .empty (ihp h.2.1) (ihc h.2.2)
      | some α => exact .mutBorrowLive rfl rfl (BC.LftValidOrBound.not_dead h.1) (ihp h.2.1) (ihc h.2.2)
  | shrBorrow α τ ih =>
      cases α with
      | none => exact .shrBorrowDead rfl rfl .empty (ih h.2)
      | some α => exact .shrBorrowLive rfl rfl (BC.LftValidOrBound.not_dead h.1) (ih h.2)
  | mutLoan α τ ih =>
      cases α with
      | none => exact .mutLoanDead rfl rfl .empty (ih h.2)
      | some α => exact .mutLoanLive rfl rfl (BC.LftValidOrBound.not_dead h.1) (ih h.2)
  | shrLoan α τ ih =>
      cases α with
      | none => exact .shrLoanDead rfl rfl .empty (ih h.2)
      | some α => exact .shrLoanLive rfl rfl (BC.LftValidOrBound.not_dead h.1) (ih h.2)
  | resBorrow α p β f ihp ihf =>
      exact .resBorrow rfl rfl (BC.endLifetime_eq_self_of_validOrBound h.1).symm
        (BC.endLifetime_eq_self_of_validOrBound h.2.1).symm (ihp h.2.2.1) (ihf h.2.2.2)
  | resLoan α p c β f ihp ihc ihf =>
      exact .resLoan rfl rfl (BC.endLifetime_eq_self_of_validOrBound h.1).symm
        (BC.endLifetime_eq_self_of_validOrBound h.2.1).symm (ihp h.2.2.1)
        (ihc h.2.2.2.1) (ihf h.2.2.2.2)
  | box τ ih => exact .box rfl rfl (ih h)
  | adt T αs τs ih =>
      refine .adt rfl ?_ rfl
        (fun i hi => ih _ (List.getElem_mem hi) (BC.Values.AllValidLifetimes.get h.2 i hi))
      rw [BC.endLftArgs_eq_self_of_validOrBound h.1]
  | cons T n τs υs iht ihv =>
      exact .cons rfl rfl rfl (fun i hi => .refl rfl)
        rfl (fun i hi => ihv _ (List.getElem_mem hi) (BC.Values.AllValidLifetimes.get h i hi))
  | bot τ ih => exact .bot rfl rfl (.refl rfl)
  | fnPtr n C τs τ ihs ih =>
      refine .fnPtr rfl ?_ rfl
        (fun i hi => ihs _ (List.getElem_mem hi) (BC.Values.AllValidLifetimes.get h.2.2.1 i hi))
        (ih h.2.2.2)
      rw [BC.endConstraints_eq_self h.1]

/-- Source validity permits identity ending whenever an actual ending witness
establishes the runtime ADT shapes. No shallow-layout restriction is imposed. -/
theorem runtime_ending_refl_of_valid {D : BC.DeclCtx} {Γ : BC.LftCtx}
    (v : Value) {w : Value} (h : v.AllValidLifetimes Γ)
    (he : Value.EndLifetimes D Γ v w) : Value.EndLifetimes D Γ v v := by
  induction he with
  | lit hs ht => subst_vars; exact .lit rfl rfl
  | ifThenElse hs ht hc hi₀ hτ ih =>
      subst_vars
      exact .ifThenElse rfl rfl (ih h.1) (bc_ending_refl_of_valid _ h.2.1) (bc_ending_refl_of_valid _ h.2.2)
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
  | mutBorrow hs ht hpin hp hc ih =>
      subst_vars
      exact .mutBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.1) (ih h.2.2.2.2)
  | deadMutBorrow hs ht hp₀ hp hc₀ hc =>
      subst_vars
      exact .deadMutBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.1)
        (bc_ending_refl_of_valid _ h.2.2.1) (bc_ending_refl_of_valid _ h.2.2.2.1) (bc_ending_refl_of_valid _ h.2.2.2.2)
  | cyclicMutLoan hs ht hf hlen hc =>
      subst_vars
      exact .cyclicMutLoan rfl (by rw [BC.LftSet.validIn_eq_self h.2.1])
        (bc_ending_refl_of_valid _ h.2.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2 _ (List.getElem_mem hi)))
  | cyclicMutBorrow hs ht hp₀ hp hc₀ hc hv ih =>
      subst_vars
      exact .cyclicMutBorrow rfl (by rw [BC.LftSet.validIn_eq_self h.2.1])
        (bc_ending_refl_of_valid _ h.2.2.1) (bc_ending_refl_of_valid _ h.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.2.1) (ih h.2.2.2.2.2.2)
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
  | resBorrow hs ht hp hlen hseq hf₀ hf =>
      subst_vars
      exact .resBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.2.2.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2.2.2.2.2 _ (List.getElem_mem hi)))
        (bc_ending_refl_of_valid _ h.2.2.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.2.2.1)
  | activatedResBorrow hs ht hp hf hc ih =>
      subst_vars
      exact .activatedResBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2) (ih h.2.2.1)
  | cyclicResBorrow hs ht hp hlen hseq hf₀ hf =>
      subst_vars
      exact .cyclicResBorrow rfl (by rw [BC.LftSet.validIn_eq_self h.2.2.1])
        (bc_ending_refl_of_valid _ h.2.2.2.2.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2.2.2.2 _ (List.getElem_mem hi)))
        (bc_ending_refl_of_valid _ h.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.1)
  | resLoan hs ht hp hc hf hlen hseq ih =>
      subst_vars
      exact .resLoan rfl rfl (bc_ending_refl_of_valid _ h.2.2.2.2.2.1) (ih h.2.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.2.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2.2.2.2.2 _ (List.getElem_mem hi)))
  | activatedResLoan hs ht hp hc hf hv ih =>
      subst_vars
      exact .activatedResLoan rfl rfl (bc_ending_refl_of_valid _ h.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.2) (ih h.2.2.1)
  | cyclicResLoan hs ht hf hlen hseq hc ih =>
      subst_vars
      exact .cyclicResLoan rfl (by rw [BC.LftSet.validIn_eq_self h.2.2.1])
        (bc_ending_refl_of_valid _ h.2.2.2.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2.2.2 _ (List.getElem_mem hi)))
        (ih h.2.2.2.1)
  | deadShrBorrow hs ht hc₀ hc =>
      subst_vars
      exact .deadShrBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.1) (bc_ending_refl_of_valid _ h.2.2)
  | box hs ht hv ih =>
      subst_vars
      simp only [Value.AllValidLifetimes] at h
      exact .box rfl rfl (ih h)
  | adt hs ht hlτ hτ hlv hv ih =>
      subst_vars
      refine .adt rfl ?_ rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.1 _ (List.getElem_mem hi)))
        rfl (fun i hi => ih i hi (Values.AllValidLifetimes.get h.2.2 i hi))
      rw [endLftArgsFree_eq_self h.1]
  | cons hs ht hlτ hτ hlv hv ih =>
      subst_vars
      exact .cons rfl rfl rfl (fun i hi => .refl rfl) rfl
        (fun i hi => ih i hi (Values.AllValidLifetimes.get h i hi))
  | botNone hs ht hc => subst_vars; exact .botNone rfl rfl (.refl rfl)
  | botSome hs ht hv hc ih =>
      subst_vars
      simp only [Value.AllValidLifetimes] at h
      exact .botSome rfl rfl (ih h) (.refl rfl)
  | fnPtr hs ht _ hτ hτ₀ =>
      subst_vars
      exact .fnPtr rfl rfl (fnPtrArgs_endDead_self h.1).symm (bc_ending_refl_of_valid _ h.2.1)
        (bc_ending_refl_of_valid _ h.2.2)

mutual
/-- Proof-only: `v` with every stored cyclic set `Α_c` restricted to its
    lifetimes valid in `Γ`, as lifetime ending does. -/
noncomputable def _root_.BorrowCheck.LLBCA.Value.restrictCyclicSets (Γ : BC.LftCtx) : Value → Value
  | .var a v => .var a (v.restrictCyclicSets Γ)
  | .tuple vs => .tuple (Values.restrictCyclicSets Γ vs)
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v => .mutBorrow ℓ α₀ α τ_p_0 τ_p (v.restrictCyclicSets Γ)
  | .cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      .cyclicMutLoan vis ℓ (BC.LftSet.validIn Γ Α_c) α τ_f τs
  | .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      .cyclicMutBorrow ℓ (BC.LftSet.validIn Γ Α_c) β τ_p_0 τ_p τ_c_0 τ_c (v.restrictCyclicSets Γ)
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α (v.restrictCyclicSets Γ) τ_f τs
  | .fakeMutLoan α v => .fakeMutLoan α (v.restrictCyclicSets Γ)
  | .shrLoan vis ℓ α v => .shrLoan vis ℓ α (v.restrictCyclicSets Γ)
  | .activatedResBorrow α τ_p β τ_f v_b =>
      .activatedResBorrow α τ_p β τ_f (v_b.restrictCyclicSets Γ)
  | .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      .cyclicResBorrow ℓ (BC.LftSet.validIn Γ Α_c) β₀ β τ_f_0 τ_f τ_p τs
  | .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      .resLoan res ℓ α₀ α τ_p (v_c.restrictCyclicSets Γ) vis β₀ β τ_f τs
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      .activatedResLoan α τ_p τ_c β τ_f (v_l.restrictCyclicSets Γ)
  | .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      .cyclicResLoan vis ℓ (BC.LftSet.validIn Γ Α_c) β₀ β τ_f τs (v_c.restrictCyclicSets Γ)
  | .box v => .box (v.restrictCyclicSets Γ)
  | .adt T n cons αs? τs vs => .adt T n cons αs? τs (Values.restrictCyclicSets Γ vs)
  | .bot (some v) τ => .bot (some (v.restrictCyclicSets Γ)) τ
  | .ifThenElse s b v τ_i_0 τ => .ifThenElse s b (v.restrictCyclicSets Γ) τ_i_0 τ
  | v@(.lit ..) | v@(.mutLoan ..) | v@(.shrBorrow ..)
  | v@(.deadMutBorrow _ _ _ _ _) | v@(.deadShrBorrow _ _ _) | v@(.resBorrow ..)
  | v@(.bot none _) | v@(.fnPtr ..) => v

/-- Pointwise `Value.restrictCyclicSets`. -/
noncomputable def _root_.BorrowCheck.LLBCA.Values.restrictCyclicSets (Γ : BC.LftCtx) : List Value → List Value
  | [] => []
  | v :: vs => v.restrictCyclicSets Γ :: Values.restrictCyclicSets Γ vs
end

theorem _root_.BorrowCheck.LLBCA.Values.restrictCyclicSets_eq_map (Γ : BC.LftCtx) (vs : List Value) :
    Values.restrictCyclicSets Γ vs = vs.map (Value.restrictCyclicSets Γ) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Values.restrictCyclicSets, List.map_cons, ih]

mutual
/-- Restricting the stored cyclic sets is invisible once they are erased. -/
theorem _root_.BorrowCheck.LLBCA.Value.restrictCyclicSets_erased (Γ : BC.LftCtx) :
    ∀ v : Value, (v.restrictCyclicSets Γ).eraseHiddenLoanLifetimes.eraseCyclicSets =
      v.eraseHiddenLoanLifetimes.eraseCyclicSets
  | .var _ v => by
      simp only [Value.restrictCyclicSets, Value.eraseHiddenLoanLifetimes,
        Value.eraseCyclicSets, Value.restrictCyclicSets_erased Γ v]
  | .tuple vs => by
      simp only [Value.restrictCyclicSets, Value.eraseHiddenLoanLifetimes,
        Value.eraseCyclicSets, Values.restrictCyclicSets_erased Γ vs]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.restrictCyclicSets, Value.eraseHiddenLoanLifetimes,
        Value.eraseCyclicSets, Value.restrictCyclicSets_erased Γ v]
  | .cyclicMutLoan .. => rfl
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.restrictCyclicSets, Value.eraseHiddenLoanLifetimes,
        Value.eraseCyclicSets, Value.restrictCyclicSets_erased Γ v]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.restrictCyclicSets, Value.eraseHiddenLoanLifetimes,
        Value.eraseCyclicSets, Value.restrictCyclicSets_erased Γ v]
  | .fakeMutLoan _ v => by
      simp only [Value.restrictCyclicSets, Value.eraseHiddenLoanLifetimes,
        Value.eraseCyclicSets, Value.restrictCyclicSets_erased Γ v]
  | .shrLoan _ _ _ v => by
      simp only [Value.restrictCyclicSets, Value.eraseHiddenLoanLifetimes,
        Value.eraseCyclicSets, Value.restrictCyclicSets_erased Γ v]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.restrictCyclicSets, Value.eraseHiddenLoanLifetimes,
        Value.eraseCyclicSets, Value.restrictCyclicSets_erased Γ v]
  | .cyclicResBorrow .. => rfl
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.restrictCyclicSets, Value.eraseHiddenLoanLifetimes,
        Value.eraseCyclicSets, Value.restrictCyclicSets_erased Γ v]
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.restrictCyclicSets, Value.eraseHiddenLoanLifetimes,
        Value.eraseCyclicSets, Value.restrictCyclicSets_erased Γ v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.restrictCyclicSets, Value.eraseHiddenLoanLifetimes,
        Value.eraseCyclicSets, Value.restrictCyclicSets_erased Γ v]
  | .box v => by
      simp only [Value.restrictCyclicSets, Value.eraseHiddenLoanLifetimes,
        Value.eraseCyclicSets, Value.restrictCyclicSets_erased Γ v]
  | .adt _ _ _ _ _ vs => by
      simp only [Value.restrictCyclicSets, Value.eraseHiddenLoanLifetimes,
        Value.eraseCyclicSets, Values.restrictCyclicSets_erased Γ vs]
  | .bot (some v) _ => by
      simp only [Value.restrictCyclicSets, Value.eraseHiddenLoanLifetimes,
        Value.eraseCyclicSets, Value.restrictCyclicSets_erased Γ v]
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.restrictCyclicSets, Value.eraseHiddenLoanLifetimes,
        Value.eraseCyclicSets, Value.restrictCyclicSets_erased Γ v]
  | .lit .. => rfl
  | .mutLoan .. => rfl
  | .shrBorrow .. => rfl
  | .deadMutBorrow _ _ _ _ _ => rfl
  | .deadShrBorrow _ _ _ => rfl
  | .resBorrow .. => rfl
  | .bot none _ => rfl
  | .fnPtr .. => rfl

theorem _root_.BorrowCheck.LLBCA.Values.restrictCyclicSets_erased (Γ : BC.LftCtx) :
    ∀ vs : List Value,
      Values.eraseCyclicSets
          (Values.eraseHiddenLoanLifetimes (Values.restrictCyclicSets Γ vs)) =
        Values.eraseCyclicSets (Values.eraseHiddenLoanLifetimes vs)
  | [] => rfl
  | v :: vs => by
      simp only [Values.restrictCyclicSets, Values.eraseHiddenLoanLifetimes,
        Values.eraseCyclicSets, Value.restrictCyclicSets_erased Γ v,
        Values.restrictCyclicSets_erased Γ vs]
end

private theorem erased_fields {Γ : BC.LftCtx} {vs : List Value}
    (h : Values.AllValidLifetimes Γ
      (Values.eraseCyclicSets (Values.eraseHiddenLoanLifetimes vs)))
    (i : Nat) (hi : i < vs.length) :
    vs[i].eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γ := by
  have hfields : Values.AllValidLifetimes Γ
      (vs.map fun v => v.eraseHiddenLoanLifetimes.eraseCyclicSets) := by
    simpa only [Values.eraseCyclicSets_eq_map, Values.eraseHiddenLoanLifetimes_eq_map,
      List.map_map, Function.comp_def] using h
  have hget := Values.AllValidLifetimes.get hfields i (by simpa using hi)
  simpa only [List.getElem_map] using hget

/-- Variant of `runtime_ending_refl_of_valid` when only the erased view is
    valid: ending lifetimes may then restrict stored cyclic sets, and the
    restricted value is a legal ending result. -/
theorem runtime_ending_restrict_of_erasedValid {D : BC.DeclCtx} {Γ : BC.LftCtx}
    (v : Value) {w : Value} (h : v.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γ)
    (he : Value.EndLifetimes D Γ v w) :
    Value.EndLifetimes D Γ v (v.restrictCyclicSets Γ) := by
  induction he with
  | lit hs ht => subst_vars; exact .lit rfl rfl
  | ifThenElse hs ht hc hi₀ hτ ih =>
      subst_vars
      exact .ifThenElse rfl rfl (ih h.1) (bc_ending_refl_of_valid _ h.2.1) (bc_ending_refl_of_valid _ h.2.2)
  | var hs ht hc ih =>
      subst_vars
      exact .var rfl rfl (ih h)
  | tuple hs ht hlen hc ih =>
      subst_vars
      refine .tuple rfl rfl (by simp [Values.restrictCyclicSets_eq_map]) ?_
      intro i hi
      have hr := ih i hi (erased_fields h i hi)
      simpa only [Values.restrictCyclicSets_eq_map, List.getElem_map] using hr
  | mutLoan hs ht hf hlen hc =>
      subst_vars
      exact .mutLoan rfl rfl (bc_ending_refl_of_valid _ h.2.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2 _ (List.getElem_mem hi)))
  | mutBorrow hs ht hpin hp hc ih =>
      subst_vars
      exact .mutBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.1) (ih h.2.2.2.2)
  | deadMutBorrow hs ht hp₀ hp hc₀ hc =>
      subst_vars
      exact .deadMutBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.1)
        (bc_ending_refl_of_valid _ h.2.2.1) (bc_ending_refl_of_valid _ h.2.2.2.1) (bc_ending_refl_of_valid _ h.2.2.2.2)
  | cyclicMutLoan hs ht hf hlen hc =>
      subst_vars
      exact .cyclicMutLoan rfl rfl (bc_ending_refl_of_valid _ h.2.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2 _ (List.getElem_mem hi)))
  | cyclicMutBorrow hs ht hp₀ hp hc₀ hc hv ih =>
      subst_vars
      exact .cyclicMutBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.2.1) (bc_ending_refl_of_valid _ h.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.1) (bc_ending_refl_of_valid _ h.2.2.2.2.2.1) (ih h.2.2.2.2.2.2)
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
  | resBorrow hs ht hp hlen hseq hf₀ hf =>
      subst_vars
      exact .resBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.2.2.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2.2.2.2.2 _ (List.getElem_mem hi)))
        (bc_ending_refl_of_valid _ h.2.2.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.2.2.1)
  | activatedResBorrow hs ht hp hf hc ih =>
      subst_vars
      exact .activatedResBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2) (ih h.2.2.1)
  | cyclicResBorrow hs ht hp hlen hseq hf₀ hf =>
      subst_vars
      exact .cyclicResBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.2.2.2.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2.2.2.2 _ (List.getElem_mem hi)))
        (bc_ending_refl_of_valid _ h.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.1)
  | resLoan hs ht hp hc hf hlen hseq ih =>
      subst_vars
      exact .resLoan rfl rfl (bc_ending_refl_of_valid _ h.2.2.2.2.2.1) (ih h.2.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.2.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2.2.2.2.2 _ (List.getElem_mem hi)))
  | activatedResLoan hs ht hp hc hf hv ih =>
      subst_vars
      exact .activatedResLoan rfl rfl (bc_ending_refl_of_valid _ h.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.2) (ih h.2.2.1)
  | cyclicResLoan hs ht hf hlen hseq hc ih =>
      subst_vars
      exact .cyclicResLoan rfl rfl (bc_ending_refl_of_valid _ h.2.2.2.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2.2.2 _ (List.getElem_mem hi)))
        (ih h.2.2.2.1)
  | deadShrBorrow hs ht hc₀ hc =>
      subst_vars
      exact .deadShrBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.1) (bc_ending_refl_of_valid _ h.2.2)
  | box hs ht hv ih =>
      subst_vars
      exact .box rfl rfl (ih h)
  | @adt _ _ _ _ _ _ _ υs _ hs ht hlτ hτ hlv hv ih =>
      subst_vars
      refine .adt (υs' := Values.restrictCyclicSets Γ υs) rfl ?_ rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.1 _ (List.getElem_mem hi)))
        ?_ ?_
      · rw [endLftArgsFree_eq_self h.1]
        rfl
      · simp [Values.restrictCyclicSets_eq_map]
      · intro i hi
        have hr := ih i hi (erased_fields h.2.2 i hi)
        simpa only [Values.restrictCyclicSets_eq_map, List.getElem_map] using hr
  | @cons _ _ _ _ _ _ υs _ hs ht hlτ hτ hlv hv ih =>
      subst_vars
      refine .cons (υs' := Values.restrictCyclicSets Γ υs) rfl rfl rfl (fun i hi => .refl rfl)
        (by simp [Values.restrictCyclicSets_eq_map]) ?_
      intro i hi
      have hr := ih i hi (erased_fields h i hi)
      simpa only [Values.restrictCyclicSets_eq_map, List.getElem_map] using hr
  | botNone hs ht hc => subst_vars; exact .botNone rfl rfl (.refl rfl)
  | botSome hs ht hv hc ih =>
      subst_vars
      exact .botSome rfl rfl (ih h) (.refl rfl)
  | @fnPtr _ _ _ τs _ _ _ _ _ hs ht _ hτ hτ₀ =>
      subst_vars
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets] at h
      exact .fnPtr (τs' := τs) rfl rfl (fnPtrArgs_endDead_self h.1).symm
        (bc_ending_refl_of_valid _ h.2.1) (bc_ending_refl_of_valid _ h.2.2)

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
