module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.RuntimeFraming
public import BorrowCheck.BC.Proofs.EndContext
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OpenBinders
public import BorrowCheck.LLBCA.Proofs.NoLifetimeValid
import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA.Call


/-- Metadata ending has an identity choice on every already-valid BC value,
including a bottom with a nonlive layout annotation. -/
theorem bc_ending_refl_of_valid {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (τ : BC.Ty) (h : τ.ValidLifetimes Γ) (hwf : τ.WellFormed D Δ)
    (hD : D.WellFormed := by assumption) :
    BC.Ty.EndLifetimes D Γ τ τ :=
  BC.Ty.EndLifetimes.refl_of_noLifetime hD
    (BC.Ty.ValidLifetimes.noLifetimeFor_of_closed τ h hwf.closed) hwf

/-- `bc_ending_refl_of_valid` for the other variants of a set-of-variants value whose full
    set (with the actual constructor `n`) is well formed. -/
theorem bc_ending_refl_of_valid_phantom {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {τs : List BC.Ty} {V : List (Option (List BC.Ty))} {n : Nat}
    {x : Option (List BC.Ty)} (h : (BC.Ty.variants T τs V).ValidLifetimes Γ)
    (hwf : (BC.Ty.variants T τs (V.set n x)).WellFormed D Δ)
    (hnone : BC.Variants.lookup V n = none) (hD : D.WellFormed := by assumption) :
    BC.Ty.EndLifetimes D Γ (.variants T τs V) (.variants T τs V) := by
  exact bc_ending_refl_of_valid _ h (hwf.variants_phantom hnone)

private theorem endLftFree_list_eq_self {Γ : BC.LftCtx} {αs : List (Option Lifetime)}
    (h : ∀ α ∈ αs, BC.LftValid Γ α) :
    ∀ i (hi : i < αs.length), αs[i] = Γ.endLft αs[i] := by
  intro i hi
  have hα := h _ (List.getElem_mem hi)
  rcases hγ : αs[i] with _ | a
  · simp [BC.LftCtx.endLft]
  · rw [hγ] at hα
    unfold BC.LftCtx.endLft
    exact (if_neg (fun hd => hd.not_live (BC.LftValid_some.mp (hα)))).symm

/-- Source validity permits identity ending whenever an actual ending witness
establishes the runtime ADT shapes. No shallow-layout restriction is imposed. -/
theorem runtime_ending_refl_of_valid {D : BC.DeclCtx} {Γ : BC.LftCtx} (hD : D.WellFormed)
    (v : Value) {w : Value} (h : v.AllValidLifetimes Γ) (hw : v.WeakWellFormed D Δ)
    (he : Value.EndLifetimes D Γ v w) : Value.EndLifetimes D Γ v v := by
  induction he with
  | lit hs ht => subst_vars; exact .lit rfl rfl
  | ifThenElse hs ht hc hi₀ hτ ih =>
      subst_vars
      exact .ifThenElse rfl rfl (ih h.1 hw.1) (bc_ending_refl_of_valid _ h.2.1 hw.2.2.2.2) (bc_ending_refl_of_valid _ h.2.2 hw.2.1)
  | var hs ht hc ih =>
      subst_vars
      simp only [Value.AllValidLifetimes] at h
      obtain ⟨_, _, _, _, hw'⟩ := hw
      exact .var rfl rfl (ih h hw')
  | tuple hs ht hlen hc ih =>
      subst_vars
      exact .tuple rfl rfl rfl (fun i hi => ih i hi (Values.AllValidLifetimes.get h i hi)
        (hw.get (List.getElem?_eq_getElem hi)))
  | mutLoan hs ht hf hlen hc =>
      subst_vars
      exact .mutLoan rfl rfl (bc_ending_refl_of_valid _ h.2.2.1 hw.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2 _ (List.getElem_mem hi)) (hw.2 _ (List.getElem_mem hi)).1)
  | mutBorrow hs ht hpin hp hc ih =>
      subst_vars
      exact .mutBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.2.1 hw.2.2.2.2)
        (bc_ending_refl_of_valid _ h.2.2.2.1 hw.2.2.1) (ih h.2.2.2.2 hw.2.1)
  | pinnedMutBorrow hs ht hp₀ hp hc hcur ih =>
      subst_vars
      exact .pinnedMutBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.2.1 hw.2.2.2.2.2.2)
        (bc_ending_refl_of_valid _ h.2.2.2.1 hw.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.1 hw.2.2.2.2.1) (ih h.2.2.2.2.2 hw.2.2.1)
  | deadMutBorrowNone hs ht hp₀ hp hc₀ hc =>
      subst_vars
      exact .deadMutBorrowNone rfl rfl (bc_ending_refl_of_valid _ h.2.1 hw.2.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.1 hw.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.1 hw.2.2.2.2.2.2)
        (bc_ending_refl_of_valid _ h.2.2.2.2 hw.2.2.1)
  | deadMutBorrowSome hs ht hp₀ hp hc₀ hc hv ih =>
      subst_vars
      exact .deadMutBorrowSome rfl rfl (bc_ending_refl_of_valid _ h.2.1 hw.2.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.1 hw.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.1 hw.2.2.2.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.1 hw.2.2.1)
        (ih h.2.2.2.2.2 hw.2.2.2.2.2.2.2.2)
  | cyclicMutLoan hs ht hf hlen hc =>
      subst_vars
      exact .cyclicMutLoan rfl (by rw [BC.LftSet.validIn_eq_self h.2.1])
        (bc_ending_refl_of_valid _ h.2.2.1 hw.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2 _ (List.getElem_mem hi)) (hw.2 _ (List.getElem_mem hi)).1)
  | cyclicMutBorrow hs ht hp₀ hp hc₀ hc hv ih =>
      subst_vars
      exact .cyclicMutBorrow rfl (by rw [BC.LftSet.validIn_eq_self h.2.1])
        (bc_ending_refl_of_valid _ h.2.2.1 hw.2.2.2.2.2.2.1) (bc_ending_refl_of_valid _ h.2.2.2.1 hw.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.1 hw.2.2.2.2.2.2.2.2)
        (bc_ending_refl_of_valid _ h.2.2.2.2.2.1 hw.2.2.2.2.1) (ih h.2.2.2.2.2.2 hw.2.2.1)
  | virtualMutLoan hs ht hv hf hlen hc ih =>
      subst_vars
      exact .virtualMutLoan rfl rfl (ih h.2.2.1 hw.1)
        (bc_ending_refl_of_valid _ h.2.2.2.1 hw.2.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2.2 _ (List.getElem_mem hi)) (hw.2.2.2 _ (List.getElem_mem hi)).1)
  | fakeMutLoan hs ht hv ih =>
      subst_vars
      exact .fakeMutLoan rfl rfl (ih h.2 hw)
  | shrLoan hs ht hv ih =>
      subst_vars
      exact .shrLoan rfl rfl (ih h.2 hw)
  | shrBorrow hs ht hi hc =>
      subst_vars
      exact .shrBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.1 hw.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2 hw.2.2)
  | resBorrow hs ht hp hlen hseq hf₀ hf =>
      subst_vars
      exact .resBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.2.2.2.1 hw.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2.2.2.2.2 _ (List.getElem_mem hi)) (hw.2.2.2.2.2 _ (List.getElem_mem hi)).1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.2.1 hw.2.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.2.2.1 hw.2.2.1)
  | activatedResBorrow hs ht hp hf hc ih =>
      subst_vars
      exact .activatedResBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.2.2.1 (BC.Ty.WellFormed.resBorrow_iff.mp hw.1).2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2 (BC.Ty.WellFormed.resBorrow_iff.mp hw.1).2.2.1) (ih h.2.2.1 hw.2.1)
  | cyclicResBorrow hs ht hp hlen hseq hf₀ hf =>
      subst_vars
      exact .cyclicResBorrow rfl (by rw [BC.LftSet.validIn_eq_self h.2.2.1])
        (bc_ending_refl_of_valid _ h.2.2.2.2.2.1 hw.2.2.2.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2.2.2.2 _ (List.getElem_mem hi)) (hw.2.2.2.2.2 _ (List.getElem_mem hi)).1)
        (bc_ending_refl_of_valid _ h.2.2.2.1 hw.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.1 hw.2.1)
  | resLoan hs ht hp hc hf hlen hseq ih =>
      subst_vars
      exact .resLoan rfl rfl (bc_ending_refl_of_valid _ h.2.2.2.2.2.1 hw.2.2.2.1) (ih h.2.2.2.2.1 hw.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.2.2.1 hw.2.2.2.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2.2.2.2.2 _ (List.getElem_mem hi)) (hw.2.2.2.2.2 _ (List.getElem_mem hi)).1)
  | activatedResLoan hs ht hp hc hf hv ih =>
      subst_vars
      exact .activatedResLoan rfl rfl (bc_ending_refl_of_valid _ h.2.2.2.1 (BC.Ty.WellFormed.resLoan_iff.mp hw.1).2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.1 (BC.Ty.WellFormed.resLoan_iff.mp hw.1).2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.2 (BC.Ty.WellFormed.resLoan_iff.mp hw.1).2.2.2.2.1) (ih h.2.2.1 hw.2.1)
  | cyclicResLoan hs ht hf hlen hseq hc ih =>
      subst_vars
      exact .cyclicResLoan rfl (by rw [BC.LftSet.validIn_eq_self h.2.2.1])
        (bc_ending_refl_of_valid _ h.2.2.2.2.1 hw.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2.2.2 _ (List.getElem_mem hi)) (hw.2.2 _ (List.getElem_mem hi)).1)
        (ih h.2.2.2.1 hw.1)
  | deadShrBorrowNone hs ht hc₀ hc =>
      subst_vars
      exact .deadShrBorrowNone rfl rfl (bc_ending_refl_of_valid _ h.2.1 hw.2.2)
        (bc_ending_refl_of_valid _ h.2.2 hw.1)
  | deadShrBorrowSome hs ht hc₀ hc hv ih =>
      subst_vars
      exact .deadShrBorrowSome rfl rfl (bc_ending_refl_of_valid _ h.2.1 hw.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.1 hw.1) (ih h.2.2.2 hw.2.2.2.2)
  | box hs ht hv ih =>
      subst_vars
      simp only [Value.AllValidLifetimes] at h
      exact .box rfl rfl (ih h hw)
  | adt hs ht hlα hα hlτ hτ hθ hlv hv hζ ih =>
      subst_vars
      exact .adt rfl rfl rfl (endLftFree_list_eq_self h.1)
        rfl (fun i hi => bc_ending_refl_of_valid _ (h.2.1 _ (List.getElem_mem hi)) (hw.2.2 _ (List.getElem_mem hi)))
        (bc_ending_refl_of_valid _ h.2.2.1 (hw.1.choose_spec.2.2.1 _ _ rfl).2.2.1)
        rfl (fun i hi => ih i hi (Values.AllValidLifetimes.get h.2.2.2.2 i hi)
          (hw.2.1.get (List.getElem?_eq_getElem hi)))
        (endLftFree_list_eq_self (αs := [_]) (by simpa using h.2.2.2.1) 0 (by simp))
  | cons hs ht hlτ hτ hlv hv ih =>
      subst_vars
      exact .cons rfl rfl rfl (fun i hi => .refl) rfl
        (fun i hi => ih i hi (Values.AllValidLifetimes.get h.2 i hi)
          (hw.2.1.get (List.getElem?_eq_getElem hi)))
  | variants hs ht hlv hv hbc ih =>
      subst_vars
      exact .variants rfl rfl rfl
        (fun i hi => ih i hi (Values.AllValidLifetimes.get h.1 i hi)
          (hw.2.2.get (List.getElem?_eq_getElem hi)))
        (by
          obtain ⟨T_dF, -, -, hbcF, -⟩ := hw.2.1
          exact bc_ending_refl_of_valid_phantom h.2 hbcF hw.1)
  | botNone hs ht hc => subst_vars; exact .botNone rfl rfl (.refl)
  | botSome hs ht hv hc ih =>
      subst_vars
      simp only [Value.AllValidLifetimes] at h
      exact .botSome rfl rfl (ih h hw.2.1) (.refl)
  | fnPtr hs ht _ _ hτ hτ₀ =>
      subst_vars
      exact .fnPtr rfl rfl rfl (fun j hj => (endDead_self_of_valid (h.1 _ (List.getElem_mem hj))).symm)
        (bc_ending_refl_of_valid _ h.2.1 hw.2.1) (bc_ending_refl_of_valid _ h.2.2 (by obtain ⟨_, _, _, _, _, hτ₀⟩ := hw.2.2; exact hτ₀))

mutual
/-- Proof-only: `v` with every stored cyclic set `Α_c` restricted to its
    lifetimes valid in `Γ`, as lifetime ending does. -/
noncomputable def _root_.BorrowCheck.LLBCA.Value.restrictCyclicSets (Γ : BC.LftCtx) : Value → Value
  | .var a v => .var a (v.restrictCyclicSets Γ)
  | .tuple vs => .tuple (Values.restrictCyclicSets Γ vs)
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v => .mutBorrow ℓ α₀ α τ_p_0 τ_p (v.restrictCyclicSets Γ)
  | .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
      .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c (v.restrictCyclicSets Γ)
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
  | .adt T n cons αs? τs vs ηs ζ φ => .adt T n cons αs? τs (Values.restrictCyclicSets Γ vs) ηs ζ φ
  | .variants T n τs vs V => .variants T n τs (Values.restrictCyclicSets Γ vs) V
  | .bot (some v) τ => .bot (some (v.restrictCyclicSets Γ)) τ
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v) =>
      .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some (v.restrictCyclicSets Γ))
  | .deadShrBorrow α τ₀ τ (some v) => .deadShrBorrow α τ₀ τ (some (v.restrictCyclicSets Γ))
  | .ifThenElse s b v τ_i_0 τ => .ifThenElse s b (v.restrictCyclicSets Γ) τ_i_0 τ
  | v@(.lit ..) | v@(.mutLoan ..) | v@(.shrBorrow ..)
  | v@(.deadMutBorrow _ _ _ _ _ none) | v@(.deadShrBorrow _ _ _ none) | v@(.resBorrow ..)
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
  | .pinnedMutBorrow _ _ _ _ _ _ v => by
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
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.restrictCyclicSets, Value.eraseHiddenLoanLifetimes,
        Value.eraseCyclicSets, Values.restrictCyclicSets_erased Γ vs]
  | .variants _ _ _ vs _ => by
      simp only [Value.restrictCyclicSets, Value.eraseHiddenLoanLifetimes,
        Value.eraseCyclicSets, Values.restrictCyclicSets_erased Γ vs]
  | .bot (some v) _ => by
      simp only [Value.restrictCyclicSets, Value.eraseHiddenLoanLifetimes,
        Value.eraseCyclicSets, Value.restrictCyclicSets_erased Γ v]
  | .deadMutBorrow _ _ _ _ _ (some v) => by
      simp only [Value.restrictCyclicSets, Value.eraseHiddenLoanLifetimes,
        Value.eraseCyclicSets, Value.restrictCyclicSets_erased Γ v]
  | .deadShrBorrow _ _ _ (some v) => by
      simp only [Value.restrictCyclicSets, Value.eraseHiddenLoanLifetimes,
        Value.eraseCyclicSets, Value.restrictCyclicSets_erased Γ v]
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.restrictCyclicSets, Value.eraseHiddenLoanLifetimes,
        Value.eraseCyclicSets, Value.restrictCyclicSets_erased Γ v]
  | .lit .. => rfl
  | .mutLoan .. => rfl
  | .shrBorrow .. => rfl
  | .deadMutBorrow _ _ _ _ _ none => rfl
  | .deadShrBorrow _ _ _ none => rfl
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
    (hD : D.WellFormed) (v : Value) {w : Value}
    (h : v.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γ)
    (hw : v.WeakWellFormed D Δ) (he : Value.EndLifetimes D Γ v w) :
    Value.EndLifetimes D Γ v (v.restrictCyclicSets Γ) := by
  induction he with
  | lit hs ht => subst_vars; exact .lit rfl rfl
  | ifThenElse hs ht hc hi₀ hτ ih =>
      subst_vars
      exact .ifThenElse rfl rfl (ih h.1 hw.1) (bc_ending_refl_of_valid _ h.2.1 hw.2.2.2.2) (bc_ending_refl_of_valid _ h.2.2 hw.2.1)
  | var hs ht hc ih =>
      subst_vars
      obtain ⟨_, _, _, _, hw'⟩ := hw
      exact .var rfl rfl (ih h hw')
  | tuple hs ht hlen hc ih =>
      subst_vars
      refine .tuple rfl rfl (by simp [Values.restrictCyclicSets_eq_map]) ?_
      intro i hi
      have hr := ih i hi (erased_fields h i hi) (hw.get (List.getElem?_eq_getElem hi))
      simpa only [Values.restrictCyclicSets_eq_map, List.getElem_map] using hr
  | mutLoan hs ht hf hlen hc =>
      subst_vars
      exact .mutLoan rfl rfl (bc_ending_refl_of_valid _ h.2.2.1 hw.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2 _ (List.getElem_mem hi)) (hw.2 _ (List.getElem_mem hi)).1)
  | mutBorrow hs ht hpin hp hc ih =>
      subst_vars
      exact .mutBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.2.1 hw.2.2.2.2)
        (bc_ending_refl_of_valid _ h.2.2.2.1 hw.2.2.1) (ih h.2.2.2.2 hw.2.1)
  | pinnedMutBorrow hs ht hp₀ hp hc hcur ih =>
      subst_vars
      exact .pinnedMutBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.2.1 hw.2.2.2.2.2.2)
        (bc_ending_refl_of_valid _ h.2.2.2.1 hw.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.1 hw.2.2.2.2.1) (ih h.2.2.2.2.2 hw.2.2.1)
  | deadMutBorrowNone hs ht hp₀ hp hc₀ hc =>
      subst_vars
      exact .deadMutBorrowNone rfl rfl (bc_ending_refl_of_valid _ h.2.1 hw.2.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.1 hw.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.1 hw.2.2.2.2.2.2)
        (bc_ending_refl_of_valid _ h.2.2.2.2 hw.2.2.1)
  | deadMutBorrowSome hs ht hp₀ hp hc₀ hc hv ih =>
      subst_vars
      exact .deadMutBorrowSome rfl rfl (bc_ending_refl_of_valid _ h.2.1 hw.2.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.1 hw.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.1 hw.2.2.2.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.1 hw.2.2.1)
        (ih h.2.2.2.2.2 hw.2.2.2.2.2.2.2.2)
  | cyclicMutLoan hs ht hf hlen hc =>
      subst_vars
      exact .cyclicMutLoan rfl rfl (bc_ending_refl_of_valid _ h.2.2.1 hw.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2 _ (List.getElem_mem hi)) (hw.2 _ (List.getElem_mem hi)).1)
  | cyclicMutBorrow hs ht hp₀ hp hc₀ hc hv ih =>
      subst_vars
      exact .cyclicMutBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.2.1 hw.2.2.2.2.2.2.1) (bc_ending_refl_of_valid _ h.2.2.2.1 hw.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.1 hw.2.2.2.2.2.2.2.2) (bc_ending_refl_of_valid _ h.2.2.2.2.2.1 hw.2.2.2.2.1) (ih h.2.2.2.2.2.2 hw.2.2.1)
  | virtualMutLoan hs ht hv hf hlen hc ih =>
      subst_vars
      exact .virtualMutLoan rfl rfl (ih h.2.2.1 hw.1)
        (bc_ending_refl_of_valid _ h.2.2.2.1 hw.2.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2.2 _ (List.getElem_mem hi)) (hw.2.2.2 _ (List.getElem_mem hi)).1)
  | fakeMutLoan hs ht hv ih =>
      subst_vars
      exact .fakeMutLoan rfl rfl (ih h.2 hw)
  | shrLoan hs ht hv ih =>
      subst_vars
      exact .shrLoan rfl rfl (ih h.2 hw)
  | shrBorrow hs ht hi hc =>
      subst_vars
      exact .shrBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.1 hw.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2 hw.2.2)
  | resBorrow hs ht hp hlen hseq hf₀ hf =>
      subst_vars
      exact .resBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.2.2.2.1 hw.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2.2.2.2.2 _ (List.getElem_mem hi)) (hw.2.2.2.2.2 _ (List.getElem_mem hi)).1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.2.1 hw.2.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.2.2.1 hw.2.2.1)
  | activatedResBorrow hs ht hp hf hc ih =>
      subst_vars
      exact .activatedResBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.2.2.1 (BC.Ty.WellFormed.resBorrow_iff.mp hw.1).2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2 (BC.Ty.WellFormed.resBorrow_iff.mp hw.1).2.2.1) (ih h.2.2.1 hw.2.1)
  | cyclicResBorrow hs ht hp hlen hseq hf₀ hf =>
      subst_vars
      exact .cyclicResBorrow rfl rfl (bc_ending_refl_of_valid _ h.2.2.2.2.2.1 hw.2.2.2.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2.2.2.2 _ (List.getElem_mem hi)) (hw.2.2.2.2.2 _ (List.getElem_mem hi)).1)
        (bc_ending_refl_of_valid _ h.2.2.2.1 hw.2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.1 hw.2.1)
  | resLoan hs ht hp hc hf hlen hseq ih =>
      subst_vars
      exact .resLoan rfl rfl (bc_ending_refl_of_valid _ h.2.2.2.2.2.1 hw.2.2.2.1) (ih h.2.2.2.2.1 hw.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.2.2.1 hw.2.2.2.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2.2.2.2.2 _ (List.getElem_mem hi)) (hw.2.2.2.2.2 _ (List.getElem_mem hi)).1)
  | activatedResLoan hs ht hp hc hf hv ih =>
      subst_vars
      exact .activatedResLoan rfl rfl (bc_ending_refl_of_valid _ h.2.2.2.1 (BC.Ty.WellFormed.resLoan_iff.mp hw.1).2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.1 (BC.Ty.WellFormed.resLoan_iff.mp hw.1).2.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.2.2.2 (BC.Ty.WellFormed.resLoan_iff.mp hw.1).2.2.2.2.1) (ih h.2.2.1 hw.2.1)
  | cyclicResLoan hs ht hf hlen hseq hc ih =>
      subst_vars
      exact .cyclicResLoan rfl rfl (bc_ending_refl_of_valid _ h.2.2.2.2.1 hw.2.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.2.2.2.2 _ (List.getElem_mem hi)) (hw.2.2 _ (List.getElem_mem hi)).1)
        (ih h.2.2.2.1 hw.1)
  | deadShrBorrowNone hs ht hc₀ hc =>
      subst_vars
      exact .deadShrBorrowNone rfl rfl (bc_ending_refl_of_valid _ h.2.1 hw.2.2)
        (bc_ending_refl_of_valid _ h.2.2 hw.1)
  | deadShrBorrowSome hs ht hc₀ hc hv ih =>
      subst_vars
      exact .deadShrBorrowSome rfl rfl (bc_ending_refl_of_valid _ h.2.1 hw.2.2.1)
        (bc_ending_refl_of_valid _ h.2.2.1 hw.1) (ih h.2.2.2 hw.2.2.2.2)
  | box hs ht hv ih =>
      subst_vars
      exact .box rfl rfl (ih h hw)
  | @adt _ _ _ _ _ _ _ _ _ _ υs _ _ ζ _ _ hs ht hlα hα hlτ hτ hθ hlv hv hζ ih =>
      subst_vars
      refine .adt (υs' := Values.restrictCyclicSets Γ υs) (ζ' := ζ) rfl ?_ rfl
        (endLftFree_list_eq_self h.1) rfl
        (fun i hi => bc_ending_refl_of_valid _ (h.2.1 _ (List.getElem_mem hi)) (hw.2.2 _ (List.getElem_mem hi)))
        (bc_ending_refl_of_valid _ h.2.2.1 (hw.1.choose_spec.2.2.1 _ _ rfl).2.2.1)
        ?_ ?_ ?_
      · rfl
      · simp [Values.restrictCyclicSets_eq_map]
      · intro i hi
        have hr := ih i hi (erased_fields h.2.2.2.2 i hi) (hw.2.1.get (List.getElem?_eq_getElem hi))
        simpa only [Values.restrictCyclicSets_eq_map, List.getElem_map] using hr
      · exact endLftFree_list_eq_self (αs := [_]) (by simpa using h.2.2.2.1) 0 (by simp)
  | @cons _ _ _ _ _ _ υs _ hs ht hlτ hτ hlv hv ih =>
      subst_vars
      refine .cons (υs' := Values.restrictCyclicSets Γ υs) rfl rfl rfl (fun i hi => .refl)
        (by simp [Values.restrictCyclicSets_eq_map]) ?_
      intro i hi
      have hr := ih i hi (erased_fields h.2 i hi) (hw.2.1.get (List.getElem?_eq_getElem hi))
      simpa only [Values.restrictCyclicSets_eq_map, List.getElem_map] using hr
  | @variants _ _ _ _ _ _ υs _ _ _ hs ht hlv hv hbc ih =>
      subst_vars
      refine .variants (υs' := Values.restrictCyclicSets Γ υs) rfl rfl
        (by simp [Values.restrictCyclicSets_eq_map]) ?_
        (by
          obtain ⟨T_dF, -, -, hbcF, -⟩ := hw.2.1
          exact bc_ending_refl_of_valid_phantom h.2 hbcF hw.1)
      intro i hi
      have hr := ih i hi (erased_fields h.1 i hi) (hw.2.2.get (List.getElem?_eq_getElem hi))
      simpa only [Values.restrictCyclicSets_eq_map, List.getElem_map] using hr
  | botNone hs ht hc => subst_vars; exact .botNone rfl rfl (.refl)
  | botSome hs ht hv hc ih =>
      subst_vars
      exact .botSome rfl rfl (ih h hw.2.1) (.refl)
  | @fnPtr _ _ _ τs _ _ _ _ _ hs ht _ _ hτ hτ₀ =>
      subst_vars
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets] at h
      exact .fnPtr (τs' := τs) rfl rfl rfl
        (fun j hj => (endDead_self_of_valid (h.1 _ (List.getElem_mem hj))).symm)
        (bc_ending_refl_of_valid _ h.2.1 hw.2.1) (bc_ending_refl_of_valid _ h.2.2 (by obtain ⟨_, _, _, _, _, hτ₀⟩ := hw.2.2; exact hτ₀))

theorem env_ending_refl_of_valid {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hD : D.WellFormed) (h : Env.AllValidLifetimes Γ Ω)
    (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ) (he : Env.EndLifetimes D Γ Ω Ω') :
    Env.EndLifetimes D Γ Ω Ω := by
  refine ⟨rfl, ?_, rfl⟩
  have hh := he.2.1
  replace h : ∀ p ∈ Ω.bindings, p.2.AllValidLifetimes (Env.hctx Γ Ω) := h
  generalize Env.hctx Γ Ω = Γh at h hh ⊢
  generalize Ω.bindings = bs at h hw hh ⊢
  generalize Ω'.bindings = bs' at hh
  induction hh with
  | nil => exact .nil
  | @cons p q ps qs hp ht ih =>
      exact .cons ⟨rfl, runtime_ending_refl_of_valid hD p.2 (h p (List.mem_cons_self ..))
          (hw p (List.mem_cons_self ..)) hp.2⟩
        (ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
          (fun p hp => hw p (List.mem_cons_of_mem _ hp)))

/-- Identity on the saved caller can be combined with any actual metadata
ending of the callee. This constructs a legal frame-preserving ending choice. -/
theorem metadata_ending_pushCallFrame {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {Ω_c Ω'_c Ω Ω₁ : Env} (hc : Env.EndLifetimes D Γ Ω_c Ω'_c)
    (hD : D.WellFormed) (hcaller : Env.AllValidLifetimes Γ Ω)
    (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ) (he : Env.EndLifetimes D Γ Ω Ω₁)
    (hhid : ∀ a, a ∈ Ω.hidden ↔ a ∈ Ω_c.hidden) :
    Env.EndLifetimes D Γ (Ω_c.pushCallFrame Ω) (Ω'_c.pushCallFrame Ω) := by
  have ht := Env.EndLifetimes.iff_extend.mp (env_ending_refl_of_valid hD hcaller hw he)
  have hc := Env.EndLifetimes.iff_extend.mp hc
  apply Env.EndLifetimes.iff_extend.mpr
  have hbind : (Ω_c.pushCallFrame Ω).bindings = Ω_c.bindings ++ Ω.bindings := by
    simp only [Env.pushCallFrame, Env.bindings, List.filterMap_append, List.filterMap_cons]
  have hpush : Γ.extend (Ω_c.pushCallFrame Ω).hidden [] = Γ.extend Ω_c.hidden [] :=
    BC.LftCtx.extend_nil_congr Γ fun a => by
      simp only [Env.hidden, hbind, List.flatMap_append, List.mem_append]
      exact ⟨fun h => h.elim id (fun h => (hhid a).1 h), Or.inl⟩
  have hcal : Γ.extend Ω.hidden [] = Γ.extend Ω_c.hidden [] :=
    BC.LftCtx.extend_nil_congr Γ hhid
  refine ⟨?_, ?_, ?_⟩
  · simp only [Env.frames, Env.pushCallFrame, List.map_append, List.map_cons]
    exact congrArg (fun es => es ++ true :: Ω.frames) hc.1
  · have hc2 := hc.2.1
    have ht2 := ht.2.1
    rw [hcal] at ht2
    have hbind' : (Ω'_c.pushCallFrame Ω).bindings = Ω'_c.bindings ++ Ω.bindings := by
      simp only [Env.pushCallFrame, Env.bindings, List.filterMap_append, List.filterMap_cons]
    rw [hpush, hbind, hbind']
    exact List.rel_append hc2 ht2
  · simp only [Env.pushCallFrame, hc.2.2]

end BorrowCheck.LLBCA.Call

end
