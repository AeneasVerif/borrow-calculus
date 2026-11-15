import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
import BorrowCheck.LLBCA.Proofs.HiddenLists

/-! Scratch (never imported): decisive facts for `reports/o6-invariant.md`. -/

namespace BorrowCheck.LLBCA.O6Inv

open BorrowCheck.BC (LftCtx)

/-- F1. The post-state of the counterexample, `&γ mut (adt(…, [γ], …))`, has no
    LLBCα forgettability derivation at all (any context, index, `inside`): only
    Forgettable-MutableBorrow concludes on a live mutable borrow, and its premise
    `γ ∉ lists(v_c)` fails. Hence `Env.AnonDroppable` is false after the give-back. -/
theorem selfList_not_forgettable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {ℓ : LoanId} {γ₀ γ : Lifetime} {τ_p_0 τ_p : BC.Value}
    {T : String} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))}
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {τ_h? : Option BC.Value}
    (hγ : γ ∈ ηs) :
    ¬ Forgettable D Δ Γ Α inside
      (.mutBorrow ℓ γ₀ (some γ) τ_p_0 τ_p (.adt T n cons αs? τs vs ηs τ_h?)) := by
  intro hf
  cases hf with
  | mutBorrow hv hnl =>
      cases hv
      exact hnl γ rfl (Value.mem_hiddenLists_adt hγ)
  | var hv | lit hv | deadMutBorrow hv | mutLoan hv | cyclicMutLoan hv | cyclicMutBorrow hv
  | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
  | resBorrow hv | activatedResBorrow hv | cyclicResBorrow hv | resLoan hv
  | activatedResLoan hv | cyclicResLoan hv | box hv | bot hv | fnPtr hv | tuple hv | adt hv
  | ifThenElse hv => cases hv

/-- F2. BC cannot tell the self list apart: the BC view of a folded value ignores its hidden
    list, so the post-state and its list-free twin have the same BC view (hence the same BC
    forgettability, BC's `β^? ∉ forbidden(Γ)` included). -/
theorem toBC_selfList_eq {ℓ : LoanId} {γ₀ γ : Lifetime} {τ_p_0 τ_p : BC.Value}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {τ_h? : Option BC.Value} :
    (Value.mutBorrow ℓ γ₀ (some γ) τ_p_0 τ_p (.adt T n false (some αs) τs vs ηs τ_h?)).toBC =
      (Value.mutBorrow ℓ γ₀ (some γ) τ_p_0 τ_p (.adt T n false (some αs) τs vs [] τ_h?)).toBC := by
  simp only [Value.toBC]

/-- F3. At a BC-visible borrow the premise is free: if the borrow's lifetime is not hidden
    (`hidden_wf` 3 for a position shown by `toBC`) and the lists are hidden (`hidden_wf` 2),
    the borrow lists not its own lifetime. So self lists live only at BC-invisible
    positions (anonymous bindings, folded fields, invisible loans, ghosts). -/
theorem notInHiddenLists_of_visible {β : Option Lifetime} {v_c : Value} {hidden : Finset Lifetime}
    (hsub : v_c.hiddenLists ⊆ hidden) (hvis : ∀ b, β = some b → b ∉ hidden) :
    Value.NotInHiddenLists β v_c :=
  fun b hb hm => hvis b hb (hsub hm)

/-- The premises of the proposed Forgettable-MutableBorrow: the old premise
    `β^? ∉ lists(v_c)` is only required when the kill-step adds assumptions
    (`H ∖ V ≠ ∅`). -/
def WeakMutBorrowPremises (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LLBCA.LftCtx) (Α : BC.LftSet)
    (β : Option Lifetime) (τ_p : BC.Value) (v_c : Value) : Prop :=
  ∃ H V : Finset Lifetime,
    (H \ V ≠ ∅ → Value.NotInHiddenLists β v_c) ∧
    KillStep D Δ Γ β v_c τ_p H V ∧
    Forgettable D Δ (Γ.extendC (LftOptConstraint.leSet β (H \ V)))
      (BC.LftSet.filterLe Γ β Α) true v_c

/-- F4. The proposed rule accepts the counterexample's post-state (indeed any content, self
    list or not), with the plain kill-step `H = V = ∅`, from exactly the facts the
    transport already uses: (A1) list freedom, BC subtyping of the BC view of the content
    into the promise in `kill(Γ, β^?)`, and forgettability of the content. No `NoSelfList`. -/
theorem weak_of_plain {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet}
    {β : Option Lifetime} {τ_p : BC.Value} {v_c : Value}
    (hfc : v_c.ListsFree Γ.toLftCtx)
    (hsub : BC.Subtype D Δ.toBC (Γ.toLftCtx.kill β) ∅ v_c.toBC τ_p)
    (hc : Forgettable D Δ Γ ∅ true v_c) :
    WeakMutBorrowPremises D Δ Γ Α β τ_p v_c := by
  refine ⟨∅, ∅, fun h => absurd (Finset.sdiff_self _) h, ?_, ?_⟩
  · refine KillStep.intro (τ_c := τ_p) (Finset.empty_inter _) (Finset.empty_subset _)
      (Value.LocalVis.empty _) (.refl rfl) ?_ ?_
    · rw [LftCtx.toLftCtx_killStepCtx_empty _ hfc, LftCtx.toLftCtx_kill]
      exact hsub
    · rw [LftCtx.toLftCtx_killStepCtx_empty _ hfc]
      exact killStep_ext τ_p
  · rw [Finset.sdiff_self]
    exact (hc.extendC_leSet_empty β).change_alpha_inside

/-- F5. The proposed rule is conservative: with the old premise, its premises give the
    current Forgettable-MutableBorrow. -/
theorem forgettable_of_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet}
    {inside : Bool} {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {v_c : Value} (hnl : Value.NotInHiddenLists β v_c)
    (h : WeakMutBorrowPremises D Δ Γ Α β τ_p v_c) :
    Forgettable D Δ Γ Α inside (.mutBorrow ℓ β₀ β τ_p_0 τ_p v_c) := by
  obtain ⟨H, V, -, hk, hf⟩ := h
  exact Forgettable.mutBorrow_of_killStep hnl hk hf

/-- F6. When the kill-step adds no assumption (`H ∖ V = ∅`), the borrow's lifetime is not
    among the folded lifetimes `H` (so the extended context `⟨kill(…, β^?), H, ∅, ∅⟩` only
    hides live lifetimes): `H ⊆ V` and `V` avoids `β^?`. -/
theorem notMem_H_of_sdiff_empty {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {β : Option Lifetime} {τ_p : BC.Value} {v_c : Value} {H V : Finset Lifetime}
    (hk : KillStep D Δ Γ β v_c τ_p H V) (hHV : H \ V = ∅) :
    ∀ b, β = some b → b ∉ H := by
  rintro b rfl hb
  have hbV : b ∈ V := by
    by_contra hn
    have : b ∈ H \ V := Finset.mem_sdiff.mpr ⟨hb, hn⟩
    rw [hHV] at this
    simp at this
  have h0 := hk.1
  have : b ∈ V ∩ (Γ.toLftCtx.lifetimes ∪ v_c.allLifetimes ∪ τ_p.allLifetimes ∪
      optionalLifetimeSet (some b)) := by
    refine Finset.mem_inter.mpr ⟨hbV, Finset.mem_union_right _ ?_⟩
    simp [optionalLifetimeSet]
  rw [h0] at this
  simp at this

end BorrowCheck.LLBCA.O6Inv

#print axioms BorrowCheck.LLBCA.O6Inv.selfList_not_forgettable
#print axioms BorrowCheck.LLBCA.O6Inv.toBC_selfList_eq
#print axioms BorrowCheck.LLBCA.O6Inv.weak_of_plain
#print axioms BorrowCheck.LLBCA.O6Inv.forgettable_of_weak
#print axioms BorrowCheck.LLBCA.O6Inv.notMem_H_of_sdiff_empty
