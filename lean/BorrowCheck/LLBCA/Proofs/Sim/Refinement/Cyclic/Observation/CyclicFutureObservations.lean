module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem lower_member {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {xs ys : List BC.Value} (h : List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) xs ys)
    {τ : BC.Value} (hm : τ ∈ ys) :
    ∃ σ, σ ∈ xs ∧ BC.SharedSubtype D Δ.toBC Γ σ τ := by
  induction h with
  | nil => cases hm
  | cons hhead htail ih =>
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨_, List.mem_cons_self, hhead⟩
      · obtain ⟨σ, hs, hsub⟩ := ih hm
        exact ⟨σ, List.mem_cons_of_mem _ hs, hsub⟩

/-- Recover any old chosen future observation. This does not assert target
    ordinary-chain validity or retained-payload typing. -/
theorem cyclic_future_observation {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime}
    {τ_f τ'_f τ_view τ : BC.Value} {τs τs' xs : List BC.Value}
    (hD : D.WellFormed)
    (hw : ∀ σ ∈ τ'_f :: (τs' ++ xs), σ.WellFormed D Δ.toBC)
    (hbase : BC.SharedSubtype D Δ.toBC Γ τ'_f τ_f)
    (hseq : List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) τs' τs)
    (hmem : τ_view ∈ τ_f :: τs)
    (hview : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) τ) :
    SharedSubtypeVT D Δ Γ (.cyclicMutLoan vis ℓ Α_c α τ'_f (τs' ++ xs)) τ := by
  obtain ⟨σ, hm, hs⟩ := lower_member (.cons hbase hseq) hmem
  have hm' : σ ∈ τ'_f :: (τs' ++ xs) := by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hm)
  have hwLoan : (BC.Value.mutLoan β σ).WellFormed D Δ.toBC :=
    BC.Value.WellFormed.mutLoan_iff.mpr (hw σ hm')
  exact .cyclicMutLoan rfl hm'
    (BC.SharedSubtype.trans hD hwLoan (.mutLoan rfl rfl (.refl rfl) hs) hview)

theorem subtypeSequence.repeat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (Α : BC.LftSet) (τ : BC.Value) (n : Nat) :
    subtypeSequence D Δ Γ Α τ (List.replicate n τ) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨.refl rfl, ih⟩

/-- Repeating a lower new base preserves each old observation and makes the
    ordinary chain reflexive at every index. Choosing and typing that new
    base against the actual retained payload remains a separate obligation. -/
theorem cyclic_future_uniform {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {τ_f τ'_f : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed) (hw : τ_f.WellFormed D Δ.toBC)
    (hw' : τ'_f.WellFormed D Δ.toBC)
    (hbase : BC.SharedSubtype D Δ.toBC Γ τ'_f τ_f)
    (hseq : subtypeSequence D Δ Γ Α τ_f τs) :
    List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) (List.replicate τs.length τ'_f) τs ∧
    ∀ Α', subtypeSequence D Δ Γ Α' τ'_f (List.replicate τs.length τ'_f) := by
  have hall : ∀ τ ∈ τs, BC.SharedSubtype D Δ.toBC Γ τ'_f τ := by
    intro τ hm
    exact BC.SharedSubtype.trans hD hw' hbase
      ((hseq.mem_subtype (List.mem_cons_of_mem _ hm)).toShared hD hw)
  refine ⟨?_, fun Α' => subtypeSequence.repeat Α' τ'_f τs.length⟩
  clear hseq
  induction τs with
  | nil => exact .nil
  | cons τ τs ih =>
      exact .cons (hall τ List.mem_cons_self)
        (ih (fun σ hm => hall σ (List.mem_cons_of_mem _ hm)))

end BorrowCheck.LLBCA

end
