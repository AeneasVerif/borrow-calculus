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
theorem cyclic_future_observation {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : BC.ExtSubtypeMode} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {β : Option Lifetime}
    {τ_f τ'_f τ_view τ : BC.Value} {τs τs' xs : List BC.Value} (hm : m.IsShared)
    (hD : D.WellFormed) (hwσ : ∀ σ ∈ τ'_f :: (τs' ++ xs), BC.Value.WellFormed D Δ.toBC σ)
    (hbase : BC.SharedSubtype D Δ.toBC Γ τ'_f τ_f)
    (hseq : List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) τs' τs)
    (hmem : τ_view ∈ τ_f :: τs)
    (hview : Pin D Δ (.ext Γ) ∅ m (.mutLoan β τ_view) τ) :
    SharedSubtypeVT D Δ Γ m (.cyclicMutLoan vis ℓ Α_c α τ'_f (τs' ++ xs)) τ := by
  obtain ⟨σ, hmσ, hs⟩ := lower_member (.cons hbase hseq) hmem
  have hm' : σ ∈ τ'_f :: (τs' ++ xs) := by
    rcases List.mem_cons.mp hmσ with rfl | hmσ
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hmσ)
  have hstrict : m.strict.IsShared := by
    rw [hm.strict_eq]
    exact Or.inl rfl
  have hstep : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β σ) (.mutLoan β τ_view) :=
    .mutLoan rfl rfl (BC.LftLe.refl rfl)
      ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩
      (by rw [BC.ExtLftCtx.seal_ext]; exact BC.SharedSubtype.toExt hstrict hs)
  have hwl : BC.Value.WellFormed D Δ.toBC (.mutLoan β σ) :=
    BC.Value.WellFormed.mutLoan_iff.mpr ⟨hwσ σ hm', by
      rcases β with _ | b
      · simp [BC.LftVar.ClosedIn]
      · simp [BC.LftVar.ClosedIn]⟩
  exact .cyclicMutLoan rfl hm' (Pin.cons hD hwl hstep hview)

/-- `cyclic_future_observation` for the bounded views. -/
theorem cyclic_future_observationB {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)}
    {Γ : LftCtx}
    {m : BC.ExtSubtypeMode} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {β : Option Lifetime}
    {τ_f τ'_f τ_view τ : BC.Value} {τs τs' xs : List BC.Value} (hm : m.IsShared)
    (hD : D.WellFormed) (hwσ : ∀ σ ∈ τ'_f :: (τs' ++ xs), BC.Value.WellFormed D Δ.toBC σ)
    (hbase : BC.SharedSubtype D Δ.toBC Γ τ'_f τ_f)
    (hseq : List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) τs' τs)
    (hmem : τ_view ∈ τ_f :: τs)
    (hview : Pin D Δ (.ext Γ) ∅ m (.mutLoan β τ_view) τ) :
    SharedSubtypeVTB D Δ U Γ m (.cyclicMutLoan vis ℓ Α_c α τ'_f (τs' ++ xs)) τ := by
  obtain ⟨σ, hmσ, hs⟩ := lower_member (.cons hbase hseq) hmem
  have hm' : σ ∈ τ'_f :: (τs' ++ xs) := by
    rcases List.mem_cons.mp hmσ with rfl | hmσ
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hmσ)
  have hstrict : m.strict.IsShared := by
    rw [hm.strict_eq]
    exact Or.inl rfl
  have hstep : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β σ) (.mutLoan β τ_view) :=
    .mutLoan rfl rfl (BC.LftLe.refl rfl)
      ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩
      (by rw [BC.ExtLftCtx.seal_ext]; exact BC.SharedSubtype.toExt hstrict hs)
  have hwl : BC.Value.WellFormed D Δ.toBC (.mutLoan β σ) :=
    BC.Value.WellFormed.mutLoan_iff.mpr ⟨hwσ σ hm', by
      rcases β with _ | b
      · simp [BC.LftVar.ClosedIn]
      · simp [BC.LftVar.ClosedIn]⟩
  exact .cyclicMutLoan rfl hm' (Pin.cons hD hwl hstep hview)

theorem subtypeSequence.repeat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (Α : BC.LftSet) (τ : BC.Value) (n : Nat) :
    subtypeSequence D Δ (.ext Γ) Α τ (List.replicate n τ) := by
  induction n with
  | zero => trivial
  | succ n ih =>
      refine ⟨?_, ih⟩
      rw [BC.ExtLftCtx.seal_ext]
      exact BC.ExtSubtype.refl_ext _

/-- Repeating a lower new base preserves each old observation and makes the
    ordinary chain reflexive at every index. Choosing and typing that new
    base against the actual retained payload remains a separate obligation. -/
theorem cyclic_future_uniform {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {τ_f τ'_f : BC.Value} {τs : List BC.Value}
    (hbase : BC.SharedSubtype D Δ.toBC Γ τ'_f τ_f)
    (hseq : subtypeSequence D Δ (.ext Γ) Α τ_f τs) :
    List.Forall₂ (BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict)
        (List.replicate τs.length τ'_f) τs ∧
    ∀ Α', subtypeSequence D Δ (.ext Γ) Α' τ'_f (List.replicate τs.length τ'_f) := by
  have hstrict : BC.ExtSubtypeMode.sharedStrict.IsShared := Or.inl rfl
  have hall : ∀ τ ∈ τs, BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict τ'_f τ := by
    intro τ hmem
    have hstep := BC.ExtSubtype.shared_change_alpha hstrict
      (BC.ExtSubtype.regular_to_shared hstrict
        (hseq.mem_subtype (List.mem_cons_of_mem _ hmem))) ∅
    exact BC.ExtSubtype.trans_ext (BC.SharedSubtype.toExt hstrict hbase) hstep
  refine ⟨?_, fun Α' => subtypeSequence.repeat Α' τ'_f τs.length⟩
  clear hseq
  induction τs with
  | nil => exact .nil
  | cons τ τs ih =>
      exact .cons (hall τ List.mem_cons_self)
        (ih (fun σ hmem => hall σ (List.mem_cons_of_mem _ hmem)))

end BorrowCheck.LLBCA

end
