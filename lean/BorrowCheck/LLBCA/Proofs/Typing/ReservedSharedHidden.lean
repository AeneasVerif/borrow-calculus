module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.ExtSubtyping

@[expose] public section

namespace BorrowCheck.LLBCA

theorem SharedSubtypeVT.resLoan_hidden_future
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode}
    {res vis allowDead : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β : Option Lifetime}
    {α : Option Lifetime} {τ_p τ_f τ_view τ : BC.Value} {τs : List BC.Value}
    {v_c : Value}
    (hD : D.WellFormed) (hm : m.IsShared)
    (hw : (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).WellFormed
      D Δ Γ Α allowDead)
    (hdead : BC.LftDead Γ β)
    (hmem : τ_view ∈ τ_f :: τs)
    (hshared : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ_view τ) :
    SharedSubtypeVT D Δ Γ m (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) τ := by
  obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hres, hvis, hp, hf, hts⟩ := hw
  have hsub : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular τ_f τ_view := by
    clear hpf hf hts
    induction τs generalizing τ_f with
    | nil =>
        obtain rfl := List.mem_singleton.mp hmem
        exact BC.ExtSubtype.refl_ext _
    | cons τ_next τs ih =>
        rcases List.mem_cons.mp hmem with he | hm'
        · subst τ_view
          exact BC.ExtSubtype.refl_ext _
        · have h₁ := hs.1
          rw [BC.ExtLftCtx.seal_ext] at h₁
          exact BC.ExtSubtype.trans_ext h₁ (ih hm' hs.2)
  have hcompat := hpf.trans (BC.ExtSubtype.toCompatRec hD hsub hf.toL)
  have hcurrent : SharedSubtypeVT D Δ Γ m.strict v_c (.bot τ_p) := .bot rfl hcp
  have hactivate : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m
      (.resLoan (none : Option Lifetime) τ_p (.bot τ_p) β τ_view)
      (.mutLoan β τ_view) :=
    .sharedResLoanActivate rfl rfl hm .empty (BC.ExtLftCtx.notForbidden_ext _ _)
      (BC.Compat.bot rfl (.refl rfl)).symm (BC.Compat.bot rfl hcompat)
  have hhide : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) τ :=
    .mutLoanDeadLeft rfl rfl hm.ne_fnptr hdead hshared
  exact .resLoan rfl (.deadLe .empty) hb (.refl rfl) hcurrent hmem
    (BC.ExtSubtype.trans_ext hactivate hhide)

theorem SharedSubtypeVT.resBorrow_mutable_view
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode}
    {allowDead : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value} {τs : List BC.Value}
    (hm : m.IsShared)
    (hw : (Value.resBorrow false ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f).WellFormed
      D Δ Γ Α allowDead) :
    SharedSubtypeVT D Δ Γ m (.resBorrow false ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)
      (.mutBorrow β τ_f (latestFuture τ_p τs)) := by
  /- `SharedSubtype-ReservedBorrow` compares the exposed future view against the
     *pinned* field (`τ'_f ≤^& τ_f_0`); value well-formedness records the current
     future below the pin, `τ_f ≤ τ_f_0`. -/
  have hpin : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ_f τ_f_0 := by
    rw [hm.strict_eq]
    exact BC.ExtSubtype.regular_to_shared (Or.inl rfl) hw.2.2.2.2.2.2.1
  have hdead : BC.LftDead Γ (some α) := hw.2.2.2.1 rfl
  exact .resBorrow rfl hw.1 hw.2.1 (latestFuture_mem τ_p τs) hpin
    (.resBorrowActivate rfl rfl hm.ne_fnptr hdead (BC.ExtLftCtx.notForbidden_ext _ _))

end BorrowCheck.LLBCA

end
