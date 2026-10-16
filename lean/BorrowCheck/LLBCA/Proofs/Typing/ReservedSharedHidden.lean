module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.LLBCA

theorem SharedSubtypeVT.resLoan_hidden_future
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {res vis allowDead : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β : Option Lifetime}
    {α : Option Lifetime} {τ_p τ_f τ_view τ : BC.Value} {τs : List BC.Value}
    {v_c : Value}
    (hD : D.WellFormed)
    (hw : (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).WellFormed
      D Δ Γ Α allowDead)
    (hdead : BC.LftDead Γ β)
    (hmem : τ_view ∈ τ_f :: τs)
    (hshared : BC.SharedSubtype D Δ.toBC Γ τ_view τ) :
    SharedSubtypeVT D Δ Γ (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) τ := by
  obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hres, hvis, hp, hf, hts⟩ := hw
  have hsub : BC.Subtype D Δ.toBC Γ Α τ_f τ_view := by
    clear hpf hf hts
    induction τs generalizing τ_f with
    | nil =>
        obtain rfl := List.mem_singleton.mp hmem
        exact .refl rfl
    | cons τ_next τs ih =>
        rcases List.mem_cons.mp hmem with he | hm
        · subst τ_view
          exact .refl rfl
        · exact .trans hs.1 (ih hm hs.2)
  have hcompat := hpf.trans (BC.Subtype.toCompatRec hD hsub hf.toL)
  have hcurrent : SharedSubtypeVT D Δ Γ v_c (.bot τ_p) := .bot rfl hcp
  have hactivate : BC.SharedSubtype D Δ.toBC Γ
      (.resLoan ((none : Option Lifetime) : Option BC.LftVar) τ_p (.bot τ_p) β τ_view)
      (.mutLoan β τ_view) :=
    .resLoanActivate rfl rfl .empty
      (BC.Compat.bot rfl (.refl rfl)).symm (BC.Compat.bot rfl hcompat)
  have hhide : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) τ :=
    .mutLoanDeadLeft rfl rfl hdead hshared
  exact .resLoan rfl (.deadLe .empty) hb (.refl rfl) hcurrent hmem
    (.transRule hactivate hhide)

theorem SharedSubtypeVT.resBorrow_mutable_view
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.resBorrow false ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f).WellFormed
      D Δ Γ Α allowDead) :
    SharedSubtypeVT D Δ Γ (.resBorrow false ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)
      (.mutBorrow β τ_f (latestFuture τ_p τs)) := by
  /- `SharedSubtype-ReservedBorrow` compares the exposed future view against the
     *pinned* field (`τ'_f ≤^& τ_f_0`); value well-formedness records the current
     future below the pin, `τ_f ≤ τ_f_0`. -/
  have hpin : BC.SharedSubtype D Δ.toBC Γ τ_f τ_f_0 :=
    hw.2.2.2.2.2.2.1.toSharedRec hD hw.2.2.2.2.2.2.2.2.1.toL
  have hdead : BC.LftDead Γ ((some α : Option Lifetime) : Option BC.LftVar) := hw.2.2.2.1 rfl
  exact .resBorrow rfl hw.1 hw.2.1 (latestFuture_mem τ_p τs) hpin
    (.resBorrowActivate rfl rfl hdead)

end BorrowCheck.LLBCA

end
