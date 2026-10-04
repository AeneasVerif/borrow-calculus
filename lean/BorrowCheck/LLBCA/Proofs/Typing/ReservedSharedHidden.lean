module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.LLBCA

theorem SharedSubtypeVT.resLoan_hidden_future
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts} {Α : BC.LftSet}
    {res vis allowDead : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β : Option Lifetime}
    {α : Option Lifetime} {τ_p τ_f τ_view τ : BC.Value} {τs : List BC.Value}
    {v_c : Value}
    (hD : D.WellFormed)
    (hw : (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).WellFormed
      D Δ Γ S Α allowDead)
    (hdead : BC.LftDead Γ β)
    (hmem : τ_view ∈ τ_f :: τs)
    (hshared : BC.SharedSubtype D Δ.toBC Γ τ_view τ) :
    SharedSubtypeVT D Δ Γ S (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) τ := by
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
  have hcompat := hpf.trans (BC.Subtype.toCompat hD hsub hf)
  have hcurrent : SharedSubtypeVT D Δ Γ S v_c (.bot τ_p) := .bot rfl hcp
  have hactivate : BC.SharedSubtype D Δ.toBC Γ
      (.resLoan none τ_p (.bot τ_p) β τ_view)
      (.mutLoan β τ_view) :=
    .resLoanActivate rfl rfl .empty
      (BC.Compat.bot rfl (.refl rfl)).symm (BC.Compat.bot rfl hcompat)
  have hhide : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) τ :=
    .mutLoanDeadLeft rfl rfl hdead hshared
  have hview : BC.Value.WellFormed D Δ.toBC τ_view := (hsub.wellFormed_iff hD).mp hf
  have hτ : BC.Value.WellFormed D Δ.toBC τ := (hshared.wellFormed_iff hD).mp hview
  have hsrc : BC.Value.WellFormed D Δ.toBC (.resLoan none τ_p (.bot τ_p) β τ_view) := by
    simp only [BC.Value.WellFormed]
    exact ⟨(BC.Compat.bot rfl (.refl rfl)).symm, hcompat, hp, hp, hview⟩
  exact .resLoan rfl (.deadLe .empty) hb (.refl rfl) hcurrent hmem
    (.of_sharedSubtype hD S (.transRule hactivate hhide) hsrc) hτ

theorem SharedSubtypeVT.resBorrow_mutable_view
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts} {Α : BC.LftSet}
    {allowDead : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value}
    (hw : (Value.resBorrow false ℓ α₀ α τ_p τs β₀ β τ_f).WellFormed
      D Δ Γ S Α allowDead) :
    SharedSubtypeVT D Δ Γ S (.resBorrow false ℓ α₀ α τ_p τs β₀ β τ_f)
      (.mutBorrow β τ_f (latestFuture τ_p τs)) := by
  obtain ⟨hα, hβ, _, hdead, _, hcf, hwp, hwf, hws⟩ := hw
  have hlatest : BC.Value.WellFormed D Δ.toBC (latestFuture τ_p τs) := by
    rcases List.mem_cons.mp (latestFuture_mem τ_p τs) with he | hm
    · rw [he]; exact hwp
    · exact hws _ hm
  have hactivate : ResolvedSharedSubtype D Δ.toBC Γ S
      (.resBorrow (some α) (latestFuture τ_p τs) β τ_f)
      (.mutBorrow β τ_f (latestFuture τ_p τs)) := by
    unfold ResolvedSharedSubtype
    simp only [SymbolFacts.resolve]
    exact .resBorrowActivate rfl rfl (hdead rfl)
  have htarget : BC.Value.WellFormed D Δ.toBC (.mutBorrow β τ_f (latestFuture τ_p τs)) := by
    simp only [BC.Value.WellFormed]
    exact ⟨hcf.symm, hwf, hlatest⟩
  exact .resBorrow rfl hα hβ (latestFuture_mem τ_p τs) (.refl rfl) hactivate htarget

end BorrowCheck.LLBCA

end
