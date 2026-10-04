/-
  BorrowCheck.LLBCA.Proofs.Typing.CopyTransportResolved — relaxed copyability
  (`BC.Value.CopyableD`) of *resolved* types travels backwards along raw BC
  subtyping.

  `⌊·⌋_S` only replaces a conditional with a known guard by its selected branch,
  and the `ifThenElse` clause of `CopyableD` is the conjunction of both
  branches, so raw relaxed copyability implies resolved relaxed copyability.
  Along `BC.Subtype` the resolved form is preserved backwards by the same
  induction as `BC.Subtype.copyableD`: the conditional rules pick the branch the
  guard selects, and every rule whose target is an ADT or a folded constructor
  application is vacuous, so no field-substitution bridge is needed.
-/
module

public import BorrowCheck.BC.Proofs.CopyTransport
public import BorrowCheck.LLBCA.SymbolFacts

@[expose] public section

set_option autoImplicit false

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftDead)

/-- Raw relaxed copyability implies relaxed copyability of the resolution. -/
theorem SymbolFacts.copyableD_resolve (S : SymbolFacts) {Γ : LftCtx} {Δ : BC.TyVarCtx} :
    ∀ {τ : BC.Value}, τ.CopyableD Γ Δ → (S.resolve τ).CopyableD Γ Δ := by
  intro τ
  induction τ using BC.Value.induct with
  | lit _ => intro h; simp only [SymbolFacts.resolve]; exact h
  | var _ => intro h; simp only [SymbolFacts.resolve]; exact h
  | symbolic _ _ => intro h; simp only [SymbolFacts.resolve]; exact h
  | bot _ => intro h; simp only [SymbolFacts.resolve]; exact h
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      cases hg : S.guard s with
      | none =>
          simp only [SymbolFacts.resolve, hg, BC.Value.CopyableD]
          exact ⟨ih₀ h.1, ih₁ h.2⟩
      | some b =>
          cases b with
          | true =>
              simp only [SymbolFacts.resolve, hg]
              exact ih₀ h.1
          | false =>
              simp only [SymbolFacts.resolve, hg]
              exact ih₁ h.2
  | tuple τs ih =>
      intro h
      simp only [SymbolFacts.resolve, BC.Value.CopyableD]
      refine BC.Values.CopyableD_of_get (fun i hi => ?_)
      rw [List.length_map] at hi
      rw [List.getElem_map]
      exact ih τs[i] (List.getElem_mem hi) (BC.Values.CopyableD_get h i hi)
  | shrBorrow _ _ _ =>
      intro h
      simp only [SymbolFacts.resolve, BC.Value.CopyableD] at h ⊢
      exact h
  | shrLoan _ τ ih =>
      intro h
      simp only [SymbolFacts.resolve, BC.Value.CopyableD] at h ⊢
      exact ih h
  | mutLoan _ τ ih =>
      intro h
      simp only [SymbolFacts.resolve, BC.Value.CopyableD] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | resLoan _ _ _ _ _ _ _ ihf =>
      intro h
      simp only [SymbolFacts.resolve, BC.Value.CopyableD] at h ⊢
      exact ⟨h.1, ihf h.2⟩
  | resBorrow _ _ _ _ _ _ => intro h; exact h.elim
  | mutBorrow _ _ _ _ _ => intro h; exact h.elim
  | box _ _ => intro h; exact h.elim
  | adt _ _ _ _ => intro h; exact h.elim
  | cons _ _ _ _ _ _ => intro h; exact h.elim

/-- **Resolved relaxed copyability is preserved by going down a raw BC
    subtyping.** The resolved mirror of `BC.Subtype.copyableD`. -/
theorem BC.Subtype.copyableD_resolve (S : SymbolFacts) {D : BC.DeclCtx}
    {Δ Δ' : BC.TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {μ τ : BC.Value} (h : BC.Subtype D Δ Γ Α μ τ) :
    (∀ α : Option BC.Lifetime, LftDead Γ α → Γ.kill α = Γ) →
    (S.resolve τ).CopyableD Γ Δ' → (S.resolve μ).CopyableD Γ Δ' := by
  refine BC.Subtype.rec (t := h)
    (motive_1 := fun Γ₀ _ μ τ _ =>
      (∀ α : Option BC.Lifetime, LftDead Γ₀ α → Γ₀.kill α = Γ₀) →
      (S.resolve τ).CopyableD Γ₀ Δ' → (S.resolve μ).CopyableD Γ₀ Δ')
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowDeadRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed ?box
    ?tuple ?bot ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons
    ?consAdt ?adtStruct ?symbolicElim ?symbolicSubtype ?ifThenElse ?ifThenElseElim
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot
    ?fSymbolic ?fIfThenElse
  case literalValue =>
      intros; subst_vars
      simp only [SymbolFacts.resolve, BC.Value.CopyableD]
  case symbolicElim =>
      intros; subst_vars
      simp only [SymbolFacts.resolve, BC.Value.CopyableD]
  case symbolicSubtype =>
      intros; subst_vars
      simp only [SymbolFacts.resolve, BC.Value.CopyableD]
  case ifThenElse =>
      intros; rename_i s he₀ he₁ h₀ h₁ ih₀ ih₁ hkill hc
      subst he₀; subst he₁
      cases hg : S.guard s with
      | none =>
          simp only [SymbolFacts.resolve, hg, BC.Value.CopyableD] at hc ⊢
          exact ⟨ih₀ hkill hc.1, ih₁ hkill hc.2⟩
      | some b =>
          cases b with
          | true =>
              simp only [SymbolFacts.resolve, hg] at hc ⊢
              exact ih₀ hkill hc
          | false =>
              simp only [SymbolFacts.resolve, hg] at hc ⊢
              exact ih₁ hkill hc
  case ifThenElseElim =>
      intros; rename_i s he h₀ h₁ ih₀ ih₁ hkill hc
      subst he
      cases hg : S.guard s with
      | none =>
          simp only [SymbolFacts.resolve, hg, BC.Value.CopyableD]
          exact ⟨ih₀ hkill hc, ih₁ hkill hc⟩
      | some b =>
          cases b with
          | true =>
              simp only [SymbolFacts.resolve, hg]
              exact ih₀ hkill hc
          | false =>
              simp only [SymbolFacts.resolve, hg]
              exact ih₁ hkill hc
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case resLoan =>
      intros; rename_i hle _ _ _ _ _ ihf hkill hc
      subst_vars
      simp only [SymbolFacts.resolve, BC.Value.CopyableD] at hc ⊢
      exact ⟨.leDead hc.1 hle, ihf hkill hc.2⟩
  case resBorrow | resBorrowActivate | resBorrowDeadRight =>
      intros
      subst_vars
      simp only [SymbolFacts.resolve, BC.Value.CopyableD] at *
  case resLoanActivate =>
      intros; rename_i he₀ he₁ _ _ _ _ _ hc
      subst he₀; subst he₁
      simp only [SymbolFacts.resolve, BC.Value.CopyableD] at hc ⊢
      exact hc
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hd _ _ _ hc
      subst he₀; subst he₁
      simp only [SymbolFacts.resolve, BC.Value.CopyableD] at hc ⊢
      exact hc
  case fResLoan => intros; trivial
  case fResBorrow => intros; trivial
  case refl =>
      intros
      rename_i he₀ _ hc
      subst he₀
      exact hc
  case transRule =>
      intros
      rename_i _ _ ih₀ ih₁ hkill hc
      exact ih₀ hkill (ih₁ hkill hc)
  case mutBorrow | box | adt | cons | consAdt | adtStruct | bot | mutBorrowDeadRight =>
      intros
      subst_vars
      simp only [SymbolFacts.resolve, BC.Value.CopyableD] at *
  case shrBorrow =>
      intros
      rename_i he₀ he₁ hlft _ _ hc
      subst he₀; subst he₁
      simp only [SymbolFacts.resolve, BC.Value.CopyableD] at hc ⊢
      exact fun hdead => hc (.leDead hdead hlft)
  case shrBorrowDeadRight =>
      intros
      rename_i he₁ hdead _ _ _ _ hc
      subst he₁
      simp only [SymbolFacts.resolve, BC.Value.CopyableD] at hc
      exact absurd hdead hc
  case mutLoan =>
      intros
      rename_i he₀ he₁ hlft _ ih hkill hc
      subst he₀; subst he₁
      simp only [SymbolFacts.resolve, BC.Value.CopyableD] at hc ⊢
      exact ⟨.leDead hc.1 hlft, ih hkill hc.2⟩
  case shrLoan =>
      intros
      rename_i he₀ he₁ _ _ ih hkill hc
      subst he₀; subst he₁
      simp only [SymbolFacts.resolve, BC.Value.CopyableD] at hc ⊢
      exact ih hkill hc
  case shrLoanSubsumed =>
      intros
      rename_i he₀ he₁ _ _ _ ih hkill hc
      subst he₀; subst he₁
      simp only [SymbolFacts.resolve, BC.Value.CopyableD]
      exact ih hkill hc
  case tuple =>
      intros
      rename_i he₀ he₁ hlen _ ih hkill hc
      subst he₀; subst he₁
      simp only [SymbolFacts.resolve, BC.Value.CopyableD] at hc ⊢
      refine BC.Values.CopyableD_of_get (fun i hi => ?_)
      rw [List.length_map] at hi
      have hci := BC.Values.CopyableD_get hc i (by rw [List.length_map]; omega)
      rw [List.getElem_map] at hci ⊢
      exact ih i hi hkill hci
  case mutLoanDeadLeft =>
      intros
      rename_i he₀ he₁ hdead _ ih hkill hc
      subst he₀; subst he₁
      simp only [SymbolFacts.resolve, BC.Value.CopyableD]
      exact ⟨hdead, ih hkill hc⟩
  case shrLoanDeadLeft =>
      intros
      rename_i he₀ he₁ _ _ ih hkill hc
      subst he₀; subst he₁
      simp only [SymbolFacts.resolve, BC.Value.CopyableD]
      exact ih hkill hc
  case mutLoanRight =>
      intros
      rename_i he₀ he₁ _ _ ih _ hkill hc
      subst he₀; subst he₁
      simp only [SymbolFacts.resolve, BC.Value.CopyableD] at hc
      rw [hkill _ hc.1] at ih
      exact ih hkill hc.2
  case mutLoanSame =>
      intros
      rename_i he₀ he₁ _ ih hkill hc
      subst he₀; subst he₁
      simp only [SymbolFacts.resolve, BC.Value.CopyableD] at hc ⊢
      exact ih hkill hc.2
  case shrLoanRight =>
      intros
      rename_i he₀ he₁ _ ih hkill hc
      subst he₀; subst he₁
      simp only [SymbolFacts.resolve, BC.Value.CopyableD] at hc
      exact ih hkill hc
  case covariant | contravariant | invariant
  | fVar | fBox | fTuple | fLit | fMutBorrow
  | fShrBorrow | fMutLoan | fShrLoan | fAdt | fCons | fStruct | fBot =>
      intros; trivial

end BorrowCheck.LLBCA

end
