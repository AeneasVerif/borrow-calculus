module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
/-- Technical strictification support: local subtype cannot rewrite CRL's
    retained body. Record its original permissive WF where strict-mode
    traversal stops at that retained current. -/
def Value.StrictIslands (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Value → Prop
  | .tuple vs => Values.StrictIslands D Δ Γ vs
  | .mutBorrow _ _ _ _ _ v | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v
  | .shrLoan _ _ _ v | .box v | .bot (some v) _
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v)
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .activatedResLoan _ _ _ _ _ v
  | .activatedResBorrow _ _ _ _ v => v.StrictIslands D Δ Γ
  | .cyclicResLoan _ _ Α_c _ _ _ _ v => v.WellFormed D Δ Γ Α_c true
  | .adt _ _ _ _ _ vs => Values.StrictIslands D Δ Γ vs
  | .variants _ _ _ vs _ => Values.StrictIslands D Δ Γ vs
  | .ifThenElse _ _ v _ _ => v.StrictIslands D Δ Γ
  -- the conditions (*) of a function pointer do not depend on its visible type
  | .fnPtr f τs _ _ => ∃ τ' τ'_0, (Value.fnPtr f τs τ' τ'_0).WellFormed D Δ Γ ∅ false
  | _ => True

def Values.StrictIslands (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : List Value → Prop
  | [] => True
  | v :: vs => v.StrictIslands D Δ Γ ∧ Values.StrictIslands D Δ Γ vs
end

theorem Values.StrictIslands.get {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vs : List Value} (h : Values.StrictIslands D Δ Γ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].StrictIslands D Δ Γ := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem Values.StrictIslands.of_get {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vs : List Value} (h : ∀ i (hi : i < vs.length), vs[i].StrictIslands D Δ Γ) :
    Values.StrictIslands D Δ Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩

theorem Value.WellFormed.strictIslands {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {v : Value} (hw : v.WellFormed D Δ Γ Α false) :
    v.StrictIslands D Δ Γ := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v Α with
  | h n ih =>
      cases v with
      | ifThenElse s b v τ_i_0 τ =>
          exact ih (sizeOf v) (by simp at hsize; omega) (v := v) hw.1 rfl
      | lit | var | mutLoan | cyclicMutLoan | cyclicMutBorrow
      | shrBorrow | resBorrow | cyclicResBorrow => trivial
      | deadMutBorrow α p₀ p c₀ c ov =>
          cases ov with
          | none => trivial
          | some w =>
              exact ih (sizeOf w) (by simp at hsize; omega) (v := w)
                hw.2.2.2.2.2.2.2.2.2 rfl
      | deadShrBorrow α τ₀ τ ov =>
          cases ov with
          | none => trivial
          | some w =>
              exact ih (sizeOf w) (by simp at hsize; omega) (v := w) hw.2.2.2.2.2.2 rfl
      | fnPtr f τs τ_fn τ_fn_0 => exact ⟨τ_fn, τ_fn_0, hw⟩
      | mutBorrow ℓ α₀ α p₀ p c =>
          exact ih (sizeOf c) (by simp at hsize; omega) (v := c) hw.2.2.2.1 rfl
      | virtualMutLoan α₀ α c f ts =>
          exact ih (sizeOf c) (by simp at hsize; omega) (v := c) hw.1 rfl
      | fakeMutLoan α c | box c =>
          exact ih (sizeOf c) (by simp at hsize; omega) (v := c) hw rfl
      | shrLoan vis ℓ α c =>
          exact ih (sizeOf c) (by simp at hsize; omega) (v := c) hw.2 rfl
      | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
          exact ih (sizeOf c) (by simp at hsize; omega) (v := c) hw.2.2.2.1 rfl
      | activatedResLoan α p c β f l =>
          exact ih (sizeOf l) (by simp at hsize; omega) (v := l) hw.2.2.1 rfl
      | activatedResBorrow α p β f b =>
          exact ih (sizeOf b) (by simp at hsize; omega) (v := b) hw.2.1 rfl
      | cyclicResLoan => exact hw.2.2.2.1
      | bot ov τ =>
          cases ov with
          | none => trivial
          | some c => exact ih (sizeOf c) (by simp at hsize; omega) (v := c) hw.2.2.1 rfl
      | tuple vs =>
          apply Values.StrictIslands.of_get
          intro i hi
          have hs := Value.getElem_size_lt vs i hi
          exact ih (sizeOf vs[i]) (by omega) (Values.WellFormed.get hw i hi) rfl
      | adt T tag cons αs ts vs =>
          apply Values.StrictIslands.of_get
          intro i hi
          have hs := Values.getElem_sizeOf_lt vs i hi
          exact ih (sizeOf vs[i]) (by simp at hsize; omega) (Values.WellFormed.get hw.2.1 i hi) rfl
      | variants T tag ts vs V =>
          apply Values.StrictIslands.of_get
          intro i hi
          have hs := Values.getElem_sizeOf_lt vs i hi
          exact ih (sizeOf vs[i]) (by simp at hsize; omega)
            (Values.WellFormed.get hw.2.2 i hi) rfl

theorem Subtype.strictIslands {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} (hs : Subtype D Δ Γ Α Λ v v') :
    v.StrictIslands D Δ Γ → v'.StrictIslands D Δ Γ := by
  apply Subtype.rec (t := hs)
    (motive_1 := fun _ _ v v' _ => v.StrictIslands D Δ Γ → v'.StrictIslands D Δ Γ)
    (motive_2 := fun _ _ _ _ => True)
  case literalValue => intros; subst_vars; trivial
  case symbolicElim => intros; subst_vars; trivial
  case symbolicSubtype => intros; subst_vars; trivial
  case ifThenElse =>
      intros; rename_i he₀ he₁ hv ht ih h
      subst he₀; subst he₁
      exact ih h
  case ifThenElse => intros; trivial
  case fnPtr => intros; subst_vars; assumption
  case fnPtr => intros; trivial
  case refl => intros; subst_vars; assumption
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ h
    exact ih₁ (ih₀ h)
  case mutBorrow | fakeMutLoan | shrLoan | box | activatedResLoan | activatedResBorrow =>
    intros
    subst_vars
    rename_i ih h
    exact ih h
  case cyclicMutBorrow | shrBorrow | mutLoan
  | cyclicMutLoan | resBorrow | cyclicResBorrow | botBotEmpty =>
    intros
    subst_vars
    trivial
  case deadMutBorrow =>
    intro _ _ v v' α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c v? hv hv' _ _ _ h
    subst v; subst v'
    cases v? with
    | none => trivial
    | some w => exact h
  case deadShrBorrow =>
    intro _ _ v v' α β τ₀ τ τ' v? hv hv' _ _ h
    subst v; subst v'
    cases v? with
    | none => trivial
    | some w => exact h
  case mutBorrowDeadRight | shrBorrowDeadRight =>
    intros
    subst_vars
    rename_i ih ihf h
    exact ih h
  case cyclicResLoan =>
    intros
    subst_vars
    assumption
  case resLoan | virtualMutLoan | bot | botBotValue | deadMutBorrowValue | deadShrBorrowValue
  | virtualMutLoanRight =>
    intros
    subst_vars
    rename_i ih ihf h
    exact ih h
  case activatedResLoanLeft | activatedResBorrowLeft | fakeMutLoanDeadLeft
  | shrLoanDeadLeft | fakeMutLoanRight =>
    intros
    subst_vars
    rename_i ih h
    exact ih h
  case activatedResLoanRight | activatedResBorrowRight =>
    intros
    subst_vars
    assumption
  case virtualMutLoanDeadLeft =>
    intro Α Λ source target inner α₀ α f ts vs hv hd hlen hfirst hlast hs ht ih h
    subst source
    have hchain : ∀ i (hi : i < vs.length), vs[i].StrictIslands D Δ Γ := by
      intro i
      induction i with
      | zero => intro hi; rw [hfirst]; exact h
      | succ i ihi => intro hi; exact ih i (by omega) (ihi (by omega))
    have hh := hchain (f :: ts).length (by omega)
    rwa [hlast] at hh
  case tuple =>
    intro Α Λ source target vs vs' hv hv' hlen hs ih h
    subst source; subst target
    apply Values.StrictIslands.of_get
    intro i hi
    exact ih i (by omega) (Values.StrictIslands.get h i (by omega))
  case adt =>
    intro Α Λ source target T n cons cons' αs αs' ts ts' vs vs'
      hv hv' hshape hshape' hlenT hc ht hlen hs hf ih h
    subst source; subst target
    apply Values.StrictIslands.of_get
    intro i hi
    exact ih i (by omega) (Values.StrictIslands.get h i (by omega))
  case variants =>
    intro Α Λ source target T T_d n τs τs' vs vs' V V' σ hv hv' _ _ _ _ _ _
      _ _ _ _ _ _ _ hlen _ ih h
    subst source; subst target
    apply Values.StrictIslands.of_get
    intro i hi
    exact ih i (by omega) (Values.StrictIslands.get h i (by omega))
  case consVariants =>
    intro Α Λ source target T T_d n τs vs vs' V hv hv' _ _ _ _ hlen _ ih h
    subst source; subst target
    apply Values.StrictIslands.of_get
    intro i hi
    exact ih i (by omega) (Values.StrictIslands.get h i (by omega))
  case variantsCons =>
    intro Α Λ source target T T_d n τs vs vs' V hv hv' _ _ _ hlen _ ih h
    subst source; subst target
    apply Values.StrictIslands.of_get
    intro i hi
    exact ih i (by omega) (Values.StrictIslands.get h i (by omega))
  case variantsAdt =>
    intro Α Λ source target T T_d n τs τs' αs' σ vs vs' V hv hv' _ _ hlen _ _ _ _ _ _ ih h
    subst source; subst target
    apply Values.StrictIslands.of_get
    intro i hi
    exact ih i (by omega) (Values.StrictIslands.get h i (by omega))
  case shrLoanRight =>
    intro Α Λ v v' inner inner' vis ℓ α hv hv' hfresh hfreshv hh hi ih h
    subst v; subst v'
    exact ih h
  case var | lit | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | mutLoan | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | box | adt | variants | bot => intros; trivial

end BorrowCheck.LLBCA

end
