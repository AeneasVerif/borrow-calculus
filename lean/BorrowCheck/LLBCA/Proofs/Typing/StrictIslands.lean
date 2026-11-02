module

public import BorrowCheck.LLBCA.Proofs.WellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
/-- Technical strictification support: local subtype cannot rewrite CRL's
    retained body. Record its original permissive WF where strict-mode
    traversal stops at that retained current. -/
def Value.StrictIslands (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Value → Prop
  | .tuple vs => Values.StrictIslands D Δ Γ vs
  | .mutBorrow _ _ _ _ _ v | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v
  | .shrLoan _ _ _ v | .box v | .bot (some v) _
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .activatedResLoan _ _ _ _ _ v
  | .activatedResBorrow _ _ _ _ v => v.StrictIslands D Δ Γ
  | .cyclicResLoan _ _ Α_c _ _ _ _ v => v.WellFormed D Δ Γ Α_c true
  | .adt _ _ _ _ _ vs _ _ => Values.StrictIslands D Δ Γ vs
  | .ifThenElse _ _ v _ _ => v.StrictIslands D Δ Γ
  -- the conditions (*) of a function pointer do not depend on its visible type
  | .fnPtr f τs _ _ => ∃ τ' τ'_0, (Value.fnPtr f τs τ' τ'_0).WellFormed D Δ Γ ∅ false
  | _ => True

def Values.StrictIslands (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : List Value → Prop
  | [] => True
  | v :: vs => v.StrictIslands D Δ Γ ∧ Values.StrictIslands D Δ Γ vs
end

theorem Values.StrictIslands.get {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs : List Value} (h : Values.StrictIslands D Δ Γ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].StrictIslands D Δ Γ := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem Values.StrictIslands.of_get {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs : List Value} (h : ∀ i (hi : i < vs.length), vs[i].StrictIslands D Δ Γ) :
    Values.StrictIslands D Δ Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩

theorem Value.WellFormed.strictIslands {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {v : Value} (hw : v.WellFormed D Δ Γ Α false) :
    v.StrictIslands D Δ Γ := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v Α with
  | h n ih =>
      cases v with
      | ifThenElse s b v τ_i_0 τ =>
          exact ih (sizeOf v) (by simp at hsize; omega) (v := v) hw.1 rfl
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow => trivial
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
          exact ih (sizeOf vs[i]) (by simp at hsize; omega) (Values.WellFormed.get hw.1 i hi) rfl

/-- Strict islands do not depend on the seal flag. -/
theorem Value.StrictIslands.seal_iff {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) (v : Value) :
    v.StrictIslands D Δ Γ.seal ↔ v.StrictIslands D Δ Γ := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      have hlist : ∀ vs : List Value, sizeOf vs < n →
          (Values.StrictIslands D Δ Γ.seal vs ↔ Values.StrictIslands D Δ Γ vs) := by
        intro vs hvs
        constructor
        · intro h
          apply Values.StrictIslands.of_get
          intro i hi
          have hs := Values.getElem_sizeOf_lt vs i hi
          exact (ih (sizeOf vs[i]) (by omega) vs[i] rfl).mp (h.get i hi)
        · intro h
          apply Values.StrictIslands.of_get
          intro i hi
          have hs := Values.getElem_sizeOf_lt vs i hi
          exact (ih (sizeOf vs[i]) (by omega) vs[i] rfl).mpr (h.get i hi)
      cases v with
      | ifThenElse s b c τ_i_0 τ =>
          exact ih (sizeOf c) (by simp at hsize; omega) c rfl
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow =>
          simp only [Value.StrictIslands]
      | fnPtr f τs τ_fn τ_fn_0 =>
          simp only [Value.StrictIslands]
          exact exists_congr fun _ => exists_congr fun _ => Value.WellFormed.seal_iff hD
      | mutBorrow ℓ α₀ α p₀ p c =>
          exact ih (sizeOf c) (by simp at hsize; omega) c rfl
      | virtualMutLoan α₀ α c f ts =>
          exact ih (sizeOf c) (by simp at hsize; omega) c rfl
      | fakeMutLoan α c =>
          exact ih (sizeOf c) (by simp at hsize; omega) c rfl
      | box c =>
          exact ih (sizeOf c) (by simp at hsize; omega) c rfl
      | shrLoan vis ℓ α c =>
          exact ih (sizeOf c) (by simp at hsize; omega) c rfl
      | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
          exact ih (sizeOf c) (by simp at hsize; omega) c rfl
      | activatedResLoan α p c β f l =>
          exact ih (sizeOf l) (by simp at hsize; omega) l rfl
      | activatedResBorrow α p β f b =>
          exact ih (sizeOf b) (by simp at hsize; omega) b rfl
      | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
          exact Value.WellFormed.seal_iff hD
      | bot ov τ =>
          cases ov with
          | none => simp only [Value.StrictIslands]
          | some c => exact ih (sizeOf c) (by simp at hsize; omega) c rfl
      | tuple vs => exact hlist vs (by simp at hsize; omega)
      | adt T tag cons αs ts vs ηs τ_h_0? => exact hlist vs (by simp at hsize; omega)

theorem Subtype.strictIslands {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} (hs : Subtype D Δ Γ Α Λ v v')
    (hD : D.WellFormed) :
    v.StrictIslands D Δ Γ → v'.StrictIslands D Δ Γ := by
  apply Subtype.rec (t := hs)
    (motive_1 := fun Γ _ _ v v' _ => v.StrictIslands D Δ Γ → v'.StrictIslands D Δ Γ)
    (motive_2 := fun Γ _ _ _ _ => True)
  case ghost =>
    intro Γ Α Λ v v' _ hstep h
    cases hstep
    case deadMutBorrow hv hv' _ _ _ =>
      subst hv hv'
      exact h
    case cyclicMutBorrow hv hv' _ _ _ =>
      subst hv hv'
      exact h
    case activatedResLoan hv hv' _ _ _ =>
      subst hv hv'
      exact h
    case ifThenElse hv hv' _ _ _ =>
      subst hv hv'
      exact h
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
    intro Γ Α Λ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ h
    exact ih₁ (ih₀ h)
  case mutBorrow | fakeMutLoan | box | activatedResLoan | activatedResBorrow =>
    intros
    subst_vars
    rename_i ih h
    exact ih h
  case shrLoan =>
    intros
    subst_vars
    rename_i ih h
    exact (Value.StrictIslands.seal_iff hD _).mp (ih ((Value.StrictIslands.seal_iff hD _).mpr h))
  case cyclicMutBorrow | deadMutBorrow | shrBorrow | deadShrBorrow | mutLoan
  | cyclicMutLoan | resBorrow | cyclicResBorrow | botBotEmpty =>
    intros
    subst_vars
    trivial
  case cyclicResLoan =>
    intros
    subst_vars
    assumption
  case resLoan | virtualMutLoan | bot | botBotValue | virtualMutLoanRight =>
    intros
    subst_vars
    rename_i ih ihf h
    exact ih h
  case activatedResLoanLeft | activatedResBorrowLeft | fakeMutLoanDeadLeft
  | fakeMutLoanRight =>
    intros
    subst_vars
    rename_i ih h
    exact ih h
  case shrLoanDeadLeft =>
    intros
    subst_vars
    rename_i ih h
    exact (Value.StrictIslands.seal_iff hD _).mp (ih ((Value.StrictIslands.seal_iff hD _).mpr h))
  case activatedResLoanRight | activatedResBorrowRight =>
    intros
    subst_vars
    assumption
  case virtualMutLoanDeadLeft =>
    intro Γ Α Λ source target inner α₀ α f ts vs hv hd hlen hfirst hlast hs ht ih h
    subst source
    have hchain : ∀ i (hi : i < vs.length), vs[i].StrictIslands D Δ Γ := by
      intro i
      induction i with
      | zero => intro hi; rw [hfirst]; exact h
      | succ i ihi =>
          intro hi
          exact (Value.StrictIslands.seal_iff hD _).mp
            (ih i (by omega) ((Value.StrictIslands.seal_iff hD _).mpr (ihi (by omega))))
    have hh := hchain (f :: ts).length (by omega)
    rwa [hlast] at hh
  case tuple =>
    intro Γ Α Λ source target vs vs' hv hv' hlen hs ih h
    subst source; subst target
    apply Values.StrictIslands.of_get
    intro i hi
    exact ih i (by omega) (Values.StrictIslands.get h i (by omega))
  case adt =>
    intro Γ Α Λ source target T n cons cons' αs αs' ts ts' vs vs' ηs ηs' τ_h_0? τ'_h_0?
      hv hv' hshape hshape' hhid hlenη hlenT hc ht hpinCons hpin hlen hs hf ih h
    subst source; subst target
    apply Values.StrictIslands.of_get
    intro i hi
    exact ih i (by omega) (Values.StrictIslands.get h i (by omega))
  case shrLoanRight =>
    intro Γ Α Λ v v' inner inner' vis ℓ α hv hv' hfresh hfreshv hh hi ih h
    subst v; subst v'
    exact (Value.StrictIslands.seal_iff hD _).mp (ih ((Value.StrictIslands.seal_iff hD _).mpr h))
  case var | lit | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | mutLoan | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | box | adt | bot => intros; trivial

end BorrowCheck.LLBCA

end
