import BorrowCheck.BC.Proofs.Transitivity.Scratch.TransPortInfra

namespace BorrowCheck.BC
namespace TransPortCasesThird

open TransPortInfra

/-- The `Subtype-Refl` case of the direct transitivity port. -/
theorem bundle_refl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ τ : Value} (he : v₀ = τ) : Bundle D Δ Γ v₀ τ := by
  subst he
  constructor
  · intro n Γ' z hΓ hsz h
    exact h
  · intro n Γ' w hΓ hsz h
    exact h

/-- The `Subtype-SharedBorrow` case of the direct transitivity port. -/
theorem bundle_shrBorrow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {v₀ v₁ : Value}
    {α β : Option Lifetime} {τ τ' : Value}
    (he₀ : v₀ = .shrBorrow α τ) (he₁ : v₁ = .shrBorrow β τ')
    (hlft : LftGe Γ α β) (hss : SharedSubtype D Δ Γ τ τ')
    (hwf : v₀.WellFormed D Δ) : Bundle D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  have hbase : Subtype D Δ Γ (.shrBorrow α τ) (.shrBorrow β τ') :=
    .shrBorrow rfl rfl hlft hss
  have hwfτ := Value.WellFormed.shrBorrow_iff.mp hwf
  constructor
  · intro n
    induction n with
    | zero =>
        exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
    | succ n ihn =>
        intro Γ' z hΓ hsz g
        cases g with
        | refl he =>
            subst he
            exact hbase.mono hΓ
        | shrBorrow he he' hlft' hss' =>
            injection he with eα eτ
            subst eα
            subst eτ
            subst he'
            exact .shrBorrow rfl rfl (LftLe.trans hlft' (hΓ.lftLe hlft))
              (SharedSubtype.trans hD hwfτ (hss.mono hΓ) hss')
        | bot he he' hf hc =>
            subst he
            subst he'
            exact .bot rfl rfl (.shrBorrow rfl)
              (Compat.trans hc (hbase.toCompat hD hwf).symm)
        | mutBorrowDeadRight he' hdead hf hpc hc =>
            subst he'
            exact .mutBorrowDeadRight rfl hdead (.shrBorrow rfl) hpc
              (Compat.trans (hbase.toCompat hD hwf) hc)
        | shrBorrowDeadRight he' hdead hf hc =>
            subst he'
            exact .shrBorrowDeadRight rfl hdead (.shrBorrow rfl)
              (Compat.trans (hbase.toCompat hD hwf) hc)
        | mutLoanRight he he' hr hf =>
            subst he
            subst he'
            refine .mutLoanRight rfl rfl
              (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr) (.shrBorrow rfl)
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | mutLoanSame he he' hr =>
            subst he
            subst he'
            refine .mutLoanSame rfl rfl (ihn hΓ ?_ hr)
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | shrLoanRight he he' hr =>
            subst he
            subst he'
            refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr)
            simp only [Value.shrLoan.sizeOf_spec] at hsz
            omega
        | mutBorrow he _ _ _ _ | mutLoan he _ _ _ | shrLoan he _ _ _
          | tuple he _ _ _ | mutLoanDeadLeft he _ _ _
          | shrLoanDeadLeft he _ _ _ =>
            exact nomatch he
        | box he _ _ =>
            exact nomatch he
        | adt he _ _ _ _ _ =>
            exact nomatch he
        | cons he _ _ _ _ =>
            exact nomatch he
        | consAdt he _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ =>
            exact nomatch he
  · intro n
    induction n with
    | zero =>
        exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
    | succ n ihn =>
        intro Γ' w hΓ hsz g
        cases g with
        | refl he =>
            subst he
            exact hbase.mono hΓ
        | shrBorrow he he' hlft' hss' =>
            injection he' with eα eτ
            subst eα
            subst eτ
            subst he
            exact .shrBorrow rfl rfl (LftLe.trans (hΓ.lftLe hlft) hlft')
              (SharedSubtype.trans hD ((hss'.wellFormed_iff hD).mpr hwfτ) hss'
                (hss.mono hΓ))
        | shrBorrowDeadRight he' hdead hf hc =>
            injection he' with eα eτ
            subst eα
            subst eτ
            exact .shrBorrowDeadRight rfl
              (LftDead.leDead hdead (hΓ.lftLe hlft)) hf
              (Compat.trans hc (hbase.toCompat hD hwf))
        | mutLoanDeadLeft he he' hdead hr =>
            subst he
            subst he'
            refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hr)
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | shrLoanDeadLeft he he' hdead hr =>
            subst he
            subst he'
            refine .shrLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hr)
            simp only [Value.shrLoan.sizeOf_spec] at hsz
            omega
        | mutBorrowDeadRight he' _ _ _ _ =>
            exact nomatch he'
        | mutBorrow _ he' _ _ _ | mutLoan _ he' _ _ | shrLoan _ he' _ _
          | tuple _ he' _ _ | bot _ he' _ _ | mutLoanRight _ he' _ _ =>
            exact nomatch he'
        | mutLoanSame _ he' _ | shrLoanRight _ he' _ | box _ he' _ =>
            exact nomatch he'
        | adt _ he' _ _ _ _ =>
            exact nomatch he'
        | cons _ he' _ _ _ =>
            exact nomatch he'
        | consAdt _ he' _ _ _ _ _ | adtStruct _ he' _ _ _ _ _ =>
            exact nomatch he'

/-- Inversion used to thread the skeleton's forgettability motive through the
    mutable-loan congruence case. -/
private theorem forgettable_mutLoan_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {inside : Bool} {α : Option Lifetime} {τ : Value}
    (h : Forgettable D Δ Γ inside (.mutLoan α τ)) :
    Forgettable D Δ Γ inside τ ∧ (inside = true ∨ LftDead Γ α) := by
  cases h with
  | mutLoan he hinner hallow =>
      injection he with eα eτ
      subst eα
      subst eτ
      exact ⟨hinner, hallow⟩
  | var he _ _ =>
      simp at he
  | box he _ =>
      simp at he
  | tuple he _ =>
      simp at he
  | lit he =>
      simp at he
  | mutBorrow he _ _ =>
      simp at he
  | mutBorrowEndable he _ =>
      simp at he
  | shrBorrow he =>
      simp at he
  | shrLoan he _ _ =>
      simp at he
  | adt he _ _ _ _ _ _ =>
      simp at he
  | cons he _ _ _ _ _ =>
      simp at he
  | struct he _ _ _ _ _ =>
      simp at he
  | bot he =>
      simp at he

/-- The `Subtype-MutableLoan` case of the direct transitivity port. -/
theorem bundle_mutLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {v₀ v₁ : Value}
    {α β : Option Lifetime} {τ τ' : Value}
    (he₀ : v₀ = .mutLoan α τ) (he₁ : v₁ = .mutLoan β τ')
    (hlft : LftLe Γ α β) (hinner : Subtype D Δ Γ τ τ')
    (ihInner : Bundle D Δ Γ τ τ')
    (ihForget : ∀ {Γ' : LftCtx} {inside : Bool}, Ctx.Le Γ Γ' →
      Forgettable D Δ Γ' inside τ' → Forgettable D Δ Γ' inside τ)
    (hwf : v₀.WellFormed D Δ) : Bundle D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  have hbase : Subtype D Δ Γ (.mutLoan α τ) (.mutLoan β τ') :=
    .mutLoan rfl rfl hlft hinner
  have hforget : ∀ {Γ' : LftCtx} {inside : Bool}, Ctx.Le Γ Γ' →
      Forgettable D Δ Γ' inside (.mutLoan β τ') →
      Forgettable D Δ Γ' inside (.mutLoan α τ) := by
    intro Γ' inside hΓ hf
    have hi := forgettable_mutLoan_inv hf
    exact .mutLoan rfl (ihForget hΓ hi.1)
      (hi.2.imp_right fun hdead =>
        LftDead.leDead hdead (hΓ.lftLe hlft))
  constructor
  · intro n
    induction n with
    | zero =>
        exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
    | succ n ihn =>
        intro Γ' z hΓ hsz g
        cases g with
        | refl he =>
            subst he
            exact hbase.mono hΓ
        | mutLoan he he' hlft' hs' =>
            injection he with eα eτ
            subst eα
            subst eτ
            subst he'
            exact .mutLoan rfl rfl (LftLe.trans (hΓ.lftLe hlft) hlft')
              (ihInner.1 _ hΓ (Nat.lt_succ_self _) hs')
        | mutLoanDeadLeft he he' hdead hs' =>
            injection he with eα eτ
            subst eα
            subst eτ
            subst he'
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead hdead (hΓ.lftLe hlft))
              (ihInner.1 _ hΓ (Nat.lt_succ_self _) hs')
        | bot he he' hf hc =>
            subst he
            subst he'
            exact .bot rfl rfl (hforget hΓ hf)
              (Compat.trans hc (hbase.toCompat hD hwf).symm)
        | mutBorrowDeadRight he' hdead hf hpc hc =>
            subst he'
            exact .mutBorrowDeadRight rfl hdead (hforget hΓ hf) hpc
              (Compat.trans (hbase.toCompat hD hwf) hc)
        | shrBorrowDeadRight he' hdead hf hc =>
            subst he'
            exact .shrBorrowDeadRight rfl hdead (hforget hΓ hf)
              (Compat.trans (hbase.toCompat hD hwf) hc)
        | mutLoanRight he he' hr hf =>
            subst he
            subst he'
            refine .mutLoanRight rfl rfl
              (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr)
              (hforget hΓ hf)
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | mutLoanSame he he' hr =>
            subst he
            subst he'
            refine .mutLoanSame rfl rfl (ihn hΓ ?_ hr)
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | shrLoanRight he he' hr =>
            subst he
            subst he'
            refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr)
            simp only [Value.shrLoan.sizeOf_spec] at hsz
            omega
        | mutBorrow he _ _ _ _ | shrBorrow he _ _ _ | shrLoan he _ _ _
          | tuple he _ _ _ | shrLoanDeadLeft he _ _ _ =>
            exact nomatch he
        | box he _ _ =>
            exact nomatch he
        | adt he _ _ _ _ _ =>
            exact nomatch he
        | cons he _ _ _ _ =>
            exact nomatch he
        | consAdt he _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ =>
            exact nomatch he
  · intro n
    induction n with
    | zero =>
        exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
    | succ n ihn =>
        intro Γ' w hΓ hsz g
        cases g with
        | refl he =>
            subst he
            exact hbase.mono hΓ
        | mutLoan he he' hlft' hs' =>
            injection he' with eα eτ
            subst eα
            subst eτ
            subst he
            exact .mutLoan rfl rfl (LftLe.trans hlft' (hΓ.lftLe hlft))
              (ihInner.2 _ hΓ (Nat.lt_succ_self _) hs')
        | mutLoanRight he he' hr hf =>
            injection he' with eα eτ
            subst eα
            subst eτ
            subst he
            exact .mutLoanRight rfl rfl
              (ihInner.2 _ (hΓ.trans (Ctx.Le.kill_self Γ' β))
                (Nat.lt_succ_self _)
                (hr.mono (Ctx.Le.kill_le (hΓ.lftLe hlft)))) hf
        | mutLoanSame he he' hr =>
            injection he' with eα eτ
            subst eα
            subst eτ
            subst he
            exact .mutLoanSame rfl rfl
              (ihInner.2 _ hΓ (Nat.lt_succ_self _) hr)
        | mutLoanDeadLeft he he' hdead hs' =>
            subst he
            subst he'
            refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs')
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | shrLoanDeadLeft he he' hdead hs' =>
            subst he
            subst he'
            refine .shrLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs')
            simp only [Value.shrLoan.sizeOf_spec] at hsz
            omega
        | mutBorrowDeadRight he' _ _ _ _ =>
            exact nomatch he'
        | mutBorrow _ he' _ _ _ | shrBorrow _ he' _ _ | shrLoan _ he' _ _
          | tuple _ he' _ _ | bot _ he' _ _ | shrBorrowDeadRight he' _ _ _ =>
            exact nomatch he'
        | shrLoanRight _ he' _ | box _ he' _ =>
            exact nomatch he'
        | adt _ he' _ _ _ _ =>
            exact nomatch he'
        | cons _ he' _ _ _ =>
            exact nomatch he'
        | consAdt _ he' _ _ _ _ _ | adtStruct _ he' _ _ _ _ _ =>
            exact nomatch he'

/-- Inversion used to thread the skeleton's forgettability motive through the
    shared-loan congruence case. -/
private theorem forgettable_shrLoan_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {inside : Bool} {α : Option Lifetime} {τ : Value}
    (h : Forgettable D Δ Γ inside (.shrLoan α τ)) :
    Forgettable D Δ Γ inside τ ∧ (inside = true ∨ LftDead Γ α) := by
  cases h with
  | shrLoan he hinner hallow =>
      injection he with eα eτ
      subst eα
      subst eτ
      exact ⟨hinner, hallow⟩
  | var he _ _ =>
      simp at he
  | box he _ =>
      simp at he
  | tuple he _ =>
      simp at he
  | lit he =>
      simp at he
  | mutBorrow he _ _ =>
      simp at he
  | mutBorrowEndable he _ =>
      simp at he
  | shrBorrow he =>
      simp at he
  | mutLoan he _ _ =>
      simp at he
  | adt he _ _ _ _ _ _ =>
      simp at he
  | cons he _ _ _ _ _ =>
      simp at he
  | struct he _ _ _ _ _ =>
      simp at he
  | bot he =>
      simp at he

/-- The `Subtype-SharedLoan` case of the direct transitivity port. -/
theorem bundle_shrLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {v₀ v₁ : Value}
    {α β : Option Lifetime} {τ τ' : Value}
    (he₀ : v₀ = .shrLoan α τ) (he₁ : v₁ = .shrLoan β τ')
    (hlft : LftLe Γ α β) (hinner : Subtype D Δ Γ τ τ')
    (ihInner : Bundle D Δ Γ τ τ')
    (ihForget : ∀ {Γ' : LftCtx} {inside : Bool}, Ctx.Le Γ Γ' →
      Forgettable D Δ Γ' inside τ' → Forgettable D Δ Γ' inside τ)
    (hwf : v₀.WellFormed D Δ) : Bundle D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  have hbase : Subtype D Δ Γ (.shrLoan α τ) (.shrLoan β τ') :=
    .shrLoan rfl rfl hlft hinner
  have hforget : ∀ {Γ' : LftCtx} {inside : Bool}, Ctx.Le Γ Γ' →
      Forgettable D Δ Γ' inside (.shrLoan β τ') →
      Forgettable D Δ Γ' inside (.shrLoan α τ) := by
    intro Γ' inside hΓ hf
    have hi := forgettable_shrLoan_inv hf
    exact .shrLoan rfl (ihForget hΓ hi.1)
      (hi.2.imp_right fun hdead =>
        LftDead.leDead hdead (hΓ.lftLe hlft))
  constructor
  · intro n
    induction n with
    | zero =>
        exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
    | succ n ihn =>
        intro Γ' z hΓ hsz g
        cases g with
        | refl he =>
            subst he
            exact hbase.mono hΓ
        | shrLoan he he' hlft' hs' =>
            injection he with eα eτ
            subst eα
            subst eτ
            subst he'
            exact .shrLoan rfl rfl (LftLe.trans (hΓ.lftLe hlft) hlft')
              (ihInner.1 _ hΓ (Nat.lt_succ_self _) hs')
        | shrLoanDeadLeft he he' hdead hs' =>
            injection he with eα eτ
            subst eα
            subst eτ
            subst he'
            exact .shrLoanDeadLeft rfl rfl
              (LftDead.leDead hdead (hΓ.lftLe hlft))
              (ihInner.1 _ hΓ (Nat.lt_succ_self _) hs')
        | bot he he' hf hc =>
            subst he
            subst he'
            exact .bot rfl rfl (hforget hΓ hf)
              (Compat.trans hc (hbase.toCompat hD hwf).symm)
        | mutBorrowDeadRight he' hdead hf hpc hc =>
            subst he'
            exact .mutBorrowDeadRight rfl hdead (hforget hΓ hf) hpc
              (Compat.trans (hbase.toCompat hD hwf) hc)
        | shrBorrowDeadRight he' hdead hf hc =>
            subst he'
            exact .shrBorrowDeadRight rfl hdead (hforget hΓ hf)
              (Compat.trans (hbase.toCompat hD hwf) hc)
        | mutLoanRight he he' hr hf =>
            subst he
            subst he'
            refine .mutLoanRight rfl rfl
              (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr)
              (hforget hΓ hf)
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | mutLoanSame he he' hr =>
            subst he
            subst he'
            refine .mutLoanSame rfl rfl (ihn hΓ ?_ hr)
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | shrLoanRight he he' hr =>
            subst he
            subst he'
            refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr)
            simp only [Value.shrLoan.sizeOf_spec] at hsz
            omega
        | mutBorrow he _ _ _ _ | shrBorrow he _ _ _ | mutLoan he _ _ _
          | tuple he _ _ _ | mutLoanDeadLeft he _ _ _ =>
            exact nomatch he
        | box he _ _ =>
            exact nomatch he
        | adt he _ _ _ _ _ =>
            exact nomatch he
        | cons he _ _ _ _ =>
            exact nomatch he
        | consAdt he _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ =>
            exact nomatch he
  · intro n
    induction n with
    | zero =>
        exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
    | succ n ihn =>
        intro Γ' w hΓ hsz g
        cases g with
        | refl he =>
            subst he
            exact hbase.mono hΓ
        | shrLoan he he' hlft' hs' =>
            injection he' with eα eτ
            subst eα
            subst eτ
            subst he
            exact .shrLoan rfl rfl (LftLe.trans hlft' (hΓ.lftLe hlft))
              (ihInner.2 _ hΓ (Nat.lt_succ_self _) hs')
        | shrLoanRight he he' hr =>
            injection he' with eα eτ
            subst eα
            subst eτ
            subst he
            exact .shrLoanRight rfl rfl
              (ihInner.2 _ hΓ (Nat.lt_succ_self _) hr)
        | mutLoanDeadLeft he he' hdead hs' =>
            subst he
            subst he'
            refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs')
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | shrLoanDeadLeft he he' hdead hs' =>
            subst he
            subst he'
            refine .shrLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs')
            simp only [Value.shrLoan.sizeOf_spec] at hsz
            omega
        | mutBorrowDeadRight he' _ _ _ _ =>
            exact nomatch he'
        | mutBorrow _ he' _ _ _ | shrBorrow _ he' _ _ | mutLoan _ he' _ _
          | tuple _ he' _ _ | bot _ he' _ _ | shrBorrowDeadRight he' _ _ _ =>
            exact nomatch he'
        | mutLoanRight _ he' _ _ | mutLoanSame _ he' _ | box _ he' _ =>
            exact nomatch he'
        | adt _ he' _ _ _ _ =>
            exact nomatch he'
        | cons _ he' _ _ _ =>
            exact nomatch he'
        | consAdt _ he' _ _ _ _ _ | adtStruct _ he' _ _ _ _ _ =>
            exact nomatch he'

#print axioms forgettable_mutLoan_inv
#print axioms forgettable_shrLoan_inv

end TransPortCasesThird
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.TransPortCasesThird.bundle_refl
#print axioms BorrowCheck.BC.TransPortCasesThird.bundle_shrBorrow
#print axioms BorrowCheck.BC.TransPortCasesThird.bundle_mutLoan
#print axioms BorrowCheck.BC.TransPortCasesThird.bundle_shrLoan
end Audit
