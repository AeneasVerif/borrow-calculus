import BorrowCheck.BC.Proofs.Transitivity.Scratch.TransPortInfra
import BorrowCheck.BC.Proofs.Transitivity.Step.Fields

namespace BorrowCheck.BC
namespace TransPortCasesBoth

open TransPortInfra

#print axioms Subtype.mono

theorem bundle_box
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ τ τ' : Value}
    (he₀ : v₀ = .box τ) (he₁ : v₁ = .box τ')
    (h : Subtype D Δ Γ τ τ')
    (ih : Bundle D Δ Γ τ τ')
    (ihForget : ∀ {Γ' : LftCtx} {inside : Bool}, Ctx.Le Γ Γ' →
      Forgettable D Δ Γ' inside τ' → Forgettable D Δ Γ' inside τ)
    (hD : D.WellFormed) (hwf : v₀.WellFormed D Δ) :
    Bundle D Δ Γ v₀ v₁ := by
  subst v₀
  subst v₁
  have hbase : Subtype D Δ Γ (.box τ) (.box τ') := .box rfl rfl h
  refine ⟨?_, ?_⟩
  case refine_1 =>
    intro n
    induction n with
    | zero =>
        intro Γ' z hΓ hsz g
        exact absurd hsz (Nat.not_lt_zero _)
    | succ n ihn =>
        intro Γ' z hΓ hsz g
        cases g with
        | refl he =>
            subst he
            exact hbase.mono hΓ
        | box he he' hs' =>
            injection he with eτ
            subst eτ
            subst he'
            exact .box rfl rfl (ih.1 _ hΓ (Nat.lt_succ_self _) hs')
        | bot he he' hf hc =>
            subst he
            subst he'
            exact .bot rfl rfl
              (.box rfl (ihForget hΓ (Forgettable.box_inv hf)))
              (Compat.trans hc (Compat.symm ((hbase.mono hΓ).toCompat hD hwf)))
        | mutBorrowDeadRight he' hdead hf hpc hc =>
            subst he'
            exact .mutBorrowDeadRight rfl hdead
              (.box rfl (ihForget hΓ (Forgettable.box_inv hf))) hpc
              (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hc)
        | shrBorrowDeadRight he' hdead hf hc =>
            subst he'
            exact .shrBorrowDeadRight rfl hdead
              (.box rfl (ihForget hΓ (Forgettable.box_inv hf)))
              (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hc)
        | mutLoanRight he he' hr hf =>
            subst he
            subst he'
            refine .mutLoanRight rfl rfl
              (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr)
              (.box rfl (ihForget hΓ (Forgettable.box_inv hf)))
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
        | mutBorrow he he' hlft hp hc =>
            exact nomatch he
        | shrBorrow he he' hlft hs =>
            exact nomatch he
        | mutLoan he he' hlft hs =>
            exact nomatch he
        | shrLoan he he' hlft hs =>
            exact nomatch he
        | tuple he he' hlen hsub =>
            exact nomatch he
        | mutLoanDeadLeft he he' hdead hs =>
            exact nomatch he
        | shrLoanDeadLeft he he' hdead hs =>
            exact nomatch he
        | adt he he' hlenα hα hlenτ hτ =>
            exact nomatch he
        | cons he he' hadt hlen hsub =>
            exact nomatch he
        | consAdt he he' hadt hlenα hα hlenτ hτ =>
            exact nomatch he
        | adtStruct he he' hadt hlenα hα hlenτ hτ =>
            exact nomatch he
  case refine_2 =>
    intro n
    induction n with
    | zero =>
        intro Γ' w hΓ hsz g
        exact absurd hsz (Nat.not_lt_zero _)
    | succ n ihn =>
        intro Γ' w hΓ hsz g
        cases g with
        | refl he =>
            subst he
            exact hbase.mono hΓ
        | box he he' hs' =>
            injection he' with eτ
            subst eτ
            subst he
            exact .box rfl rfl (ih.2 _ hΓ (Nat.lt_succ_self _) hs')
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
        | mutBorrowDeadRight he' hdead hf hpc hc =>
            exact nomatch he'
        | mutBorrow he he' hlft hp hc =>
            exact nomatch he'
        | shrBorrow he he' hlft hs =>
            exact nomatch he'
        | mutLoan he he' hlft hs =>
            exact nomatch he'
        | shrLoan he he' hlft hs =>
            exact nomatch he'
        | tuple he he' hlen hsub =>
            exact nomatch he'
        | bot he he' hf hc =>
            exact nomatch he'
        | shrBorrowDeadRight he' hdead hf hc =>
            exact nomatch he'
        | mutLoanRight he he' hr hf =>
            exact nomatch he'
        | mutLoanSame he he' hr =>
            exact nomatch he'
        | shrLoanRight he he' hr =>
            exact nomatch he'
        | adt he he' hlenα hα hlenτ hτ =>
            exact nomatch he'
        | cons he he' hadt hlen hsub =>
            exact nomatch he'
        | consAdt he he' hadt hlenα hα hlenτ hτ =>
            exact nomatch he'
        | adtStruct he he' hadt hlenα hα hlenτ hτ =>
            exact nomatch he'

theorem bundle_tuple
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    {τs τs' : List Value}
    (he₀ : v₀ = .tuple τs) (he₁ : v₁ = .tuple τs')
    (hlen : τs.length = τs'.length)
    (hsub : ∀ i (hi : i < τs.length), Subtype D Δ Γ τs[i] τs'[i])
    (ih : ∀ i (hi : i < τs.length), Bundle D Δ Γ τs[i] τs'[i])
    (ihForget : ∀ i (hi : i < τs.length) {Γ' : LftCtx} {inside : Bool},
      Ctx.Le Γ Γ' → Forgettable D Δ Γ' inside τs'[i] →
      Forgettable D Δ Γ' inside τs[i])
    (hD : D.WellFormed) (hwf : v₀.WellFormed D Δ) :
    Bundle D Δ Γ v₀ v₁ := by
  subst v₀
  subst v₁
  have hbase : Subtype D Δ Γ (.tuple τs) (.tuple τs') :=
    .tuple rfl rfl hlen hsub
  refine ⟨?_, ?_⟩
  case refine_1 =>
    intro n
    induction n with
    | zero =>
        intro Γ' z hΓ hsz g
        exact absurd hsz (Nat.not_lt_zero _)
    | succ n ihn =>
        intro Γ' z hΓ hsz g
        cases g with
        | refl he =>
            subst he
            exact hbase.mono hΓ
        | tuple he he' hlen' hsub' =>
            injection he with eτ
            subst eτ
            subst he'
            exact .tuple rfl rfl (by omega)
              (fun i hi =>
                (ih i hi).1 _ hΓ (Nat.lt_succ_self _) (hsub' i (by omega)))
        | bot he he' hf hc =>
            subst he
            subst he'
            exact .bot rfl rfl
              (.tuple rfl (fun i hi =>
                ihForget i hi hΓ (Forgettable.tuple_inv hf i (by omega))))
              (Compat.trans hc (Compat.symm ((hbase.mono hΓ).toCompat hD hwf)))
        | mutBorrowDeadRight he' hdead hf hpc hc =>
            subst he'
            exact .mutBorrowDeadRight rfl hdead
              (.tuple rfl (fun i hi =>
                ihForget i hi hΓ (Forgettable.tuple_inv hf i (by omega))))
              hpc (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hc)
        | shrBorrowDeadRight he' hdead hf hc =>
            subst he'
            exact .shrBorrowDeadRight rfl hdead
              (.tuple rfl (fun i hi =>
                ihForget i hi hΓ (Forgettable.tuple_inv hf i (by omega))))
              (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hc)
        | mutLoanRight he he' hr hf =>
            subst he
            subst he'
            refine .mutLoanRight rfl rfl
              (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr)
              (.tuple rfl (fun i hi =>
                ihForget i hi hΓ (Forgettable.tuple_inv hf i (by omega))))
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
        | mutBorrow he he' hlft hp hc =>
            exact nomatch he
        | shrBorrow he he' hlft hs =>
            exact nomatch he
        | mutLoan he he' hlft hs =>
            exact nomatch he
        | shrLoan he he' hlft hs =>
            exact nomatch he
        | box he he' hs =>
            exact nomatch he
        | mutLoanDeadLeft he he' hdead hs =>
            exact nomatch he
        | shrLoanDeadLeft he he' hdead hs =>
            exact nomatch he
        | adt he he' hlenα hα hlenτ hτ =>
            exact nomatch he
        | cons he he' hadt hlen' hs =>
            exact nomatch he
        | consAdt he he' hadt hlenα hα hlenτ hτ =>
            exact nomatch he
        | adtStruct he he' hadt hlenα hα hlenτ hτ =>
            exact nomatch he
  case refine_2 =>
    intro n
    induction n with
    | zero =>
        intro Γ' w hΓ hsz g
        exact absurd hsz (Nat.not_lt_zero _)
    | succ n ihn =>
        intro Γ' w hΓ hsz g
        cases g with
        | refl he =>
            subst he
            exact hbase.mono hΓ
        | tuple he he' hlen' hsub' =>
            injection he' with eτ
            subst eτ
            subst he
            exact .tuple rfl rfl (by omega)
              (fun i hi =>
                (ih i (by omega)).2 _ hΓ (Nat.lt_succ_self _) (hsub' i hi))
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
        | mutBorrowDeadRight he' hdead hf hpc hc =>
            exact nomatch he'
        | mutBorrow he he' hlft hp hc =>
            exact nomatch he'
        | shrBorrow he he' hlft hs =>
            exact nomatch he'
        | mutLoan he he' hlft hs =>
            exact nomatch he'
        | shrLoan he he' hlft hs =>
            exact nomatch he'
        | box he he' hs =>
            exact nomatch he'
        | bot he he' hf hc =>
            exact nomatch he'
        | shrBorrowDeadRight he' hdead hf hc =>
            exact nomatch he'
        | mutLoanRight he he' hr hf =>
            exact nomatch he'
        | mutLoanSame he he' hr =>
            exact nomatch he'
        | shrLoanRight he he' hr =>
            exact nomatch he'
        | adt he he' hlenα hα hlenτ hτ =>
            exact nomatch he'
        | cons he he' hadt hlen' hs =>
            exact nomatch he'
        | consAdt he he' hadt hlenα hα hlenτ hτ =>
            exact nomatch he'
        | adtStruct he he' hadt hlenα hα hlenτ hτ =>
            exact nomatch he'

theorem bundle_mutLoanDeadLeft
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    {α : Option Lifetime} {τ τ' : Value}
    (he₀ : v₀ = .mutLoan α τ) (he₁ : v₁ = τ')
    (hdead : LftDead Γ α) (hs : Subtype D Δ Γ τ τ')
    (ih : Bundle D Δ Γ τ τ') :
    Bundle D Δ Γ v₀ v₁ := by
  subst v₀
  subst v₁
  have hbase : Subtype D Δ Γ (.mutLoan α τ) τ' :=
    .mutLoanDeadLeft rfl rfl hdead hs
  refine ⟨?_, ?_⟩
  case refine_1 =>
    intro n Γ' z hΓ hsz g
    exact .mutLoanDeadLeft rfl rfl (hΓ.lftDead hdead) (ih.1 n hΓ hsz g)
  case refine_2 =>
    intro n
    induction n with
    | zero =>
        intro Γ' w hΓ hsz g
        exact absurd hsz (Nat.not_lt_zero _)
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
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (hΓ.lftDead hdead) hlft')
              (ih.2 _ hΓ (Nat.lt_succ_self _) hs')
        | mutLoanRight he he' hr hforget =>
            injection he' with eα eτ
            subst eα
            subst eτ
            subst he
            exact ih.2 _ hΓ (Nat.lt_succ_self _)
              (hr.mono (Ctx.Le.kill_dead (hΓ.lftDead hdead)))
        | mutLoanSame he he' hr =>
            injection he' with eα eτ
            subst eα
            subst eτ
            subst he
            exact ih.2 _ hΓ (Nat.lt_succ_self _) hr
        | mutLoanDeadLeft he he' hdead' hs' =>
            subst he
            subst he'
            refine .mutLoanDeadLeft rfl rfl hdead' (ihn hΓ ?_ hs')
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | shrLoanDeadLeft he he' hdead' hs' =>
            subst he
            subst he'
            refine .shrLoanDeadLeft rfl rfl hdead' (ihn hΓ ?_ hs')
            simp only [Value.shrLoan.sizeOf_spec] at hsz
            omega
        | mutBorrowDeadRight he' hdead' hforget hpc hc =>
            exact nomatch he'
        | mutBorrow he he' hlft hp hc =>
            exact nomatch he'
        | shrBorrow he he' hlft hs' =>
            exact nomatch he'
        | shrLoan he he' hlft hs' =>
            exact nomatch he'
        | tuple he he' hlen hsub =>
            exact nomatch he'
        | bot he he' hforget hc =>
            exact nomatch he'
        | shrBorrowDeadRight he' hdead' hforget hc =>
            exact nomatch he'
        | shrLoanRight he he' hr =>
            exact nomatch he'
        | box he he' hs' =>
            exact nomatch he'
        | adt he he' hlenα hα hlenτ hτ =>
            exact nomatch he'
        | cons he he' hadt hlen hsub =>
            exact nomatch he'
        | consAdt he he' hadt hlenα hα hlenτ hτ =>
            exact nomatch he'
        | adtStruct he he' hadt hlenα hα hlenτ hτ =>
            exact nomatch he'

theorem bundle_shrLoanDeadLeft
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    {α : Option Lifetime} {τ τ' : Value}
    (he₀ : v₀ = .shrLoan α τ) (he₁ : v₁ = τ')
    (hdead : LftDead Γ α) (hs : Subtype D Δ Γ τ τ')
    (ih : Bundle D Δ Γ τ τ') :
    Bundle D Δ Γ v₀ v₁ := by
  subst v₀
  subst v₁
  have hbase : Subtype D Δ Γ (.shrLoan α τ) τ' :=
    .shrLoanDeadLeft rfl rfl hdead hs
  refine ⟨?_, ?_⟩
  case refine_1 =>
    intro n Γ' z hΓ hsz g
    exact .shrLoanDeadLeft rfl rfl (hΓ.lftDead hdead) (ih.1 n hΓ hsz g)
  case refine_2 =>
    intro n
    induction n with
    | zero =>
        intro Γ' w hΓ hsz g
        exact absurd hsz (Nat.not_lt_zero _)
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
            exact .shrLoanDeadLeft rfl rfl
              (LftDead.leDead (hΓ.lftDead hdead) hlft')
              (ih.2 _ hΓ (Nat.lt_succ_self _) hs')
        | shrLoanRight he he' hr =>
            injection he' with eα eτ
            subst eα
            subst eτ
            subst he
            exact ih.2 _ hΓ (Nat.lt_succ_self _) hr
        | mutLoanDeadLeft he he' hdead' hs' =>
            subst he
            subst he'
            refine .mutLoanDeadLeft rfl rfl hdead' (ihn hΓ ?_ hs')
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | shrLoanDeadLeft he he' hdead' hs' =>
            subst he
            subst he'
            refine .shrLoanDeadLeft rfl rfl hdead' (ihn hΓ ?_ hs')
            simp only [Value.shrLoan.sizeOf_spec] at hsz
            omega
        | mutBorrowDeadRight he' hdead' hforget hpc hc =>
            exact nomatch he'
        | mutBorrow he he' hlft hp hc =>
            exact nomatch he'
        | shrBorrow he he' hlft hs' =>
            exact nomatch he'
        | mutLoan he he' hlft hs' =>
            exact nomatch he'
        | tuple he he' hlen hsub =>
            exact nomatch he'
        | bot he he' hforget hc =>
            exact nomatch he'
        | shrBorrowDeadRight he' hdead' hforget hc =>
            exact nomatch he'
        | mutLoanRight he he' hr hforget =>
            exact nomatch he'
        | mutLoanSame he he' hr =>
            exact nomatch he'
        | box he he' hs' =>
            exact nomatch he'
        | adt he he' hlenα hα hlenτ hτ =>
            exact nomatch he'
        | cons he he' hadt hlen hsub =>
            exact nomatch he'
        | consAdt he he' hadt hlenα hα hlenτ hτ =>
            exact nomatch he'
        | adtStruct he he' hadt hlenα hα hlenτ hτ =>
            exact nomatch he'

end TransPortCasesBoth
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.TransPortCasesBoth.bundle_box
#print axioms BorrowCheck.BC.TransPortCasesBoth.bundle_tuple
#print axioms BorrowCheck.BC.TransPortCasesBoth.bundle_mutLoanDeadLeft
#print axioms BorrowCheck.BC.TransPortCasesBoth.bundle_shrLoanDeadLeft
end Audit
