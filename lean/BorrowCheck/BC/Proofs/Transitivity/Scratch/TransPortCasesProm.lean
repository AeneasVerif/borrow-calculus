import BorrowCheck.BC.Proofs.Transitivity.Scratch.TransPortInfra

/-! # Signature-independent transitivity helpers — laneProm cases

Each helper takes recursive child compositions, same-parent fuel calls, and
backward forgettability explicitly.  No helper invokes a recursive definition.
-/

namespace BorrowCheck.BC
namespace TransPortCasesProm

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

open TransPortInfra

#print axioms BorrowCheck.BC.Subtype.mono
#print axioms BorrowCheck.BC.Subtype.toCompat

/-! ## `mutLoanSame` -/

theorem compose_mutLoanSame_left
    (hD : D.WellFormed) {x τ' : Value} {α : Option Lifetime}
    (hwf : x.WellFormed D Δ) (hs : Subtype D Δ Γ x τ')
    (ihInner : ∀ {Γ' : LftCtx} {z : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' τ' z → Subtype D Δ Γ' x z)
    {fuel : Nat}
    (ihOuter : ∀ {Γ' : LftCtx} {z : Value}, Ctx.Le Γ Γ' →
      sizeOf z < fuel → Subtype D Δ Γ' (.mutLoan α τ') z →
      Subtype D Δ Γ' x z)
    (ihForget : ∀ {Γ' : LftCtx} {inside : Bool}, Ctx.Le Γ Γ' →
      Forgettable D Δ Γ' inside (.mutLoan α τ') →
      Forgettable D Δ Γ' inside x)
    {Γ' : LftCtx} {z : Value} (hΓ : Ctx.Le Γ Γ')
    (hsz : sizeOf z < fuel + 1)
    (g : Subtype D Δ Γ' (.mutLoan α τ') z) :
    Subtype D Δ Γ' x z := by
  have hbase : Subtype D Δ Γ x (.mutLoan α τ') :=
    .mutLoanSame rfl rfl hs
  cases g with
  | refl he =>
      subst he
      exact hbase.mono hΓ
  | mutLoan he he' hle hs' =>
      injection he with eα eτ
      subst eα
      subst eτ
      subst he'
      exact .mutLoanSame rfl rfl (ihInner hΓ hs')
  | mutLoanDeadLeft he he' hdead hs' =>
      injection he with eα eτ
      subst eα
      subst eτ
      subst he'
      exact ihInner hΓ hs'
  | bot he he' hf hc =>
      subst he
      subst he'
      exact .bot rfl rfl (ihForget hΓ hf)
        (Compat.trans hc ((hbase.mono hΓ).toCompat hD hwf).symm)
  | mutBorrowDeadRight he' hdead hf hpc hc =>
      subst he'
      exact .mutBorrowDeadRight rfl hdead (ihForget hΓ hf) hpc
        (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hc)
  | shrBorrowDeadRight he' hdead hf hc =>
      subst he'
      exact .shrBorrowDeadRight rfl hdead (ihForget hΓ hf)
        (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hc)
  | mutLoanRight he he' hr hf =>
      subst he
      subst he'
      exact .mutLoanRight rfl rfl
        (ihOuter (hΓ.trans (Ctx.Le.kill_self Γ' _)) (by
          simp only [Value.mutLoan.sizeOf_spec] at hsz
          omega) hr)
        (ihForget hΓ hf)
  | mutLoanSame he he' hr =>
      subst he
      subst he'
      exact .mutLoanSame rfl rfl (ihOuter hΓ (by
        simp only [Value.mutLoan.sizeOf_spec] at hsz
        omega) hr)
  | shrLoanRight he he' hr =>
      subst he
      subst he'
      exact .shrLoanRight rfl rfl (ihOuter hΓ (by
        simp only [Value.shrLoan.sizeOf_spec] at hsz
        omega) hr)
  | mutBorrow he _ _ _ _ => exact nomatch he
  | shrBorrow he _ _ _ => exact nomatch he
  | shrLoan he _ _ _ => exact nomatch he
  | tuple he _ _ _ => exact nomatch he
  | shrLoanDeadLeft he _ _ _ => exact nomatch he
  | box he _ _ => exact nomatch he
  | adt he _ _ _ _ _ => exact nomatch he
  | cons he _ _ _ _ => exact nomatch he
  | consAdt he _ _ _ _ _ _ => exact nomatch he
  | adtStruct he _ _ _ _ _ _ => exact nomatch he

theorem compose_mutLoanSame_right
    {w τ' : Value} {α : Option Lifetime}
    (ihInner : Subtype D Δ Γ w τ') :
    Subtype D Δ Γ w (.mutLoan α τ') :=
  .mutLoanSame rfl rfl ihInner

/-! ## `shrLoanRight` -/

theorem compose_shrLoanRight_left
    (hD : D.WellFormed) {x τ' : Value} {α : Option Lifetime}
    (hwf : x.WellFormed D Δ) (hs : Subtype D Δ Γ x τ')
    (ihInner : ∀ {Γ' : LftCtx} {z : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' τ' z → Subtype D Δ Γ' x z)
    {fuel : Nat}
    (ihOuter : ∀ {Γ' : LftCtx} {z : Value}, Ctx.Le Γ Γ' →
      sizeOf z < fuel → Subtype D Δ Γ' (.shrLoan α τ') z →
      Subtype D Δ Γ' x z)
    (ihForget : ∀ {Γ' : LftCtx} {inside : Bool}, Ctx.Le Γ Γ' →
      Forgettable D Δ Γ' inside (.shrLoan α τ') →
      Forgettable D Δ Γ' inside x)
    {Γ' : LftCtx} {z : Value} (hΓ : Ctx.Le Γ Γ')
    (hsz : sizeOf z < fuel + 1)
    (g : Subtype D Δ Γ' (.shrLoan α τ') z) :
    Subtype D Δ Γ' x z := by
  have hbase : Subtype D Δ Γ x (.shrLoan α τ') :=
    .shrLoanRight rfl rfl hs
  cases g with
  | refl he =>
      subst he
      exact hbase.mono hΓ
  | shrLoan he he' hle hs' =>
      injection he with eα eτ
      subst eα
      subst eτ
      subst he'
      exact .shrLoanRight rfl rfl (ihInner hΓ hs')
  | shrLoanDeadLeft he he' hdead hs' =>
      injection he with eα eτ
      subst eα
      subst eτ
      subst he'
      exact ihInner hΓ hs'
  | bot he he' hf hc =>
      subst he
      subst he'
      exact .bot rfl rfl (ihForget hΓ hf)
        (Compat.trans hc ((hbase.mono hΓ).toCompat hD hwf).symm)
  | mutBorrowDeadRight he' hdead hf hpc hc =>
      subst he'
      exact .mutBorrowDeadRight rfl hdead (ihForget hΓ hf) hpc
        (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hc)
  | shrBorrowDeadRight he' hdead hf hc =>
      subst he'
      exact .shrBorrowDeadRight rfl hdead (ihForget hΓ hf)
        (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hc)
  | mutLoanRight he he' hr hf =>
      subst he
      subst he'
      exact .mutLoanRight rfl rfl
        (ihOuter (hΓ.trans (Ctx.Le.kill_self Γ' _)) (by
          simp only [Value.mutLoan.sizeOf_spec] at hsz
          omega) hr)
        (ihForget hΓ hf)
  | mutLoanSame he he' hr =>
      subst he
      subst he'
      exact .mutLoanSame rfl rfl (ihOuter hΓ (by
        simp only [Value.mutLoan.sizeOf_spec] at hsz
        omega) hr)
  | shrLoanRight he he' hr =>
      subst he
      subst he'
      exact .shrLoanRight rfl rfl (ihOuter hΓ (by
        simp only [Value.shrLoan.sizeOf_spec] at hsz
        omega) hr)
  | mutBorrow he _ _ _ _ => exact nomatch he
  | shrBorrow he _ _ _ => exact nomatch he
  | mutLoan he _ _ _ => exact nomatch he
  | tuple he _ _ _ => exact nomatch he
  | mutLoanDeadLeft he _ _ _ => exact nomatch he
  | box he _ _ => exact nomatch he
  | adt he _ _ _ _ _ => exact nomatch he
  | cons he _ _ _ _ => exact nomatch he
  | consAdt he _ _ _ _ _ _ => exact nomatch he
  | adtStruct he _ _ _ _ _ _ => exact nomatch he

theorem compose_shrLoanRight_right
    {w τ' : Value} {α : Option Lifetime}
    (ihInner : Subtype D Δ Γ w τ') :
    Subtype D Δ Γ w (.shrLoan α τ') :=
  .shrLoanRight rfl rfl ihInner

/-! ## `cons` -/

theorem compose_cons_left
    (hD : D.WellFormed) {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' υs υs' : List Value}
    (hwf : (Value.cons T n αs τs υs).WellFormed D Δ)
    (hadt : Subtype D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hlenυ : υs.length = υs'.length)
    (hυ : ∀ k (hk : k < υs.length), Subtype D Δ Γ υs[k] υs'[k])
    (ihAdt : ∀ {Γ' : LftCtx} {z : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' (.adt T αs' τs') z →
      Subtype D Δ Γ' (.adt T αs τs) z)
    (ihField : ∀ k (hk : k < υs.length) {Γ' : LftCtx} {z : Value},
      Ctx.Le Γ Γ' → Subtype D Δ Γ' υs'[k] z →
      Subtype D Δ Γ' υs[k] z)
    {fuel : Nat}
    (ihOuter : ∀ {Γ' : LftCtx} {z : Value}, Ctx.Le Γ Γ' →
      sizeOf z < fuel → Subtype D Δ Γ' (.cons T n αs' τs' υs') z →
      Subtype D Δ Γ' (.cons T n αs τs υs) z)
    (ihForget : ∀ {Γ' : LftCtx} {inside : Bool}, Ctx.Le Γ Γ' →
      Forgettable D Δ Γ' inside (.cons T n αs' τs' υs') →
      Forgettable D Δ Γ' inside (.cons T n αs τs υs))
    {Γ' : LftCtx} {z : Value} (hΓ : Ctx.Le Γ Γ')
    (hsz : sizeOf z < fuel + 1)
    (g : Subtype D Δ Γ' (.cons T n αs' τs' υs') z) :
    Subtype D Δ Γ' (.cons T n αs τs υs) z := by
  have hbase : Subtype D Δ Γ
      (.cons T n αs τs υs) (.cons T n αs' τs' υs') :=
    .cons rfl rfl hadt hlenυ hυ
  cases g with
  | refl he =>
      subst he
      exact hbase.mono hΓ
  | cons he he' hadt' hlenυ' hυ' =>
      injection he with eT en eαs eτs eυs
      subst eT
      subst en
      subst eαs
      subst eτs
      subst eυs
      subst he'
      exact .cons rfl rfl (ihAdt hΓ hadt') (by omega)
        (fun k hk => ihField k hk hΓ (hυ' k (by omega)))
  | consAdt he he' hadt' hm hfields hlenυ' hυ' =>
      injection he with eT en eαs eτs eυs
      subst eT
      subst en
      subst eαs
      subst eτs
      subst eυs
      subst he'
      exact .consAdt rfl rfl (ihAdt hΓ hadt') hm hfields (by omega)
        (fun k hk => ihField k hk hΓ (hυ' k (by omega)))
  | bot he he' hf hc =>
      subst he
      subst he'
      exact .bot rfl rfl (ihForget hΓ hf)
        (Compat.trans hc ((hbase.mono hΓ).toCompat hD hwf).symm)
  | mutBorrowDeadRight he' hdead hf hpc hc =>
      subst he'
      exact .mutBorrowDeadRight rfl hdead (ihForget hΓ hf) hpc
        (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hc)
  | shrBorrowDeadRight he' hdead hf hc =>
      subst he'
      exact .shrBorrowDeadRight rfl hdead (ihForget hΓ hf)
        (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hc)
  | mutLoanRight he he' hr hf =>
      subst he
      subst he'
      exact .mutLoanRight rfl rfl
        (ihOuter (hΓ.trans (Ctx.Le.kill_self Γ' _)) (by
          simp only [Value.mutLoan.sizeOf_spec] at hsz
          omega) hr)
        (ihForget hΓ hf)
  | mutLoanSame he he' hr =>
      subst he
      subst he'
      exact .mutLoanSame rfl rfl (ihOuter hΓ (by
        simp only [Value.mutLoan.sizeOf_spec] at hsz
        omega) hr)
  | shrLoanRight he he' hr =>
      subst he
      subst he'
      exact .shrLoanRight rfl rfl (ihOuter hΓ (by
        simp only [Value.shrLoan.sizeOf_spec] at hsz
        omega) hr)
  | mutBorrow he _ _ _ _ => exact nomatch he
  | shrBorrow he _ _ _ => exact nomatch he
  | mutLoan he _ _ _ => exact nomatch he
  | shrLoan he _ _ _ => exact nomatch he
  | tuple he _ _ _ => exact nomatch he
  | mutLoanDeadLeft he _ _ _ => exact nomatch he
  | shrLoanDeadLeft he _ _ _ => exact nomatch he
  | box he _ _ => exact nomatch he
  | adt he _ _ _ _ _ => exact nomatch he
  | adtStruct he _ _ _ _ _ _ => exact nomatch he

theorem compose_cons_right
    {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' υs υs' : List Value}
    (hadt : Subtype D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hlenυ : υs.length = υs'.length)
    (hυ : ∀ k (hk : k < υs.length), Subtype D Δ Γ υs[k] υs'[k])
    (ihAdt : ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' w (.adt T αs τs) →
      Subtype D Δ Γ' w (.adt T αs' τs'))
    (ihField : ∀ k (hk : k < υs.length) {Γ' : LftCtx} {w : Value},
      Ctx.Le Γ Γ' → Subtype D Δ Γ' w υs[k] →
      Subtype D Δ Γ' w υs'[k])
    {fuel : Nat}
    (ihOuter : ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      sizeOf w < fuel → Subtype D Δ Γ' w (.cons T n αs τs υs) →
      Subtype D Δ Γ' w (.cons T n αs' τs' υs'))
    {Γ' : LftCtx} {w : Value} (hΓ : Ctx.Le Γ Γ')
    (hsz : sizeOf w < fuel + 1)
    (g : Subtype D Δ Γ' w (.cons T n αs τs υs)) :
    Subtype D Δ Γ' w (.cons T n αs' τs' υs') := by
  cases g with
  | refl he =>
      subst he
      exact (Subtype.cons rfl rfl hadt hlenυ hυ).mono hΓ
  | cons he he' hadt' hlenυ' hυ' =>
      injection he' with eT en eαs eτs eυs
      subst eT
      subst en
      subst eαs
      subst eτs
      subst eυs
      subst he
      exact .cons rfl rfl (ihAdt hΓ hadt') (by omega)
        (fun k hk => ihField k (by omega) hΓ (hυ' k hk))
  | adtStruct he he' hone hadt' hfields hlenυ' hυ' =>
      injection he' with eT en eαs eτs eυs
      subst eT
      subst en
      subst eαs
      subst eτs
      subst eυs
      subst he
      exact .adtStruct rfl rfl hone (ihAdt hΓ hadt') hfields (by omega)
        (fun k hk => ihField k (by omega) hΓ (hυ' k hk))
  | mutLoanDeadLeft he he' hdead hs' =>
      subst he
      subst he'
      exact .mutLoanDeadLeft rfl rfl hdead (ihOuter hΓ (by
        simp only [Value.mutLoan.sizeOf_spec] at hsz
        omega) hs')
  | shrLoanDeadLeft he he' hdead hs' =>
      subst he
      subst he'
      exact .shrLoanDeadLeft rfl rfl hdead (ihOuter hΓ (by
        simp only [Value.shrLoan.sizeOf_spec] at hsz
        omega) hs')
  | mutBorrowDeadRight he' _ _ _ _ => exact nomatch he'
  | mutBorrow _ he' _ _ _ => exact nomatch he'
  | shrBorrow _ he' _ _ => exact nomatch he'
  | mutLoan _ he' _ _ => exact nomatch he'
  | shrLoan _ he' _ _ => exact nomatch he'
  | tuple _ he' _ _ => exact nomatch he'
  | bot _ he' _ _ => exact nomatch he'
  | shrBorrowDeadRight he' _ _ _ => exact nomatch he'
  | mutLoanRight _ he' _ _ => exact nomatch he'
  | mutLoanSame _ he' _ => exact nomatch he'
  | shrLoanRight _ he' _ => exact nomatch he'
  | box _ he' _ => exact nomatch he'
  | adt _ he' _ _ _ _ => exact nomatch he'
  | consAdt _ he' _ _ _ _ _ => exact nomatch he'

/-! ## Complete per-constructor bundles -/

theorem bundle_mutLoanSame
    (hD : D.WellFormed) {x τ' : Value} {α : Option Lifetime}
    (hwf : x.WellFormed D Δ) (hs : Subtype D Δ Γ x τ')
    (ih : Bundle D Δ Γ x τ')
    (hforget : ∀ {Γ' : LftCtx} {inside : Bool}, Ctx.Le Γ Γ' →
      Forgettable D Δ Γ' inside (.mutLoan α τ') →
      Forgettable D Δ Γ' inside x) :
    Bundle D Δ Γ x (.mutLoan α τ') := by
  refine ⟨?_, ?_⟩
  · intro n
    induction n with
    | zero =>
        intro Γ' z hΓ hsz g
        exact absurd hsz (Nat.not_lt_zero _)
    | succ n ihn =>
        intro Γ' z hΓ hsz g
        exact compose_mutLoanSame_left hD hwf hs
          (fun hΓ' h => ih.1 (sizeOf _ + 1) hΓ' (Nat.lt_succ_self _) h)
          ihn hforget hΓ hsz g
  · intro n Γ' w hΓ hsz g
    exact compose_mutLoanSame_right (ih.2 n hΓ hsz g)

theorem bundle_shrLoanRight
    (hD : D.WellFormed) {x τ' : Value} {α : Option Lifetime}
    (hwf : x.WellFormed D Δ) (hs : Subtype D Δ Γ x τ')
    (ih : Bundle D Δ Γ x τ')
    (hforget : ∀ {Γ' : LftCtx} {inside : Bool}, Ctx.Le Γ Γ' →
      Forgettable D Δ Γ' inside (.shrLoan α τ') →
      Forgettable D Δ Γ' inside x) :
    Bundle D Δ Γ x (.shrLoan α τ') := by
  refine ⟨?_, ?_⟩
  · intro n
    induction n with
    | zero =>
        intro Γ' z hΓ hsz g
        exact absurd hsz (Nat.not_lt_zero _)
    | succ n ihn =>
        intro Γ' z hΓ hsz g
        exact compose_shrLoanRight_left hD hwf hs
          (fun hΓ' h => ih.1 (sizeOf _ + 1) hΓ' (Nat.lt_succ_self _) h)
          ihn hforget hΓ hsz g
  · intro n Γ' w hΓ hsz g
    exact compose_shrLoanRight_right (ih.2 n hΓ hsz g)

theorem bundle_cons
    (hD : D.WellFormed) {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' υs υs' : List Value}
    (hwf : (Value.cons T n αs τs υs).WellFormed D Δ)
    (hadt : Subtype D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hlenυ : υs.length = υs'.length)
    (hυ : ∀ k (hk : k < υs.length), Subtype D Δ Γ υs[k] υs'[k])
    (ihAdt : Bundle D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (ihField : ∀ k (hk : k < υs.length), Bundle D Δ Γ υs[k] υs'[k])
    (hforget : ∀ {Γ' : LftCtx} {inside : Bool}, Ctx.Le Γ Γ' →
      Forgettable D Δ Γ' inside (.cons T n αs' τs' υs') →
      Forgettable D Δ Γ' inside (.cons T n αs τs υs)) :
    Bundle D Δ Γ (.cons T n αs τs υs) (.cons T n αs' τs' υs') := by
  refine ⟨?_, ?_⟩
  · intro fuel
    induction fuel with
    | zero =>
        intro Γ' z hΓ hsz g
        exact absurd hsz (Nat.not_lt_zero _)
    | succ fuel ihfuel =>
        intro Γ' z hΓ hsz g
        exact compose_cons_left hD hwf hadt hlenυ hυ
          (fun hΓ' h => ihAdt.1 (sizeOf _ + 1) hΓ' (Nat.lt_succ_self _) h)
          (fun k hk {Γ'} {z} hΓ' h =>
            (ihField k hk).1 (sizeOf z + 1) hΓ' (Nat.lt_succ_self _) h)
          ihfuel hforget hΓ hsz g
  · intro fuel
    induction fuel with
    | zero =>
        intro Γ' w hΓ hsz g
        exact absurd hsz (Nat.not_lt_zero _)
    | succ fuel ihfuel =>
        intro Γ' w hΓ hsz g
        exact compose_cons_right hadt hlenυ hυ
          (fun hΓ' h => ihAdt.2 (sizeOf _ + 1) hΓ' (Nat.lt_succ_self _) h)
          (fun k hk {Γ'} {w} hΓ' h =>
            (ihField k hk).2 (sizeOf w + 1) hΓ' (Nat.lt_succ_self _) h)
          ihfuel hΓ hsz g

end TransPortCasesProm
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.TransPortCasesProm.compose_mutLoanSame_left
#print axioms BorrowCheck.BC.TransPortCasesProm.compose_mutLoanSame_right
#print axioms BorrowCheck.BC.TransPortCasesProm.compose_shrLoanRight_left
#print axioms BorrowCheck.BC.TransPortCasesProm.compose_shrLoanRight_right
#print axioms BorrowCheck.BC.TransPortCasesProm.compose_cons_left
#print axioms BorrowCheck.BC.TransPortCasesProm.compose_cons_right
#print axioms BorrowCheck.BC.TransPortCasesProm.bundle_mutLoanSame
#print axioms BorrowCheck.BC.TransPortCasesProm.bundle_shrLoanRight
#print axioms BorrowCheck.BC.TransPortCasesProm.bundle_cons
end Audit
