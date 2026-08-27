import BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetBackLemmaRows

/-! # FAMILY A — the eight missing `Bundle` (`motive_1`, first component) cases

`TransPortCases{Both,Prom,Third}` already prove eleven of `Subtype`'s nineteen
`bundle_*` cases.  The missing eight are `mutBorrow`, `bot`, `mutBorrowDeadRight`,
`shrBorrowDeadRight`, `mutLoanRight`, `adt`, `consAdt`, `adtStruct`.

Every case takes the rule's own premises, `Bundle` at each subtyping premise, and
`BundleElim.ForgetBack` where the partner's rule asks for forgettability of the
source.  ⛔ Nothing consumes `Subtype.trans`, `Forgettable.of_subtype`,
`Forgettable.ofSubtypeT`, `ComposeRec.ofFuel` or `Subtype.forgettable_left`.
-/

namespace BorrowCheck.BC
namespace BundleCasesRest

open TransPortInfra BundleElim

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- **`Subtype-MutableBorrow`, family A.**

    ⭐ The two `Bundle` IHs are consumed at **all four** projections, one pair per
    half: `.1` uses `ihp.2` (contravariant promise) and `ihc.1` (covariant
    current); `.2` uses `ihp.1` and `ihc.2`.  ⭐⭐ `BundleMutBorrow.mutBorrow_structural_step`
    is exactly the `.1`/`mutBorrow` branch below, and it goes through unchanged.

    The `ForgetBack` of the rule's own conclusion — needed by the partner's
    `bot` and the two dead-right borrows — is **not assumed**: it is built here
    from `ForgetBackCases.fb_mutBorrow`, i.e. from the same three IHs. -/
theorem bundle_mutBorrow (hD : D.WellFormed) {v₀ v₁ : Value}
    {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (he₀ : v₀ = .mutBorrow α τ_p τ_c) (he₁ : v₁ = .mutBorrow β τ'_p τ'_c)
    (hlft : LftGe Γ α β)
    (hp : Subtype D Δ Γ τ'_p τ_p) (hc : Subtype D Δ Γ τ_c τ'_c)
    (ihp : Bundle D Δ Γ τ'_p τ_p) (ihc : Bundle D Δ Γ τ_c τ'_c)
    (ihcForget : ForgetBack D Δ Γ τ_c τ'_c)
    (hwf : v₀.WellFormed D Δ) : Bundle D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  have hbase : Subtype D Δ Γ (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) :=
    .mutBorrow rfl rfl hlft hp hc
  have ihForget : ForgetBack D Δ Γ (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) :=
    ForgetBackCases.fb_mutBorrow rfl rfl hlft ihp ihc ihcForget
  obtain ⟨hpc₀, hwfp, hwfc⟩ := Value.WellFormed.mutBorrow_iff.mp hwf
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
        | mutBorrow he he' hlft' hp' hc' =>
            injection he with eβ ep ec
            subst eβ
            subst ep
            subst ec
            subst he'
            exact .mutBorrow rfl rfl (LftLe.trans hlft' (hΓ.lftLe hlft))
              (ihp.2 _ hΓ (Nat.lt_succ_self _) hp')
              (ihc.1 _ hΓ (Nat.lt_succ_self _) hc')
        | bot he he' hf hcompat =>
            subst he
            subst he'
            exact .bot rfl rfl (ihForget hΓ hf)
              (Compat.trans hcompat
                (Compat.symm ((hbase.mono hΓ).toCompat hD hwf)))
        | mutBorrowDeadRight he' hdead hf hpc hcompat =>
            subst he'
            exact .mutBorrowDeadRight rfl hdead (ihForget hΓ hf) hpc
              (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hcompat)
        | shrBorrowDeadRight he' hdead hf hcompat =>
            subst he'
            exact .shrBorrowDeadRight rfl hdead (ihForget hΓ hf)
              (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hcompat)
        | mutLoanRight he he' hr hf =>
            subst he
            subst he'
            refine .mutLoanRight rfl rfl
              (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr) (ihForget hΓ hf)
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
        | shrBorrow he he' hlft' hs => exact nomatch he
        | mutLoan he he' hlft' hs => exact nomatch he
        | shrLoan he he' hlft' hs => exact nomatch he
        | box he he' hs => exact nomatch he
        | tuple he he' hlen hsub => exact nomatch he
        | mutLoanDeadLeft he he' hdead hs => exact nomatch he
        | shrLoanDeadLeft he he' hdead hs => exact nomatch he
        | adt he he' hlenα hα hlenτ hτ => exact nomatch he
        | cons he he' hadt hlen hsub => exact nomatch he
        | consAdt he he' hadt hn' hτf hlen hsub => exact nomatch he
        | adtStruct he he' hone hadt hτf hlen hsub => exact nomatch he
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
        | mutBorrow he he' hlft' hp' hc' =>
            injection he' with eα ep ec
            subst eα
            subst ep
            subst ec
            subst he
            exact .mutBorrow rfl rfl (LftLe.trans (hΓ.lftLe hlft) hlft')
              (ihp.1 _ hΓ (Nat.lt_succ_self _) hp')
              (ihc.2 _ hΓ (Nat.lt_succ_self _) hc')
        | mutBorrowDeadRight he' hdead hf hpc hcompat =>
            injection he' with eα ep ec
            subst eα
            subst ep
            subst ec
            refine .mutBorrowDeadRight rfl
              (LftDead.leDead hdead (hΓ.lftLe hlft)) hf ?_
              (Compat.trans hcompat ((hbase.mono hΓ).toCompat hD hwf))
            exact Compat.trans (hp.toCompat_target hD hwfp)
              (Compat.trans hpc (hc.toCompat hD hwfc))
        | mutLoanDeadLeft he he' hdead hs =>
            subst he
            subst he'
            refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs)
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | shrLoanDeadLeft he he' hdead hs =>
            subst he
            subst he'
            refine .shrLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs)
            simp only [Value.shrLoan.sizeOf_spec] at hsz
            omega
        | shrBorrow he he' hlft' hs => exact nomatch he'
        | mutLoan he he' hlft' hs => exact nomatch he'
        | shrLoan he he' hlft' hs => exact nomatch he'
        | box he he' hs => exact nomatch he'
        | tuple he he' hlen hsub => exact nomatch he'
        | bot he he' hf hcompat => exact nomatch he'
        | shrBorrowDeadRight he' hdead hf hcompat => exact nomatch he'
        | mutLoanRight he he' hr hf => exact nomatch he'
        | mutLoanSame he he' hr => exact nomatch he'
        | shrLoanRight he he' hr => exact nomatch he'
        | adt he he' hlenα hα hlenτ hτ => exact nomatch he'
        | cons he he' hadt hlen hsub => exact nomatch he'
        | consAdt he he' hadt hn' hτf hlen hsub => exact nomatch he'
        | adtStruct he he' hone hadt hτf hlen hsub => exact nomatch he'

/-! ## §2 — ⛔ THE FOUR RULES THAT CARRY A `Forgettable` PREMISE ON THEIR **SOURCE**

⭐⭐⭐ **Caveat 2, fired.**  `Subtype-Bot`, `-MutableBorrow-Dead-Right`,
`-SharedBorrow-Dead-Right` and `-MutableLoan-Right` each carry a `Forgettable`
premise **on the source**, and their `SharedSubtype` counterparts **do not**:

```lean
| SharedSubtype.bot : v₀ = τ → v₁ = .bot τ_p → Compat D τ τ_p → …        -- Compat only
| Subtype.bot       : v₀ = τ → v₁ = .bot τ_b →
                      Forgettable D Δ Γ false τ → Compat D τ_b τ → …     -- ⭐ plus Forgettable
```

⇒ in the **compose-right** half (`.2`), where the partner `g : w ≤ x` is arbitrary
and `x` is this rule's own source, the rebuilt rule needs `Forgettable … w`, which
is `Forgettable … x` transported backwards along **`g`** — ⛔ **not along any
sub-derivation of ours**.  No `Bundle`/`ForgetBack` induction hypothesis supplies
it, because it is a fact about the *partner's* derivation.

⇒ the four cases below are **complete modulo exactly one named hypothesis**,
`PartnerForget`.  ⛔ Nothing is weakened: each theorem proves its full `Bundle`,
and the hypothesis is stated, not assumed away. -/

/-- ⛔⛔ **THE ONE MISSING OBJECT.**  Backward forgettability along an **arbitrary**
    partner derivation whose *target* is `x`.

    ⭐ This is `Subtype.forgettable_left` restricted to a single target — and it is
    the **only** thing standing between the four rules below and a `Bundle`.
    ⚠ It is *not* `BundleElim.ForgetBack D Δ Γ w x`: that would be a statement
    about a specific sub-derivation, whereas this quantifies over **every** `w`
    and every derivation reaching `x`. -/
def PartnerForget (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (x : Value) : Prop :=
  ∀ {Γ' : LftCtx} {ins : Bool} {w : Value}, Ctx.Le Γ Γ' →
    Subtype D Δ Γ' w x → Forgettable D Δ Γ' ins x → Forgettable D Δ Γ' ins w

/-- **`Subtype-Bot`, family A.**  ⭐ `.1` is unconditional; ⛔ `.2` is the whole of
    this rule's dependence on `PartnerForget`, and it needs **no fuel and no case
    analysis at all** — one application of `Subtype-Bot` closes it. -/
theorem bundle_bot (hD : D.WellFormed) {v₀ v₁ τ τ_b : Value}
    (he₀ : v₀ = τ) (he₁ : v₁ = .bot τ_b)
    (hfg : Forgettable D Δ Γ false τ) (hcp : Compat D τ_b τ)
    (hpf : PartnerForget D Δ Γ τ)
    (hwf : v₀.WellFormed D Δ) : Bundle D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  have hbase : Subtype D Δ Γ v₀ (.bot τ_b) := .bot rfl rfl hfg hcp
  have ihForget : ForgetBack D Δ Γ v₀ (.bot τ_b) :=
    ForgetBackCases.fb_ofSourceForgettable hfg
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
        | bot he he' hf hcompat =>
            subst he
            subst he'
            exact .bot rfl rfl (ihForget hΓ hf)
              (Compat.trans hcompat
                (Compat.symm ((hbase.mono hΓ).toCompat hD hwf)))
        | mutBorrowDeadRight he' hdead hf hpc hcompat =>
            subst he'
            exact .mutBorrowDeadRight rfl hdead (ihForget hΓ hf) hpc
              (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hcompat)
        | shrBorrowDeadRight he' hdead hf hcompat =>
            subst he'
            exact .shrBorrowDeadRight rfl hdead (ihForget hΓ hf)
              (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hcompat)
        | mutLoanRight he he' hr hf =>
            subst he
            subst he'
            refine .mutLoanRight rfl rfl
              (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr) (ihForget hΓ hf)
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
        | mutBorrow he he' hlft' hp' hc' => exact nomatch he
        | shrBorrow he he' hlft' hs => exact nomatch he
        | mutLoan he he' hlft' hs => exact nomatch he
        | shrLoan he he' hlft' hs => exact nomatch he
        | box he he' hs => exact nomatch he
        | tuple he he' hlen hsub => exact nomatch he
        | mutLoanDeadLeft he he' hdead hs => exact nomatch he
        | shrLoanDeadLeft he he' hdead hs => exact nomatch he
        | adt he he' hlenα hα hlenτ hτ => exact nomatch he
        | cons he he' hadt hlen hsub => exact nomatch he
        | consAdt he he' hadt hn' hτf hlen hsub => exact nomatch he
        | adtStruct he he' hone hadt hτf hlen hsub => exact nomatch he
  case refine_2 =>
    intro n Γ' w hΓ hsz g
    exact .bot rfl rfl (hpf hΓ g (hfg.mono hΓ))
      (Compat.trans hcp (Compat.symm (g.toCompat_target hD hwf)))

/-- **`Subtype-MutableBorrow-Dead-Right`, family A.** -/
theorem bundle_mutBorrowDeadRight (hD : D.WellFormed) {v₀ v₁ : Value}
    {α : Option Lifetime} {τ_p τ_c : Value}
    (he₁ : v₁ = .mutBorrow α τ_p τ_c) (hdead : LftDead Γ α)
    (hfg : Forgettable D Δ Γ false v₀) (hpc : Compat D τ_p τ_c)
    (hcp : Compat D v₀ (.mutBorrow α τ_p τ_c))
    (hpf : PartnerForget D Δ Γ v₀)
    (hwf : v₀.WellFormed D Δ) : Bundle D Δ Γ v₀ v₁ := by
  subst he₁
  have hbase : Subtype D Δ Γ v₀ (.mutBorrow α τ_p τ_c) :=
    .mutBorrowDeadRight rfl hdead hfg hpc hcp
  have ihForget : ForgetBack D Δ Γ v₀ (.mutBorrow α τ_p τ_c) :=
    ForgetBackCases.fb_ofSourceForgettable hfg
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
        | mutBorrow he he' hlft' hp' hc' =>
            injection he with eα ep ec
            subst eα
            subst ep
            subst ec
            subst he'
            obtain ⟨-, hwfp, hwfc⟩ := Value.WellFormed.mutBorrow_iff.mp
              ((hbase.wellFormed_iff hD).mp hwf)
            have hcp₁ := hp'.toCompat_target hD hwfp
            have hcp₂ := hc'.toCompat hD hwfc
            exact .mutBorrowDeadRight rfl
              (LftDead.leDead (hΓ.lftDead hdead) hlft') (hfg.mono hΓ)
              (Compat.trans hcp₁ (Compat.trans hpc hcp₂))
              (Compat.trans hcp
                (Compat.mutBorrow rfl rfl (Compat.symm hcp₁) hcp₂))
        | bot he he' hf hcompat =>
            subst he
            subst he'
            exact .bot rfl rfl (ihForget hΓ hf)
              (Compat.trans hcompat
                (Compat.symm ((hbase.mono hΓ).toCompat hD hwf)))
        | mutBorrowDeadRight he' hdead' hf hpc' hcompat =>
            subst he'
            exact .mutBorrowDeadRight rfl hdead' (ihForget hΓ hf) hpc'
              (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hcompat)
        | shrBorrowDeadRight he' hdead' hf hcompat =>
            subst he'
            exact .shrBorrowDeadRight rfl hdead' (ihForget hΓ hf)
              (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hcompat)
        | mutLoanRight he he' hr hf =>
            subst he
            subst he'
            refine .mutLoanRight rfl rfl
              (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr) (ihForget hΓ hf)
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
        | shrBorrow he he' hlft' hs => exact nomatch he
        | mutLoan he he' hlft' hs => exact nomatch he
        | shrLoan he he' hlft' hs => exact nomatch he
        | box he he' hs => exact nomatch he
        | tuple he he' hlen hsub => exact nomatch he
        | mutLoanDeadLeft he he' hdead' hs => exact nomatch he
        | shrLoanDeadLeft he he' hdead' hs => exact nomatch he
        | adt he he' hlenα hα hlenτ hτ => exact nomatch he
        | cons he he' hadt hlen hsub => exact nomatch he
        | consAdt he he' hadt hn' hτf hlen hsub => exact nomatch he
        | adtStruct he he' hone hadt hτf hlen hsub => exact nomatch he
  case refine_2 =>
    intro n Γ' w hΓ hsz g
    exact .mutBorrowDeadRight rfl (hΓ.lftDead hdead)
      (hpf hΓ g (hfg.mono hΓ)) hpc
      (Compat.trans (g.toCompat_target hD hwf) hcp)

/-- **`Subtype-SharedBorrow-Dead-Right`, family A.** -/
theorem bundle_shrBorrowDeadRight (hD : D.WellFormed) {v₀ v₁ : Value}
    {α : Option Lifetime} {τ : Value}
    (he₁ : v₁ = .shrBorrow α τ) (hdead : LftDead Γ α)
    (hfg : Forgettable D Δ Γ false v₀)
    (hcp : Compat D v₀ (.shrBorrow α τ))
    (hpf : PartnerForget D Δ Γ v₀)
    (hwf : v₀.WellFormed D Δ) : Bundle D Δ Γ v₀ v₁ := by
  subst he₁
  have hbase : Subtype D Δ Γ v₀ (.shrBorrow α τ) :=
    .shrBorrowDeadRight rfl hdead hfg hcp
  have ihForget : ForgetBack D Δ Γ v₀ (.shrBorrow α τ) :=
    ForgetBackCases.fb_ofSourceForgettable hfg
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
        | shrBorrow he he' hlft' hs =>
            injection he with eα eτ
            subst eα
            subst eτ
            subst he'
            have hwfi := Value.WellFormed.shrBorrow_iff.mp
              ((hbase.wellFormed_iff hD).mp hwf)
            exact .shrBorrowDeadRight rfl
              (LftDead.leDead (hΓ.lftDead hdead) hlft') (hfg.mono hΓ)
              (Compat.trans hcp
                (Compat.shrBorrow rfl rfl (hs.toCompat hD hwfi)))
        | bot he he' hf hcompat =>
            subst he
            subst he'
            exact .bot rfl rfl (ihForget hΓ hf)
              (Compat.trans hcompat
                (Compat.symm ((hbase.mono hΓ).toCompat hD hwf)))
        | mutBorrowDeadRight he' hdead' hf hpc' hcompat =>
            subst he'
            exact .mutBorrowDeadRight rfl hdead' (ihForget hΓ hf) hpc'
              (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hcompat)
        | shrBorrowDeadRight he' hdead' hf hcompat =>
            subst he'
            exact .shrBorrowDeadRight rfl hdead' (ihForget hΓ hf)
              (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hcompat)
        | mutLoanRight he he' hr hf =>
            subst he
            subst he'
            refine .mutLoanRight rfl rfl
              (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr) (ihForget hΓ hf)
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
        | mutBorrow he he' hlft' hp' hc' => exact nomatch he
        | mutLoan he he' hlft' hs => exact nomatch he
        | shrLoan he he' hlft' hs => exact nomatch he
        | box he he' hs => exact nomatch he
        | tuple he he' hlen hsub => exact nomatch he
        | mutLoanDeadLeft he he' hdead' hs => exact nomatch he
        | shrLoanDeadLeft he he' hdead' hs => exact nomatch he
        | adt he he' hlenα hα hlenτ hτ => exact nomatch he
        | cons he he' hadt hlen hsub => exact nomatch he
        | consAdt he he' hadt hn' hτf hlen hsub => exact nomatch he
        | adtStruct he he' hone hadt hτf hlen hsub => exact nomatch he
  case refine_2 =>
    intro n Γ' w hΓ hsz g
    exact .shrBorrowDeadRight rfl (hΓ.lftDead hdead)
      (hpf hΓ g (hfg.mono hΓ))
      (Compat.trans (g.toCompat_target hD hwf) hcp)

/-- **`Subtype-MutableLoan-Right`, family A.**  ⭐ The `.1` half is the one the
    handover marked *"mechanical **with fuel**"*, and so it is: three partner
    rules spend the inner `induction n`.  ⛔ `.2` needs `PartnerForget`. -/
theorem bundle_mutLoanRight (hD : D.WellFormed) {v₀ v₁ τ τ' : Value}
    {α : Option Lifetime}
    (he₀ : v₀ = τ) (he₁ : v₁ = .mutLoan α τ')
    (hr : Subtype D Δ (Γ.kill α) τ τ')
    (hfg : Forgettable D Δ Γ true τ)
    (ih : Bundle D Δ (Γ.kill α) τ τ')
    (ihInnerForget : ForgetBack D Δ (Γ.kill α) τ τ')
    (hpf : PartnerForget D Δ Γ τ)
    (hwf : v₀.WellFormed D Δ) : Bundle D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  have hbase : Subtype D Δ Γ v₀ (.mutLoan α τ') := .mutLoanRight rfl rfl hr hfg
  have ihForget : ForgetBack D Δ Γ v₀ (.mutLoan α τ') :=
    ForgetBackCases.fb_mutLoanRight rfl rfl hfg ihInnerForget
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
        | mutLoan he he' hlft' hs =>
            injection he with eα eτ
            subst eα
            subst eτ
            subst he'
            exact .mutLoanRight rfl rfl
              (ih.1 _ ((hΓ.kill α).trans (Ctx.Le.kill_le hlft'))
                (Nat.lt_succ_self _) (hs.mono (Ctx.Le.kill_self Γ' _)))
              (hfg.mono hΓ)
        | mutLoanDeadLeft he he' hdead' hs =>
            injection he with eα eτ
            subst eα
            subst eτ
            subst he'
            exact ih.1 _ ((hΓ.kill α).trans (Ctx.Le.kill_dead hdead'))
              (Nat.lt_succ_self _) hs
        | bot he he' hf hcompat =>
            subst he
            subst he'
            exact .bot rfl rfl (ihForget hΓ hf)
              (Compat.trans hcompat
                (Compat.symm ((hbase.mono hΓ).toCompat hD hwf)))
        | mutBorrowDeadRight he' hdead' hf hpc' hcompat =>
            subst he'
            exact .mutBorrowDeadRight rfl hdead' (ihForget hΓ hf) hpc'
              (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hcompat)
        | shrBorrowDeadRight he' hdead' hf hcompat =>
            subst he'
            exact .shrBorrowDeadRight rfl hdead' (ihForget hΓ hf)
              (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hcompat)
        | mutLoanRight he he' hr' hf =>
            subst he
            subst he'
            refine .mutLoanRight rfl rfl
              (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr') (ihForget hΓ hf)
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | mutLoanSame he he' hr' =>
            subst he
            subst he'
            refine .mutLoanSame rfl rfl (ihn hΓ ?_ hr')
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | shrLoanRight he he' hr' =>
            subst he
            subst he'
            refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr')
            simp only [Value.shrLoan.sizeOf_spec] at hsz
            omega
        | mutBorrow he he' hlft' hp' hc' => exact nomatch he
        | shrBorrow he he' hlft' hs => exact nomatch he
        | shrLoan he he' hlft' hs => exact nomatch he
        | box he he' hs => exact nomatch he
        | tuple he he' hlen hsub => exact nomatch he
        | shrLoanDeadLeft he he' hdead' hs => exact nomatch he
        | adt he he' hlenα hα hlenτ hτ => exact nomatch he
        | cons he he' hadt hlen hsub => exact nomatch he
        | consAdt he he' hadt hn' hτf hlen hsub => exact nomatch he
        | adtStruct he he' hone hadt hτf hlen hsub => exact nomatch he
  case refine_2 =>
    intro n Γ' w hΓ hsz g
    exact .mutLoanRight rfl rfl
      (ih.2 _ (hΓ.kill α) (Nat.lt_succ_self _)
        (g.mono (Ctx.Le.kill_self Γ' α)))
      (hpf hΓ g (hfg.mono hΓ))

end BundleCasesRest
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.BundleCasesRest.bundle_mutBorrow
#print axioms BorrowCheck.BC.BundleCasesRest.bundle_bot
#print axioms BorrowCheck.BC.BundleCasesRest.bundle_mutBorrowDeadRight
#print axioms BorrowCheck.BC.BundleCasesRest.bundle_shrBorrowDeadRight
#print axioms BorrowCheck.BC.BundleCasesRest.bundle_mutLoanRight
end Audit
