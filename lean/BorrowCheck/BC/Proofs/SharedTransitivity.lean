/-
  BorrowCheck.BC.Proofs.SharedTransitivity — transitivity of *shared* subtyping.

  Shared subtyping is a self-contained fragment: none of its rules mentions
  `Subtype` or `Forgettable`, so its transitivity can be proved before the full
  subtyping theory. Keeping it in its own module lets
  `BC.Proofs.SubtypeTransport` use it, which is what supplies the
  `Subtype-SharedBorrow` premise when both endpoints of a derivation move under
  an ADT header substitution.
-/
module

public import BorrowCheck.BC.Proofs.VarianceTransport

@[expose] public section

namespace BorrowCheck.BC

/-- The two `-Dead-Right` rules can follow *any* derivation: their only premises
    are a dead lifetime and a compatibility, and compatibility composes. So they
    are dispatched once, up front, instead of appearing in all 21 partner case
    analyses of `SharedSubtype.trans`. -/
private theorem SharedSubtype.deadRight_comp {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {a b z : Value} (ha : a.WellFormed D Δ)
    (hbase : SharedSubtype D Δ Γ a b) (h : SharedSubtype D Δ Γ b z)
    (hz : (∃ α τ_p τ_c, z = .mutBorrow α τ_p τ_c ∧ LftDead Γ α) ∨
          (∃ α τ, z = .shrBorrow α τ ∧ LftDead Γ α)) :
    SharedSubtype D Δ Γ a z := by
  have hb : b.WellFormed D Δ := (hbase.wellFormed_iff hD).mp ha
  rcases hz with ⟨α, τ_p, τ_c, rfl, hdead⟩ | ⟨α, τ, rfl, hdead⟩
  · exact .mutBorrowDeadRight rfl hdead
      (Compat.trans (hbase.toCompat hD ha) (h.toCompat hD hb))
  · exact .shrBorrowDeadRight rfl hdead
      (Compat.trans (hbase.toCompat hD ha) (h.toCompat hD hb))

/-- Unfolding an ADT header to a constructor value strictly increases the value
    size. This is what lets the `-Cons-Adt`/`-Adt-Struct` partner analyses of
    `SharedSubtype.trans` re-enter the fuel induction at the header comparison. -/
private theorem sizeOf_adt_lt_cons {T : String} {m n : Nat}
    {αs : List (Option Lifetime)} {τs υs : List Value}
    (h : sizeOf (Value.cons T m αs τs υs) < n + 1) :
    sizeOf (Value.adt T αs τs) < n := by
  have hpos : 0 < sizeOf υs := by
    cases υs with
    | nil => simp
    | cons a as => simp only [List.cons.sizeOf_spec]; omega
  simp only [Value.cons.sizeOf_spec, Value.adt.sizeOf_spec] at h ⊢
  omega

/-- The composition package carried at a *variance-indexed* premise by the second
motive of `SharedSubtype.trans`.

Unlike a plain `SharedSubtypeV`, it records the four one-sided compositions
separately, each guarded by the polarity that makes it available. That is
exactly the shape of `SubstHdr`, which is what lets the `Adt ∘ Adt-Struct` case
build a header at the ambient context out of the induction hypotheses at the
rule's own type-argument premises. -/
def SharedSubtypeV.Comp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (q : Variance)
    (a b : Value) : Prop :=
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {z : Value}, Ctx.Le Γ Γ' →
      SharedSubtype D Δ Γ' b z → SharedSubtype D Δ Γ' a z) ∧
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      SharedSubtype D Δ Γ' w a → SharedSubtype D Δ Γ' w b) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {z : Value}, Ctx.Le Γ Γ' →
      SharedSubtype D Δ Γ' a z → SharedSubtype D Δ Γ' b z) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      SharedSubtype D Δ Γ' w b → SharedSubtype D Δ Γ' w a)

/-- Compose the package on the left of a variance-indexed partner. -/
private theorem SharedSubtypeV.Comp.compL {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {q : Variance} {a b c : Value}
    (h : SharedSubtypeV.Comp D Δ Γ q a b) (hΓ : Ctx.Le Γ Γ')
    (g : SharedSubtypeV D Δ Γ' q b c) : SharedSubtypeV D Δ Γ' q a c := by
  cases g with
  | covariant g => exact .covariant (h.1 Variance.le_refl hΓ g)
  | contravariant g => exact .contravariant (h.2.2.2 Variance.le_refl hΓ g)
  | invariant g g' =>
      exact .invariant (h.1 Variance.le_invariant hΓ g)
        (h.2.2.2 Variance.le_invariant hΓ g')

/-- Compose the package on the right of a variance-indexed partner. -/
private theorem SharedSubtypeV.Comp.compR {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {q : Variance} {a b c : Value}
    (h : SharedSubtypeV.Comp D Δ Γ q a b) (hΓ : Ctx.Le Γ Γ')
    (g : SharedSubtypeV D Δ Γ' q c a) : SharedSubtypeV D Δ Γ' q c b := by
  cases g with
  | covariant g => exact .covariant (h.2.1 Variance.le_refl hΓ g)
  | contravariant g => exact .contravariant (h.2.2.1 Variance.le_refl hΓ g)
  | invariant g g' =>
      exact .invariant (h.2.1 Variance.le_invariant hΓ g)
        (h.2.2.1 Variance.le_invariant hΓ g')

/-- **Shared subtyping is transitive.**

The recursion is structural on the *first* derivation, carrying two motives:
`M d` composes `d` on the left of an arbitrary derivation, `N d` composes it on
the right. `N` is what absorbs the contravariant swap in the `Adt ∘ Adt` case,
where the two variance-indexed premises must be composed in the opposite order.

Both motives are generalized over a weakening `Ctx.Le Γ Γ'`, which is what lets
the `-Right` rules re-enter at `Γ'.kill α` without an unusable `mono` step, and
carry a value-size fuel for the partner derivation. The fuel is only needed for
the four "universal" rules — `mutLoanRight`/`shrLoanRight` in `M` and
`mutLoanDeadLeft`/`shrLoanLeft` in `N` — each of which strips a loan off the
partner's far endpoint, so that endpoint's `sizeOf` decreases.

The `Adt ∘ Adt-Struct` case is the one that cannot be closed by an induction
hypothesis at all: it needs a manufactured variance transport on the side the
recursion is not descending on. That is `SharedSubtype.substDeclTrans`, whose
header premises are supplied here from the `M`/`N` induction hypotheses at this
rule's own type-argument premises. -/
theorem SharedSubtype.trans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (hD : D.WellFormed) (hw₀ : v₀.WellFormed D Δ)
    (h₀ : SharedSubtype D Δ Γ v₀ v₁) (h₁ : SharedSubtype D Δ Γ v₁ v₂) :
    SharedSubtype D Δ Γ v₀ v₂ := by
  have key : ∀ {Γ₀ : LftCtx} {x y : Value}, SharedSubtype D Δ Γ₀ x y →
      x.WellFormed D Δ →
      (∀ (n : Nat) {Γ' : LftCtx} {z : Value}, Ctx.Le Γ₀ Γ' → sizeOf z < n →
         SharedSubtype D Δ Γ' y z → SharedSubtype D Δ Γ' x z) ∧
      (∀ (n : Nat) {Γ' : LftCtx} {w : Value}, Ctx.Le Γ₀ Γ' → sizeOf w < n →
         SharedSubtype D Δ Γ' w x → SharedSubtype D Δ Γ' w y) := by
    intro Γ₀ x y d
    refine SharedSubtype.rec
      (motive_1 := fun Γ' a b _ => a.WellFormed D Δ →
        (∀ (n : Nat) {Γ'' : LftCtx} {z : Value}, Ctx.Le Γ' Γ'' → sizeOf z < n →
           SharedSubtype D Δ Γ'' b z → SharedSubtype D Δ Γ'' a z) ∧
        (∀ (n : Nat) {Γ'' : LftCtx} {w : Value}, Ctx.Le Γ' Γ'' → sizeOf w < n →
           SharedSubtype D Δ Γ'' w a → SharedSubtype D Δ Γ'' w b))
      (motive_2 := fun Γ' q a b _ => a.WellFormed D Δ →
        SharedSubtypeV.Comp D Δ Γ' q a b)
      ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanLeft
      ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
      ?covariant ?contravariant ?invariant d
    case refl =>
        intro _ a b heq hwf
        subst heq
        exact ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩
    case mutBorrow =>
        intro Γ₁ _ _ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hlft hp hcur ih hwf
        subst he₀; subst he₁
        have hbase : SharedSubtype D Δ Γ₁ (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) :=
          .mutBorrow rfl rfl hlft hp hcur
        have hwfd := Value.WellFormed.mutBorrow_iff.mp hwf
        have ih := ih hwfd.2.2
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' z hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | mutBorrow he he' hlft' hp' hcur' =>
                  injection he with eα eτp eτc
                  subst eα; subst eτp; subst eτc; subst he'
                  exact .mutBorrow rfl rfl (LftLe.trans hlft' (hΓ.lftLe hlft))
                    (Compat.trans hp hp') (ih.1 _ hΓ (Nat.lt_succ_self _) hcur')
              | bot he he' hc =>
                  subst he; subst he'
                  exact .bot rfl rfl (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutBorrowDeadRight he' hdead hc =>
                  exact .mutBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | shrBorrowDeadRight he' hdead hc =>
                  exact .shrBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutLoanRight he he' hr =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoan he _ _ | box he _ _ | shrLoanLeft he _ _ =>
                  exact nomatch he
              | shrBorrow he _ _ _ | mutLoan he _ _ _ | tuple he _ _ _ | mutLoanDeadLeft he _ _ _ =>
                  exact nomatch he
              | cons he _ _ _ _ =>
                  exact nomatch he
              | adt he _ _ _ _ _ =>
                  exact nomatch he
              | consAdt he _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ =>
                  exact nomatch he
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' w hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | mutBorrow he he' hlft' hp' hcur' =>
                  injection he' with eα eτp eτc
                  subst eα; subst eτp; subst eτc; subst he
                  exact .mutBorrow rfl rfl (LftLe.trans (hΓ.lftLe hlft) hlft')
                    (Compat.trans hp' hp) (ih.2 _ hΓ (Nat.lt_succ_self _) hcur')
              | mutBorrowDeadRight he' hdead hc =>
                  injection he' with eα eτp eτc
                  subst eα; subst eτp; subst eτc
                  exact .mutBorrowDeadRight rfl (LftDead.leDead hdead (hΓ.lftLe hlft))
                    (Compat.trans hc (hbase.toCompat hD hwf))
              | mutLoanDeadLeft he he' hdead hs =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanLeft he he' hs =>
                  subst he; subst he'
                  refine .shrLoanLeft rfl rfl (ihn hΓ ?_ hs)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrBorrowDeadRight he _ _ =>
                  exact nomatch he
              | shrLoan _ he _ | box _ he _ | bot _ he _ | mutLoanRight _ he _
              | shrLoanRight _ he _ =>
                  exact nomatch he
              | shrBorrow _ he _ _ | mutLoan _ he _ _ | tuple _ he _ _ =>
                  exact nomatch he
              | cons _ he _ _ _ =>
                  exact nomatch he
              | adt _ he _ _ _ _ =>
                  exact nomatch he
              | consAdt _ he _ _ _ _ _ | adtStruct _ he _ _ _ _ _ =>
                  exact nomatch he
    case shrBorrow =>
        intro Γ₁ _ _ α β τ τ' he₀ he₁ hlft hs ih hwf
        subst he₀; subst he₁
        have hbase : SharedSubtype D Δ Γ₁ (.shrBorrow α τ) (.shrBorrow β τ') :=
          .shrBorrow rfl rfl hlft hs
        have ih := ih (Value.WellFormed.shrBorrow_iff.mp hwf)
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' z hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | shrBorrow he he' hlft' hs' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact .shrBorrow rfl rfl (LftLe.trans hlft' (hΓ.lftLe hlft))
                    (ih.1 _ hΓ (Nat.lt_succ_self _) hs')
              | bot he he' hc =>
                  subst he; subst he'
                  exact .bot rfl rfl (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutBorrowDeadRight he' hdead hc =>
                  exact .mutBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | shrBorrowDeadRight he' hdead hc =>
                  exact .shrBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutLoanRight he he' hr =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoan he _ _ | box he _ _ | shrLoanLeft he _ _ =>
                  exact nomatch he
              | mutLoan he _ _ _ | tuple he _ _ _ | mutLoanDeadLeft he _ _ _ =>
                  exact nomatch he
              | mutBorrow he _ _ _ _ | cons he _ _ _ _ =>
                  exact nomatch he
              | adt he _ _ _ _ _ =>
                  exact nomatch he
              | consAdt he _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ =>
                  exact nomatch he
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' w hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | shrBorrow he he' hlft' hs' =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact .shrBorrow rfl rfl (LftLe.trans (hΓ.lftLe hlft) hlft')
                    (ih.2 _ hΓ (Nat.lt_succ_self _) hs')
              | shrBorrowDeadRight he' hdead hc =>
                  injection he' with eα eτ
                  subst eα; subst eτ
                  exact .shrBorrowDeadRight rfl (LftDead.leDead hdead (hΓ.lftLe hlft))
                    (Compat.trans hc (hbase.toCompat hD hwf))
              | mutLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanLeft he he' hs' =>
                  subst he; subst he'
                  refine .shrLoanLeft rfl rfl (ihn hΓ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he _ _ =>
                  exact nomatch he
              | shrLoan _ he _ | box _ he _ | bot _ he _ | mutLoanRight _ he _
              | shrLoanRight _ he _ =>
                  exact nomatch he
              | mutLoan _ he _ _ | tuple _ he _ _ =>
                  exact nomatch he
              | mutBorrow _ he _ _ _ | cons _ he _ _ _ =>
                  exact nomatch he
              | adt _ he _ _ _ _ =>
                  exact nomatch he
              | consAdt _ he _ _ _ _ _ | adtStruct _ he _ _ _ _ _ =>
                  exact nomatch he
    case mutLoan =>
        intro Γ₁ _ _ α β τ τ' he₀ he₁ hlft hs ih hwf
        subst he₀; subst he₁
        have hbase : SharedSubtype D Δ Γ₁ (.mutLoan α τ) (.mutLoan β τ') :=
          .mutLoan rfl rfl hlft hs
        have ih := ih (Value.WellFormed.mutLoan_iff.mp hwf)
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' z hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | mutLoan he he' hlft' hs' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact .mutLoan rfl rfl (LftLe.trans (hΓ.lftLe hlft) hlft')
                    (ih.1 _ hΓ (Nat.lt_succ_self _) hs')
              | mutLoanDeadLeft he he' hdead hs' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact .mutLoanDeadLeft rfl rfl (LftDead.leDead hdead (hΓ.lftLe hlft))
                    (ih.1 _ hΓ (Nat.lt_succ_self _) hs')
              | bot he he' hc =>
                  subst he; subst he'
                  exact .bot rfl rfl (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutBorrowDeadRight he' hdead hc =>
                  exact .mutBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | shrBorrowDeadRight he' hdead hc =>
                  exact .shrBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutLoanRight he he' hr =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoan he _ _ | box he _ _ | shrLoanLeft he _ _ =>
                  exact nomatch he
              | shrBorrow he _ _ _ | tuple he _ _ _ =>
                  exact nomatch he
              | mutBorrow he _ _ _ _ | cons he _ _ _ _ =>
                  exact nomatch he
              | adt he _ _ _ _ _ =>
                  exact nomatch he
              | consAdt he _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ =>
                  exact nomatch he
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' w hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | mutLoan he he' hlft' hs' =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact .mutLoan rfl rfl (LftLe.trans hlft' (hΓ.lftLe hlft))
                    (ih.2 _ hΓ (Nat.lt_succ_self _) hs')
              | mutLoanRight he he' hr =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact .mutLoanRight rfl rfl
                    (ih.2 _ (hΓ.trans (Ctx.Le.kill_self Γ' β)) (Nat.lt_succ_self _)
                      (hr.mono (Ctx.Le.kill_le (hΓ.lftLe hlft))))
              | mutLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanLeft he he' hs' =>
                  subst he; subst he'
                  refine .shrLoanLeft rfl rfl (ihn hΓ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he _ _ | shrBorrowDeadRight he _ _ =>
                  exact nomatch he
              | shrLoan _ he _ | box _ he _ | bot _ he _ | shrLoanRight _ he _ =>
                  exact nomatch he
              | shrBorrow _ he _ _ | tuple _ he _ _ =>
                  exact nomatch he
              | mutBorrow _ he _ _ _ | cons _ he _ _ _ =>
                  exact nomatch he
              | adt _ he _ _ _ _ =>
                  exact nomatch he
              | consAdt _ he _ _ _ _ _ | adtStruct _ he _ _ _ _ _ =>
                  exact nomatch he
    case shrLoan =>
        intro Γ₁ _ _ α β τ τ' he₀ he₁ hs ih hwf
        subst he₀; subst he₁
        have hbase : SharedSubtype D Δ Γ₁ (.shrLoan α τ) (.shrLoan β τ') := .shrLoan rfl rfl hs
        have ih := ih (Value.WellFormed.shrLoan_iff.mp hwf)
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' z hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | shrLoan he he' hs' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact .shrLoan rfl rfl (ih.1 _ hΓ (Nat.lt_succ_self _) hs')
              | shrLoanLeft he he' hs' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact .shrLoanLeft rfl rfl (ih.1 _ hΓ (Nat.lt_succ_self _) hs')
              | bot he he' hc =>
                  subst he; subst he'
                  exact .bot rfl rfl (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutBorrowDeadRight he' hdead hc =>
                  exact .mutBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | shrBorrowDeadRight he' hdead hc =>
                  exact .shrBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutLoanRight he he' hr =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | box he _ _ =>
                  exact nomatch he
              | shrBorrow he _ _ _ | mutLoan he _ _ _ | tuple he _ _ _ | mutLoanDeadLeft he _ _ _ =>
                  exact nomatch he
              | mutBorrow he _ _ _ _ | cons he _ _ _ _ =>
                  exact nomatch he
              | adt he _ _ _ _ _ =>
                  exact nomatch he
              | consAdt he _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ =>
                  exact nomatch he
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' w hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | shrLoan he he' hs' =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact .shrLoan rfl rfl (ih.2 _ hΓ (Nat.lt_succ_self _) hs')
              | shrLoanRight he he' hr =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact .shrLoanRight rfl rfl (ih.2 _ hΓ (Nat.lt_succ_self _) hr)
              | mutLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanLeft he he' hs' =>
                  subst he; subst he'
                  refine .shrLoanLeft rfl rfl (ihn hΓ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he _ _ | shrBorrowDeadRight he _ _ =>
                  exact nomatch he
              | box _ he _ | bot _ he _ | mutLoanRight _ he _ =>
                  exact nomatch he
              | shrBorrow _ he _ _ | mutLoan _ he _ _ | tuple _ he _ _ =>
                  exact nomatch he
              | mutBorrow _ he _ _ _ | cons _ he _ _ _ =>
                  exact nomatch he
              | adt _ he _ _ _ _ =>
                  exact nomatch he
              | consAdt _ he _ _ _ _ _ | adtStruct _ he _ _ _ _ _ =>
                  exact nomatch he
    case box =>
        intro Γ₁ _ _ τ τ' he₀ he₁ hs ih hwf
        subst he₀; subst he₁
        have hbase : SharedSubtype D Δ Γ₁ (.box τ) (.box τ') := .box rfl rfl hs
        have ih := ih (Value.WellFormed.box_iff.mp hwf)
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' z hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | box he he' hs' =>
                  injection he with eτ
                  subst eτ; subst he'
                  exact .box rfl rfl (ih.1 _ hΓ (Nat.lt_succ_self _) hs')
              | bot he he' hc =>
                  subst he; subst he'
                  exact .bot rfl rfl (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutBorrowDeadRight he' hdead hc =>
                  exact .mutBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | shrBorrowDeadRight he' hdead hc =>
                  exact .shrBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutLoanRight he he' hr =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoan he _ _ | shrLoanLeft he _ _ =>
                  exact nomatch he
              | shrBorrow he _ _ _ | mutLoan he _ _ _ | tuple he _ _ _ | mutLoanDeadLeft he _ _ _ =>
                  exact nomatch he
              | mutBorrow he _ _ _ _ | cons he _ _ _ _ =>
                  exact nomatch he
              | adt he _ _ _ _ _ =>
                  exact nomatch he
              | consAdt he _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ =>
                  exact nomatch he
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' w hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | box he he' hs' =>
                  injection he' with eτ
                  subst eτ; subst he
                  exact .box rfl rfl (ih.2 _ hΓ (Nat.lt_succ_self _) hs')
              | mutLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanLeft he he' hs' =>
                  subst he; subst he'
                  refine .shrLoanLeft rfl rfl (ihn hΓ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he _ _ | shrBorrowDeadRight he _ _ =>
                  exact nomatch he
              | shrLoan _ he _ | bot _ he _ | mutLoanRight _ he _ | shrLoanRight _ he _ =>
                  exact nomatch he
              | shrBorrow _ he _ _ | mutLoan _ he _ _ | tuple _ he _ _ =>
                  exact nomatch he
              | mutBorrow _ he _ _ _ | cons _ he _ _ _ =>
                  exact nomatch he
              | adt _ he _ _ _ _ =>
                  exact nomatch he
              | consAdt _ he _ _ _ _ _ | adtStruct _ he _ _ _ _ _ =>
                  exact nomatch he
    case tuple =>
        intro Γ₁ _ _ τs τs' he₀ he₁ hlen hsub ih hwf
        subst he₀; subst he₁
        have hbase : SharedSubtype D Δ Γ₁ (.tuple τs) (.tuple τs') := .tuple rfl rfl hlen hsub
        have ih := fun i (hi : i < τs.length) =>
          ih i hi (Value.WellFormed.tuple_iff.mp hwf τs[i] (List.getElem_mem hi))
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' z hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | tuple he he' hlen' hsub' =>
                  injection he with eτ
                  subst eτ; subst he'
                  exact .tuple rfl rfl (by omega)
                    (fun i hi => (ih i hi).1 _ hΓ (Nat.lt_succ_self _) (hsub' i (by omega)))
              | bot he he' hc =>
                  subst he; subst he'
                  exact .bot rfl rfl (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutBorrowDeadRight he' hdead hc =>
                  exact .mutBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | shrBorrowDeadRight he' hdead hc =>
                  exact .shrBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutLoanRight he he' hr =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoan he _ _ | box he _ _ | shrLoanLeft he _ _ =>
                  exact nomatch he
              | shrBorrow he _ _ _ | mutLoan he _ _ _ | mutLoanDeadLeft he _ _ _ =>
                  exact nomatch he
              | mutBorrow he _ _ _ _ | cons he _ _ _ _ =>
                  exact nomatch he
              | adt he _ _ _ _ _ =>
                  exact nomatch he
              | consAdt he _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ =>
                  exact nomatch he
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' w hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | tuple he he' hlen' hsub' =>
                  injection he' with eτ
                  subst eτ; subst he
                  exact .tuple rfl rfl (by omega)
                    (fun i hi => (ih i (by omega)).2 _ hΓ (Nat.lt_succ_self _) (hsub' i hi))
              | mutLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanLeft he he' hs' =>
                  subst he; subst he'
                  refine .shrLoanLeft rfl rfl (ihn hΓ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he _ _ | shrBorrowDeadRight he _ _ =>
                  exact nomatch he
              | shrLoan _ he _ | box _ he _ | bot _ he _ | mutLoanRight _ he _
              | shrLoanRight _ he _ =>
                  exact nomatch he
              | shrBorrow _ he _ _ | mutLoan _ he _ _ =>
                  exact nomatch he
              | mutBorrow _ he _ _ _ | cons _ he _ _ _ =>
                  exact nomatch he
              | adt _ he _ _ _ _ =>
                  exact nomatch he
              | consAdt _ he _ _ _ _ _ | adtStruct _ he _ _ _ _ _ =>
                  exact nomatch he
    case bot =>
        intro Γ₁ x₀ _ τ τ_p he₀ he₁ hc hwf
        subst he₀; subst he₁
        have hbase : SharedSubtype D Δ Γ₁ x₀ (.bot τ_p) := .bot rfl rfl hc
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' z hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | bot he he' hc' =>
                  subst he; subst he'
                  exact .bot rfl rfl (Compat.trans (hbase.toCompat hD hwf) hc')
              | mutBorrowDeadRight he' hdead hc' =>
                  exact .mutBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc')
              | shrBorrowDeadRight he' hdead hc' =>
                  exact .shrBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc')
              | mutLoanRight he he' hr =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoan he _ _ | box he _ _ | shrLoanLeft he _ _ =>
                  exact nomatch he
              | shrBorrow he _ _ _ | mutLoan he _ _ _ | tuple he _ _ _ | mutLoanDeadLeft he _ _ _ =>
                  exact nomatch he
              | mutBorrow he _ _ _ _ | cons he _ _ _ _ =>
                  exact nomatch he
              | adt he _ _ _ _ _ =>
                  exact nomatch he
              | consAdt he _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ =>
                  exact nomatch he
        · intro _ Γ' w _ _ g
          exact .bot rfl rfl (Compat.trans (g.toCompat_target hD hwf) hc)
    case mutBorrowDeadRight =>
        intro Γ₁ x₀ _ α τ_p τ_c he₁ hdead hc hwf
        subst he₁
        have hbase : SharedSubtype D Δ Γ₁ x₀ (.mutBorrow α τ_p τ_c) :=
          .mutBorrowDeadRight rfl hdead hc
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' z hΓ hsz g
              have hgc := g.toCompat hD ((hbase.wellFormed_iff hD).mp hwf)
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | mutBorrow he he' hlft' _ _ =>
                  injection he with eα eτp eτc
                  subst eα; subst eτp; subst eτc; subst he'
                  exact .mutBorrowDeadRight rfl (LftDead.leDead (hΓ.lftDead hdead) hlft')
                    (Compat.trans hc hgc)
              | bot he he' hc' =>
                  subst he; subst he'
                  exact .bot rfl rfl (Compat.trans hc hc')
              | mutBorrowDeadRight he' hdead' hc' =>
                  exact .mutBorrowDeadRight he' hdead' (Compat.trans hc hc')
              | shrBorrowDeadRight he' hdead' hc' =>
                  exact .shrBorrowDeadRight he' hdead' (Compat.trans hc hc')
              | mutLoanRight he he' hr =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoan he _ _ | box he _ _ | shrLoanLeft he _ _ =>
                  exact nomatch he
              | shrBorrow he _ _ _ | mutLoan he _ _ _ | tuple he _ _ _ | mutLoanDeadLeft he _ _ _ =>
                  exact nomatch he
              | cons he _ _ _ _ =>
                  exact nomatch he
              | adt he _ _ _ _ _ =>
                  exact nomatch he
              | consAdt he _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ =>
                  exact nomatch he
        · intro _ Γ' w hΓ _ g
          exact .mutBorrowDeadRight rfl (hΓ.lftDead hdead) (Compat.trans (g.toCompat_target hD hwf) hc)
    case shrBorrowDeadRight =>
        intro Γ₁ x₀ _ α τ he₁ hdead hc hwf
        subst he₁
        have hbase : SharedSubtype D Δ Γ₁ x₀ (.shrBorrow α τ) :=
          .shrBorrowDeadRight rfl hdead hc
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' z hΓ hsz g
              have hgc := g.toCompat hD ((hbase.wellFormed_iff hD).mp hwf)
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | shrBorrow he he' hlft' _ =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact .shrBorrowDeadRight rfl (LftDead.leDead (hΓ.lftDead hdead) hlft')
                    (Compat.trans hc hgc)
              | bot he he' hc' =>
                  subst he; subst he'
                  exact .bot rfl rfl (Compat.trans hc hc')
              | mutBorrowDeadRight he' hdead' hc' =>
                  exact .mutBorrowDeadRight he' hdead' (Compat.trans hc hc')
              | shrBorrowDeadRight he' hdead' hc' =>
                  exact .shrBorrowDeadRight he' hdead' (Compat.trans hc hc')
              | mutLoanRight he he' hr =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoan he _ _ | box he _ _ | shrLoanLeft he _ _ =>
                  exact nomatch he
              | mutLoan he _ _ _ | tuple he _ _ _ | mutLoanDeadLeft he _ _ _ =>
                  exact nomatch he
              | mutBorrow he _ _ _ _ | cons he _ _ _ _ =>
                  exact nomatch he
              | adt he _ _ _ _ _ =>
                  exact nomatch he
              | consAdt he _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ =>
                  exact nomatch he
        · intro _ Γ' w hΓ _ g
          exact .shrBorrowDeadRight rfl (hΓ.lftDead hdead) (Compat.trans (g.toCompat_target hD hwf) hc)
    case mutLoanDeadLeft =>
        intro Γ₁ _ y₁ α τ τ' he₀ he₁ hdead hs ih hwf
        subst he₀; subst he₁
        have hbase : SharedSubtype D Δ Γ₁ (.mutLoan α τ) y₁ := .mutLoanDeadLeft rfl rfl hdead hs
        have ih := ih (Value.WellFormed.mutLoan_iff.mp hwf)
        refine ⟨?_, ?_⟩
        · intro n Γ' z hΓ hsz g
          exact .mutLoanDeadLeft rfl rfl (hΓ.lftDead hdead) (ih.1 n hΓ hsz g)
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' w hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | mutLoan he he' hlft' hs' =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact .mutLoanDeadLeft rfl rfl (LftDead.leDead (hΓ.lftDead hdead) hlft')
                    (ih.2 _ hΓ (Nat.lt_succ_self _) hs')
              | mutLoanRight he he' hr =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact ih.2 _ hΓ (Nat.lt_succ_self _)
                    (hr.mono (Ctx.Le.kill_dead (hΓ.lftDead hdead)))
              | mutLoanDeadLeft he he' hdead' hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead' (ihn hΓ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanLeft he he' hs' =>
                  subst he; subst he'
                  refine .shrLoanLeft rfl rfl (ihn hΓ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he _ _ | shrBorrowDeadRight he _ _ =>
                  exact nomatch he
              | shrLoan _ he _ | box _ he _ | bot _ he _ | shrLoanRight _ he _ =>
                  exact nomatch he
              | shrBorrow _ he _ _ | tuple _ he _ _ =>
                  exact nomatch he
              | mutBorrow _ he _ _ _ | cons _ he _ _ _ =>
                  exact nomatch he
              | adt _ he _ _ _ _ =>
                  exact nomatch he
              | consAdt _ he _ _ _ _ _ | adtStruct _ he _ _ _ _ _ =>
                  exact nomatch he
    case shrLoanLeft =>
        intro Γ₁ _ y₁ α τ τ' he₀ he₁ hs ih hwf
        subst he₀; subst he₁
        have hbase : SharedSubtype D Δ Γ₁ (.shrLoan α τ) y₁ := .shrLoanLeft rfl rfl hs
        have ih := ih (Value.WellFormed.shrLoan_iff.mp hwf)
        refine ⟨?_, ?_⟩
        · intro n Γ' z hΓ hsz g
          exact .shrLoanLeft rfl rfl (ih.1 n hΓ hsz g)
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' w hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | shrLoan he he' hs' =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact .shrLoanLeft rfl rfl (ih.2 _ hΓ (Nat.lt_succ_self _) hs')
              | shrLoanRight he he' hr =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact ih.2 _ hΓ (Nat.lt_succ_self _) hr
              | mutLoanDeadLeft he he' hdead' hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead' (ihn hΓ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanLeft he he' hs' =>
                  subst he; subst he'
                  refine .shrLoanLeft rfl rfl (ihn hΓ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he _ _ | shrBorrowDeadRight he _ _ =>
                  exact nomatch he
              | box _ he _ | bot _ he _ | mutLoanRight _ he _ =>
                  exact nomatch he
              | shrBorrow _ he _ _ | mutLoan _ he _ _ | tuple _ he _ _ =>
                  exact nomatch he
              | mutBorrow _ he _ _ _ | cons _ he _ _ _ =>
                  exact nomatch he
              | adt _ he _ _ _ _ =>
                  exact nomatch he
              | consAdt _ he _ _ _ _ _ | adtStruct _ he _ _ _ _ _ =>
                  exact nomatch he
    case mutLoanRight =>
        intro Γ₁ x₀ _ α τ τ' he₀ he₁ hs ih hwf
        subst he₀; subst he₁
        have hbase : SharedSubtype D Δ Γ₁ x₀ (.mutLoan α τ') := .mutLoanRight rfl rfl hs
        have ih := ih hwf
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' z hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | mutLoan he he' hlft' hs' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact .mutLoanRight rfl rfl
                    (ih.1 _ ((hΓ.kill α).trans (Ctx.Le.kill_le hlft')) (Nat.lt_succ_self _)
                      (hs'.mono (Ctx.Le.kill_self Γ' _)))
              | mutLoanDeadLeft he he' hdead hs' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact ih.1 _ ((hΓ.kill α).trans (Ctx.Le.kill_dead hdead))
                    (Nat.lt_succ_self _) hs'
              | bot he he' hc =>
                  subst he; subst he'
                  exact .bot rfl rfl (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutBorrowDeadRight he' hdead hc =>
                  exact .mutBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | shrBorrowDeadRight he' hdead hc =>
                  exact .shrBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutLoanRight he he' hr =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoan he _ _ | box he _ _ | shrLoanLeft he _ _ =>
                  exact nomatch he
              | shrBorrow he _ _ _ | tuple he _ _ _ =>
                  exact nomatch he
              | mutBorrow he _ _ _ _ | cons he _ _ _ _ =>
                  exact nomatch he
              | adt he _ _ _ _ _ =>
                  exact nomatch he
              | consAdt he _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ =>
                  exact nomatch he
        · intro _ Γ' w hΓ _ g
          exact .mutLoanRight rfl rfl
            (ih.2 _ (hΓ.kill α) (Nat.lt_succ_self _) (g.mono (Ctx.Le.kill_self Γ' α)))
    case shrLoanRight =>
        intro Γ₁ x₀ _ α τ τ' he₀ he₁ hs ih hwf
        subst he₀; subst he₁
        have hbase : SharedSubtype D Δ Γ₁ x₀ (.shrLoan α τ') := .shrLoanRight rfl rfl hs
        have ih := ih hwf
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' z hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | shrLoan he he' hs' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact .shrLoanRight rfl rfl (ih.1 _ hΓ (Nat.lt_succ_self _) hs')
              | shrLoanLeft he he' hs' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact ih.1 _ hΓ (Nat.lt_succ_self _) hs'
              | bot he he' hc =>
                  subst he; subst he'
                  exact .bot rfl rfl (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutBorrowDeadRight he' hdead hc =>
                  exact .mutBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | shrBorrowDeadRight he' hdead hc =>
                  exact .shrBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutLoanRight he he' hr =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | box he _ _ =>
                  exact nomatch he
              | shrBorrow he _ _ _ | mutLoan he _ _ _ | tuple he _ _ _ | mutLoanDeadLeft he _ _ _ =>
                  exact nomatch he
              | mutBorrow he _ _ _ _ | cons he _ _ _ _ =>
                  exact nomatch he
              | adt he _ _ _ _ _ =>
                  exact nomatch he
              | consAdt he _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ =>
                  exact nomatch he
        · intro _ Γ' w hΓ _ g
          exact .shrLoanRight rfl rfl (ih.2 _ hΓ (Nat.lt_succ_self _) g)
    case adt =>
        intro Γ₁ _ _ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hα hlenτ hτ ih hwf
        subst he₀; subst he₁
        have hbase : SharedSubtype D Δ Γ₁ (.adt T αs τs) (.adt T αs' τs') :=
          .adt rfl rfl hd hlenα hα hlenτ hτ
        obtain ⟨hndl, hndt⟩ := hD.lookup_nodup hd
        have hwfa := Value.WellFormed.adt_iff.mp hwf
        have hwfa' := Value.WellFormed.adt_iff.mp ((hbase.wellFormed_iff hD).mp hwf)
        obtain ⟨⟨T_d₀, hd₀, _, hlenτ₀⟩, hwfArgs⟩ := hwfa
        obtain ⟨⟨T_d₁, hd₁, _, hlenτ₁⟩, hwfArgs'⟩ := hwfa'
        have heq₀ := hd.unique hd₀
        have heq₁ := hd.unique hd₁
        subst T_d₀
        subst T_d₁
        have ih := fun j (hj : j < τs.length) =>
          ih j hj (hwfArgs τs[j] (List.getElem_mem hj))
        have hsubwf : SubstWfOk D T_d Δ τs τs' :=
          ⟨hD, hlenτ₀, hlenτ₁, hwfArgs, hwfArgs',
            SharedSubtypeV.map_shape hlenτ hτ⟩
        /- the header package the two ADT-unfolding compositions need: it is the
           *only* place where a transport must be manufactured on the side the
           recursion is not descending on -/
        have hdr : SubstHdr D Δ Γ₁ T_d αs αs' τs τs' :=
          SubstHdr.ofPositional hndl hndt hsubwf hlenα hα hlenτ
            (fun j hj hp _ _ hΓ' h => (ih j hj).2.1 hp hΓ' h)
            (fun j hj hp _ _ hΓ' h => (ih j hj).2.2.2 hp hΓ' h)
            (fun j hj hp _ _ hΓ' h => (ih j hj).1 hp hΓ' h)
            (fun j hj hp _ _ hΓ' h => (ih j hj).2.2.1 hp hΓ' h)
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' z hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | adt he he' hd' hlenα' hα' hlenτ' hτ' =>
                  injection he with eT eαs eτs
                  subst eT; subst eαs; subst eτs; subst he'
                  cases hd.unique hd'
                  exact .adt rfl rfl hd (by omega)
                    (fun i hi => (LftComp.mono hΓ (hα i hi)).trans (hα' i (by omega)))
                    (by omega)
                    (fun j hj => (ih j hj).compL hΓ (hτ' j (by omega)))
              | adtStruct he he' hd' hone hadt' hfields' hlenυ' hυ' =>
                  injection he with eT eαs eτs
                  subst eT; subst eαs; subst eτs; subst he'; subst hfields'
                  cases hd.unique hd'
                  refine .adtStruct rfl rfl hd hone
                    (ihn hΓ (sizeOf_adt_lt_cons hsz) hadt') rfl ?_ ?_
                  · simpa only [TypeDecl.fieldTypes, List.length_map] using hlenυ'
                  · intro k hk
                    have hk' : k < (T_d.ctor 0).fields.length := by
                      simpa only [TypeDecl.fieldTypes, List.length_map] using hk
                    have hf := hD.ctor_wfDeclTy hd 0 (List.getElem_mem hk')
                    have hd := hυ' k (by
                      simpa only [TypeDecl.fieldTypes, List.length_map] using hk')
                    simp only [TypeDecl.fieldTypes, List.getElem_map]
                    refine (SharedSubtype.substDeclTrans hD hdr hd hΓ hf).2.2.1
                      Variance.le_refl ?_
                    simp only [TypeDecl.fieldTypes, List.getElem_map]
              | bot he he' hc =>
                  subst he; subst he'
                  exact .bot rfl rfl (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutBorrowDeadRight he' hdead hc =>
                  exact .mutBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | shrBorrowDeadRight he' hdead hc =>
                  exact .shrBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutLoanRight he he' hr =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoan he _ _ | box he _ _ | shrLoanLeft he _ _ =>
                  exact nomatch he
              | shrBorrow he _ _ _ | mutLoan he _ _ _ | tuple he _ _ _ | mutLoanDeadLeft he _ _ _ =>
                  exact nomatch he
              | mutBorrow he _ _ _ _ | cons he _ _ _ _ =>
                  exact nomatch he
              | consAdt he _ _ _ _ _ _ =>
                  exact nomatch he
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' w hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | adt he he' hd' hlenα' hα' hlenτ' hτ' =>
                  injection he' with eT eαs eτs
                  subst eT; subst eαs; subst eτs; subst he
                  cases hd.unique hd'
                  exact .adt rfl rfl hd (by omega)
                    (fun i hi => (hα' i hi).trans (LftComp.mono hΓ (hα i (by omega))))
                    (by omega)
                    (fun j hj => (ih j (by omega)).compR hΓ (hτ' j hj))
              | consAdt he he' hd' hadt' hm hfields' hlenυ' hυ' =>
                  injection he' with eT eαs eτs
                  subst eT; subst eαs; subst eτs; subst he; subst hfields'
                  cases hd.unique hd'
                  refine .consAdt rfl rfl hd
                    (ihn hΓ (sizeOf_adt_lt_cons hsz) hadt') hm rfl ?_ ?_
                  · simpa only [TypeDecl.fieldTypes, List.length_map] using hlenυ'
                  · intro k hk
                    have hl := hlenυ'
                    simp only [TypeDecl.fieldTypes, List.length_map] at hl
                    have hk' := hl ▸ hk
                    have hf := hD.ctor_wfDeclTy hd _ (List.getElem_mem hk')
                    have hd := hυ' k hk
                    simp only [TypeDecl.fieldTypes, List.getElem_map]
                    refine (SharedSubtype.substDeclTrans hD hdr hd hΓ hf).1
                      Variance.le_refl ?_
                    simp only [TypeDecl.fieldTypes, List.getElem_map]
              | mutLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanLeft he he' hs' =>
                  subst he; subst he'
                  refine .shrLoanLeft rfl rfl (ihn hΓ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he _ _ | shrBorrowDeadRight he _ _ =>
                  exact nomatch he
              | shrLoan _ he _ | box _ he _ | bot _ he _ | mutLoanRight _ he _
              | shrLoanRight _ he _ =>
                  exact nomatch he
              | shrBorrow _ he _ _ | mutLoan _ he _ _ | tuple _ he _ _ =>
                  exact nomatch he
              | mutBorrow _ he _ _ _ | cons _ he _ _ _ =>
                  exact nomatch he
              | adtStruct _ he _ _ _ _ _ =>
                  exact nomatch he
    case cons =>
        intro Γ₁ _ _ T m αs αs' τs τs' υs υs' he₀ he₁ hadt hlenυ hυ ihadt ihυ hwf
        subst he₀; subst he₁
        have hbase : SharedSubtype D Δ Γ₁ (.cons T m αs τs υs) (.cons T m αs' τs' υs') :=
          .cons rfl rfl hadt hlenυ hυ
        have hwfc := Value.WellFormed.cons_iff.mp hwf
        have ihadt := ihadt hwfc.1
        have ihυ := fun k (hk : k < υs.length) =>
          ihυ k hk (hwfc.2.2 υs[k] (List.getElem_mem hk))
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' z hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | cons he he' hadt' hlenυ' hυ' =>
                  injection he with eT em eαs eτs eυs
                  subst eT; subst em; subst eαs; subst eτs; subst eυs; subst he'
                  exact .cons rfl rfl (ihadt.1 _ hΓ (Nat.lt_succ_self _) hadt') (by omega)
                    (fun k hk => (ihυ k hk).1 _ hΓ (Nat.lt_succ_self _) (hυ' k (by omega)))
              | consAdt he he' hd' hadt' hm hfields hlenυ' hυ' =>
                  injection he with eT em eαs eτs eυs
                  subst eT; subst em; subst eαs; subst eτs; subst eυs; subst he'
                  exact .consAdt rfl rfl hd'
                    (ihadt.1 _ hΓ (Nat.lt_succ_self _) hadt') hm hfields
                    (by omega)
                    (fun k hk => (ihυ k hk).1 _ hΓ (Nat.lt_succ_self _) (hυ' k (by omega)))
              | bot he he' hc =>
                  subst he; subst he'
                  exact .bot rfl rfl (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutBorrowDeadRight he' hdead hc =>
                  exact .mutBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | shrBorrowDeadRight he' hdead hc =>
                  exact .shrBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutLoanRight he he' hr =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoan he _ _ | box he _ _ | shrLoanLeft he _ _ =>
                  exact nomatch he
              | shrBorrow he _ _ _ | mutLoan he _ _ _ | tuple he _ _ _ | mutLoanDeadLeft he _ _ _ =>
                  exact nomatch he
              | mutBorrow he _ _ _ _ =>
                  exact nomatch he
              | adt he _ _ _ _ _ =>
                  exact nomatch he
              | adtStruct he _ _ _ _ _ _ =>
                  exact nomatch he
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' w hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | cons he he' hadt' hlenυ' hυ' =>
                  injection he' with eT em eαs eτs eυs
                  subst eT; subst em; subst eαs; subst eτs; subst eυs; subst he
                  exact .cons rfl rfl (ihadt.2 _ hΓ (Nat.lt_succ_self _) hadt') (by omega)
                    (fun k hk => (ihυ k (by omega)).2 _ hΓ (Nat.lt_succ_self _) (hυ' k hk))
              | adtStruct he he' hd' hone hadt' hfields hlenυ' hυ' =>
                  injection he' with eT em eαs eτs eυs
                  subst eT; subst em; subst eαs; subst eτs; subst eυs; subst he
                  exact .adtStruct rfl rfl hd' hone
                    (ihadt.2 _ hΓ (Nat.lt_succ_self _) hadt')
                    hfields (by omega)
                    (fun k hk => (ihυ k (by omega)).2 _ hΓ (Nat.lt_succ_self _) (hυ' k hk))
              | mutLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanLeft he he' hs' =>
                  subst he; subst he'
                  refine .shrLoanLeft rfl rfl (ihn hΓ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he _ _ | shrBorrowDeadRight he _ _ =>
                  exact nomatch he
              | shrLoan _ he _ | box _ he _ | bot _ he _ | mutLoanRight _ he _
              | shrLoanRight _ he _ =>
                  exact nomatch he
              | shrBorrow _ he _ _ | mutLoan _ he _ _ | tuple _ he _ _ =>
                  exact nomatch he
              | mutBorrow _ he _ _ _ =>
                  exact nomatch he
              | adt _ he _ _ _ _ =>
                  exact nomatch he
              | consAdt _ he _ _ _ _ _ =>
                  exact nomatch he
    case consAdt =>
        intro Γ₁ _ _ T T_d m αs αs' τs τs' υs τf
          he₀ he₁ hd hadt hm hfields hlenυ hυ ihadt ihυ hwf
        subst he₀; subst he₁
        have hbase : SharedSubtype D Δ Γ₁ (.cons T m αs τs υs) (.adt T αs' τs') :=
          .consAdt rfl rfl hd hadt hm hfields hlenυ hυ
        have hwfc := Value.WellFormed.cons_iff.mp hwf
        have ihadt := ihadt hwfc.1
        have ihυ := fun k (hk : k < υs.length) =>
          ihυ k hk (hwfc.2.2 υs[k] (List.getElem_mem hk))
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' z hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | adt he he' hd' hlenα' hα' hlenτ' hτ' =>
                  injection he with eT eαs eτs
                  subst eT; subst eαs; subst eτs; subst he'; subst hfields
                  cases hd.unique hd'
                  refine .consAdt rfl rfl hd
                    (ihadt.1 _ hΓ (Nat.lt_succ_self _)
                      (.adt rfl rfl hd hlenα' hα' hlenτ' hτ'))
                    hm rfl ?_ ?_
                  · simpa only [TypeDecl.fieldTypes, List.length_map] using hlenυ
                  · intro k hk
                    have hgadt : SharedSubtype D Δ Γ' _ _ :=
                      SharedSubtype.adt rfl rfl hd hlenα' hα' hlenτ' hτ'
                    have hwfm := (hadt.wellFormed_iff hD).mp hwfc.1
                    have hwf1 := Value.WellFormed.adt_iff.mp hwfm
                    have hwf2 := Value.WellFormed.adt_iff.mp
                      ((hgadt.wellFormed_iff hD).mp hwfm)
                    obtain ⟨⟨T_d₁, hd₁, _, hlenτ₁⟩, hargs₁⟩ := hwf1
                    obtain ⟨⟨T_d₂, hd₂, _, hlenτ₂⟩, hargs₂⟩ := hwf2
                    cases hd.unique hd₁
                    cases hd.unique hd₂
                    exact (ihυ k hk).1 _ hΓ (Nat.lt_succ_self _)
                      (TypeDecl.fieldTypes_sharedSubtype (hD.consistent hd)
                        (hD.wfVarianceCond hd) (hD.wellFormedCtors hd)
                        ⟨hD, hlenτ₁, hlenτ₂, hargs₁, hargs₂,
                          SharedSubtypeV.map_shape hlenτ' hτ'⟩
                        hlenα' hα' hlenτ' hτ' k (hlenυ ▸ hk))
              | adtStruct he he' hd' hone hadt' hfields' hlenυ' hυ' =>
                  injection he with eT eαs eτs
                  subst eT; subst eαs; subst eτs; subst he'
                  cases hd.unique hd'
                  have hm0 : m = 0 := by omega
                  subst hm0
                  rw [hfields'] at hfields
                  subst hfields
                  exact .cons rfl rfl (ihadt.1 _ hΓ (Nat.lt_succ_self _) hadt') (by omega)
                    (fun k hk => (ihυ k hk).1 _ hΓ (Nat.lt_succ_self _) (hυ' k (by omega)))
              | bot he he' hc =>
                  subst he; subst he'
                  exact .bot rfl rfl (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutBorrowDeadRight he' hdead hc =>
                  exact .mutBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | shrBorrowDeadRight he' hdead hc =>
                  exact .shrBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutLoanRight he he' hr =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoan he _ _ | box he _ _ | shrLoanLeft he _ _ =>
                  exact nomatch he
              | shrBorrow he _ _ _ | mutLoan he _ _ _ | tuple he _ _ _ | mutLoanDeadLeft he _ _ _ =>
                  exact nomatch he
              | mutBorrow he _ _ _ _ | cons he _ _ _ _ =>
                  exact nomatch he
              | consAdt he _ _ _ _ _ _ =>
                  exact nomatch he
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' w hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | cons he he' hadt' hlenυ' hυ' =>
                  injection he' with eT em eαs eτs eυs
                  subst eT; subst em; subst eαs; subst eτs; subst eυs; subst he
                  exact .consAdt rfl rfl hd
                    (ihadt.2 _ hΓ (Nat.lt_succ_self _) hadt') hm hfields
                    (by omega)
                    (fun k hk => (ihυ k (by omega)).2 _ hΓ (Nat.lt_succ_self _) (hυ' k hk))
              | adtStruct he he' hd' hone hadt' hfields' hlenυ' hυ' =>
                  injection he' with eT em eαs eτs eυs
                  subst eT; subst em; subst eαs; subst eτs; subst eυs; subst he
                  exact ihadt.2 _ hΓ (Nat.lt_succ_self _) hadt'
              | mutLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanLeft he he' hs' =>
                  subst he; subst he'
                  refine .shrLoanLeft rfl rfl (ihn hΓ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he _ _ | shrBorrowDeadRight he _ _ =>
                  exact nomatch he
              | shrLoan _ he _ | box _ he _ | bot _ he _ | mutLoanRight _ he _
              | shrLoanRight _ he _ =>
                  exact nomatch he
              | shrBorrow _ he _ _ | mutLoan _ he _ _ | tuple _ he _ _ =>
                  exact nomatch he
              | mutBorrow _ he _ _ _ =>
                  exact nomatch he
              | adt _ he _ _ _ _ =>
                  exact nomatch he
              | consAdt _ he _ _ _ _ _ =>
                  exact nomatch he
    case adtStruct =>
        intro Γ₁ _ _ T T_d αs αs' τs τs' υs τf
          he₀ he₁ hd hone hadt hfields hlenυ hυ ihadt ihυ hwf
        subst he₀; subst he₁
        have hbase : SharedSubtype D Δ Γ₁ (.adt T αs τs) (.cons T 0 αs' τs' υs) :=
          .adtStruct rfl rfl hd hone hadt hfields hlenυ hυ
        have ihadt := ihadt hwf
        have hτfwf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ := by
          subst hfields
          exact TypeDecl.fieldTypes_wellFormed hD hd hwf
        have ihυ := fun k (hk : k < τf.length) => ihυ k hk (hτfwf k hk)
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' z hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | cons he he' hadt' hlenυ' hυ' =>
                  injection he with eT em eαs eτs eυs
                  subst eT; subst em; subst eαs; subst eτs; subst eυs; subst he'
                  exact .adtStruct rfl rfl hd hone
                    (ihadt.1 _ hΓ (Nat.lt_succ_self _) hadt')
                    hfields (by omega)
                    (fun k hk => (ihυ k hk).1 _ hΓ (Nat.lt_succ_self _) (hυ' k (by omega)))
              | consAdt he he' hd' hadt' _ _ _ _ =>
                  injection he with eT em eαs eτs eυs
                  subst eT; subst em; subst eαs; subst eτs; subst eυs; subst he'
                  exact ihadt.1 _ hΓ (Nat.lt_succ_self _) hadt'
              | bot he he' hc =>
                  subst he; subst he'
                  exact .bot rfl rfl (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutBorrowDeadRight he' hdead hc =>
                  exact .mutBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | shrBorrowDeadRight he' hdead hc =>
                  exact .shrBorrowDeadRight he' hdead (Compat.trans (hbase.toCompat hD hwf) hc)
              | mutLoanRight he he' hr =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoan he _ _ | box he _ _ | shrLoanLeft he _ _ =>
                  exact nomatch he
              | shrBorrow he _ _ _ | mutLoan he _ _ _ | tuple he _ _ _ | mutLoanDeadLeft he _ _ _ =>
                  exact nomatch he
              | mutBorrow he _ _ _ _ =>
                  exact nomatch he
              | adt he _ _ _ _ _ =>
                  exact nomatch he
              | adtStruct he _ _ _ _ _ _ =>
                  exact nomatch he
        · intro n
          induction n with
          | zero => exact fun _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' w hΓ hsz g
              cases g with
              | refl he => subst he; exact hbase.mono hΓ
              | adt he he' hd' hlenα' hα' hlenτ' hτ' =>
                  injection he' with eT eαs eτs
                  subst eT; subst eαs; subst eτs; subst he; subst hfields
                  cases hd.unique hd'
                  refine .adtStruct rfl rfl hd hone
                    (ihadt.2 _ hΓ (Nat.lt_succ_self _)
                      (.adt rfl rfl hd hlenα' hα' hlenτ' hτ'))
                    rfl ?_ ?_
                  · simpa only [TypeDecl.fieldTypes, List.length_map] using hlenυ
                  · intro k hk
                    refine (ihυ k (by
                        simpa only [TypeDecl.fieldTypes, List.length_map] using hk)).2 _ hΓ
                      (Nat.lt_succ_self _) ?_
                    have hgadt : SharedSubtype D Δ Γ' _ _ :=
                      SharedSubtype.adt rfl rfl hd hlenα' hα' hlenτ' hτ'
                    have hwf1 := Value.WellFormed.adt_iff.mp hwf
                    have hwf2 := Value.WellFormed.adt_iff.mp
                      ((hgadt.wellFormed_iff hD).mpr hwf)
                    obtain ⟨⟨T_d₁, hd₁, _, hlenτ₁⟩, hargs₁⟩ := hwf1
                    obtain ⟨⟨T_d₂, hd₂, _, hlenτ₂⟩, hargs₂⟩ := hwf2
                    cases hd.unique hd₁
                    cases hd.unique hd₂
                    exact TypeDecl.fieldTypes_sharedSubtype (hD.consistent hd)
                      (hD.wfVarianceCond hd) (hD.wellFormedCtors hd)
                      ⟨hD, hlenτ₂, hlenτ₁, hargs₂, hargs₁,
                        SharedSubtypeV.map_shape hlenτ' hτ'⟩
                      hlenα' hα' hlenτ' hτ' k hk
              | consAdt he he' hd' hadt' hm hfields' hlenυ' hυ' =>
                  injection he' with eT eαs eτs
                  subst eT; subst eαs; subst eτs; subst he
                  cases hd.unique hd'
                  rw [hone] at hm
                  have hm0 := Nat.lt_one_iff.mp hm
                  subst hm0
                  rw [hfields] at hfields'
                  subst hfields'
                  exact .cons rfl rfl (ihadt.2 _ hΓ (Nat.lt_succ_self _) hadt') (by omega)
                    (fun k hk => (ihυ k (by omega)).2 _ hΓ (Nat.lt_succ_self _) (hυ' k hk))
              | mutLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanLeft he he' hs' =>
                  subst he; subst he'
                  refine .shrLoanLeft rfl rfl (ihn hΓ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he _ _ | shrBorrowDeadRight he _ _ =>
                  exact nomatch he
              | shrLoan _ he _ | box _ he _ | bot _ he _ | mutLoanRight _ he _
              | shrLoanRight _ he _ =>
                  exact nomatch he
              | shrBorrow _ he _ _ | mutLoan _ he _ _ | tuple _ he _ _ =>
                  exact nomatch he
              | mutBorrow _ he _ _ _ | cons _ he _ _ _ =>
                  exact nomatch he
              | adtStruct _ he _ _ _ _ _ =>
                  exact nomatch he
    case covariant =>
        /- at `covariant` only the two forward transports are available -/
        intro _ a b _ ih hwf
        have ih := ih hwf
        exact ⟨fun _ _ _ hΓ h => ih.1 _ hΓ (Nat.lt_succ_self _) h,
          fun _ _ _ hΓ h => ih.2 _ hΓ (Nat.lt_succ_self _) h,
          fun hp => absurd hp Variance.contravariant_not_le_covariant,
          fun hp => absurd hp Variance.contravariant_not_le_covariant⟩
    case contravariant =>
        /- the underlying derivation runs backwards, so the two motives swap -/
        intro _ a b hsub ih hwf
        have ih := ih ((hsub.wellFormed_iff hD).mpr hwf)
        exact ⟨fun hp => absurd hp Variance.covariant_not_le_contravariant,
          fun hp => absurd hp Variance.covariant_not_le_contravariant,
          fun _ _ _ hΓ h => ih.1 _ hΓ (Nat.lt_succ_self _) h,
          fun _ _ _ hΓ h => ih.2 _ hΓ (Nat.lt_succ_self _) h⟩
    case invariant =>
        intro _ a b hsub _ ih₀ ih₁ hwf
        have ih₁ := ih₁ ((hsub.wellFormed_iff hD).mp hwf)
        have ih₀ := ih₀ hwf
        exact ⟨fun _ _ _ hΓ h => ih₀.1 _ hΓ (Nat.lt_succ_self _) h,
          fun _ _ _ hΓ h => ih₀.2 _ hΓ (Nat.lt_succ_self _) h,
          fun _ _ _ hΓ h => ih₁.1 _ hΓ (Nat.lt_succ_self _) h,
          fun _ _ _ hΓ h => ih₁.2 _ hΓ (Nat.lt_succ_self _) h⟩
  exact (key h₀ hw₀).1 (sizeOf v₂ + 1) (Ctx.Le.refl Γ) (Nat.lt_succ_self _) h₁

private theorem SharedSubtype.botTrans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {τ τ_b τ' : Value}
    (hD : D.WellFormed) (hw : τ.WellFormed D Δ)
    (hleft : Subtype D Δ Γ Α τ (.bot τ_b))
    (hright : SharedSubtype D Δ Γ (.bot τ_b) τ') :
    SharedSubtype D Δ Γ τ τ' :=
  SharedSubtype.trans hD hw
    (.bot rfl rfl (hleft.toCompat hD hw).bot_right)
    hright

end BorrowCheck.BC

end
