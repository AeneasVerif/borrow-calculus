import BorrowCheck.BC.Proofs.Transitivity.Scratch.BundleAdtCases

/-! # ⛔ THE ONE REMAINING GAP, AS A SINGLE GLOBAL STATEMENT

All **27** cases of the `Subtype.rec` structural recursion are now written and
`sorryAx`-free (`ForgetBackCases`, `ForgetBackLemmaRows`, `BundleCasesRest`,
`BundleAdtCases`, plus the eleven pre-existing `TransPortCases*`).

⭐ **Four of them — and only four — are conditional**, on
`BundleCasesRest.PartnerForget`.  This module states the *global* object those
four instantiate, and checks that it does instantiate them.

⛔⛔ **This is NOT an assembly of `CompLRSupplier.BundleSupplied`, and must not be
read as one.**  It records **one** fact: the four conditional cases are conditional
on **one** statement, not four, and that statement has a name and a type.
-/

namespace BorrowCheck.BC
namespace BundleGap

open TransPortInfra BundleElim BundleCasesRest

/-- ⛔ **The single global object the structural route does not supply.**

    Backward forgettability along an arbitrary subtyping derivation.  This is
    exactly the content of the shipped `Subtype.forgettable_left` /
    `Forgettable.of_subtype`, which are ⛔ **`sorryAx`-tainted** (measured
    Addenda 40 and 44) because their route runs through `Subtype.trans`.

    ⭐ It is *true*; what this lane establishes is that a `Subtype.rec`
    **structural** recursion cannot produce it, because the four rules that need
    it need it **about the partner's derivation**, not about a sub-derivation of
    the one being recursed on. -/
def ForgetBackAll (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : LftCtx} {ins : Bool} {w x : Value},
    Subtype D Δ Γ w x → Forgettable D Δ Γ ins x → Forgettable D Δ Γ ins w

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- ⭐ **One statement, not four.**  `ForgetBackAll` instantiates
    `PartnerForget` at **every** context and **every** source, so the four
    conditional family-A cases are conditional on this single fact. -/
theorem partnerForget_of_forgetBackAll (H : ForgetBackAll D Δ)
    (Γ : LftCtx) (x : Value) : PartnerForget D Δ Γ x :=
  fun _ g hf => H g hf

/-! ## The four consumers, discharged against the global statement

⭐ Each line below is a **positive control**: it fails to elaborate if the
case lemma's hypothesis is not the one `ForgetBackAll` supplies. -/

section Consumers

variable {Γ : LftCtx}

/-- `Subtype-Bot`'s `Bundle`, given the global statement. -/
theorem bundle_bot_of (H : ForgetBackAll D Δ) (hD : D.WellFormed)
    {v₀ v₁ τ τ_b : Value} (he₀ : v₀ = τ) (he₁ : v₁ = .bot τ_b)
    (hfg : Forgettable D Δ Γ false τ) (hcp : Compat D τ_b τ)
    (hwf : v₀.WellFormed D Δ) : Bundle D Δ Γ v₀ v₁ :=
  bundle_bot hD he₀ he₁ hfg hcp (partnerForget_of_forgetBackAll H Γ τ) hwf

/-- `Subtype-MutableBorrow-Dead-Right`'s `Bundle`, given the global statement. -/
theorem bundle_mutBorrowDeadRight_of (H : ForgetBackAll D Δ) (hD : D.WellFormed)
    {v₀ v₁ : Value} {α : Option Lifetime} {τ_p τ_c : Value}
    (he₁ : v₁ = .mutBorrow α τ_p τ_c) (hdead : LftDead Γ α)
    (hfg : Forgettable D Δ Γ false v₀) (hpc : Compat D τ_p τ_c)
    (hcp : Compat D v₀ (.mutBorrow α τ_p τ_c))
    (hwf : v₀.WellFormed D Δ) : Bundle D Δ Γ v₀ v₁ :=
  bundle_mutBorrowDeadRight hD he₁ hdead hfg hpc hcp
    (partnerForget_of_forgetBackAll H Γ v₀) hwf

/-- `Subtype-SharedBorrow-Dead-Right`'s `Bundle`, given the global statement. -/
theorem bundle_shrBorrowDeadRight_of (H : ForgetBackAll D Δ) (hD : D.WellFormed)
    {v₀ v₁ : Value} {α : Option Lifetime} {τ : Value}
    (he₁ : v₁ = .shrBorrow α τ) (hdead : LftDead Γ α)
    (hfg : Forgettable D Δ Γ false v₀)
    (hcp : Compat D v₀ (.shrBorrow α τ))
    (hwf : v₀.WellFormed D Δ) : Bundle D Δ Γ v₀ v₁ :=
  bundle_shrBorrowDeadRight hD he₁ hdead hfg hcp
    (partnerForget_of_forgetBackAll H Γ v₀) hwf

/-- `Subtype-MutableLoan-Right`'s `Bundle`, given the global statement. -/
theorem bundle_mutLoanRight_of (H : ForgetBackAll D Δ) (hD : D.WellFormed)
    {v₀ v₁ τ τ' : Value} {α : Option Lifetime}
    (he₀ : v₀ = τ) (he₁ : v₁ = .mutLoan α τ')
    (hr : Subtype D Δ (Γ.kill α) τ τ')
    (hfg : Forgettable D Δ Γ true τ)
    (ih : Bundle D Δ (Γ.kill α) τ τ')
    (ihInnerForget : ForgetBack D Δ (Γ.kill α) τ τ')
    (hwf : v₀.WellFormed D Δ) : Bundle D Δ Γ v₀ v₁ :=
  bundle_mutLoanRight hD he₀ he₁ hr hfg ih ihInnerForget
    (partnerForget_of_forgetBackAll H Γ τ) hwf

end Consumers

/-! ## ⛔ WHAT IS **NOT** HERE, DELIBERATELY

⛔ **No `CompLRSupplier.BundleSupplied` assembly.**  ⚠ The ban's stated condition
(*"until the cases actually exist"*) is now met, but a complete assembly is
**impossible** while `ForgetBackAll` is open, and an assembly that quietly dropped
it would be exactly the vacuity this lane has declined six rounds running.

⛔ **No claim that `ForgetBackAll` is unprovable.**  It is provable — the shipped
`SubtypeTTrans.ForgetBackChain` proves it, jointly with `ComposeChain`, under a
**shared lexicographic triple** whose third component is
`st.chain.mass + st.hf.size`.  ⭐ That `+ st.hf.size` is the shipped code's own
record that transitivity and backward forgettability must share one measure —
which is precisely why the *structural* route cannot separate them.
-/

end BundleGap
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.BundleGap.partnerForget_of_forgetBackAll
#print axioms BorrowCheck.BC.BundleGap.bundle_bot_of
#print axioms BorrowCheck.BC.BundleGap.bundle_mutBorrowDeadRight_of
#print axioms BorrowCheck.BC.BundleGap.bundle_shrBorrowDeadRight_of
#print axioms BorrowCheck.BC.BundleGap.bundle_mutLoanRight_of
end Audit
