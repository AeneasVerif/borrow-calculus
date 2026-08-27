import BorrowCheck.BC.Proofs.Transitivity.Scratch.Compose3

/-! # ⛔⛔⛔ THE FOUR `PartnerForget` ROWS — the residue is **NOT** `TransAll`.  It is **worse**.

The commissioned question:

> ⭐ *"Is `mutBorrowLegP_iff_transAll` true of ALL FOUR `PartnerForget` rows — is the residue
> EXACTLY transitivity?  The four are `bot`, `mutBorrowDeadRight`, `shrBorrowDeadRight`,
> `mutLoanRight`."*

## ⭐⭐⭐ THE ANSWER: **NO — and the reason is stronger than either branch anticipated.**

⛔ The residue of the four rows is **not** `TransAll`.  ⭐ It is **`PartnerForget` itself** — the
conjunct's own global statement, verbatim.

**Why**, and it is a fact about the constructors, not about a measure.  Open all four
(`BC/Subtyping.lean`) and count their **`Subtype` premises**:

| rule | `Subtype` premises | ⇒ the `PartnerForget` row's induction hypotheses |
|---|---|---|
| `Subtype-Bot` | ⛔ **NONE** (`Forgettable D Δ Γ false τ` and `Compat D τ_b τ`) | ⛔ **none at all** |
| `Subtype-MutableBorrow-Dead-Right` | ⛔ **NONE** (`LftDead`, `Forgettable … false v₀`, two `Compat`s) | ⛔ **none at all** |
| `Subtype-SharedBorrow-Dead-Right` | ⛔ **NONE** (`LftDead`, `Forgettable … false v₀`, one `Compat`) | ⛔ **none at all** |
| `Subtype-MutableLoan-Right` | ⚠ **one**, `Subtype D Δ (Γ.kill α) τ τ'` — at the **SAME source `τ`**, in the **KILLED** context | ⚠ `PartnerForget D Δ (Γ.kill α) τ` — the goal at an **unreachable** context |

⇒ ⭐⭐⭐ **THE SAME STRUCTURAL FEATURE BOTH CREATES THE NEED AND DESTROYS THE SUPPLY.**  These are
*exactly* the four rules that carry a `Forgettable` premise **on their source** — caveat 2's four —
and carrying a `Forgettable` premise **instead of** a `Subtype` premise is precisely what leaves the
`PartnerForget` conjunct with nothing to recurse on.

## ⇒ WHICH BRANCH OF THE COMMISSION FIRES

The commission offered two:
* *"If all four reduce to `TransAll`, the `Prop`-level route is dead by CONTENT."*
* *"If some do not, the blocker shrinks."*

⛔ **Neither, and the first is fired in a stronger form.**  The route is dead by content — ⭐ but not
because the residue is *the other* theorem; **because it is the SAME theorem.**  ⇒ *"no rank could
work"* is established without reference to any rank: ⛔ **there is nothing for a rank to measure.**

⚠ **The blocker does NOT shrink**: all four are the same obligation, and §2 proves `bot`'s is
`↔`-equivalent to a global statement with no descent in it.
-/

namespace BorrowCheck.BC
namespace PartnerForgetRows

open TransPortInfra BundleElim BundleCasesRest BundleGapShape

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ## §1 — THE GLOBAL STATEMENT THE ROWS REDUCE TO -/

/-- ⛔ **`ForgetBackAll` restricted to `false`-forgettable targets.**  ⚠ Note there is **no
    derivation and no descent anywhere in it** — it quantifies over `x` and over every partner
    reaching `x`. -/
def ForgetBackAllOfFalse (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : LftCtx} {x : Value}, Forgettable D Δ Γ false x → PartnerForget D Δ Γ x

/-- ⭐ It is implied by the unrestricted statement, so it is **not** a new object — it is
    `BundleGap.ForgetBackAll` with one hypothesis added. -/
theorem forgetBackAllOfFalse_of_forgetBackAll (H : BundleGap.ForgetBackAll D Δ) :
    ForgetBackAllOfFalse D Δ := by
  intro Γ x _ Γ' ins w _ g hf
  exact H g hf

/-! ## §2 — ⭐⭐⭐ `Subtype-Bot`'s ROW **IS** THAT STATEMENT — both directions -/

/-- `Subtype-Bot`'s `PartnerForget` row, **with its full binder list**.
    ⛔ Both premises are the rule's own, and **neither is a `Subtype` derivation**, so there is no
    induction hypothesis to write down. -/
def PFRowBot (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : LftCtx} {τ τ_b : Value},
    Forgettable D Δ Γ false τ → Compat D τ_b τ → PartnerForget D Δ Γ τ

/-- ⇐ trivial: the row simply drops the `Compat`. -/
theorem pfRowBot_of_forgetBackAllOfFalse (H : ForgetBackAllOfFalse D Δ) : PFRowBot D Δ :=
  fun {_ _ _} hf _ => H hf

/-- ⭐⭐⭐ ⇒ **and the row gives the global statement back**, because the `Compat` it also demands is
    free (`Compat.refl'`).  ⇒ ⛔ **the row carries no content beyond the statement itself.** -/
theorem forgetBackAllOfFalse_of_pfRowBot (H : PFRowBot D Δ) : ForgetBackAllOfFalse D Δ :=
  fun {_ x} hf => H hf (Compat.refl' x)

/-- ⛔⛔ **`Subtype-Bot`'s row ↔ the global statement.**  ⇒ **not `TransAll`; the conjunct itself.** -/
theorem pfRowBot_iff : PFRowBot D Δ ↔ ForgetBackAllOfFalse D Δ :=
  ⟨forgetBackAllOfFalse_of_pfRowBot, pfRowBot_of_forgetBackAllOfFalse⟩

/-! ## §3 — THE TWO DEAD-RIGHT ROWS — ⚠ implied by it, and ⛔ **not assumed to transfer** -/

/-- `Subtype-MutableBorrow-Dead-Right`'s row, full binder list.  ⛔ Again **no `Subtype` premise**. -/
def PFRowMutBorrowDeadRight (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : LftCtx} {v₀ : Value} {α : Option Lifetime} {τ_p τ_c : Value},
    LftDead Γ α → Forgettable D Δ Γ false v₀ →
    Compat D τ_p τ_c → Compat D v₀ (.mutBorrow α τ_p τ_c) →
    PartnerForget D Δ Γ v₀

/-- `Subtype-SharedBorrow-Dead-Right`'s row, full binder list. -/
def PFRowShrBorrowDeadRight (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : LftCtx} {v₀ : Value} {α : Option Lifetime} {τ : Value},
    LftDead Γ α → Forgettable D Δ Γ false v₀ →
    Compat D v₀ (.shrBorrow α τ) →
    PartnerForget D Δ Γ v₀

theorem pfRowMutBorrowDeadRight_of (H : ForgetBackAllOfFalse D Δ) :
    PFRowMutBorrowDeadRight D Δ :=
  fun {_ _ _ _ _} _ hf _ _ => H hf

theorem pfRowShrBorrowDeadRight_of (H : ForgetBackAllOfFalse D Δ) :
    PFRowShrBorrowDeadRight D Δ :=
  fun {_ _ _ _} _ hf _ => H hf

/-! ⚠⚠ **The converses are NOT claimed, and the discipline that caught this lane twice says why.**
Recovering the global statement from a dead-right row would need a `Compat D v₀ (.mutBorrow …)`
(resp. `(.shrBorrow …)`) **for an arbitrary `v₀`**, and ⛔ `Compat` supplies no such witness — its
`refl` trick, which is what makes `bot`'s converse work, is unavailable because the target's shape
is pinned by the rule.  ⇒ ⛔ **these two rows are implied by the statement and not proved equal to
it**; they are recorded as *"no descent available"*, which is what §0's table establishes
independently of any `↔`. -/

/-! ## §4 — ⚠ `Subtype-MutableLoan-Right`'s ROW: the one with an IH, and ⛔ it is the goal itself -/

/-- `Subtype-MutableLoan-Right`'s row, **with its full binder list, IH included**.
    ⭐ This is the only one of the four with a `Subtype` premise, hence the only one with an
    induction hypothesis — and the IH's `PartnerForget` sits at `Γ.kill α`, on the **same value `τ`**. -/
def PFRowMutLoanRight (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : LftCtx} {α : Option Lifetime} {τ τ' : Value},
    Subtype D Δ (Γ.kill α) τ τ' → Forgettable D Δ Γ true τ →
    Bundle D Δ (Γ.kill α) τ τ' →
    ForgetBack D Δ (Γ.kill α) τ τ' →
    PartnerForget D Δ (Γ.kill α) τ →          -- ⭐ the IH
    PartnerForget D Δ Γ τ

theorem pfRowMutLoanRight_of (H : BundleGap.ForgetBackAll D Δ) :
    PFRowMutLoanRight D Δ := by
  intro Γ α τ τ' _ _ _ _ _ Γ' ins w _ g hf
  exact H g hf

/-- ⛔⛔ **The IH is the goal.**  At `α = none`, `LftCtx.kill Γ none = Γ` **definitionally**, so the
    row's induction hypothesis and its conclusion are the **same proposition** — the row is
    discharged by `id` and establishes nothing.

    ⇒ ⭐ whatever content the row has must come from `α ≠ none`; and there the IH sits at
    `Γ.kill α`, which is **above** `Γ` in `Ctx.Le` (`Ctx.Le.kill_self`), while `Forgettable` and
    `PartnerForget` transport **upward only**.  ⛔ **There is no descent.** -/
theorem pfRowMutLoanRight_ih_is_goal :
    ∀ {Γ : LftCtx} {τ τ' : Value},
      Subtype D Δ (Γ.kill none) τ τ' → Forgettable D Δ Γ true τ →
      Bundle D Δ (Γ.kill none) τ τ' → ForgetBack D Δ (Γ.kill none) τ τ' →
      PartnerForget D Δ (Γ.kill none) τ → PartnerForget D Δ Γ τ :=
  fun _ _ _ _ ih => ih

/-- ⭐ …and the context direction that makes `α ≠ none` no better: killing only ever moves **up**. -/
theorem kill_is_upward (Γ : LftCtx) (α : Option Lifetime) : Ctx.Le Γ (Γ.kill α) :=
  Ctx.Le.kill_self Γ α

/-! ## §5 — ⛔ THE VERDICT, AND WHAT IT IS A VERDICT **ABOUT**

⚠ Naming the object, per the rule this lane earned the hard way:

* **Object**: the `PartnerForget` conjunct's rows at `bot`, `mutBorrowDeadRight`,
  `shrBorrowDeadRight`, `mutLoanRight`, each **with its full binder list**.
* **Verdict**: ⛔ the residue is **not** `TransAll`.  ⭐ For `bot` it is **`↔` the conjunct's own
  global statement** (§2); for the two dead-right rows it is that statement with no descent
  available (§3); for `mutLoanRight` the sole IH **is** the goal (§4).
* ⛔ **Not claimed**: that the two dead-right rows are `↔`-equivalent to the statement (their
  converse needs a `Compat` witness `Compat` does not supply), nor anything about the other 15
  `PartnerForget` rows, several of which plainly close.

⇒ ⭐⭐⭐ **One row failing is enough** — a `motive_1` conjunct must hold at **every** constructor —
and here **four** fail, for one shared structural reason.  ⇒ **the `Prop`-level structural route is
dead by CONTENT**, and no choice of rank can revive it, because ⛔ **at these four rules there is
nothing for a rank to measure.**

⛔ **Doctrine 21**: nothing here is inhabited.  Every theorem above is `sorryAx`-free **and
conditional**, and `ForgetBackAllOfFalse` is an **open** statement, not a supplier.
-/

end PartnerForgetRows
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.PartnerForgetRows.forgetBackAllOfFalse_of_forgetBackAll
#print axioms BorrowCheck.BC.PartnerForgetRows.pfRowBot_iff
#print axioms BorrowCheck.BC.PartnerForgetRows.pfRowMutBorrowDeadRight_of
#print axioms BorrowCheck.BC.PartnerForgetRows.pfRowShrBorrowDeadRight_of
#print axioms BorrowCheck.BC.PartnerForgetRows.pfRowMutLoanRight_of
#print axioms BorrowCheck.BC.PartnerForgetRows.pfRowMutLoanRight_ih_is_goal
#print axioms BorrowCheck.BC.PartnerForgetRows.kill_is_upward
end Audit
