/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LoanEngine — laneThird.

  ⭐⭐ **The endpoint-typing ENGINE (per-element), `hT`-free, `sorryAx`-free.**

  The corrected engine (T41): a loan-shaped SOURCE is read ONLY by loan rules or the
  arbitrary-source loan intros — congruence rules pin their source to a non-loan shape
  (dependent-match refuted), and the forgettable-source rules that COULD read a loan
  (`bot`/`mutBorrowDeadRight`/`shrBorrowDeadRight`) are **forget-gates** and so excluded on a
  `¬AnyGate` chain.  The gate exclusion is stated RULE-LEVEL (`IsGateRule`, the keying of
  `asForgetGate?`), keeping the engine free of the dependent-`asForgetGate?` `Eq.rec`.

  ⛔ Does NOT use `Forgettable.ofSubtypeT` (`sorryAx`-tainted).  Axiom-clean.

  ⚠ The two engine proofs enumerate all `SubtypeT` constructors mechanically
  (`cases h <;> simp_all [<rule predicates>]`): loan rules discharge the goal disjunct,
  gate rules contradict `hg`, `refl` contradicts `hnr`, and every other rule pins its source
  to a non-`loan` shape that `simp_all` refutes against the fixed `mutLoan`/`shrLoan` source.
-/
import BorrowCheck.BC.Proofs.Transitivity.ForgetBack

namespace BorrowCheck.BC

/-- **The `mutLoanRight` intro rule** (the one loan intro EXCLUDED from `Is{Mut,Shr}LoanRule`). -/
def SubtypeT.IsMutLoanRightRule {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} :
    SubtypeT D Δ Γ a b → Prop
  | .mutLoanRight _ _ _ _ => True
  | _ => False

/-- **The reflexivity rule** (excluded on the `NoRefl` residue). -/
def SubtypeT.IsReflRule {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} :
    SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | _ => False

/-- **The three forget-GATE rules** — exactly the constructors `SubtypeVT.asForgetGate?` reads
    (`ForgetBack.lean:217`).  Rule-level keying of "is a forget-gate". -/
def SubtypeT.IsGateRule {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} :
    SubtypeT D Δ Γ a b → Prop
  | .bot _ _ _ _ => True
  | .mutBorrowDeadRight _ _ _ _ _ => True
  | .shrBorrowDeadRight _ _ _ _ => True
  | _ => False

namespace Block1LoanEngine

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- ⭐⭐ **ENGINE (mut source):** an element whose SOURCE is `mutLoan`, NOT a forget-gate rule
    and NOT `refl`, is a loan rule or `mutLoanRight`. -/
theorem loanRuleOrRight_of_mutLoanSource {α : Option Lifetime} {τ b : Value}
    (h : SubtypeT D Δ Γ (.mutLoan α τ) b)
    (hg : ¬ h.IsGateRule) (hnr : ¬ h.IsReflRule) :
    h.IsMutLoanRule ∨ h.IsShrLoanRule ∨ h.IsMutLoanRightRule := by
  cases h <;>
    simp_all [SubtypeT.IsMutLoanRule, SubtypeT.IsShrLoanRule,
      SubtypeT.IsMutLoanRightRule, SubtypeT.IsReflRule, SubtypeT.IsGateRule] <;>
    contradiction

/-- ⭐⭐ **ENGINE (shr source):** the shared mirror, stated from `shrLoan`'s own source. -/
theorem loanRuleOrRight_of_shrLoanSource {α : Option Lifetime} {τ b : Value}
    (h : SubtypeT D Δ Γ (.shrLoan α τ) b)
    (hg : ¬ h.IsGateRule) (hnr : ¬ h.IsReflRule) :
    h.IsMutLoanRule ∨ h.IsShrLoanRule ∨ h.IsMutLoanRightRule := by
  cases h <;>
    simp_all [SubtypeT.IsMutLoanRule, SubtypeT.IsShrLoanRule,
      SubtypeT.IsMutLoanRightRule, SubtypeT.IsReflRule, SubtypeT.IsGateRule] <;>
    contradiction


/-! # §2 — the two per-element bridges (chain certificate ⇒ per-element hypothesis) -/

/-- ⭐ **Bridge (a) forward:** a gate rule fires `asForgetGate?` (the `Eq.rec` handled once,
    via the shipped `asForgetGate?_isSome_*` lemmas). -/
theorem asForgetGate?_isSome_of_isGateRule {a b : Value} (h : SubtypeT D Δ Γ a b)
    (hg : h.IsGateRule) :
    (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant h)).asForgetGate?.isSome = true := by
  cases h with
  | bot hv hv' hf hc => exact Gen.asForgetGate?_isSome_bot hv hv' hf hc
  | mutBorrowDeadRight hv' hd hf hpc hc =>
      exact Gen.asForgetGate?_isSome_mutBorrowDeadRight hv' hd hf hpc hc
  | shrBorrowDeadRight hv' hd hf hc =>
      exact Gen.asForgetGate?_isSome_shrBorrowDeadRight hv' hd hf hc
  | _ => exact absurd hg not_false

/-- ⭐ **Bridge (a):** a non-gate element (`asForgetGate? = none`) is not a gate rule. -/
theorem not_isGateRule_of_asForgetGate?_none {a b : Value} (h : SubtypeT D Δ Γ a b)
    (hng : (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant h)).asForgetGate? = none) :
    ¬ h.IsGateRule := fun hg => by
  have := asForgetGate?_isSome_of_isGateRule h hg
  rw [hng] at this; exact absurd this (by simp)

/-- ⭐ **Bridge (b):** a non-refl element (`isRefl? = none`) is not the refl rule. -/
theorem not_isReflRule_of_isRefl?_none {a b : Value} (h : SubtypeT D Δ Γ a b)
    (hnr : (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant h)).isRefl? = none) :
    ¬ h.IsReflRule := fun hr => by
  cases h with
  | refl he => simp [Gen.isRefl?] at hnr
  | _ => exact absurd hr not_false

end Block1LoanEngine
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1LoanEngine.loanRuleOrRight_of_mutLoanSource
#print axioms BorrowCheck.BC.Block1LoanEngine.loanRuleOrRight_of_shrLoanSource
#print axioms BorrowCheck.BC.Block1LoanEngine.not_isGateRule_of_asForgetGate?_none
#print axioms BorrowCheck.BC.Block1LoanEngine.not_isReflRule_of_isRefl?_none
end Audit
