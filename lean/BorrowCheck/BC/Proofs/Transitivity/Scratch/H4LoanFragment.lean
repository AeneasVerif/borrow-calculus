/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.H4LoanFragment —
  ⭐ laneRec module (UNREGISTERED — tell the supervisor to register
  `BorrowCheck.BC.Proofs.Transitivity.Scratch.H4LoanFragment`).

  ⭐⭐⭐ **THE MIXED-FAMILY LOAN COVERAGE INDUCTION** — `mutLoanFragment_covered`
  (`Step/Loans.lean:4930`) generalised from a UNIFORM `AllMutLoanRule` chain to a
  chain whose every element is a mut-OR-shr loan rule (`AllLoanRule`).

  ⚠ `Step/Loans.lean` is read-only; everything here is proved in-module about it.

  The engine (laneRec round 4's refutation hunt, now a lemma): **a family switch is
  structurally constrained.**  A mut compare/intro has target `mutLoan _`; a shr
  compare/elim has source `shrLoan _`; these cannot be the same middle value, so a
  mut compare/intro head **cannot** sit atop a shr-compare or shr-elim-headed tail
  — Lean's dependent pattern match eliminates those cases outright.  What remains is
  handled exactly as `mutLoanFragment_covered` does within one family, plus the
  head-independent end-read (`asMutLoanSame?`/`asShrLoanRight?`) and scan
  (`asLoanCancel?`) `cons` lemmas, which propagate regardless of the head's family.
-/
import BorrowCheck.BC.Proofs.Transitivity
import BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclineSpec

namespace BorrowCheck.BC
namespace H4LoanFragment

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- An element that is a mutable-OR-shared loan rule. -/
def Gen.IsLoanRule {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) : Prop :=
  g.IsMutLoanRule ∨ g.IsShrLoanRule

/-- A chain every element of which is a loan rule (either family). -/
def GenChain.AllLoanRule {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => Gen.IsLoanRule g
  | _, _, .cons g c => Gen.IsLoanRule g ∧ GenChain.AllLoanRule c

/-- The seven-way loan coverage disjunction. -/
def GenChain.LoanCovered {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) : Prop :=
  c.asMutLoan?.isSome = true ∨ c.asMutLoanSame?.isSome = true ∨
    c.asMutLoanDeadLeft?.isSome = true ∨ c.asShrLoan?.isSome = true ∨
    c.asShrLoanRight?.isSome = true ∨ c.asShrLoanDeadLeft?.isSome = true ∨
    c.asLoanCancel?.isSome = true

/-- ⭐ **Base case.**  A one-element loan-rule chain is covered — by the six
    single-element view lemmas via `mutLoanRule_view`/`shrLoanRule_view`. -/
theorem single_loanCovered {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : Gen.IsLoanRule g) : GenChain.LoanCovered (GenChain.single g) := by
  rcases hg with hg | hg
  · rcases Gen.mutLoanRule_view g hg with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact Or.inl (GenChain.asMutLoan?_isSome_single g h)
    · exact Or.inr (Or.inl (GenChain.asMutLoanSame?_isSome_single g h))
    · exact Or.inr (Or.inr (Or.inl (GenChain.asMutLoanDeadLeft?_isSome_single g h)))
  · rcases Gen.shrLoanRule_view g hg with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl (GenChain.asShrLoan?_isSome_single g h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (GenChain.asShrLoanRight?_isSome_single g h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (GenChain.asShrLoanDeadLeft?_isSome_single g h))))))

/-- ⭐ **Head-independent propagation.**  If the tail is covered by an *end-read*
    view (`asMutLoanSame?`/`asShrLoanRight?`) or the *scan* (`asLoanCancel?`), the
    whole `cons` is covered for **any** head `g` — the three `cons` lemmas ignore
    `g`.  These are the four of the seven IH disjuncts that need no family match. -/
theorem cons_loanCovered_of_endread_scan {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (ht : t.asMutLoanSame?.isSome = true ∨ t.asShrLoanRight?.isSome = true ∨
      t.asLoanCancel?.isSome = true) :
    GenChain.LoanCovered (GenChain.cons g t) := by
  rcases ht with ht | ht | ht
  · exact Or.inr (Or.inl (GenChain.asMutLoanSame?_isSome_cons g t ht))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (GenChain.asShrLoanRight?_isSome_cons g t ht)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (GenChain.asLoanCancel?_isSome_cons g t ht))))))

/-- ⭐ **Head-elim propagation.**  If the head is a loan *elimination*, the
    `cons` is covered directly by the first-read view — the tail is irrelevant. -/
theorem cons_loanCovered_of_head_elim {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hg : g.asMutLoanDeadLeftFirst?.isSome = true ∨
      g.asShrLoanDeadLeftFirst?.isSome = true) :
    GenChain.LoanCovered (GenChain.cons g t) := by
  rcases hg with hg | hg
  · exact Or.inr (Or.inr (Or.inl (GenChain.asMutLoanDeadLeft?_isSome_cons g t hg)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (GenChain.asShrLoanDeadLeft?_isSome_cons g t hg))))))

/-! ## §2 — endpoint-shape lemmas (proved ABOUT read-only `Step/Loans.lean` views)

Each loan view's result type already carries a `PLift` on the relevant endpoint;
these lemmas project it out.  They are the vehicle for the cross-family
impossibility: a middle value cannot be both `mutLoan _` and `shrLoan _`. -/

/-- Element mut-compare ⇒ target is `mutLoan`. -/
theorem asMutLoan?_tgt {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asMutLoan?.isSome = true) : ∃ β τ', b = Value.mutLoan β τ' := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
  exact ⟨w.2.2.1, w.2.2.2.1, w.2.2.2.2.2.1.down⟩

/-- Element mut-intro ⇒ target is `mutLoan`. -/
theorem asMutLoanSameLast?_tgt {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asMutLoanSameLast?.isSome = true) : ∃ α τ', b = Value.mutLoan α τ' := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
  exact ⟨w.1, w.2.1, w.2.2.2.1.down⟩

/-- Element shr-compare ⇒ target is `shrLoan`. -/
theorem asShrLoan?_tgt {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asShrLoan?.isSome = true) : ∃ β τ', b = Value.shrLoan β τ' := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
  exact ⟨w.2.2.1, w.2.2.2.1, w.2.2.2.2.2.1.down⟩

/-- Element shr-intro ⇒ target is `shrLoan`. -/
theorem asShrLoanRightLast?_tgt {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asShrLoanRightLast?.isSome = true) : ∃ α τ', b = Value.shrLoan α τ' := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
  exact ⟨w.1, w.2.1, w.2.2.2.1.down⟩

/-- Chain mut-compare ⇒ source is `mutLoan`. -/
theorem chain_asMutLoan?_src {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (h : c.asMutLoan?.isSome = true) :
    ∃ α τ, a = Value.mutLoan α τ := by
  obtain ⟨v, _⟩ := Option.isSome_iff_exists.mp h
  exact ⟨v.1, v.2.1, v.2.2.2.2.1.down⟩

/-- Chain shr-compare ⇒ source is `shrLoan`. -/
theorem chain_asShrLoan?_src {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (h : c.asShrLoan?.isSome = true) :
    ∃ α τ, a = Value.shrLoan α τ := by
  obtain ⟨v, _⟩ := Option.isSome_iff_exists.mp h
  exact ⟨v.1, v.2.1, v.2.2.2.2.1.down⟩

/-- Chain mut-elim ⇒ source is `mutLoan`. -/
theorem chain_asMutLoanDeadLeft?_src {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (h : c.asMutLoanDeadLeft?.isSome = true) :
    ∃ α τ, a = Value.mutLoan α τ := by
  obtain ⟨v, _⟩ := Option.isSome_iff_exists.mp h
  exact ⟨v.1, v.2.1, v.2.2.2.1.down⟩

/-- Chain shr-elim ⇒ source is `shrLoan`. -/
theorem chain_asShrLoanDeadLeft?_src {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (h : c.asShrLoanDeadLeft?.isSome = true) :
    ∃ α τ, a = Value.shrLoan α τ := by
  obtain ⟨v, _⟩ := Option.isSome_iff_exists.mp h
  exact ⟨v.1, v.2.1, v.2.2.2.1.down⟩

/-- ⭐ **The cross-family impossibility**, from two incompatible middle-value
    shapes. -/
theorem no_cross {C : Prop} {m : Value} (hmut : ∃ β τ, m = Value.mutLoan β τ)
    (hshr : ∃ β τ, m = Value.shrLoan β τ) : C := by
  obtain ⟨_, _, h1⟩ := hmut; obtain ⟨_, _, h2⟩ := hshr
  rw [h1] at h2; exact absurd h2 (by simp)

/-! ## §2b — family-disjointness (a `mut` view is `none` on a `shr` rule, and
    mirror), and the classification lemmas the `pairStep` branches consume. -/

theorem mutElim_none_of_shr {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.IsShrLoanRule) : g.asMutLoanDeadLeftFirst? = none := by
  cases g with
  | base hg₀ => cases hg₀ with
      | covariant g₁ => cases g₁ <;>
          (first | rfl | exact absurd h id | simp_all [Gen.asMutLoanDeadLeftFirst?, SubtypeT.descMutLoanDeadLeft?])
      | contravariant _ => exact absurd h id
      | invariant _ _ => exact absurd h id
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | flip _ => exact absurd h id
  | both _ _ => exact absurd h id

theorem mutComp_none_of_shr {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.IsShrLoanRule) : g.asMutLoan? = none := by
  cases g with
  | base hg₀ => cases hg₀ with
      | covariant g₁ => cases g₁ <;>
          (first | rfl | exact absurd h id | simp_all [Gen.asMutLoan?, SubtypeT.descMutLoan?])
      | contravariant _ => exact absurd h id
      | invariant _ _ => exact absurd h id
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | flip _ => exact absurd h id
  | both _ _ => exact absurd h id

theorem shrElim_none_of_mut {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.IsMutLoanRule) : g.asShrLoanDeadLeftFirst? = none := by
  cases g with
  | base hg₀ => cases hg₀ with
      | covariant g₁ => cases g₁ <;>
          (first | rfl | exact absurd h id | simp_all [Gen.asShrLoanDeadLeftFirst?, SubtypeT.descShrLoanDeadLeft?])
      | contravariant _ => exact absurd h id
      | invariant _ _ => exact absurd h id
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | flip _ => exact absurd h id
  | both _ _ => exact absurd h id

theorem shrComp_none_of_mut {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.IsMutLoanRule) : g.asShrLoan? = none := by
  cases g with
  | base hg₀ => cases hg₀ with
      | covariant g₁ => cases g₁ <;>
          (first | rfl | exact absurd h id | simp_all [Gen.asShrLoan?, SubtypeT.descShrLoan?])
      | contravariant _ => exact absurd h id
      | invariant _ _ => exact absurd h id
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | flip _ => exact absurd h id
  | both _ _ => exact absurd h id

theorem isMut_of_mutElim {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hlr : Gen.IsLoanRule g) (hd : g.asMutLoanDeadLeftFirst?.isSome = true) :
    g.IsMutLoanRule := by
  rcases hlr with hm | hs
  · exact hm
  · rw [mutElim_none_of_shr g hs] at hd; exact absurd hd (by simp)

theorem isMut_of_mutComp {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hlr : Gen.IsLoanRule g) (hd : g.asMutLoan?.isSome = true) : g.IsMutLoanRule := by
  rcases hlr with hm | hs
  · exact hm
  · rw [mutComp_none_of_shr g hs] at hd; exact absurd hd (by simp)

theorem isShr_of_shrElim {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hlr : Gen.IsLoanRule g) (hd : g.asShrLoanDeadLeftFirst?.isSome = true) :
    g.IsShrLoanRule := by
  rcases hlr with hm | hs
  · rw [shrElim_none_of_mut g hm] at hd; exact absurd hd (by simp)
  · exact hs

theorem isShr_of_shrComp {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hlr : Gen.IsLoanRule g) (hd : g.asShrLoan?.isSome = true) : g.IsShrLoanRule := by
  rcases hlr with hm | hs
  · rw [shrComp_none_of_mut g hm] at hd; exact absurd hd (by simp)
  · exact hs

theorem mutBlk_none_of_shr {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.IsShrLoanRule) : g.asMutLoanB? = none := by
  cases g with
  | base hg₀ => cases hg₀ with
      | covariant g₁ => cases g₁ <;>
          (first | rfl | exact absurd h id | simp_all [Gen.asMutLoanB?, Gen.asMutLoanF?, Gen.asMutLoan?, SubtypeT.descMutLoan?])
      | contravariant _ => exact absurd h id
      | invariant _ _ => exact absurd h id
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | flip _ => exact absurd h id
  | both _ _ => exact absurd h id

theorem shrBlk_none_of_mut {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.IsMutLoanRule) : g.asShrLoanB? = none := by
  cases g with
  | base hg₀ => cases hg₀ with
      | covariant g₁ => cases g₁ <;>
          (first | rfl | exact absurd h id | simp_all [Gen.asShrLoanB?, Gen.asShrLoanF?, Gen.asShrLoan?, SubtypeT.descShrLoan?])
      | contravariant _ => exact absurd h id
      | invariant _ _ => exact absurd h id
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | flip _ => exact absurd h id
  | both _ _ => exact absurd h id

theorem isMut_of_mutBlk {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hlr : Gen.IsLoanRule g) (hd : g.asMutLoanB?.isSome = true) : g.IsMutLoanRule := by
  rcases hlr with hm | hs
  · exact hm
  · rw [mutBlk_none_of_shr g hs] at hd; exact absurd hd (by simp)

theorem isShr_of_shrBlk {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hlr : Gen.IsLoanRule g) (hd : g.asShrLoanB?.isSome = true) : g.IsShrLoanRule := by
  rcases hlr with hm | hs
  · rw [shrBlk_none_of_mut g hm] at hd; exact absurd hd (by simp)
  · exact hs

/-! ## §3 — THE MIXED-FAMILY LOAN COVERAGE INDUCTION -/

/-- ⭐⭐⭐ **THE MIXED-FAMILY LOAN COVERAGE INDUCTION.** -/
theorem allLoanFragment_covered {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → GenChain.AllLoanRule c →
    GenChain.LoanCovered c
  | _, _, .single g, hall => single_loanCovered g hall
  | _, _, .cons g t, hall => by
      have ht := allLoanFragment_covered t hall.2
      rcases hall.1 with hgm | hgs
      · rcases Gen.mutLoanRule_view g hgm with ⟨hc, _, hgnd⟩ | ⟨hs, _, hgnd⟩ | ⟨hd, _, _⟩
        · -- g mut-COMPARE  (target = mutLoan)
          rcases ht with ih | ih | ih | ih | ih | ih | ih
          · exact Or.inl (GenChain.asMutLoan?_isSome_cons g t hc ih)
          · exact cons_loanCovered_of_endread_scan g t (Or.inl ih)
          · cases t with
            | single h =>
                have hhd := GenChain.asMutLoanDeadLeft?_head_single h ih
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (GenChain.asLoanCancel?_isSome_of_pairStep_single g h
                    (Gen.pairStep?_isSome_of_elimRight g h hgm hgnd
                      (isMut_of_mutElim h hall.2 hhd) hhd)))))))
            | cons h t' =>
                have hhd := GenChain.asMutLoanDeadLeft?_head h t' ih
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (GenChain.asLoanCancel?_isSome_of_pairStep_cons g h t'
                    (Gen.pairStep?_isSome_of_elimRight g h hgm hgnd
                      (isMut_of_mutElim h hall.2.1 hhd) hhd)))))))
          · exact no_cross (asMutLoan?_tgt g hc) (chain_asShrLoan?_src t ih)
          · exact cons_loanCovered_of_endread_scan g t (Or.inr (Or.inl ih))
          · exact no_cross (asMutLoan?_tgt g hc) (chain_asShrLoanDeadLeft?_src t ih)
          · exact cons_loanCovered_of_endread_scan g t (Or.inr (Or.inr ih))
        · -- g mut-INTRO  (target = mutLoan)
          rcases ht with ih | ih | ih | ih | ih | ih | ih
          · cases t with
            | single h =>
                have hhblk := GenChain.asMutLoan?_head_single h ih
                have hh := isMut_of_mutBlk h hall.2 hhblk
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (GenChain.asLoanCancel?_isSome_of_pairStep_single g h
                    (Gen.pairStep?_isSome_of_introLeft g h hgm hs hh
                      (Gen.asMutLoan?_isSome_of_blk h hh hhblk))))))))
            | cons h t' =>
                have hhblk := GenChain.asMutLoan?_head h t' ih
                have hh := isMut_of_mutBlk h hall.2.1 hhblk
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (GenChain.asLoanCancel?_isSome_of_pairStep_cons g h t'
                    (Gen.pairStep?_isSome_of_introLeft g h hgm hs hh
                      (Gen.asMutLoan?_isSome_of_blk h hh hhblk))))))))
          · exact cons_loanCovered_of_endread_scan g t (Or.inl ih)
          · cases t with
            | single h =>
                have hhd := GenChain.asMutLoanDeadLeft?_head_single h ih
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (GenChain.asLoanCancel?_isSome_of_pairStep_single g h
                    (Gen.pairStep?_isSome_of_elimRight g h hgm hgnd
                      (isMut_of_mutElim h hall.2 hhd) hhd)))))))
            | cons h t' =>
                have hhd := GenChain.asMutLoanDeadLeft?_head h t' ih
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (GenChain.asLoanCancel?_isSome_of_pairStep_cons g h t'
                    (Gen.pairStep?_isSome_of_elimRight g h hgm hgnd
                      (isMut_of_mutElim h hall.2.1 hhd) hhd)))))))
          · exact no_cross (asMutLoanSameLast?_tgt g hs) (chain_asShrLoan?_src t ih)
          · exact cons_loanCovered_of_endread_scan g t (Or.inr (Or.inl ih))
          · exact no_cross (asMutLoanSameLast?_tgt g hs)
              (chain_asShrLoanDeadLeft?_src t ih)
          · exact cons_loanCovered_of_endread_scan g t (Or.inr (Or.inr ih))
        · exact cons_loanCovered_of_head_elim g t (Or.inl hd)
      · rcases Gen.shrLoanRule_view g hgs with ⟨hc, _, hgnd⟩ | ⟨hs, _, hgnd⟩ | ⟨hd, _, _⟩
        · -- g shr-COMPARE  (target = shrLoan)
          rcases ht with ih | ih | ih | ih | ih | ih | ih
          · exact no_cross (chain_asMutLoan?_src t ih) (asShrLoan?_tgt g hc)
          · exact cons_loanCovered_of_endread_scan g t (Or.inl ih)
          · exact no_cross (chain_asMutLoanDeadLeft?_src t ih) (asShrLoan?_tgt g hc)
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              (GenChain.asShrLoan?_isSome_cons g t hc ih))))
          · exact cons_loanCovered_of_endread_scan g t (Or.inr (Or.inl ih))
          · cases t with
            | single h =>
                have hhd := GenChain.asShrLoanDeadLeft?_head_single h ih
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (GenChain.asLoanCancel?_isSome_of_pairStep_single g h
                    (Gen.pairStep?_isSome_of_shrElimRight g h hgs hgnd
                      (isShr_of_shrElim h hall.2 hhd) hhd)))))))
            | cons h t' =>
                have hhd := GenChain.asShrLoanDeadLeft?_head h t' ih
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (GenChain.asLoanCancel?_isSome_of_pairStep_cons g h t'
                    (Gen.pairStep?_isSome_of_shrElimRight g h hgs hgnd
                      (isShr_of_shrElim h hall.2.1 hhd) hhd)))))))
          · exact cons_loanCovered_of_endread_scan g t (Or.inr (Or.inr ih))
        · -- g shr-INTRO  (target = shrLoan)
          rcases ht with ih | ih | ih | ih | ih | ih | ih
          · exact no_cross (chain_asMutLoan?_src t ih) (asShrLoanRightLast?_tgt g hs)
          · exact cons_loanCovered_of_endread_scan g t (Or.inl ih)
          · exact no_cross (chain_asMutLoanDeadLeft?_src t ih)
              (asShrLoanRightLast?_tgt g hs)
          · cases t with
            | single h =>
                have hhblk := GenChain.asShrLoan?_head_single h ih
                have hh := isShr_of_shrBlk h hall.2 hhblk
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (GenChain.asLoanCancel?_isSome_of_pairStep_single g h
                    (Gen.pairStep?_isSome_of_shrIntroLeft g h hgs hs hh
                      (Gen.asShrLoan?_isSome_of_blk h hh hhblk))))))))
            | cons h t' =>
                have hhblk := GenChain.asShrLoan?_head h t' ih
                have hh := isShr_of_shrBlk h hall.2.1 hhblk
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (GenChain.asLoanCancel?_isSome_of_pairStep_cons g h t'
                    (Gen.pairStep?_isSome_of_shrIntroLeft g h hgs hs hh
                      (Gen.asShrLoan?_isSome_of_blk h hh hhblk))))))))
          · exact cons_loanCovered_of_endread_scan g t (Or.inr (Or.inl ih))
          · cases t with
            | single h =>
                have hhd := GenChain.asShrLoanDeadLeft?_head_single h ih
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (GenChain.asLoanCancel?_isSome_of_pairStep_single g h
                    (Gen.pairStep?_isSome_of_shrElimRight g h hgs hgnd
                      (isShr_of_shrElim h hall.2 hhd) hhd)))))))
            | cons h t' =>
                have hhd := GenChain.asShrLoanDeadLeft?_head h t' ih
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (GenChain.asLoanCancel?_isSome_of_pairStep_cons g h t'
                    (Gen.pairStep?_isSome_of_shrElimRight g h hgs hgnd
                      (isShr_of_shrElim h hall.2.1 hhd) hhd)))))))
          · exact cons_loanCovered_of_endread_scan g t (Or.inr (Or.inr ih))
        · exact cons_loanCovered_of_head_elim g t (Or.inr hd)

end H4LoanFragment
end BorrowCheck.BC

/-! ## AUDIT — scope BY FILE PATH; wrapping control (defect 7). -/

section Audit
#print axioms BorrowCheck.BC.H4LoanFragment.single_loanCovered
#print axioms BorrowCheck.BC.H4LoanFragment.cons_loanCovered_of_endread_scan
#print axioms BorrowCheck.BC.H4LoanFragment.cons_loanCovered_of_head_elim
#print axioms BorrowCheck.BC.H4LoanFragment.allLoanFragment_covered
-- ⭐ wrap-exercising positive control (defect 7): carries a wrapped sorryAx.
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
