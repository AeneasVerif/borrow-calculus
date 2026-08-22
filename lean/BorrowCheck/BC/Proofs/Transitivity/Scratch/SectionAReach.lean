import BorrowCheck.BC.Proofs.Transitivity.SubtypeTReachable

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.SectionAReach —
  **are §A chains — those holding a `Gen.flip (Gen.subst … at a mutBorrow …)` —
  ever `GenChain.Reachable`?**

  ## ⚠⚠⚠ ANSWER: the "never reachable" hope is **NOT** available.  The
  mechanism that builds §A is machine-checked below, and it is a `Reachable`
  constructor's own conclusion.

  ## The production path, in three links

  1. **`Gen.asMutBorrowBlkF?` accepts a `subst` block and returns a promise
     element that is ITSELF A BLOCK.**  Its `subst` arm (`Step/Loans.lean:1561`)
     builds `.subst T_d σp αs αs' τs τs' …` for the promise half — **not** a
     `Gen.base`.  So if the block sits at `σ = .mutBorrow β₀ σp σc` with
     `σp` itself a `.mutBorrow`, **the promise element is a `subst` at a
     `mutBorrow`.**
  2. **`GenChain.reverse` wraps EVERY element in `Gen.flip`**
     (`SubtypeTGen.lean:431-449`: `| .single g => .single g.flip`).  So the
     reversed promise chain holds **`Gen.flip (Gen.subst … at a mutBorrow …)`**
     — literally §A.
  3. ⚠⚠ **`GenChain.Reachable.mutBorrowSpliceEnd`'s conclusion contains
     `v.<promise>.reverse`** (`SubtypeTReachable.lean:237-244`).  So the §A
     element is inside a chain the inductive itself declares `Reachable`.

  ⚠ **`mutBorrowSplice`/`mutBorrowSpliceEnd` are the ONLY constructors on this
  path, and they are the only ones using `asMutBorrowBlkF?`** — the view that
  accepts blocks.  `Reachable.mutBorrowPromise` uses `GenChain.asMutBorrow?`,
  whose `subst` arm is `none`, so it cannot produce a block promise at all.
  **The route is unique, and it is open.**

  ## ⚠ What remains, stated honestly

  The theorem below is **conditional on the source chain being `Reachable`**.
  It does not manufacture that hypothesis.  But it is not a remote condition:
  `Scratch/BlockAdjacency.lean:268` (`block_special_adjacency_reachable`)
  already machine-checks a **reachable** chain that is **not**
  `AllUses GenKinds.allBase`, i.e. one that **holds a `Gen.subst`**, obtained
  from `Reachable.entry` by a single `Reachable.adtField` descent.  ⚠ And
  `Scratch/CovBaseResidue.lean:40` records the same in prose: *"ADT descents, so
  'no `Gen.subst`' is not a theorem about reachable chains."*

  > ⚠⚠ **So the honest verdict is: §A is reachable as soon as any reachable
  > covariant chain is accepted by `asMutBorrowBlkF?` carrying a block at a
  > nested `mutBorrow` — and reachable block-bearing chains already exist in the
  > tree.  A proof that §A is NEVER reachable would have to refute that, and
  > this module shows what it is up against.**

  ⚠ I did **not** assume the convenient answer, as the brief warned.  What is
  proved here is the mechanism, by `rfl` and by the constructor itself.
-/

namespace BorrowCheck.BC
namespace SectionAReach

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the §A predicate, defined THROUGH the block predicate

⚠ Defining `IsSectionA` as `| .flip g => IsSubstMutBorrow g` rather than by a
nested pattern makes the key step (`§2`) hold by `rfl` **by construction**,
instead of relying on two independently-written matchers being definitionally
equal.  The controls in §5 confirm the predicate still discriminates.
-/

/-- **A `Gen.subst` block standing at a `mutBorrow`.** -/
def Gen.IsSubstMutBorrow {p : Variance} {a b : Value} :
    Gen D Δ Γ p a b → Prop
  | .subst _ (.mutBorrow _ _ _) _ _ _ _ _ _ _ _ _ _ _ => True
  | _ => False

/-- **The §A element shape**: a `Gen.flip` whose body is such a block. -/
def Gen.IsSectionA {p : Variance} {a b : Value} :
    Gen D Δ Γ p a b → Prop
  | .flip g => Gen.IsSubstMutBorrow g
  | _ => False

/-- **A chain holds a §A element.** -/
def GenChain.HasSectionA {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => Gen.IsSectionA g
  | _, _, .cons g t => Gen.IsSectionA g ∨ GenChain.HasSectionA t

/-- **A chain holds a `subst` block at a `mutBorrow`.** -/
def GenChain.HasSubstMutBorrow {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => Gen.IsSubstMutBorrow g
  | _, _, .cons g t => Gen.IsSubstMutBorrow g ∨ GenChain.HasSubstMutBorrow t

/-! ## §2 — link 2: reversal turns such a block into a §A element -/

/-- ✅ **The key step, by `rfl`**: flipping a `subst`-at-`mutBorrow` block yields
    a §A element. -/
theorem isSectionA_flip {p : Variance} {a b : Value} {g : Gen D Δ Γ p a b}
    (h : Gen.IsSubstMutBorrow g) : Gen.IsSectionA g.flip := h

/-- `HasSectionA` survives `reverseAux` when the accumulator already has it. -/
theorem hasSectionA_reverseAux_acc {p : Variance} {d : Value} :
    {m b : Value} → (t : GenChain D Δ Γ p m b) →
    (acc : GenChain D Δ Γ p.reverse m d) → GenChain.HasSectionA acc →
    GenChain.HasSectionA (GenChain.reverseAux t acc)
  | _, _, .single _, _, h => Or.inr h
  | _, _, .cons _ t, acc, h =>
      hasSectionA_reverseAux_acc t (GenChain.cons _ acc) (Or.inr h)

/-- …and `reverseAux` creates it from a block anywhere in the reversed chain. -/
theorem hasSectionA_reverseAux {p : Variance} {d : Value} :
    {m b : Value} → (t : GenChain D Δ Γ p m b) →
    (acc : GenChain D Δ Γ p.reverse m d) → GenChain.HasSubstMutBorrow t →
    GenChain.HasSectionA (GenChain.reverseAux t acc)
  | _, _, .single g, _, h => Or.inl (isSectionA_flip h)
  | _, _, .cons g t, acc, h =>
      match h with
      | Or.inl hg =>
          hasSectionA_reverseAux_acc t (GenChain.cons g.flip acc)
            (Or.inl (isSectionA_flip hg))
      | Or.inr ht => hasSectionA_reverseAux t (GenChain.cons g.flip acc) ht

/-- ✅✅ **Reversal of any chain holding a `subst`-at-`mutBorrow` block is a §A
    chain.**  This is link 2 in full generality — not just for one-element
    promise chains. -/
theorem hasSectionA_reverse {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
    GenChain.HasSubstMutBorrow c → GenChain.HasSectionA c.reverse
  | _, _, .single g, h => isSectionA_flip h
  | _, _, .cons g t, h =>
      match h with
      | Or.inl hg =>
          hasSectionA_reverseAux_acc t (GenChain.single g.flip)
            (isSectionA_flip hg)
      | Or.inr ht => hasSectionA_reverseAux t (GenChain.single g.flip) ht

/-! ## §3 — ⚠⚠ link 3: the constructor's own conclusion

`mutBorrowSpliceEnd` splices `content ++ [base h] ++ promise.reverse`.  §2 shows
the reversed promise is §A; §3 shows the splice keeps it.
-/

/-- `HasSectionA` survives being appended on the right. -/
theorem hasSectionA_append_right {p : Variance} :
    {a b c : Value} → (s : GenChain D Δ Γ p a b) → (t : GenChain D Δ Γ p b c) →
    GenChain.HasSectionA t → GenChain.HasSectionA (s.append t)
  | _, _, _, .single _, _, h => Or.inr h
  | _, _, _, .cons _ s, t, h =>
      Or.inr (hasSectionA_append_right s t h)

/-- …and being consed onto. -/
theorem hasSectionA_cons {p : Variance} {a b c : Value}
    (g : Gen D Δ Γ p a b) (t : GenChain D Δ Γ p b c)
    (h : GenChain.HasSectionA t) : GenChain.HasSectionA (GenChain.cons g t) :=
  Or.inr h

/-! ## §4 — ⚠⚠⚠ THE VERDICT

The statement is deliberately **conditional on a reachable source chain** and
otherwise fully general: any `ch`, any `v` the view returns, any premise `h`.
-/

/-- ⚠⚠⚠ **A §A chain is `Reachable`**, whenever some reachable covariant chain
    is accepted by `GenChain.asMutBorrowBlkF?` with a promise half that is a
    one-element `subst` block at a `mutBorrow`.

    Both conjuncts are proved: the chain **is** `Reachable` (by the constructor
    itself) and it **does** hold a §A element (by §2 and §3).

    ⚠ This is the negation of the informal adjudication that §A chains are
    "chains the construction does not produce": **the construction produces
    them, by `mutBorrowSpliceEnd`.** -/
theorem sectionA_reachable_of_splice {a b : Value}
    (ch : GenChain D Δ Γ .covariant a b) (hr : ch.Reachable)
    (v) (hv : v ∈ ch.asMutBorrowBlkF?)
    (h : SubtypeT D Δ Γ v.2.2.2.2.2.1 v.2.2.2.2.1)
    (hpromise : GenChain.HasSubstMutBorrow v.2.2.2.2.2.2.2.2.2.1) :
    GenChain.Reachable
        (v.2.2.2.2.2.2.2.2.2.2.1.append
          (GenChain.cons (Gen.base (SubtypeVT.covariant h))
            v.2.2.2.2.2.2.2.2.2.1.reverse))
      ∧ GenChain.HasSectionA
        (v.2.2.2.2.2.2.2.2.2.2.1.append
          (GenChain.cons (Gen.base (SubtypeVT.covariant h))
            v.2.2.2.2.2.2.2.2.2.1.reverse)) :=
  ⟨GenChain.Reachable.mutBorrowSpliceEnd ch hr v hv h,
   hasSectionA_append_right _ _
     (hasSectionA_cons _ _ (hasSectionA_reverse _ hpromise))⟩

/-! ## §4b — ⚠⚠ link 1, PROVED: the view's promise element really IS a block

The brief's caution — *"a control is only a control once its premise is shown
SATISFIABLE"* — applies to §4's `hpromise`.  So it is discharged here rather
than asserted from reading the source.
-/

/-- ✅✅ **`Gen.asMutBorrowBlkF?` on a `subst` block at a NESTED `mutBorrow`
    returns a promise element that is itself a `subst` at a `mutBorrow`.**

    ⚠ This is what makes §4's hypothesis satisfiable: the `subst` arm
    (`Step/Loans.lean:1561`) builds `.subst T_d σp …` for the promise half, and
    with `σp = .mutBorrow …` that promise is a block at a `mutBorrow`. -/
theorem promise_isSubstMutBorrow {p : Variance}
    (T_d : TypeDecl) (β β' : Option Lifetime) (σpp σpc σc : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    ∀ w ∈ Gen.asMutBorrowBlkF? (D := D) (Δ := Δ) (Γ := Γ) (p := p)
      (Gen.subst T_d (.mutBorrow β (.mutBorrow β' σpp σpc) σc) αs αs' τs τs'
        hv hwf har hα hτsh hok ps),
      Gen.IsSubstMutBorrow w.2.2.2.2.2.2.2.2.2.1 := by
  intro w hw
  rw [Option.mem_def] at hw
  injection hw with hw'
  subst hw'
  trivial

/-- ✅ …hence the one-element promise CHAIN carries the block. -/
theorem promise_chain_hasSubstMutBorrow {p : Variance}
    (T_d : TypeDecl) (β β' : Option Lifetime) (σpp σpc σc : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    ∀ w ∈ Gen.asMutBorrowBlkF? (D := D) (Δ := Δ) (Γ := Γ) (p := p)
      (Gen.subst T_d (.mutBorrow β (.mutBorrow β' σpp σpc) σc) αs αs' τs τs'
        hv hwf har hα hτsh hok ps),
      GenChain.HasSubstMutBorrow
        (GenChain.single w.2.2.2.2.2.2.2.2.2.1) := by
  intro w hw
  exact promise_isSubstMutBorrow T_d β β' σpp σpc σc αs αs' τs τs' hv hwf har
    hα hτsh hok ps w hw

/-! ## §5 — ⚠ CONTROLS

Per house style the control must oppose the verdict.  The verdict is
"§A **is** produced", so the control must show the predicate can say **no**.
-/

/-- ⚠ **NEGATIVE CONTROL — `Gen.IsSectionA` is not vacuously true.**  A `flip`
    over a **`base`** is not §A, so the predicate discriminates and §2's
    `trivial` is not proving `True` of everything. -/
theorem control_flip_base_not_sectionA {p : Variance} {a b : Value}
    (h : SubtypeVT D Δ Γ p a b) :
    ¬ Gen.IsSectionA (Gen.flip (Gen.base h)) := id

/-- ⚠ **NEGATIVE CONTROL — a `subst` that is NOT under a `flip` is not §A**,
    so the `flip` wrapper is genuinely required. -/
theorem control_bare_subst_not_sectionA {p : Variance}
    (T_d : TypeDecl) (β : Option Lifetime) (σp σc : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    ¬ Gen.IsSectionA (D := D) (Δ := Δ) (Γ := Γ)
      (Gen.subst (p := p) T_d (.mutBorrow β σp σc) αs αs' τs τs' hv hwf har hα
        hτsh hok ps) := id

/-- ⚠ **NEGATIVE CONTROL — a `flip` over a block at a NON-`mutBorrow` is not
    §A**, so "at a mutBorrow" is doing work rather than being decoration. -/
theorem control_flip_subst_box_not_sectionA {p : Variance}
    (T_d : TypeDecl) (σ₀ : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    ¬ Gen.IsSectionA (D := D) (Δ := Δ) (Γ := Γ)
      (Gen.flip (Gen.subst (p := p) T_d (.box σ₀) αs αs' τs τs' hv hwf har hα
        hτsh hok ps)) := id

end SectionAReach
end BorrowCheck.BC

/-! ## §6 — axiom audit (every declaration in this module) -/

#print axioms BorrowCheck.BC.SectionAReach.Gen.IsSubstMutBorrow
#print axioms BorrowCheck.BC.SectionAReach.Gen.IsSectionA
#print axioms BorrowCheck.BC.SectionAReach.GenChain.HasSectionA
#print axioms BorrowCheck.BC.SectionAReach.GenChain.HasSubstMutBorrow
#print axioms BorrowCheck.BC.SectionAReach.isSectionA_flip
#print axioms BorrowCheck.BC.SectionAReach.hasSectionA_reverseAux_acc
#print axioms BorrowCheck.BC.SectionAReach.hasSectionA_reverseAux
#print axioms BorrowCheck.BC.SectionAReach.hasSectionA_reverse
#print axioms BorrowCheck.BC.SectionAReach.hasSectionA_append_right
#print axioms BorrowCheck.BC.SectionAReach.hasSectionA_cons
#print axioms BorrowCheck.BC.SectionAReach.promise_isSubstMutBorrow
#print axioms BorrowCheck.BC.SectionAReach.promise_chain_hasSubstMutBorrow
#print axioms BorrowCheck.BC.SectionAReach.sectionA_reachable_of_splice
#print axioms BorrowCheck.BC.SectionAReach.control_flip_base_not_sectionA
#print axioms BorrowCheck.BC.SectionAReach.control_bare_subst_not_sectionA
#print axioms BorrowCheck.BC.SectionAReach.control_flip_subst_box_not_sectionA
