/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Coverage —
  **was a scratch experiment; now load-bearing.**

  ⛔ **STALE AS OF THE PROMOTION — this module IS now in the shipped `BC`
  closure** (`lake build BC`, via `BC/Proofs/Transitivity.lean` →
  `Scratch/Assembly.lean`).  It stays under `Scratch/` and stays registered in
  `Scratch.lean`, so it is now checked by **both** targets; but it is no longer
  "outside the construction", and a change here can redden `lake build BC`.

  §68 of `reports/report-nodes-gate-agent.md`.

  §67.0 established that `composeFuel`'s `| none => sorry` is a **totality**
  obligation on a `match`, and that only a global *coverage* theorem discharges
  it.  This module builds the coverage argument from the bottom up, starting
  with the piece that is complete **by construction** rather than by
  enumeration: the element-level view classification.

  What is here:

  * §2/§3 — the **element-level view classification**, complete by `cases` over
    `SubtypeT`'s nineteen constructors, at `covariant` (no residue) and at
    `contravariant` (one residue rule, R1);
  * §4/§4b/§4c — the symbolic elements, the invariant matched pairs, and
    machine-checked proofs that residues **R1** and **R2** are read by *none* of
    the fourteen views (⚠ R1 is *superseded* by §7 — a fifteenth view reads it);
  * §5 — the two **unconditional** chain lifts (last-element introduction,
    first-element elimination);
  * §6 — the **endpoint inversion table**: for each of the eleven `Value`
    shapes, which rules may stand at a left endpoint of that shape and which at
    a right endpoint.  Twenty-two lemmas, nineteen arms each.  This is what
    makes an adjacency argument possible.

  * §7 — **§69**: the contravariant classification is now **complete**.  Residue
    R1 was closed by building the missing view (`GenChain.asMutLoanRightFirst?`,
    `composeMutLoanRightContra`), so `Gen.ViewFires15` — the fourteen views plus
    the front reading of `Subtype-MutableLoan-Right` — is fired by **every**
    `base` element of a `NoRefl` chain at `covariant` *and* at `contravariant`.
    §7 also records the development's **third unconditional chain lift** and one
    `FlipFree` consequence of §69's fourth normalisation pass.

  ⚠ The chain-level *combination* of these (§68.7 of the report) is **not**
  formalised here.  See §68.11 item 1 for exactly what it needs.

  Nothing here is imported by `BorrowCheck.BC`.  It contains **no `sorry`** and
  **no `axiom`**.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace Coverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the element-level view disjunction

`composeFuel` has seventeen guards, but at the **element** level they are fed by
thirteen views.  `Gen.asAdtField?` is not among them: all four ADT rules
(`Subtype-Adt`, `-Cons`, `-Cons-Adt`, `-Adt-Struct`) are already read by
`SubtypeT.adtHeader?` (`Step/Adt.lean:99`), so the header view subsumes the
field view at the element level. -/

/-- **Some element view reads `g`.**  The thirteen element-level views
    `composeFuel`'s guards are built from. -/
def Gen.ViewFires {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) : Prop :=
  (g.asBox? hnr).isSome = true ∨
  (g.asTuple? hnr).isSome = true ∨
  g.asMutLoan?.isSome = true ∨
  g.asShrLoan?.isSome = true ∨
  g.asMutBorrow?.isSome = true ∨
  g.asShrBorrow?.isSome = true ∨
  g.asMutLoanSameLast?.isSome = true ∨
  g.asShrLoanRightLast?.isSome = true ∨
  g.asMutLoanDeadLeftFirst?.isSome = true ∨
  g.asShrLoanDeadLeftFirst?.isSome = true ∨
  g.asMutLoanRightLast?.isSome = true ∨
  g.asForgetGate?.isSome = true ∨
  g.asAdtHeader?.isSome = true ∨
  g.asForgetGateFirst?.isSome = true

/-! ### Injections into the thirteen-fold disjunction -/

section Inj
variable {P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ P₉ P₁₀ P₁₁ P₁₂ P₁₃ P₁₄ : Prop}
local notation "D13" => P₁ ∨ P₂ ∨ P₃ ∨ P₄ ∨ P₅ ∨ P₆ ∨ P₇ ∨ P₈ ∨ P₉ ∨ P₁₀ ∨ P₁₁ ∨
  P₁₂ ∨ P₁₃ ∨ P₁₄

theorem v1 (h : P₁) : D13 := Or.inl h
theorem v2 (h : P₂) : D13 := Or.inr (Or.inl h)
theorem v3 (h : P₃) : D13 := Or.inr (Or.inr (Or.inl h))
theorem v4 (h : P₄) : D13 := Or.inr (Or.inr (Or.inr (Or.inl h)))
theorem v5 (h : P₅) : D13 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
theorem v6 (h : P₆) : D13 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
theorem v7 (h : P₇) : D13 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
theorem v8 (h : P₈) : D13 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
theorem v9 (h : P₉) : D13 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl h))))))))
theorem v10 (h : P₁₀) : D13 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl h)))))))))
theorem v11 (h : P₁₁) : D13 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl h))))))))))
theorem v12 (h : P₁₂) : D13 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl h)))))))))))
theorem v13 (h : P₁₃) : D13 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
theorem v14 (h : P₁₄) : D13 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))
end Inj

/-! ## §2 — the covariant element classification, complete by `cases`

Nineteen rules; `Subtype-Refl` is excluded by the `NoRefl` hypothesis every
descent already carries, and each of the other eighteen is read by exactly one
of the thirteen views. -/

theorem viewFires_base_covariant {a b : Value} (h₀ : SubtypeT D Δ Γ a b)
    (hnr : (Gen.base (Γ := Γ) (p := .covariant) (.covariant h₀)).isRefl? = none) :
    Gen.ViewFires (Gen.base (Γ := Γ) (p := .covariant) (.covariant h₀)) hnr := by
  cases h₀ with
  | refl he => exact absurd hnr (by simp [Gen.isRefl?])
  | box hv hv' hin => exact v1 rfl
  | tuple hv hv' hlen hs => exact v2 rfl
  | mutLoan hv hv' hle hin => exact v3 rfl
  | shrLoan hv hv' hle hin => exact v4 rfl
  | mutBorrow hv hv' hle hp hc => exact v5 rfl
  | shrBorrow hv hv' hle hs => exact v6 rfl
  | mutLoanSame hv hv' hin => exact v7 (by subst hv; subst hv'; rfl)
  | shrLoanRight hv hv' hin => exact v8 (by subst hv; subst hv'; rfl)
  | mutLoanDeadLeft hv hv' hd hin => exact v9 (by subst hv; subst hv'; rfl)
  | shrLoanDeadLeft hv hv' hd hin => exact v10 (by subst hv; subst hv'; rfl)
  | mutLoanRight hv hv' hin hf => exact v11 (by subst hv; subst hv'; rfl)
  | bot hv hv' hfb hc => exact v12 (by subst hv; rfl)
  | mutBorrowDeadRight hv' hdead hfb hpc hc => exact v12 rfl
  | shrBorrowDeadRight hv' hdead hfb hc => exact v12 rfl
  | adt hv hv' hlenα hα hlenτ hτ => exact v13 rfl
  | cons hv hv' hadt hlenυ hf => exact v13 rfl
  | consAdt s hv hv' hadt hn hft hlenυ hf => exact v13 rfl
  | adtStruct s hv hv' hone hadt hft hlenυ hf => exact v13 rfl

/-! ## §3 — the contravariant element classification

At `contravariant` the element's own left endpoint `a` is the derivation's
**right** end, so every view reads the mirror rule.  The mirror table is a
permutation of §2's, with three exceptions that are the substance of this
section:

* `Subtype-MutableLoan-Same` and `-Dead-Left` swap: `descMutLoanSame?` reads a
  contravariant `-Dead-Left`, and `descMutLoanDeadLeft?` a contravariant
  `-Same` (`Step/Loans.lean:1080`, `:1400`).  Same for the shared pair.
* `Subtype-MutableLoan-Right` has **no** contravariant reading: its premise
  lives at `Γ.kill α` and reversing it would need the premise at `Γ`.
* The three bare-forgettability rules (`Subtype-Bot`,
  `-MutableBorrow-Dead-Right`, `-SharedBorrow-Dead-Right`) have no
  contravariant reading in `asForgetGate?` either — that is the *front* gate,
  read by `SubtypeVT.asForgetGateFirst?` and `composeForgetGateContra`, which
  is a chain-level guard and not one of the thirteen element views. -/

/-- **The one contravariant rule no element view reads** —
    `Subtype-MutableLoan-Right` at `contravariant`.  `SubtypeVT.descMutLoanRight?`
    is `covariant`-only by construction (`MutLoanRight.lean:76`: its premise is
    stated at `Γ.kill α`, and reversing the rule would need that premise at `Γ`),
    and no other view claims it. -/
def IsMutLoanRightRule {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .mutLoanRight _ _ _ _ => True
  | _ => False

theorem viewFires_base_contravariant {a b : Value} (h₀ : SubtypeT D Δ Γ b a)
    (hnr : (Gen.base (Γ := Γ) (p := .contravariant)
      (.contravariant h₀)).isRefl? = none) :
    Gen.ViewFires (Gen.base (Γ := Γ) (p := .contravariant)
      (.contravariant h₀)) hnr ∨ IsMutLoanRightRule h₀ := by
  cases h₀ with
  | refl he => exact absurd hnr (by simp [Gen.isRefl?])
  | box hv hv' hin => exact Or.inl (v1 rfl)
  | tuple hv hv' hlen hs => exact Or.inl (v2 rfl)
  | mutLoan hv hv' hle hin => exact Or.inl (v3 rfl)
  | shrLoan hv hv' hle hin => exact Or.inl (v4 rfl)
  | mutBorrow hv hv' hle hp hc => exact Or.inl (v5 rfl)
  | shrBorrow hv hv' hle hs => exact Or.inl (v6 rfl)
  | mutLoanDeadLeft hv hv' hd hin => exact Or.inl (v7 (by subst hv; subst hv'; rfl))
  | shrLoanDeadLeft hv hv' hd hin => exact Or.inl (v8 (by subst hv; subst hv'; rfl))
  | mutLoanSame hv hv' hin => exact Or.inl (v9 (by subst hv; subst hv'; rfl))
  | shrLoanRight hv hv' hin => exact Or.inl (v10 (by subst hv; subst hv'; rfl))
  | adt hv hv' hlenα hα hlenτ hτ => exact Or.inl (v13 rfl)
  | cons hv hv' hadt hlenυ hf => exact Or.inl (v13 rfl)
  | consAdt s hv hv' hadt hn hft hlenυ hf => exact Or.inl (v13 rfl)
  | adtStruct s hv hv' hone hadt hft hlenυ hf => exact Or.inl (v13 rfl)
  | bot hv hv' hfb hc => exact Or.inl (v14 (by subst hv; rfl))
  | mutBorrowDeadRight hv' hdead hfb hpc hc => exact Or.inl (v14 rfl)
  | shrBorrowDeadRight hv' hdead hfb hc => exact Or.inl (v14 rfl)
  -- (the three bare-forgettability rules read at the chain's FRONT)
  | mutLoanRight hv hv' hin hf => exact Or.inr trivial

/-! ## §4 — the symbolic elements

`Gen` has four non-`base` constructors.  Only three of the fourteen views look
at them at all:

* `Gen.asBox?` reads a `subst` and a `declSub` over a **`.box`** declared type
  (`Step/Shapes.lean:261`, `:274`);
* `Gen.asTuple?` reads them over a **`.tuple`** declared type;
* `Gen.asAdtHeader?` reads them over an **ADT-argument-bearing** declared type,
  and is additionally **transparent to `flip` and `both`**
  (`Step/Adt.lean:446`, `:452`).

Everything else answers `none` on every one of the four constructors.  Since
`GenChain.Normal` only removes `subst` blocks over `.var`, `.lit` and `.bot`
(`Step/Normalise.lean:187–228`), the declared-type shapes a `Normal` chain may
still present are `.tuple`, `.box`, `.adt`, `.cons`, `.mutBorrow`,
`.shrBorrow`, `.mutLoan` and `.shrLoan` — and the **last four are read by
nothing**.

⚠ For `flip` and `both` the gap is a *representation* artefact rather than a
mathematical one, and that is worth stating precisely because it is actionable:
`Gen.flip (.base (.covariant h))` and `Gen.base (.contravariant h)` denote the
same derivation, and `Gen.both (.base (.covariant h)) (.base (.covariant h'))`
denotes the same as `Gen.base (.invariant h h')` — but they are *different
terms*, and eleven of the fourteen views match on the constructor.  See §68.4 of
`reports/report-nodes-gate-agent.md` for why `Gen.handOut?` cannot host the
normalisation that would remove them. -/

section Symbolic
variable {p : Variance} {a b : Value}

/-- **Eleven of the fourteen views are blind to `Gen.flip`.**  All `rfl`. -/
theorem flip_blind (g : Gen D Δ Γ p a b)
    (hnr : (Gen.flip g).isRefl? = none) :
    (Gen.asBox? (Gen.flip g) hnr) = none ∧
    (Gen.asTuple? (Gen.flip g) hnr) = none ∧
    (Gen.flip g).asMutLoan? = none ∧
    (Gen.flip g).asShrLoan? = none ∧
    (Gen.flip g).asMutBorrow? = none ∧
    (Gen.flip g).asShrBorrow? = none ∧
    (Gen.flip g).asMutLoanSameLast? = none ∧
    (Gen.flip g).asShrLoanRightLast? = none ∧
    (Gen.flip g).asMutLoanDeadLeftFirst? = none ∧
    (Gen.flip g).asShrLoanDeadLeftFirst? = none ∧
    (Gen.flip g).asMutLoanRightLast? = none ∧
    (Gen.flip g).asForgetGate? = none ∧
    (Gen.flip g).asForgetGateFirst? = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **…and to `Gen.both`.** -/
theorem both_blind (g : Gen D Δ Γ .covariant a b) (g' : Gen D Δ Γ .covariant b a)
    (hnr : (Gen.both g g').isRefl? = none) :
    (Gen.asBox? (Gen.both g g') hnr) = none ∧
    (Gen.asTuple? (Gen.both g g') hnr) = none ∧
    (Gen.both g g').asMutLoan? = none ∧
    (Gen.both g g').asShrLoan? = none ∧
    (Gen.both g g').asMutBorrow? = none ∧
    (Gen.both g g').asShrBorrow? = none ∧
    (Gen.both g g').asMutLoanSameLast? = none ∧
    (Gen.both g g').asShrLoanRightLast? = none ∧
    (Gen.both g g').asMutLoanDeadLeftFirst? = none ∧
    (Gen.both g g').asShrLoanDeadLeftFirst? = none ∧
    (Gen.both g g').asMutLoanRightLast? = none ∧
    (Gen.both g g').asForgetGate? = none ∧
    (Gen.both g g').asForgetGateFirst? = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **A non-`base` element.** -/
def NotBase : Gen D Δ Γ p a b → Prop
  | .base _ => False
  | _ => True

/-- **Eleven of the fourteen views read a `base` element and nothing else.**
    The three exceptions are `asBox?`, `asTuple?` and `asAdtHeader?`.  So on a
    `Normal` chain the only declared-type shapes any view can claim are
    `.box`, `.tuple`, `.adt` and `.cons`: a `subst` or `declSub` block over
    `.mutBorrow`, `.shrBorrow`, `.mutLoan` or `.shrLoan` is read by **nothing**,
    and so is every `flip`/`both` over a non-ADT element. -/
theorem elevenViews_none_of_notBase (g : Gen D Δ Γ p a b) (hb : NotBase g)
    (hnr : g.isRefl? = none) :
    g.asMutLoan? = none ∧ g.asShrLoan? = none ∧
    g.asMutBorrow? = none ∧ g.asShrBorrow? = none ∧
    g.asMutLoanSameLast? = none ∧ g.asShrLoanRightLast? = none ∧
    g.asMutLoanDeadLeftFirst? = none ∧ g.asShrLoanDeadLeftFirst? = none ∧
    g.asMutLoanRightLast? = none ∧ g.asForgetGate? = none ∧
    g.asForgetGateFirst? = none := by
  cases g with
  | base h => exact False.elim hb
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | flip _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | both _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### RESIDUE R2, proved -/

/-- **A substitution block over a loan- or borrow-shaped declared type.**
    `GenChain.Normal` does not remove it — it removes only `.var`, `.lit` and
    `.bot` blocks. -/
def IsLoanOrBorrowBlock : Gen D Δ Γ p a b → Prop
  | .subst _ (.mutLoan _ _) _ _ _ _ _ _ _ _ _ _ _ => True
  | .subst _ (.shrLoan _ _) _ _ _ _ _ _ _ _ _ _ _ => True
  | .subst _ (.mutBorrow _ _ _) _ _ _ _ _ _ _ _ _ _ _ => True
  | .subst _ (.shrBorrow _ _) _ _ _ _ _ _ _ _ _ _ _ => True
  | _ => False

/-- **RESIDUE R2, proved: the three views that *do* look at blocks all decline
    a loan- or borrow-shaped one.**  With `elevenViews_none_of_notBase` that is
    all fourteen. -/
theorem loanOrBorrowBlock_uncovered (g : Gen D Δ Γ p a b)
    (hs : IsLoanOrBorrowBlock g) (hnr : g.isRefl? = none) :
    (Gen.asBox? g hnr) = none ∧ (Gen.asTuple? g hnr) = none ∧
      g.asAdtHeader? = none := by
  cases g with
  | base _ => exact False.elim hs
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hs
  | flip _ => exact False.elim hs
  | both _ _ => exact False.elim hs
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | mutLoan _ _ => exact ⟨rfl, rfl, rfl⟩
      | shrLoan _ _ => exact ⟨rfl, rfl, rfl⟩
      | mutBorrow _ _ _ => exact ⟨rfl, rfl, rfl⟩
      | shrBorrow _ _ => exact ⟨rfl, rfl, rfl⟩
      | lit _ => exact False.elim hs
      | var _ => exact False.elim hs
      | tuple _ => exact False.elim hs
      | box _ => exact False.elim hs
      | adt _ _ _ => exact False.elim hs
      | cons _ _ _ _ _ => exact False.elim hs
      | bot _ => exact False.elim hs

end Symbolic

/-! ## §4b — the invariant element classification

At `invariant` a `base` element carries **two** derivations, `h₀ : a → b` and
`h₁ : b → a`, and every `invariant` arm of every `desc…?` view demands that the
two apply *matching* rules.  The positive half of the classification is below,
one lemma per matched pair; the residue **R5** is everything else. -/

section Invariant
variable {a b : Value}

theorem inv_box (h₀ : SubtypeT D Δ Γ a b) (h₁ : SubtypeT D Δ Γ b a)
    {τ τ' : Value} (hv : a = .box τ) (hv' : b = .box τ')
    (hin : SubtypeT D Δ Γ τ τ')
    (hnr : (Gen.base (Γ := Γ) (p := .invariant)
      (.invariant (.box hv hv' hin) h₁)).isRefl? = none) :
    Gen.ViewFires (Gen.base (Γ := Γ) (p := .invariant)
      (.invariant (.box hv hv' hin) h₁)) hnr := v1 rfl

theorem inv_tuple (h₁ : SubtypeT D Δ Γ b a) {τs τs' : List Value}
    (hv : a = .tuple τs) (hv' : b = .tuple τs')
    (hlen : τs.length = τs'.length)
    (hs : ∀ i (hi : i < τs.length), SubtypeT D Δ Γ τs[i] τs'[i])
    (hnr : (Gen.base (Γ := Γ) (p := .invariant)
      (.invariant (.tuple hv hv' hlen hs) h₁)).isRefl? = none) :
    Gen.ViewFires (Gen.base (Γ := Γ) (p := .invariant)
      (.invariant (.tuple hv hv' hlen hs) h₁)) hnr := v2 rfl

theorem inv_mutLoan {α β : Option Lifetime} {τ τ' : Value}
    (hv : a = .mutLoan α τ) (hv' : b = .mutLoan β τ')
    (hle : LftLe Γ α β) (hin : SubtypeT D Δ Γ τ τ')
    (hw : b = .mutLoan β τ') (hw' : a = .mutLoan α τ)
    (hle' : LftLe Γ β α) (hin' : SubtypeT D Δ Γ τ' τ)
    (hnr : (Gen.base (Γ := Γ) (p := .invariant)
      (.invariant (.mutLoan hv hv' hle hin)
        (.mutLoan hw hw' hle' hin'))).isRefl? = none) :
    Gen.ViewFires (Gen.base (Γ := Γ) (p := .invariant)
      (.invariant (.mutLoan hv hv' hle hin)
        (.mutLoan hw hw' hle' hin'))) hnr := v3 rfl

theorem inv_shrLoan {α β : Option Lifetime} {τ τ' : Value}
    (hv : a = .shrLoan α τ) (hv' : b = .shrLoan β τ')
    (hle : LftLe Γ α β) (hin : SubtypeT D Δ Γ τ τ')
    (hw : b = .shrLoan β τ') (hw' : a = .shrLoan α τ)
    (hle' : LftLe Γ β α) (hin' : SubtypeT D Δ Γ τ' τ)
    (hnr : (Gen.base (Γ := Γ) (p := .invariant)
      (.invariant (.shrLoan hv hv' hle hin)
        (.shrLoan hw hw' hle' hin'))).isRefl? = none) :
    Gen.ViewFires (Gen.base (Γ := Γ) (p := .invariant)
      (.invariant (.shrLoan hv hv' hle hin)
        (.shrLoan hw hw' hle' hin'))) hnr := v4 rfl

theorem inv_mutLoanSame {α α₁ : Option Lifetime} {τ₀ τ₀' τ₁ τ₁' : Value}
    (hv0 : a = τ₀) (hv0' : b = .mutLoan α τ₀') (hin0 : SubtypeT D Δ Γ τ₀ τ₀')
    (hv1 : b = .mutLoan α₁ τ₁) (hv1' : a = τ₁') (hd : LftDead Γ α₁)
    (hin1 : SubtypeT D Δ Γ τ₁ τ₁')
    (hnr : (Gen.base (Γ := Γ) (p := .invariant)
      (.invariant (.mutLoanSame hv0 hv0' hin0)
        (.mutLoanDeadLeft hv1 hv1' hd hin1))).isRefl? = none) :
    Gen.ViewFires (Gen.base (Γ := Γ) (p := .invariant)
      (.invariant (.mutLoanSame hv0 hv0' hin0)
        (.mutLoanDeadLeft hv1 hv1' hd hin1))) hnr := by
  subst hv0
  subst hv1'
  rw [hv0'] at hv1
  injection hv1 with hαβ hττ
  subst hαβ
  subst hττ
  exact v7 rfl

theorem inv_shrLoanRight {α α₁ : Option Lifetime} {τ₀ τ₀' τ₁ τ₁' : Value}
    (hv0 : a = τ₀) (hv0' : b = .shrLoan α τ₀') (hin0 : SubtypeT D Δ Γ τ₀ τ₀')
    (hv1 : b = .shrLoan α₁ τ₁) (hv1' : a = τ₁') (hd : LftDead Γ α₁)
    (hin1 : SubtypeT D Δ Γ τ₁ τ₁')
    (hnr : (Gen.base (Γ := Γ) (p := .invariant)
      (.invariant (.shrLoanRight hv0 hv0' hin0)
        (.shrLoanDeadLeft hv1 hv1' hd hin1))).isRefl? = none) :
    Gen.ViewFires (Gen.base (Γ := Γ) (p := .invariant)
      (.invariant (.shrLoanRight hv0 hv0' hin0)
        (.shrLoanDeadLeft hv1 hv1' hd hin1))) hnr := by
  subst hv0
  subst hv1'
  rw [hv0'] at hv1
  injection hv1 with hαβ hττ
  subst hαβ
  subst hττ
  exact v8 rfl

end Invariant

/-! ## §4c — RESIDUE R1, proved: no view reads a contravariant
    `Subtype-MutableLoan-Right`

§68.3 leaves exactly one contravariant rule unclaimed.  Here that is upgraded
from "no view I could find" to **all fourteen views answer `none`**. -/

theorem contra_mutLoanRight_uncovered {a b : Value} {α : Option Lifetime}
    {τ τ' : Value} (hv : b = τ) (hv' : a = .mutLoan α τ')
    (hin : SubtypeT D Δ (Γ.kill α) τ τ') (hf : ForgettableT D Δ Γ true τ)
    (hnr : (Gen.base (Γ := Γ) (p := .contravariant)
      (.contravariant (.mutLoanRight hv hv' hin hf))).isRefl? = none) :
    (Gen.asBox? (Gen.base (Γ := Γ) (p := .contravariant)
        (.contravariant (.mutLoanRight hv hv' hin hf))) hnr) = none ∧
    (Gen.asTuple? (Gen.base (Γ := Γ) (p := .contravariant)
        (.contravariant (.mutLoanRight hv hv' hin hf))) hnr) = none ∧
    (Gen.base (Γ := Γ) (p := .contravariant)
        (.contravariant (.mutLoanRight hv hv' hin hf))).asMutLoan? = none ∧
    (Gen.base (Γ := Γ) (p := .contravariant)
        (.contravariant (.mutLoanRight hv hv' hin hf))).asShrLoan? = none ∧
    (Gen.base (Γ := Γ) (p := .contravariant)
        (.contravariant (.mutLoanRight hv hv' hin hf))).asMutBorrow? = none ∧
    (Gen.base (Γ := Γ) (p := .contravariant)
        (.contravariant (.mutLoanRight hv hv' hin hf))).asShrBorrow? = none ∧
    (Gen.base (Γ := Γ) (p := .contravariant)
        (.contravariant (.mutLoanRight hv hv' hin hf))).asMutLoanSameLast?
          = none ∧
    (Gen.base (Γ := Γ) (p := .contravariant)
        (.contravariant (.mutLoanRight hv hv' hin hf))).asShrLoanRightLast?
          = none ∧
    (Gen.base (Γ := Γ) (p := .contravariant)
        (.contravariant (.mutLoanRight hv hv' hin hf))).asMutLoanDeadLeftFirst?
          = none ∧
    (Gen.base (Γ := Γ) (p := .contravariant)
        (.contravariant (.mutLoanRight hv hv' hin hf))).asShrLoanDeadLeftFirst?
          = none ∧
    (Gen.base (Γ := Γ) (p := .contravariant)
        (.contravariant (.mutLoanRight hv hv' hin hf))).asMutLoanRightLast?
          = none ∧
    (Gen.base (Γ := Γ) (p := .contravariant)
        (.contravariant (.mutLoanRight hv hv' hin hf))).asForgetGate? = none ∧
    (Gen.base (Γ := Γ) (p := .contravariant)
        (.contravariant (.mutLoanRight hv hv' hin hf))).asForgetGateFirst?
          = none ∧
    (Gen.base (Γ := Γ) (p := .contravariant)
        (.contravariant (.mutLoanRight hv hv' hin hf))).asAdtHeader? = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## §5 — the chain level: the two **unconditional** lifts

Four of `composeFuel`'s seventeen guards lift from a single element with **no
side condition at all**, and that is what makes the element classification of
§2/§3 usable:

* `GenChain.asMutLoanSame?` and `asShrLoanRight?` on `.cons g t` are *literally*
  `t.asMutLoanSame?` / `t.asShrLoanRight?` (`Step/Loans.lean:1259`, `:1284`), so
  they see the chain's **last** element and nothing else;
* `GenChain.asMutLoanDeadLeft?` and `asShrLoanDeadLeft?` on `.cons g rest`
  head-match `g` (`:1507`, `:1533`), so they see the **first** element and
  nothing else.

`composeForgetGate` and `composeMutLoanRight` also read the last element, but
they additionally have to carry a premise across the front with `forgetBack`;
`composeForgetGateContra` reads the first element and carries across the back.
Those are the row-4 conditions and are **not** unconditional. -/

section ChainLifts
variable {p : Variance}

/-- **The chain's last element introduces a loan.** -/
def LastIsIntro : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g =>
      g.asMutLoanSameLast?.isSome = true ∨ g.asShrLoanRightLast?.isSome = true
  | _, _, .cons _ t => LastIsIntro t

/-- **The chain's first element eliminates a dead loan.** -/
def FirstIsElim : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g =>
      g.asMutLoanDeadLeftFirst?.isSome = true ∨
        g.asShrLoanDeadLeftFirst?.isSome = true
  | _, _, .cons g _ =>
      g.asMutLoanDeadLeftFirst?.isSome = true ∨
        g.asShrLoanDeadLeftFirst?.isSome = true

/-- **A chain ending in a loan introduction is covered, unconditionally.** -/
theorem chain_covered_of_lastIsIntro :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → LastIsIntro c →
    c.asMutLoanSame?.isSome = true ∨ c.asShrLoanRight?.isSome = true
  | _, _, .single g, h => by
      rcases h with h | h
      · exact Or.inl (GenChain.asMutLoanSame?_isSome_single g h)
      · exact Or.inr (GenChain.asShrLoanRight?_isSome_single g h)
  | _, _, .cons g t, h => by
      rcases chain_covered_of_lastIsIntro t h with ih | ih
      · exact Or.inl (GenChain.asMutLoanSame?_isSome_cons g t ih)
      · exact Or.inr (GenChain.asShrLoanRight?_isSome_cons g t ih)

/-- **A chain beginning with a dead-loan elimination is covered,
    unconditionally.** -/
theorem chain_covered_of_firstIsElim :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → FirstIsElim c →
    c.asMutLoanDeadLeft?.isSome = true ∨ c.asShrLoanDeadLeft?.isSome = true
  | _, _, .single g, h => by
      rcases h with h | h
      · exact Or.inl (GenChain.asMutLoanDeadLeft?_isSome_single g h)
      · exact Or.inr (GenChain.asShrLoanDeadLeft?_isSome_single g h)
  | _, _, .cons g t, h => by
      rcases h with h | h
      · exact Or.inl (GenChain.asMutLoanDeadLeft?_isSome_cons g t h)
      · exact Or.inr (GenChain.asShrLoanDeadLeft?_isSome_cons g t h)

end ChainLifts


/-! ## §6 — the endpoint inversion table

The structural enumeration §67 asked for, generated once and checked by the
compiler: for each of the eleven `Value` shapes, **which of the nineteen rules
can stand at a left endpoint of that shape, and which at a right endpoint**.
Twenty-two lemmas, each nineteen `cases` arms, every excluded arm closed by the
same `absurd (h.symm.trans hq) (by simp)` as
`SubtypeT.botSucc_of_bot_left` (`Step/Loans.lean:3703`).

This is what makes an adjacency argument possible: between two chain elements
`g : a → m` and `h : m → b`, `RightShape_S` constrains `g` and `LeftShape_S`
constrains `h`, and the two lists intersected are the transitions the pair scan
must cover. -/

section Inversion
variable {a b : Value}

/-- The rules that admit a **left** endpoint of shape `lit` — 7 of the
    nineteen. -/
def SubtypeT.LeftShape_lit {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .bot _ _ _ _ => True
  | .mutBorrowDeadRight _ _ _ _ _ => True
  | .shrBorrowDeadRight _ _ _ _ => True
  | .mutLoanRight _ _ _ _ => True
  | .mutLoanSame _ _ _ => True
  | .shrLoanRight _ _ _ => True
  | _ => False

theorem SubtypeT.LeftShape_lit_of {a b : Value} (l : Literal.Ty) (h : SubtypeT D Δ Γ a b)
    (ha : a = Value.lit l) : SubtypeT.LeftShape_lit h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow hq _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrBorrow hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | mutLoan hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrLoan hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | box hq _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | tuple hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | bot _ _ _ _ => exact True.intro
  | mutBorrowDeadRight _ _ _ _ _ => exact True.intro
  | shrBorrowDeadRight _ _ _ _ => exact True.intro
  | mutLoanDeadLeft hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrLoanDeadLeft hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | mutLoanRight _ _ _ _ => exact True.intro
  | mutLoanSame _ _ _ => exact True.intro
  | shrLoanRight _ _ _ => exact True.intro
  | adt hq _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | cons hq _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | consAdt _ hq _ _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | adtStruct _ hq _ _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)

/-- The rules that admit a **left** endpoint of shape `var` — 7 of the
    nineteen. -/
def SubtypeT.LeftShape_var {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .bot _ _ _ _ => True
  | .mutBorrowDeadRight _ _ _ _ _ => True
  | .shrBorrowDeadRight _ _ _ _ => True
  | .mutLoanRight _ _ _ _ => True
  | .mutLoanSame _ _ _ => True
  | .shrLoanRight _ _ _ => True
  | _ => False

theorem SubtypeT.LeftShape_var_of {a b : Value} (x : String) (h : SubtypeT D Δ Γ a b)
    (ha : a = Value.var x) : SubtypeT.LeftShape_var h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow hq _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrBorrow hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | mutLoan hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrLoan hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | box hq _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | tuple hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | bot _ _ _ _ => exact True.intro
  | mutBorrowDeadRight _ _ _ _ _ => exact True.intro
  | shrBorrowDeadRight _ _ _ _ => exact True.intro
  | mutLoanDeadLeft hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrLoanDeadLeft hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | mutLoanRight _ _ _ _ => exact True.intro
  | mutLoanSame _ _ _ => exact True.intro
  | shrLoanRight _ _ _ => exact True.intro
  | adt hq _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | cons hq _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | consAdt _ hq _ _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | adtStruct _ hq _ _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)

/-- The rules that admit a **left** endpoint of shape `tuple` — 8 of the
    nineteen. -/
def SubtypeT.LeftShape_tuple {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .tuple _ _ _ _ => True
  | .bot _ _ _ _ => True
  | .mutBorrowDeadRight _ _ _ _ _ => True
  | .shrBorrowDeadRight _ _ _ _ => True
  | .mutLoanRight _ _ _ _ => True
  | .mutLoanSame _ _ _ => True
  | .shrLoanRight _ _ _ => True
  | _ => False

theorem SubtypeT.LeftShape_tuple_of {a b : Value} (σs : List Value) (h : SubtypeT D Δ Γ a b)
    (ha : a = Value.tuple σs) : SubtypeT.LeftShape_tuple h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow hq _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrBorrow hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | mutLoan hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrLoan hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | box hq _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | tuple _ _ _ _ => exact True.intro
  | bot _ _ _ _ => exact True.intro
  | mutBorrowDeadRight _ _ _ _ _ => exact True.intro
  | shrBorrowDeadRight _ _ _ _ => exact True.intro
  | mutLoanDeadLeft hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrLoanDeadLeft hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | mutLoanRight _ _ _ _ => exact True.intro
  | mutLoanSame _ _ _ => exact True.intro
  | shrLoanRight _ _ _ => exact True.intro
  | adt hq _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | cons hq _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | consAdt _ hq _ _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | adtStruct _ hq _ _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)

/-- The rules that admit a **left** endpoint of shape `mutBorrow` — 8 of the
    nineteen. -/
def SubtypeT.LeftShape_mutBorrow {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .mutBorrow _ _ _ _ _ => True
  | .bot _ _ _ _ => True
  | .mutBorrowDeadRight _ _ _ _ _ => True
  | .shrBorrowDeadRight _ _ _ _ => True
  | .mutLoanRight _ _ _ _ => True
  | .mutLoanSame _ _ _ => True
  | .shrLoanRight _ _ _ => True
  | _ => False

theorem SubtypeT.LeftShape_mutBorrow_of {a b : Value} (α : Option Lifetime) (σp σc : Value) (h : SubtypeT D Δ Γ a b)
    (ha : a = Value.mutBorrow α σp σc) : SubtypeT.LeftShape_mutBorrow h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow _ _ _ _ _ => exact True.intro
  | shrBorrow hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | mutLoan hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrLoan hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | box hq _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | tuple hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | bot _ _ _ _ => exact True.intro
  | mutBorrowDeadRight _ _ _ _ _ => exact True.intro
  | shrBorrowDeadRight _ _ _ _ => exact True.intro
  | mutLoanDeadLeft hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrLoanDeadLeft hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | mutLoanRight _ _ _ _ => exact True.intro
  | mutLoanSame _ _ _ => exact True.intro
  | shrLoanRight _ _ _ => exact True.intro
  | adt hq _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | cons hq _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | consAdt _ hq _ _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | adtStruct _ hq _ _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)

/-- The rules that admit a **left** endpoint of shape `shrBorrow` — 8 of the
    nineteen. -/
def SubtypeT.LeftShape_shrBorrow {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .shrBorrow _ _ _ _ => True
  | .bot _ _ _ _ => True
  | .mutBorrowDeadRight _ _ _ _ _ => True
  | .shrBorrowDeadRight _ _ _ _ => True
  | .mutLoanRight _ _ _ _ => True
  | .mutLoanSame _ _ _ => True
  | .shrLoanRight _ _ _ => True
  | _ => False

theorem SubtypeT.LeftShape_shrBorrow_of {a b : Value} (α : Option Lifetime) (σ : Value) (h : SubtypeT D Δ Γ a b)
    (ha : a = Value.shrBorrow α σ) : SubtypeT.LeftShape_shrBorrow h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow hq _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrBorrow _ _ _ _ => exact True.intro
  | mutLoan hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrLoan hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | box hq _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | tuple hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | bot _ _ _ _ => exact True.intro
  | mutBorrowDeadRight _ _ _ _ _ => exact True.intro
  | shrBorrowDeadRight _ _ _ _ => exact True.intro
  | mutLoanDeadLeft hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrLoanDeadLeft hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | mutLoanRight _ _ _ _ => exact True.intro
  | mutLoanSame _ _ _ => exact True.intro
  | shrLoanRight _ _ _ => exact True.intro
  | adt hq _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | cons hq _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | consAdt _ hq _ _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | adtStruct _ hq _ _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)

/-- The rules that admit a **left** endpoint of shape `mutLoan` — 9 of the
    nineteen. -/
def SubtypeT.LeftShape_mutLoan {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .mutLoan _ _ _ _ => True
  | .bot _ _ _ _ => True
  | .mutBorrowDeadRight _ _ _ _ _ => True
  | .shrBorrowDeadRight _ _ _ _ => True
  | .mutLoanDeadLeft _ _ _ _ => True
  | .mutLoanRight _ _ _ _ => True
  | .mutLoanSame _ _ _ => True
  | .shrLoanRight _ _ _ => True
  | _ => False

theorem SubtypeT.LeftShape_mutLoan_of {a b : Value} (α : Option Lifetime) (σ : Value) (h : SubtypeT D Δ Γ a b)
    (ha : a = Value.mutLoan α σ) : SubtypeT.LeftShape_mutLoan h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow hq _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrBorrow hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | mutLoan _ _ _ _ => exact True.intro
  | shrLoan hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | box hq _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | tuple hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | bot _ _ _ _ => exact True.intro
  | mutBorrowDeadRight _ _ _ _ _ => exact True.intro
  | shrBorrowDeadRight _ _ _ _ => exact True.intro
  | mutLoanDeadLeft _ _ _ _ => exact True.intro
  | shrLoanDeadLeft hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | mutLoanRight _ _ _ _ => exact True.intro
  | mutLoanSame _ _ _ => exact True.intro
  | shrLoanRight _ _ _ => exact True.intro
  | adt hq _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | cons hq _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | consAdt _ hq _ _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | adtStruct _ hq _ _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)

/-- The rules that admit a **left** endpoint of shape `shrLoan` — 9 of the
    nineteen. -/
def SubtypeT.LeftShape_shrLoan {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .shrLoan _ _ _ _ => True
  | .bot _ _ _ _ => True
  | .mutBorrowDeadRight _ _ _ _ _ => True
  | .shrBorrowDeadRight _ _ _ _ => True
  | .shrLoanDeadLeft _ _ _ _ => True
  | .mutLoanRight _ _ _ _ => True
  | .mutLoanSame _ _ _ => True
  | .shrLoanRight _ _ _ => True
  | _ => False

theorem SubtypeT.LeftShape_shrLoan_of {a b : Value} (α : Option Lifetime) (σ : Value) (h : SubtypeT D Δ Γ a b)
    (ha : a = Value.shrLoan α σ) : SubtypeT.LeftShape_shrLoan h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow hq _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrBorrow hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | mutLoan hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrLoan _ _ _ _ => exact True.intro
  | box hq _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | tuple hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | bot _ _ _ _ => exact True.intro
  | mutBorrowDeadRight _ _ _ _ _ => exact True.intro
  | shrBorrowDeadRight _ _ _ _ => exact True.intro
  | mutLoanDeadLeft hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrLoanDeadLeft _ _ _ _ => exact True.intro
  | mutLoanRight _ _ _ _ => exact True.intro
  | mutLoanSame _ _ _ => exact True.intro
  | shrLoanRight _ _ _ => exact True.intro
  | adt hq _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | cons hq _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | consAdt _ hq _ _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | adtStruct _ hq _ _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)

/-- The rules that admit a **left** endpoint of shape `box` — 8 of the
    nineteen. -/
def SubtypeT.LeftShape_box {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .box _ _ _ => True
  | .bot _ _ _ _ => True
  | .mutBorrowDeadRight _ _ _ _ _ => True
  | .shrBorrowDeadRight _ _ _ _ => True
  | .mutLoanRight _ _ _ _ => True
  | .mutLoanSame _ _ _ => True
  | .shrLoanRight _ _ _ => True
  | _ => False

theorem SubtypeT.LeftShape_box_of {a b : Value} (σ : Value) (h : SubtypeT D Δ Γ a b)
    (ha : a = Value.box σ) : SubtypeT.LeftShape_box h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow hq _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrBorrow hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | mutLoan hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrLoan hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | box _ _ _ => exact True.intro
  | tuple hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | bot _ _ _ _ => exact True.intro
  | mutBorrowDeadRight _ _ _ _ _ => exact True.intro
  | shrBorrowDeadRight _ _ _ _ => exact True.intro
  | mutLoanDeadLeft hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrLoanDeadLeft hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | mutLoanRight _ _ _ _ => exact True.intro
  | mutLoanSame _ _ _ => exact True.intro
  | shrLoanRight _ _ _ => exact True.intro
  | adt hq _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | cons hq _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | consAdt _ hq _ _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | adtStruct _ hq _ _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)

/-- The rules that admit a **left** endpoint of shape `adt` — 9 of the
    nineteen. -/
def SubtypeT.LeftShape_adt {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .bot _ _ _ _ => True
  | .mutBorrowDeadRight _ _ _ _ _ => True
  | .shrBorrowDeadRight _ _ _ _ => True
  | .mutLoanRight _ _ _ _ => True
  | .mutLoanSame _ _ _ => True
  | .shrLoanRight _ _ _ => True
  | .adt _ _ _ _ _ _ => True
  | .adtStruct _ _ _ _ _ _ _ _ => True
  | _ => False

theorem SubtypeT.LeftShape_adt_of {a b : Value} (T : String) (βs : List (Option Lifetime)) (σs : List Value) (h : SubtypeT D Δ Γ a b)
    (ha : a = Value.adt T βs σs) : SubtypeT.LeftShape_adt h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow hq _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrBorrow hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | mutLoan hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrLoan hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | box hq _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | tuple hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | bot _ _ _ _ => exact True.intro
  | mutBorrowDeadRight _ _ _ _ _ => exact True.intro
  | shrBorrowDeadRight _ _ _ _ => exact True.intro
  | mutLoanDeadLeft hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrLoanDeadLeft hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | mutLoanRight _ _ _ _ => exact True.intro
  | mutLoanSame _ _ _ => exact True.intro
  | shrLoanRight _ _ _ => exact True.intro
  | adt _ _ _ _ _ _ => exact True.intro
  | cons hq _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | consAdt _ hq _ _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | adtStruct _ _ _ _ _ _ _ _ => exact True.intro

/-- The rules that admit a **left** endpoint of shape `cons` — 9 of the
    nineteen. -/
def SubtypeT.LeftShape_cons {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .bot _ _ _ _ => True
  | .mutBorrowDeadRight _ _ _ _ _ => True
  | .shrBorrowDeadRight _ _ _ _ => True
  | .mutLoanRight _ _ _ _ => True
  | .mutLoanSame _ _ _ => True
  | .shrLoanRight _ _ _ => True
  | .cons _ _ _ _ _ => True
  | .consAdt _ _ _ _ _ _ _ _ => True
  | _ => False

theorem SubtypeT.LeftShape_cons_of {a b : Value} (T : String) (n : Nat) (βs : List (Option Lifetime)) (σs υs : List Value) (h : SubtypeT D Δ Γ a b)
    (ha : a = Value.cons T n βs σs υs) : SubtypeT.LeftShape_cons h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow hq _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrBorrow hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | mutLoan hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrLoan hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | box hq _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | tuple hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | bot _ _ _ _ => exact True.intro
  | mutBorrowDeadRight _ _ _ _ _ => exact True.intro
  | shrBorrowDeadRight _ _ _ _ => exact True.intro
  | mutLoanDeadLeft hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrLoanDeadLeft hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | mutLoanRight _ _ _ _ => exact True.intro
  | mutLoanSame _ _ _ => exact True.intro
  | shrLoanRight _ _ _ => exact True.intro
  | adt hq _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | cons _ _ _ _ _ => exact True.intro
  | consAdt _ _ _ _ _ _ _ _ => exact True.intro
  | adtStruct _ hq _ _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)

/-- The rules that admit a **left** endpoint of shape `bot` — 7 of the
    nineteen. -/
def SubtypeT.LeftShape_bot {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .bot _ _ _ _ => True
  | .mutBorrowDeadRight _ _ _ _ _ => True
  | .shrBorrowDeadRight _ _ _ _ => True
  | .mutLoanRight _ _ _ _ => True
  | .mutLoanSame _ _ _ => True
  | .shrLoanRight _ _ _ => True
  | _ => False

theorem SubtypeT.LeftShape_bot_of {a b : Value} (σ : Value) (h : SubtypeT D Δ Γ a b)
    (ha : a = Value.bot σ) : SubtypeT.LeftShape_bot h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow hq _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrBorrow hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | mutLoan hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrLoan hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | box hq _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | tuple hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | bot _ _ _ _ => exact True.intro
  | mutBorrowDeadRight _ _ _ _ _ => exact True.intro
  | shrBorrowDeadRight _ _ _ _ => exact True.intro
  | mutLoanDeadLeft hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | shrLoanDeadLeft hq _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | mutLoanRight _ _ _ _ => exact True.intro
  | mutLoanSame _ _ _ => exact True.intro
  | shrLoanRight _ _ _ => exact True.intro
  | adt hq _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | cons hq _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | consAdt _ hq _ _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)
  | adtStruct _ hq _ _ _ _ _ _ => exact absurd (ha.symm.trans hq) (by simp)

/-- The rules that admit a **right** endpoint of shape `lit` — 3 of the
    nineteen. -/
def SubtypeT.RightShape_lit {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .mutLoanDeadLeft _ _ _ _ => True
  | .shrLoanDeadLeft _ _ _ _ => True
  | _ => False

theorem SubtypeT.RightShape_lit_of {a b : Value} (l : Literal.Ty) (h : SubtypeT D Δ Γ a b)
    (hb : b = Value.lit l) : SubtypeT.RightShape_lit h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow _ hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrBorrow _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoan _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrLoan _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | box _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | tuple _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | bot _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutBorrowDeadRight hq _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrBorrowDeadRight hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoanDeadLeft _ _ _ _ => exact True.intro
  | shrLoanDeadLeft _ _ _ _ => exact True.intro
  | mutLoanRight _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoanSame _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrLoanRight _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | adt _ hq _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | cons _ hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | consAdt _ _ hq _ _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | adtStruct _ _ hq _ _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)

/-- The rules that admit a **right** endpoint of shape `var` — 3 of the
    nineteen. -/
def SubtypeT.RightShape_var {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .mutLoanDeadLeft _ _ _ _ => True
  | .shrLoanDeadLeft _ _ _ _ => True
  | _ => False

theorem SubtypeT.RightShape_var_of {a b : Value} (x : String) (h : SubtypeT D Δ Γ a b)
    (hb : b = Value.var x) : SubtypeT.RightShape_var h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow _ hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrBorrow _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoan _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrLoan _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | box _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | tuple _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | bot _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutBorrowDeadRight hq _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrBorrowDeadRight hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoanDeadLeft _ _ _ _ => exact True.intro
  | shrLoanDeadLeft _ _ _ _ => exact True.intro
  | mutLoanRight _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoanSame _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrLoanRight _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | adt _ hq _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | cons _ hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | consAdt _ _ hq _ _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | adtStruct _ _ hq _ _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)

/-- The rules that admit a **right** endpoint of shape `tuple` — 4 of the
    nineteen. -/
def SubtypeT.RightShape_tuple {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .tuple _ _ _ _ => True
  | .mutLoanDeadLeft _ _ _ _ => True
  | .shrLoanDeadLeft _ _ _ _ => True
  | _ => False

theorem SubtypeT.RightShape_tuple_of {a b : Value} (σs : List Value) (h : SubtypeT D Δ Γ a b)
    (hb : b = Value.tuple σs) : SubtypeT.RightShape_tuple h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow _ hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrBorrow _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoan _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrLoan _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | box _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | tuple _ _ _ _ => exact True.intro
  | bot _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutBorrowDeadRight hq _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrBorrowDeadRight hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoanDeadLeft _ _ _ _ => exact True.intro
  | shrLoanDeadLeft _ _ _ _ => exact True.intro
  | mutLoanRight _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoanSame _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrLoanRight _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | adt _ hq _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | cons _ hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | consAdt _ _ hq _ _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | adtStruct _ _ hq _ _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)

/-- The rules that admit a **right** endpoint of shape `mutBorrow` — 5 of the
    nineteen. -/
def SubtypeT.RightShape_mutBorrow {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .mutBorrow _ _ _ _ _ => True
  | .mutBorrowDeadRight _ _ _ _ _ => True
  | .mutLoanDeadLeft _ _ _ _ => True
  | .shrLoanDeadLeft _ _ _ _ => True
  | _ => False

theorem SubtypeT.RightShape_mutBorrow_of {a b : Value} (α : Option Lifetime) (σp σc : Value) (h : SubtypeT D Δ Γ a b)
    (hb : b = Value.mutBorrow α σp σc) : SubtypeT.RightShape_mutBorrow h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow _ _ _ _ _ => exact True.intro
  | shrBorrow _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoan _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrLoan _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | box _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | tuple _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | bot _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutBorrowDeadRight _ _ _ _ _ => exact True.intro
  | shrBorrowDeadRight hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoanDeadLeft _ _ _ _ => exact True.intro
  | shrLoanDeadLeft _ _ _ _ => exact True.intro
  | mutLoanRight _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoanSame _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrLoanRight _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | adt _ hq _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | cons _ hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | consAdt _ _ hq _ _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | adtStruct _ _ hq _ _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)

/-- The rules that admit a **right** endpoint of shape `shrBorrow` — 5 of the
    nineteen. -/
def SubtypeT.RightShape_shrBorrow {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .shrBorrow _ _ _ _ => True
  | .shrBorrowDeadRight _ _ _ _ => True
  | .mutLoanDeadLeft _ _ _ _ => True
  | .shrLoanDeadLeft _ _ _ _ => True
  | _ => False

theorem SubtypeT.RightShape_shrBorrow_of {a b : Value} (α : Option Lifetime) (σ : Value) (h : SubtypeT D Δ Γ a b)
    (hb : b = Value.shrBorrow α σ) : SubtypeT.RightShape_shrBorrow h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow _ hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrBorrow _ _ _ _ => exact True.intro
  | mutLoan _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrLoan _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | box _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | tuple _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | bot _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutBorrowDeadRight hq _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrBorrowDeadRight _ _ _ _ => exact True.intro
  | mutLoanDeadLeft _ _ _ _ => exact True.intro
  | shrLoanDeadLeft _ _ _ _ => exact True.intro
  | mutLoanRight _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoanSame _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrLoanRight _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | adt _ hq _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | cons _ hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | consAdt _ _ hq _ _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | adtStruct _ _ hq _ _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)

/-- The rules that admit a **right** endpoint of shape `mutLoan` — 6 of the
    nineteen. -/
def SubtypeT.RightShape_mutLoan {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .mutLoan _ _ _ _ => True
  | .mutLoanDeadLeft _ _ _ _ => True
  | .shrLoanDeadLeft _ _ _ _ => True
  | .mutLoanRight _ _ _ _ => True
  | .mutLoanSame _ _ _ => True
  | _ => False

theorem SubtypeT.RightShape_mutLoan_of {a b : Value} (α : Option Lifetime) (σ : Value) (h : SubtypeT D Δ Γ a b)
    (hb : b = Value.mutLoan α σ) : SubtypeT.RightShape_mutLoan h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow _ hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrBorrow _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoan _ _ _ _ => exact True.intro
  | shrLoan _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | box _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | tuple _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | bot _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutBorrowDeadRight hq _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrBorrowDeadRight hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoanDeadLeft _ _ _ _ => exact True.intro
  | shrLoanDeadLeft _ _ _ _ => exact True.intro
  | mutLoanRight _ _ _ _ => exact True.intro
  | mutLoanSame _ _ _ => exact True.intro
  | shrLoanRight _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | adt _ hq _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | cons _ hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | consAdt _ _ hq _ _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | adtStruct _ _ hq _ _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)

/-- The rules that admit a **right** endpoint of shape `shrLoan` — 5 of the
    nineteen. -/
def SubtypeT.RightShape_shrLoan {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .shrLoan _ _ _ _ => True
  | .mutLoanDeadLeft _ _ _ _ => True
  | .shrLoanDeadLeft _ _ _ _ => True
  | .shrLoanRight _ _ _ => True
  | _ => False

theorem SubtypeT.RightShape_shrLoan_of {a b : Value} (α : Option Lifetime) (σ : Value) (h : SubtypeT D Δ Γ a b)
    (hb : b = Value.shrLoan α σ) : SubtypeT.RightShape_shrLoan h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow _ hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrBorrow _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoan _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrLoan _ _ _ _ => exact True.intro
  | box _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | tuple _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | bot _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutBorrowDeadRight hq _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrBorrowDeadRight hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoanDeadLeft _ _ _ _ => exact True.intro
  | shrLoanDeadLeft _ _ _ _ => exact True.intro
  | mutLoanRight _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoanSame _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrLoanRight _ _ _ => exact True.intro
  | adt _ hq _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | cons _ hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | consAdt _ _ hq _ _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | adtStruct _ _ hq _ _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)

/-- The rules that admit a **right** endpoint of shape `box` — 4 of the
    nineteen. -/
def SubtypeT.RightShape_box {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .box _ _ _ => True
  | .mutLoanDeadLeft _ _ _ _ => True
  | .shrLoanDeadLeft _ _ _ _ => True
  | _ => False

theorem SubtypeT.RightShape_box_of {a b : Value} (σ : Value) (h : SubtypeT D Δ Γ a b)
    (hb : b = Value.box σ) : SubtypeT.RightShape_box h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow _ hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrBorrow _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoan _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrLoan _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | box _ _ _ => exact True.intro
  | tuple _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | bot _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutBorrowDeadRight hq _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrBorrowDeadRight hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoanDeadLeft _ _ _ _ => exact True.intro
  | shrLoanDeadLeft _ _ _ _ => exact True.intro
  | mutLoanRight _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoanSame _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrLoanRight _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | adt _ hq _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | cons _ hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | consAdt _ _ hq _ _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | adtStruct _ _ hq _ _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)

/-- The rules that admit a **right** endpoint of shape `adt` — 5 of the
    nineteen. -/
def SubtypeT.RightShape_adt {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .mutLoanDeadLeft _ _ _ _ => True
  | .shrLoanDeadLeft _ _ _ _ => True
  | .adt _ _ _ _ _ _ => True
  | .consAdt _ _ _ _ _ _ _ _ => True
  | _ => False

theorem SubtypeT.RightShape_adt_of {a b : Value} (T : String) (βs : List (Option Lifetime)) (σs : List Value) (h : SubtypeT D Δ Γ a b)
    (hb : b = Value.adt T βs σs) : SubtypeT.RightShape_adt h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow _ hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrBorrow _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoan _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrLoan _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | box _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | tuple _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | bot _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutBorrowDeadRight hq _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrBorrowDeadRight hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoanDeadLeft _ _ _ _ => exact True.intro
  | shrLoanDeadLeft _ _ _ _ => exact True.intro
  | mutLoanRight _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoanSame _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrLoanRight _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | adt _ _ _ _ _ _ => exact True.intro
  | cons _ hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | consAdt _ _ _ _ _ _ _ _ => exact True.intro
  | adtStruct _ _ hq _ _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)

/-- The rules that admit a **right** endpoint of shape `cons` — 5 of the
    nineteen. -/
def SubtypeT.RightShape_cons {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .mutLoanDeadLeft _ _ _ _ => True
  | .shrLoanDeadLeft _ _ _ _ => True
  | .cons _ _ _ _ _ => True
  | .adtStruct _ _ _ _ _ _ _ _ => True
  | _ => False

theorem SubtypeT.RightShape_cons_of {a b : Value} (T : String) (n : Nat) (βs : List (Option Lifetime)) (σs υs : List Value) (h : SubtypeT D Δ Γ a b)
    (hb : b = Value.cons T n βs σs υs) : SubtypeT.RightShape_cons h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow _ hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrBorrow _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoan _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrLoan _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | box _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | tuple _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | bot _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutBorrowDeadRight hq _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrBorrowDeadRight hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoanDeadLeft _ _ _ _ => exact True.intro
  | shrLoanDeadLeft _ _ _ _ => exact True.intro
  | mutLoanRight _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoanSame _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrLoanRight _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | adt _ hq _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | cons _ _ _ _ _ => exact True.intro
  | consAdt _ _ hq _ _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | adtStruct _ _ _ _ _ _ _ _ => exact True.intro

/-- The rules that admit a **right** endpoint of shape `bot` — 4 of the
    nineteen. -/
def SubtypeT.RightShape_bot {a b : Value} : SubtypeT D Δ Γ a b → Prop
  | .refl _ => True
  | .bot _ _ _ _ => True
  | .mutLoanDeadLeft _ _ _ _ => True
  | .shrLoanDeadLeft _ _ _ _ => True
  | _ => False

theorem SubtypeT.RightShape_bot_of {a b : Value} (σ : Value) (h : SubtypeT D Δ Γ a b)
    (hb : b = Value.bot σ) : SubtypeT.RightShape_bot h := by
  cases h with
  | refl _ => exact True.intro
  | mutBorrow _ hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrBorrow _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoan _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrLoan _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | box _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | tuple _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | bot _ _ _ _ => exact True.intro
  | mutBorrowDeadRight hq _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrBorrowDeadRight hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoanDeadLeft _ _ _ _ => exact True.intro
  | shrLoanDeadLeft _ _ _ _ => exact True.intro
  | mutLoanRight _ hq _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | mutLoanSame _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | shrLoanRight _ hq _ => exact absurd (hb.symm.trans hq) (by simp)
  | adt _ hq _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | cons _ hq _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | consAdt _ _ hq _ _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)
  | adtStruct _ _ hq _ _ _ _ _ => exact absurd (hb.symm.trans hq) (by simp)

end Inversion

/-! ## §7 — §69: **the contravariant element classification is now COMPLETE**

§69.6 closed residue **R1** by building the missing view:
`GenChain.asMutLoanRightFirst?` reads `Subtype-MutableLoan-Right` at the
*contravariant* chain's **first** element, which is where a contravariant chain's
conclusion lives.  `composeMutLoanRightContra` is a real arm of `composeFuel`.

So the element-level disjunction gains a fifteenth member, and §3's residue
disjunct disappears.  ⚠ Everything in §1–§6 above is left **exactly** as it was;
this section adds, it does not replace.  In particular
`contra_mutLoanRight_uncovered` (§4c) remains true and remains machine-checked —
it says the *fourteen* views of §1 answer `none`, which they still do. -/

/-- **Some element view reads `g`** — the fifteen-fold disjunction, `ViewFires`
    plus the front reading of `Subtype-MutableLoan-Right` (§69.6). -/
def Gen.ViewFires15 {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) : Prop :=
  Gen.ViewFires g hnr ∨ g.asMutLoanRightFirst?.isSome = true

theorem viewFires15_of_viewFires {p : Variance} {a b : Value}
    {g : Gen D Δ Γ p a b} {hnr : g.isRefl? = none} (h : Gen.ViewFires g hnr) :
    Gen.ViewFires15 g hnr := Or.inl h

/-- ✅ **The covariant element classification, in the fifteen-fold form.** -/
theorem viewFires15_base_covariant {a b : Value} (h₀ : SubtypeT D Δ Γ a b)
    (hnr : (Gen.base (Γ := Γ) (p := .covariant) (.covariant h₀)).isRefl? = none) :
    Gen.ViewFires15 (Gen.base (Γ := Γ) (p := .covariant) (.covariant h₀)) hnr :=
  viewFires15_of_viewFires (viewFires_base_covariant h₀ hnr)

/-- ✅ **The contravariant element classification — COMPLETE, no residue.**
    Nineteen arms, all discharged: eighteen by §3, and `Subtype-MutableLoan-Right`
    by the fifteenth view.

    This is the statement §68.3 could not make.  Together with
    `viewFires15_base_covariant` it says: **every `base` element of a `NoRefl`
    chain, at `covariant` and at `contravariant`, is read by a named view.** -/
theorem viewFires15_base_contravariant {a b : Value} (h₀ : SubtypeT D Δ Γ b a)
    (hnr : (Gen.base (Γ := Γ) (p := .contravariant)
      (.contravariant h₀)).isRefl? = none) :
    Gen.ViewFires15 (Gen.base (Γ := Γ) (p := .contravariant)
      (.contravariant h₀)) hnr := by
  rcases viewFires_base_contravariant h₀ hnr with h | h
  · exact Or.inl h
  · cases h₀ with
    | mutLoanRight hv hv' hin hf =>
        exact Or.inr
          (Gen.asMutLoanRightFirst?_isSome_mutLoanRight hv hv' hin hf)
    | _ => exact absurd h (by simp [IsMutLoanRightRule])

/-- ✅ **RESIDUE R1 IS COVERED.**  The direct statement, for the record: the
    contravariant `Subtype-MutableLoan-Right` element `contra_mutLoanRight_uncovered`
    showed the fourteen views decline is read by the fifteenth. -/
theorem contra_mutLoanRight_covered {a b : Value} {α : Option Lifetime}
    {τ τ' : Value} (hv : b = τ) (hv' : a = .mutLoan α τ')
    (hin : SubtypeT D Δ (Γ.kill α) τ τ') (hf : ForgettableT D Δ Γ true τ) :
    (Gen.base (Γ := Γ) (p := .contravariant)
      (.contravariant (.mutLoanRight hv hv' hin hf))).asMutLoanRightFirst?.isSome
        = true :=
  Gen.asMutLoanRightFirst?_isSome_mutLoanRight hv hv' hin hf

/-! ### The **third** unconditional chain lift

§5's two lifts (`chain_covered_of_lastIsIntro`, `chain_covered_of_firstIsElim`)
read an *end* of the chain and need nothing of the rest.  The front reading of
`Subtype-MutableLoan-Right` is a third of the same kind, and it is the strongest:
`GenChain.asMutLoanRightFirst?` is **not recursive**, so a chain whose head is the
gate is covered whatever its tail is — no `forgetBack` side condition on the
*subtyping* half at all. -/

/-- **A one-element chain whose element is a contravariant
    `Subtype-MutableLoan-Right` is covered.** -/
theorem chain_covered_of_firstIsMutLoanRight {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hg : g.asMutLoanRightFirst?.isSome = true) :
    (GenChain.asMutLoanRightFirst? (GenChain.single g)).isSome = true :=
  GenChain.asMutLoanRightFirst?_isSome_single g hg

/-- …and it survives `cons` with **no hypothesis on the tail whatever**. -/
theorem chain_covered_of_firstIsMutLoanRight_cons {p : Variance}
    {a m b : Value} (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hg : g.asMutLoanRightFirst?.isSome = true) :
    (GenChain.asMutLoanRightFirst? (GenChain.cons g t)).isSome = true :=
  GenChain.asMutLoanRightFirst?_isSome_cons g t hg

/-! ### §7b — `FlipFree`: what the fourth normalisation pass removed (§69.2)

`GenChain.pushFlips` runs before the dispatch, so a `Normalised` chain now
carries `FlipFree`.  The fact below says what that buys for residue **R4**: the
merged shape `Gen.both` of two covariant `base` elements — which is exactly what
`Gen.fieldBlockInv` and `AdtFieldsG.both` produce once their arguments are real
derivations — cannot survive normalisation.

⚠ The corresponding **R3** statement is *not* recorded as a Lean theorem here.
`Gen.pushFlip?`'s `flip`-over-`base` branch is guarded by a `match` on the
result's own `isRefl?` (§69.3(2)), and rewriting under that guard's `hres :`
binder is not motive-correct; the fact is true and is what the pass's carried
fields say, but stating it needs the guard inverted, which is a nineteen-arm
`cases` on the underlying rule.  Left for the successor. -/

/-- **R4 is gone**: a `Gen.both` of two covariant `base` elements is *always* a
    `pushFlip?` redex, so it never survives into a `FlipFree` chain. -/
theorem flipFree_not_both_base {a b : Value} (h₀ : SubtypeT D Δ Γ a b)
    (h₁ : SubtypeT D Δ Γ b a) :
    (Gen.both (Γ := Γ) (.base (.covariant h₀))
      (.base (.covariant h₁))).pushFlip?.isSome = true := rfl

/-! ## §8 — §70: **residue R2's loan and shared-borrow rows are COVERED**

§68.4 recorded residue **R2**: a `subst`/`declSub` block over a `.mutLoan`,
`.shrLoan`, `.mutBorrow` or `.shrBorrow` declared type was read by **no** view.
§68.8 and §69.9 both called it "genuine".

§70 closes three of those four rows, by finding the reduction rather than by
building machinery: a block over a loan-shaped declared type **is** a loan
comparison, because `Value.substDecl` is a congruence — it sends
`.mutLoan α σ₀` to `.mutLoan (α.bind (T_d.lftArg αs)) (σ₀.substDecl …)`, so both
endpoints are loans, the content is the *same block* over `σ₀`, and the lifetime
side condition is `hα` at the binder the declared type names.  This is the
reduction `Gen.asBox?` has always performed for `.box`; it simply had never been
performed for the loan shapes.

The three new element views are `Gen.asMutLoanBlk?`, `Gen.asShrLoanBlk?` and
`Gen.asShrBorrowBlk?` (`Step/Loans.lean`).  `GenChain.asMutLoan?`,
`GenChain.asShrLoan?` and `GenChain.asShrBorrow?` are repointed at them, so the
shapes now reach `composeMutLoan` / `composeShrLoan` / `composeShrBorrow`.

⚠ **Everything in §1–§7 above is again left exactly as it was.**  In particular
`elevenViews_none_of_notBase` (§4) and `loanOrBorrowBlock_uncovered` (§4) remain
**true** and remain machine-checked: they are statements about the *fourteen*
views of §1, and those fourteen are untouched — `Gen.asMutLoan?` still declines
every block.  The extension lives in new names, exactly as §69 added a fifteenth
view rather than widening `descMutLoanRight?`. -/

section Blocks
variable {p : Variance}

/-- ✅ **R2, mutable-loan row: COVERED.**  A `subst` block over a `.mutLoan`
    declared type is read by `Gen.asMutLoanBlk?`.  `rfl`. -/
theorem mutLoanBlock_covered (T_d : TypeDecl) (α₀ : Option Lifetime) (σ₀ : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv : WfVariance D false p T_d (.mutLoan α₀ σ₀))
    (hwf : (Value.mutLoan α₀ σ₀).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.mutLoan α₀ σ₀).ArityOk D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.mutLoan α₀ σ₀)
      αs αs' τs τs' hv hwf har hα hτsh hok ps).asMutLoanBlk?.isSome = true := rfl

/-- ✅ **R2, shared-loan row: COVERED.** -/
theorem shrLoanBlock_covered (T_d : TypeDecl) (α₀ : Option Lifetime) (σ₀ : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv : WfVariance D false p T_d (.shrLoan α₀ σ₀))
    (hwf : (Value.shrLoan α₀ σ₀).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.shrLoan α₀ σ₀).ArityOk D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.shrLoan α₀ σ₀)
      αs αs' τs τs' hv hwf har hα hτsh hok ps).asShrLoanBlk?.isSome = true := rfl

/-- ✅ **R2, shared-borrow row: COVERED.**  The shared-borrow view carries no
    `Descends` obligation at all — a shared borrow's content recurses in
    `SharedSubtype.trans`, not in `compose` — so the block branch is free. -/
theorem shrBorrowBlock_covered (T_d : TypeDecl) (α₀ : Option Lifetime) (σ₀ : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv : WfVariance D false p T_d (.shrBorrow α₀ σ₀))
    (hwf : (Value.shrBorrow α₀ σ₀).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.shrBorrow α₀ σ₀).ArityOk D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.shrBorrow α₀ σ₀)
      αs αs' τs τs' hv hwf har hα hτsh hok ps).asShrBorrowBlk?.isSome = true := rfl

/-- The extension is conservative: whatever the fourteen views claimed, the
    widened ones still claim.  So §1–§7's positive facts all survive. -/
theorem blk_extends {a b : Value} (g : Gen D Δ Γ p a b) :
    (g.asMutLoan?.isSome = true → g.asMutLoanBlk?.isSome = true) ∧
    (g.asShrLoan?.isSome = true → g.asShrLoanBlk?.isSome = true) ∧
    (g.asShrBorrow?.isSome = true → g.asShrBorrowBlk?.isSome = true) :=
  ⟨Gen.asMutLoanBlk?_isSome_of_asMutLoan? g,
   Gen.asShrLoanBlk?_isSome_of_asShrLoan? g,
   Gen.asShrBorrowBlk?_isSome_of_asShrBorrow? g⟩

/-! ### ⚠ **The mutable-borrow row is NOT closed, and the obstruction is the
    *measure*, not the view**

`Gen.asMutBorrow?` hands back a **promise** element at `p.reverse` and a current
element at `p`, and each must satisfy `Descends … (parent measure)` — whose first
component is `Gen.npromoAt`, the `comp₁` charge.

For a `base` element that is harmless: `Gen.npromoAt (.base h) = h.npromo`, which
does not mention the polarity at all.  For a **block** it is fatal:

```
Gen.npromoAt (.subst … ps)  =  sumUpTo T_d.typeVars.length (fun i hi => (ps i hi).npromoAt p)
```

is *polarity-indexed*, and `SubtypeVT.npromoAt_add_reverse` says the two
polarities charge **disjoint halves** of each premise — `h.npromoAt p +
h.npromoAt p.reverse ≤ h.npromo`.  So the promise child's charge is not bounded
by the parent's; it is the *complementary* half, and it can be strictly larger.
`Descends`'s first conjunct therefore fails, and no rearrangement of the view
repairs it, because the two halves are genuinely different premises.

The statement below is the arithmetic core, in the form Lean can state: the two
polarities of one premise are *complementary*, not *monotone*. -/

/-- **Why the mutable-borrow block is blocked.**  The promise half's charge and
    the current half's charge are complementary halves of the premise, so the
    former is not bounded by the latter — which is exactly what `Descends`'s
    first component would need. -/
theorem mutBorrowBlock_charge_split {v : Variance} {a b : Value}
    (h : SubtypeVT D Δ Γ v a b) (p : Variance) (hp : p ≠ .invariant) :
    h.npromoAt p + h.npromoAt p.reverse ≤ h.npromo :=
  SubtypeVT.npromoAt_add_reverse p h hp

/-- …and the complementary half is genuinely *nonzero* in the shape that
    matters: a contravariant premise charges `0` at `covariant` and its whole
    count at `contravariant`.  So a covariant block over `.mutBorrow` whose
    premise is contravariant has `npromoAt .covariant = 0` while its promise
    child needs `npromoAt .contravariant = h.npromo`. -/
theorem npromoAt_contra_of_covariant {a b : Value} (h : SubtypeT D Δ Γ b a) :
    (SubtypeVT.contravariant (D := D) (Δ := Δ) (Γ := Γ) h).npromoAt .covariant = 0 ∧
    (SubtypeVT.contravariant (D := D) (Δ := Δ) (Γ := Γ) h).npromoAt .contravariant
      = h.npromo :=
  ⟨rfl, rfl⟩

end Blocks

/-! ## §9 — §70: **residue R6 is dead, and R7's loan and shared-borrow rows with
    it** — the views now see through one `flip`

§69.4 recorded **R6** (`Gen.asBox?`/`asTuple?` blind to a `flip` over a
`subst`/`declSub`) and **R7** (the same for the loan and borrow shapes, i.e. "R2
under a flip").  §69.8 attempted R6 by adding a `.flip g₀` branch to
`Gen.asBox?` itself, which made it **recursive**, destroyed its equation lemmas
and broke `GenNodes.lean` in 101 places; the attempt was honestly reverted, and
§69.8 proposed spelling the inner shapes out one at a time as the fix.

§70 takes a **more general and cheaper** route.  No case analysis on what sits
under the `flip` is needed at all, because

> **the flip of a shape descent *is* a shape descent.**  `.flip g₀` compares the
> two ends of `g₀` the other way round, so the two shapes come back swapped and
> the descended element is the `flip` of the one underneath; and `Gen.npromoAt`,
> `Gen.declSize`, `Gen.mass`, `Gen.roots` and `Gen.nodes` are **all** transparent
> to `flip`, so the `Descends`, roots and node clauses are literally the ones
> underneath.

So each wrapper peels one `flip`, calls the *unchanged* narrow view, and re-flips
— **non-recursive**, so every narrow view keeps its equation lemmas and every
recorded fact about it.  In particular `flip_blind` (§4) is still true and still
machine-checked: it is a statement about `Gen.asBox?`, `Gen.asTuple?` and the
nine others, none of which was touched.

The five wrappers are `Gen.asBoxF?`, `Gen.asTupleF?` (`Step/Shapes.lean`) and
`Gen.asMutLoanF?`, `Gen.asShrLoanF?`, `Gen.asShrBorrowF?` (`Step/Loans.lean`);
`GenChain.asBox?`, `asTuple?`, `asMutLoan?`, `asShrLoan?` and `asShrBorrow?` are
repointed at them.  The whole change cost **four** use-site fixes in
`GenNodes.lean`, not 101 errors.

⚠ Two limitations, both deliberate: `.flip (.flip …)` is not peeled twice, and
`Gen.both` is **not** handled — §69.8's second obstruction (`Gen.isRefl?` on
`.both g₀ g₁` reads only `g₀`) is real and unchanged. -/

section FlipTransparency
variable {p : Variance} {a b : Value}

/-- ✅ **R6, box row: COVERED.**  Whatever `Gen.asBox?` reads underneath a
    `flip`, `Gen.asBoxF?` reads through it. -/
theorem flip_box_covered (g₀ : Gen D Δ Γ p a b)
    (hnr : (Gen.flip g₀).isRefl? = none)
    (h : (g₀.asBox? (Gen.isRefl?_of_flip_eq_none hnr)).isSome = true) :
    ((Gen.flip g₀).asBoxF? hnr).isSome = true := by
  simp only [Gen.asBoxF?]
  cases hv : g₀.asBox? (Gen.isRefl?_of_flip_eq_none hnr) with
  | none => rw [hv] at h; exact absurd h (by simp)
  | some v => rfl

/-- ✅ **R6, tuple row: COVERED.** -/
theorem flip_tuple_covered (g₀ : Gen D Δ Γ p a b)
    (hnr : (Gen.flip g₀).isRefl? = none)
    (h : (g₀.asTuple? (Gen.isRefl?_of_flip_eq_none hnr)).isSome = true) :
    ((Gen.flip g₀).asTupleF? hnr).isSome = true := by
  simp only [Gen.asTupleF?]
  cases hv : g₀.asTuple? (Gen.isRefl?_of_flip_eq_none hnr) with
  | none => rw [hv] at h; exact absurd h (by simp)
  | some v => rfl

/-- ✅ **R7, mutable-loan row: COVERED** — and note the inner view is
    `asMutLoanBlk?`, so this reads a *block* under a `flip`, which is exactly the
    shape R7 named. -/
theorem flip_mutLoan_covered (g₀ : Gen D Δ Γ p a b)
    (h : g₀.asMutLoanBlk?.isSome = true) :
    (Gen.flip g₀).asMutLoanF?.isSome = true := by
  simp only [Gen.asMutLoanF?]
  cases hv : g₀.asMutLoanBlk? with
  | none => rw [hv] at h; exact absurd h (by simp)
  | some v => rfl

/-- ✅ **R7, shared-loan row: COVERED.** -/
theorem flip_shrLoan_covered (g₀ : Gen D Δ Γ p a b)
    (h : g₀.asShrLoanBlk?.isSome = true) :
    (Gen.flip g₀).asShrLoanF?.isSome = true := by
  simp only [Gen.asShrLoanF?]
  cases hv : g₀.asShrLoanBlk? with
  | none => rw [hv] at h; exact absurd h (by simp)
  | some v => rfl

/-- ✅ **R7, shared-borrow row: COVERED.** -/
theorem flip_shrBorrow_covered (g₀ : Gen D Δ Γ p a b)
    (h : g₀.asShrBorrowBlk?.isSome = true) :
    (Gen.flip g₀).asShrBorrowF?.isSome = true := by
  simp only [Gen.asShrBorrowF?]
  cases hv : g₀.asShrBorrowBlk? with
  | none => rw [hv] at h; exact absurd h (by simp)
  | some v => rfl

/-- The five wrappers are conservative extensions of the five narrow views, so
    §1–§8's positive facts all survive unchanged. -/
theorem flipWrappers_extend (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none) :
    ((g.asBox? hnr).isSome = true → (g.asBoxF? hnr).isSome = true) ∧
    ((g.asTuple? hnr).isSome = true → (g.asTupleF? hnr).isSome = true) ∧
    (g.asMutLoanBlk?.isSome = true → g.asMutLoanF?.isSome = true) ∧
    (g.asShrLoanBlk?.isSome = true → g.asShrLoanF?.isSome = true) ∧
    (g.asShrBorrowBlk?.isSome = true → g.asShrBorrowF?.isSome = true) :=
  ⟨Gen.asBoxF?_isSome_of_asBox? g hnr, Gen.asTupleF?_isSome_of_asTuple? g hnr,
   Gen.asMutLoanF?_isSome_of_blk g, Gen.asShrLoanF?_isSome_of_blk g,
   Gen.asShrBorrowF?_isSome_of_blk g⟩

/-! ### ✅ A bonus: **R3′ is covered for every shape a wrapper reads**

§69.3(2) recorded **R3′** — `Gen.pushFlip?` declines
`.flip (.base (.invariant h₀ h₁))` when `h₁` is a `Subtype-Refl` and `h₀` is not,
so that shape survives normalisation as a `flip` over a `base`.

It is now read, and for free: the wrappers peel the `flip` and hand the `base`
to the narrow view, which reads an `invariant` element through its **first**
half (`SubtypeVT.asBox? (.invariant h _) = h.asBox?`, `Step/Shapes.lean:216`) —
and `h₀`, the first half, is exactly the one R3′ says is *not* reflexive. -/

/-- ✅ **R3′, box instance: COVERED.**  A `flip` over an invariant `base` whose
    **first** half is `Subtype-Box` — R3′'s shape — is read by `asBoxF?`. -/
theorem flip_invariant_box_covered {σ σ' : Value}
    (h₀ : SubtypeT D Δ Γ (.box σ) (.box σ')) (h₁ : SubtypeT D Δ Γ (.box σ') (.box σ))
    (hbox : (SubtypeVT.invariant (D := D) (Δ := Δ) (Γ := Γ) h₀ h₁).asBox?.isSome
      = true)
    (hnr : (Gen.flip (Gen.base (Γ := Γ) (p := .invariant)
      (.invariant h₀ h₁))).isRefl? = none) :
    ((Gen.flip (Gen.base (Γ := Γ) (p := .invariant)
      (.invariant h₀ h₁))).asBoxF? hnr).isSome = true := by
  refine flip_box_covered _ hnr ?_
  simp only [Gen.asBox?]
  cases hv : SubtypeVT.asBox?
      (SubtypeVT.invariant (D := D) (Δ := Δ) (Γ := Γ) h₀ h₁) with
  | none => rw [hv] at hbox; exact absurd hbox (by simp)
  | some v => rfl

end FlipTransparency

/-! ## §10 — §71: **residue R7's `both` row is DEAD**, at all six shapes

§69.8, §70.6 and §70.9 recorded the `both` row as open on this ground:

> `Gen.isRefl?` on `.both g₀ g₁` reads only `g₀`, so a `NoRefl` chain says
> nothing about `g₁`, while the narrow view demands `g₁.isRefl? = none`.

The diagnosis is right; the conclusion is not.  `Gen.asBox?` wants
`isRefl? = none` for exactly one purpose — the **strict** disjunct of `Descends`
in its `base` arm — and a `.both` descends *two* elements whose measures **add**.
A sum is strict as soon as one summand is, so the second half only has to be
non-increasing.  `Gen.asBoxLe?` / `Gen.asTupleLe?` are the narrow views with
`Descends` weakened to `Weakens` and the hypothesis deleted, and
`Gen.asBoxLeF?` / `Gen.asTupleLeF?` peel one `flip` off them; `Gen.asBoxB?` and
`Gen.asTupleB?` combine the `…F?` and `…LeF?` levels by
`Descends.add_weakens`, so **each half of a `both` may itself be a `flip` over a
block**.

For the four **loan and borrow** views the obstruction never applied at all:
they take no `isRefl?` argument, so both halves descend strictly and the two
`Descends` simply add.

⚠ The wrappers are non-recursive (that is what keeps every narrow view's equation
lemmas), so `.both (.both …) …` is still not read.  `.both (.flip …) …` **is**,
because the loan wrappers call the `…F?` level on each half. -/

section BothTransparency
variable {a b : Value}

/-- ✅ **R7, box row under a `both`: COVERED.** -/
theorem both_box_covered (g₀ : Gen D Δ Γ .covariant a b)
    (g₁ : Gen D Δ Γ .covariant b a)
    (hnr : (Gen.both g₀ g₁).isRefl? = none)
    (h : (g₀.asBoxF? (Gen.isRefl?_of_both_eq_none hnr)).isSome = true)
    (h' : g₁.asBoxLeF?.isSome = true) :
    ((Gen.both g₀ g₁).asBoxB? hnr).isSome = true := by
  simp only [Gen.asBoxB?]
  cases hu : g₀.asBoxF? (Gen.isRefl?_of_both_eq_none hnr) with
  | none => rw [hu] at h; exact absurd h (by simp)
  | some u =>
      cases hv : g₁.asBoxLeF? with
      | none => rw [hv] at h'; exact absurd h' (by simp)
      | some v => rfl

/-- ✅ **R7, tuple row under a `both`: COVERED.** -/
theorem both_tuple_covered (g₀ : Gen D Δ Γ .covariant a b)
    (g₁ : Gen D Δ Γ .covariant b a)
    (hnr : (Gen.both g₀ g₁).isRefl? = none)
    (h : (g₀.asTupleF? (Gen.isRefl?_of_both_eq_none hnr)).isSome = true)
    (h' : g₁.asTupleLeF?.isSome = true) :
    ((Gen.both g₀ g₁).asTupleB? hnr).isSome = true := by
  simp only [Gen.asTupleB?]
  cases hu : g₀.asTupleF? (Gen.isRefl?_of_both_eq_none hnr) with
  | none => rw [hu] at h; exact absurd h (by simp)
  | some u =>
      cases hv : g₁.asTupleLeF? with
      | none => rw [hv] at h'; exact absurd h' (by simp)
      | some v => rfl

/-- ✅ **R7, mutable-loan row under a `both`: COVERED** — and the halves are read
    by `asMutLoanF?`, so a **block under a `flip` under a `both`** is read. -/
theorem both_mutLoan_covered (g₀ : Gen D Δ Γ .covariant a b)
    (g₁ : Gen D Δ Γ .covariant b a)
    (h : g₀.asMutLoanF?.isSome = true) (h' : g₁.asMutLoanF?.isSome = true) :
    (Gen.both g₀ g₁).asMutLoanB?.isSome = true := by
  simp only [Gen.asMutLoanB?]
  cases hu : g₀.asMutLoanF? with
  | none => rw [hu] at h; exact absurd h (by simp)
  | some u =>
      cases hv : g₁.asMutLoanF? with
      | none => rw [hv] at h'; exact absurd h' (by simp)
      | some v => rfl

/-- ✅ **R7, shared-loan row under a `both`: COVERED.** -/
theorem both_shrLoan_covered (g₀ : Gen D Δ Γ .covariant a b)
    (g₁ : Gen D Δ Γ .covariant b a)
    (h : g₀.asShrLoanF?.isSome = true) (h' : g₁.asShrLoanF?.isSome = true) :
    (Gen.both g₀ g₁).asShrLoanB?.isSome = true := by
  simp only [Gen.asShrLoanB?]
  cases hu : g₀.asShrLoanF? with
  | none => rw [hu] at h; exact absurd h (by simp)
  | some u =>
      cases hv : g₁.asShrLoanF? with
      | none => rw [hv] at h'; exact absurd h' (by simp)
      | some v => rfl

/-- ✅ **R7, shared-borrow row under a `both`: COVERED.** -/
theorem both_shrBorrow_covered (g₀ : Gen D Δ Γ .covariant a b)
    (g₁ : Gen D Δ Γ .covariant b a)
    (h : g₀.asShrBorrowF?.isSome = true) (h' : g₁.asShrBorrowF?.isSome = true) :
    (Gen.both g₀ g₁).asShrBorrowB?.isSome = true := by
  simp only [Gen.asShrBorrowB?]
  cases hu : g₀.asShrBorrowF? with
  | none => rw [hu] at h; exact absurd h (by simp)
  | some u =>
      cases hv : g₁.asShrBorrowF? with
      | none => rw [hv] at h'; exact absurd h' (by simp)
      | some v => rfl

set_option maxHeartbeats 4000000 in
/-- ✅ **R7, mutable-borrow row under a `both`: COVERED.**  ⚠ Unrelated to §70.3:
    that obstruction is about a `subst` element, whose `comp₁` charge is
    *polarity-split*; a `both` charges the **sum** at every polarity. -/
theorem both_mutBorrow_covered (g₀ : Gen D Δ Γ .covariant a b)
    (g₁ : Gen D Δ Γ .covariant b a)
    (h : g₀.asMutBorrow?.isSome = true) (h' : g₁.asMutBorrow?.isSome = true) :
    (Gen.both g₀ g₁).asMutBorrowB?.isSome = true := by
  simp only [Gen.asMutBorrowB?]
  cases hu : g₀.asMutBorrow? with
  | none => rw [hu] at h; exact absurd h (by simp)
  | some u =>
      cases hv : g₁.asMutBorrow? with
      | none => rw [hv] at h'; exact absurd h' (by simp)
      | some v => rfl

/-- The six `B?` wrappers are conservative extensions of the six `F?`/narrow
    views, so every positive fact of §1–§9 survives unchanged. -/
theorem bothWrappers_extend {p : Variance} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) :
    ((g.asBoxF? hnr).isSome = true → (g.asBoxB? hnr).isSome = true) ∧
    ((g.asTupleF? hnr).isSome = true → (g.asTupleB? hnr).isSome = true) ∧
    (g.asMutLoanF?.isSome = true → g.asMutLoanB?.isSome = true) ∧
    (g.asShrLoanF?.isSome = true → g.asShrLoanB?.isSome = true) ∧
    (g.asShrBorrowF?.isSome = true → g.asShrBorrowB?.isSome = true) ∧
    (g.asMutBorrow?.isSome = true → g.asMutBorrowB?.isSome = true) :=
  ⟨Gen.asBoxB?_isSome_of_asBoxF? g hnr, Gen.asTupleB?_isSome_of_asTupleF? g hnr,
   Gen.asMutLoanB?_isSome_of_F g, Gen.asShrLoanB?_isSome_of_F g,
   Gen.asShrBorrowB?_isSome_of_F g, Gen.asMutBorrowB?_isSome_of_asMutBorrow? g⟩

end BothTransparency

/-! ## §11 — §71: ⚠ **§70.4's `declSub` vacuity route is NOT statable as recorded**

§70.4 observed that every occurrence of the `Gen.declSub` **constructor** in the
tree is a descent from an existing `declSub`, and concluded:

> `GenChain.Reachable` *is* the inductive characterisation of "the chains
> `composeFuel` reaches".  So `∀ c, c.Reachable → c.DeclSubFree` **is** statable
> and provable by induction on `Reachable` — ⚠ **eighteen** constructors (§112.0
> corrects "nineteen", which was never asked of Lean), each needing
> "this descent preserves the element constructor".

**Statable, yes.  Provable by that induction, no** — and the obstruction is not
the length of the induction.  `GenChain.Reachable.normalise` reads

```lean
| normalise (ch) (hr : ch.Reachable) (w : Normalised ch) : Reachable w.1
```

i.e. `Reachable` is closed under replacement by an **arbitrary** `Normalised`
witness, and `Normalised` (`SubtypeTReachable.lean:31`) constrains only

* `MLe c'.measure c.measure`, `c'.Normal`, `c'.NoRefl`,
* the roots covering clause, `c'.nodes.Subperm c.nodes`, and `c'.FlipFree`

— **not one of which mentions an element constructor**.  So any proof of
`∀ c, c.Reachable → c.DeclSubFree` immediately yields `w.1.DeclSubFree` for every
such witness, which is a statement about a *subtype defined by six measure- and
normal-form clauses*, not about the descents `composeFuel` performs.

The two lemmas below make that precise.  The route is therefore:
**strengthen `Normalised` first** — add a clause
`c.DeclSubFree → c'.DeclSubFree`, which forces the four normalisation passes
(`handOut`, `dropReflCons`, the merge step and `pushFlipStep`) each to prove
preservation — and only then attempt the eighteen view lemmas.  That is a phase,
not a cheap win. -/

section DeclSubVacuity

/-- **An element with no `declSub` anywhere in it.**  `subst`'s premise family is
    a family of `SubtypeVT`s, not of `Gen`s, so only `flip` and `both` recurse. -/
def _root_.BorrowCheck.BC.Gen.DeclSubFree {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} :
    Gen D Δ Γ p a b → Prop
  | .base _ => True
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => False
  | .flip g => g.DeclSubFree
  | .both g g' => g.DeclSubFree ∧ g'.DeclSubFree

/-- **A chain with no `declSub` element.** -/
def _root_.BorrowCheck.BC.GenChain.DeclSubFree {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.DeclSubFree
  | _, _, .cons g c => g.DeclSubFree ∧ c.DeclSubFree

/-- **`Reachable` is closed under arbitrary `Normalised` replacement.**  One
    constructor application — this is the whole content of the obstruction. -/
theorem reachable_of_normalised {p : Variance} {a b : Value}
    {ch : GenChain D Δ Γ p a b} (hr : ch.Reachable) (w : Normalised ch) :
    w.1.Reachable :=
  GenChain.Reachable.normalise ch hr w

/-- ⚠ **Hence §70.4's target implies a statement about `Normalised` alone.**  Any
    proof of "every reachable chain is `declSub`-free" proves, in particular,
    that *every* chain satisfying `Normalised`'s six measure/normal-form clauses
    over a reachable chain is `declSub`-free.  Since `Normalised` says nothing
    about element constructors, the induction on `Reachable` cannot supply this
    in its `normalise` case: the clause has to be **added to `Normalised`** and
    discharged by the normalisation passes. -/
theorem declSubFree_of_reachable_forces_normalised
    (H : ∀ {Γ' : LftCtx} {p : Variance} {x y : Value}
      (c : GenChain D Δ Γ' p x y), c.Reachable → c.DeclSubFree)
    {p : Variance} {a b : Value} {ch : GenChain D Δ Γ p a b}
    (hr : ch.Reachable) (w : Normalised ch) : w.1.DeclSubFree :=
  H w.1 (reachable_of_normalised hr w)

/-- The box descent of a real element is `declSub`-free — it is a `base`. -/
theorem baseBox_declSubFree {p : Variance} {a b τ τ' : Value}
    (h : SubtypeVT D Δ Γ p a b) (ha : a = .box τ) (hb : b = .box τ')
    (hnr : h.isReflB = false) : (Gen.baseBox h ha hb hnr).1.DeclSubFree := by
  subst ha; subst hb; exact trivial

/-- The positive half that *is* cheap, recorded so the successor knows the shape
    and the cost of the eighteen view lemmas the route still needs: **the box
    descent preserves `declSub`-freeness**.  Every arm is decided by the
    element's own constructor — the `declSub` arm is discharged by the
    hypothesis, not by the view. -/
theorem asBox?_declSubFree {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hd : g.DeclSubFree) :
    ∀ w ∈ g.asBox? hnr, w.2.2.2.2.1.DeclSubFree := by
  intro w hw
  cases g with
  | base h =>
      simp only [Gen.asBox?] at hw
      split at hw
      case _ =>
          rw [Option.mem_def] at hw
          exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact baseBox_declSubFree h v.2.2.1.down v.2.2.2.down
            (Gen.isReflB_of_isRefl?_none hnr)
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | box σ₀ =>
          rw [Option.mem_def] at hw
          simp only [Gen.asBox?] at hw
          injection hw with hw'
          subst hw'
          exact trivial
      | _ => simp [Gen.asBox?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip g₀ => simp [Gen.asBox?] at hw
  | both g₀ g₁ => simp [Gen.asBox?] at hw

end DeclSubVacuity

/-! ## §12 — §71: **R5's `refl` sub-row and R3′ are dead — by normalisation, not by a view**

§70.8 named R5's cheapest sub-row: `base (.invariant h₀ h₁)` with `h₁` a
`Subtype-Refl`, which the four loan/borrow views decline because they demand a
*matching pair*, while `Gen.isRefl?` read `h₀` **only** and so let the shape
survive a `NoRefl` chain.  §69.3(2) named R3′, the same shape under a `flip`.

Both are gone, and no view was written.  The reduction:

> If `h₁ : SubtypeT D Δ Γ b a` is `Subtype-Refl` then `b = a`, so the element's
> **two endpoints are equal** — it is a reflexivity element that `Gen.isRefl?`
> failed to recognise.  Recognising it is one extra arm, and normalisation then
> *removes* the element (`GenChain.dropReflCons`), which is sound for exactly the
> reason the existing `refl` arms are: the chain's endpoints do not move.

The same argument applies to a `Gen.both` whose **second** half is reflexive, and
that arm was added at the same time.  ⚠ That is §69.8's "second obstruction"
(`Gen.isRefl?` on `.both g₀ g₁` reads only `g₀`) closed at its root: a `NoRefl`
chain now certifies **both** halves.

⚠ These four facts are `rfl`, i.e. they hold **by the definition of
`Gen.isRefl?`** — they are recorded so the successor can see at a glance which
shapes normalisation now removes. -/

section ReflRecognition
variable {a b : Value}

/-- ✅ **R5's `refl` sub-row: DEAD.**  An invariant `base` whose *second* half is
    `Subtype-Refl` is a reflexivity element, so no `NoRefl` chain holds one. -/
theorem invariant_right_refl_isRefl (h₀ : SubtypeT D Δ Γ a b) (he : b = a) :
    (Gen.base (Γ := Γ) (p := .invariant)
      (.invariant h₀ (SubtypeT.refl he))).isRefl?.isSome = true := by
  cases h₀ with
  | refl h => rfl
  | _ => rfl

/-- ✅ **R3′: DEAD.**  The same shape under a `flip` — §69.3(2)'s residue, which
    §70.7 could only cover for the shapes a wrapper reads. -/
theorem flip_invariant_right_refl_isRefl (h₀ : SubtypeT D Δ Γ a b) (he : b = a) :
    (Gen.flip (Gen.base (Γ := Γ) (p := .invariant)
      (.invariant h₀ (SubtypeT.refl he)))).isRefl?.isSome = true := by
  cases h₀ with
  | refl h => rfl
  | _ => rfl

/-- ✅ **§69.8's second obstruction: DEAD at its root.**  A `NoRefl` chain now
    certifies the *second* half of a `both` as well as the first. -/
theorem both_right_isRefl {g₀ : Gen D Δ Γ .covariant a b}
    {g₁ : Gen D Δ Γ .covariant b a} (h : g₁.isRefl?.isSome = true) :
    (Gen.both g₀ g₁).isRefl?.isSome = true := by
  simp only [Gen.isRefl?]
  cases hg : g₀.isRefl? with
  | some v => rfl
  | none =>
      cases hg' : g₁.isRefl? with
      | some v => rfl
      | none => rw [hg'] at h; exact absurd h (by simp)

/-- …stated the way a chain uses it: `NoRefl` gives the right half too. -/
theorem noRefl_both_right {g₀ : Gen D Δ Γ .covariant a b}
    {g₁ : Gen D Δ Γ .covariant b a} (h : (Gen.both g₀ g₁).isRefl? = none) :
    g₁.isRefl? = none :=
  Gen.isRefl?_of_both_eq_none_right h

end ReflRecognition


/-! ## §13 — §72: **the `declSub` vacuity, now that `Normalised` carries the
element-constructor clause**

§71.4 showed that `∀ c, c.Reachable → c.DeclSubFree` is *not* provable while
`Normalised` says nothing about element constructors.  §72 added the clause —
generically, as `∀ S : GenKinds, c.AllUses S → c'.AllUses S`
(`SubtypeTGen.lean`, `SubtypeTReachable.lean`) — and every normalisation pass
discharges it.

What remains is the other half §71.4 predicted: **one preservation lemma per
descent**.  They are collected here.  Each is decided by the element's own
constructor: the `declSub` arm of a view is discharged by the *hypothesis*, never
by the view. -/

section DeclSubVacuity13

/-- The constructor set the whole argument runs at: everything but `declSub`. -/
abbrev NDS : GenKinds := GenKinds.noDeclSub

@[simp] theorem NDS_subst : NDS.subst := trivial
@[simp] theorem NDS_flip : NDS.flip := trivial
@[simp] theorem NDS_both : NDS.both := trivial

/-- A `declSub` element violates `NDS`. -/
theorem declSub_not_uses {p : Variance} (T_d) (σ_c σ_p) (Γ_d) (αs) (τs)
    (hD) (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p) (hok) (harc) (harp)
    (hwc) (hwp) :
    ¬ (Gen.declSub (Δ := Δ) (Γ := Γ) T_d σ_c σ_p Γ_d αs τs hD hsub hok
        harc harp hwc hwp).Uses NDS := id

/-- The endpoint cast keeps the element's constructors. -/
theorem castEnds_uses {p : Variance} {x x' y y' : Value} (hx : x = x')
    (hy : y = y') (g : Gen D Δ Γ p x y) {S : GenKinds} (h : g.Uses S) :
    (Gen.castEnds hx hy g).1.Uses S := by
  subst hx; subst hy; exact h

/-- The chain endpoint cast keeps the chain's constructors. -/
theorem castStart_allUses {p : Variance} {x y b : Value} (h : x = y)
    (c : GenChain D Δ Γ p y b) {S : GenKinds} (hc : c.AllUses S) :
    (GenChain.castStart h c).1.AllUses S := by
  subst h; exact hc

/-! ### The box family -/

/-- `Gen.baseBox` produces a `base` element. -/
theorem baseBox_uses {p : Variance} {a b τ τ' : Value}
    (h : SubtypeVT D Δ Γ p a b) (ha : a = .box τ) (hb : b = .box τ')
    (hnr : h.isReflB = false) {S : GenKinds} :
    (Gen.baseBox h ha hb hnr).1.Uses S := by
  subst ha; subst hb; exact trivial

/-- `Gen.baseBoxLe` produces a `base` element. -/
theorem baseBoxLe_uses {p : Variance} {a b τ τ' : Value}
    (h : SubtypeVT D Δ Γ p a b) (ha : a = .box τ) (hb : b = .box τ')
    {S : GenKinds} : (Gen.baseBoxLe h ha hb).1.Uses S := by
  subst ha; subst hb; exact trivial

/-- **The narrow box descent preserves the invariant.** -/
theorem asBox?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hd : g.Uses NDS) :
    ∀ w ∈ g.asBox? hnr, w.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h =>
      simp only [Gen.asBox?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact baseBox_uses h v.2.2.1.down v.2.2.2.down
            (Gen.isReflB_of_isRefl?_none hnr)
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | box σ₀ =>
          rw [Option.mem_def] at hw
          simp only [Gen.asBox?] at hw
          injection hw with hw'
          subst hw'
          exact trivial
      | _ => simp [Gen.asBox?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip g₀ => simp [Gen.asBox?] at hw
  | both g₀ g₁ => simp [Gen.asBox?] at hw

/-- **The non-strict box descent preserves the invariant.** -/
theorem asBoxLe?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) : ∀ w ∈ g.asBoxLe?, w.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h =>
      simp only [Gen.asBoxLe?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact baseBoxLe_uses h v.2.2.1.down v.2.2.2.down
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | box σ₀ =>
          rw [Option.mem_def] at hw
          simp only [Gen.asBoxLe?] at hw
          injection hw with hw'
          subst hw'
          exact trivial
      | _ => simp [Gen.asBoxLe?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip g₀ => simp [Gen.asBoxLe?] at hw
  | both g₀ g₁ => simp [Gen.asBoxLe?] at hw

/-- **The box descent through one `flip` preserves the invariant.** -/
theorem asBoxF?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hd : g.Uses NDS) :
    ∀ w ∈ g.asBoxF? hnr, w.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | flip g₀ =>
      simp only [Gen.asBoxF?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact ⟨trivial, asBox?_uses g₀ (Gen.isRefl?_of_flip_eq_none hnr)
            hd.2 v (Option.mem_def.mpr hv)⟩
  | base h => exact asBox?_uses _ hnr hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asBox?_uses _ hnr hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | both _ _ => exact asBox?_uses _ hnr hd w hw

/-- **The non-strict box descent through one `flip` preserves the invariant.** -/
theorem asBoxLeF?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) : ∀ w ∈ g.asBoxLeF?, w.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | flip g₀ =>
      simp only [Gen.asBoxLeF?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact ⟨trivial, asBoxLe?_uses g₀ hd.2 v (Option.mem_def.mpr hv)⟩
  | base h => exact asBoxLe?_uses _ hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asBoxLe?_uses _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | both _ _ => exact asBoxLe?_uses _ hd w hw

/-- **The full box element view preserves the invariant** — through one `flip`
    under one `Gen.both`. -/
theorem asBoxB?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hd : g.Uses NDS) :
    ∀ w ∈ g.asBoxB? hnr, w.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | both g₀ g₁ =>
      simp only [Gen.asBoxB?] at hw
      split at hw
      case _ u v hu hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          refine ⟨trivial, ?_, ?_⟩
          · exact asBoxF?_uses g₀ (Gen.isRefl?_of_both_eq_none hnr) hd.2.1 u
              (Option.mem_def.mpr hu)
          · exact castEnds_uses _ _ _
              (asBoxLeF?_uses g₁ hd.2.2 v (Option.mem_def.mpr hv))
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
  | base h => exact asBoxF?_uses _ hnr hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asBoxF?_uses _ hnr hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ => exact asBoxF?_uses _ hnr hd w hw

/-- **The box chain descent preserves the invariant.** -/
theorem chain_asBox?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → (hnr : c.NoRefl) → c.AllUses NDS →
    ∀ v ∈ c.asBox? hnr, v.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hnr, hd, v, hv => by
      simp only [GenChain.asBox?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asBoxB?_uses g hnr hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hnr, hd, v, hv => by
      simp only [GenChain.asBox?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨asBoxB?_uses g hnr.1 hd.1 u (Option.mem_def.mpr hu), ?_⟩
          exact castStart_allUses _ _
            (chain_asBox?_uses c hnr.2 hd.2 t (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)


/-! ### The tuple family -/

/-- The plain endpoint cast keeps the element's constructors. -/
theorem cast_uses {p : Variance} {x x' y y' : Value} (hx : x = x')
    (hy : y = y') (g : Gen D Δ Γ p x y) {S : GenKinds} (h : g.Uses S) :
    (Gen.cast hx hy g).1.Uses S := by
  subst hx; subst hy; exact h

/-- The family cast keeps every member's constructors. -/
theorem castFam_uses {p : Variance} {xs xs' ys ys' : List Value}
    (hx : xs = xs') (hy : ys = ys')
    (gs : ∀ i (hi : i < xs.length) (hi' : i < ys.length), Gen D Δ Γ p xs[i] ys[i])
    {S : GenKinds} (h : ∀ i hi hi', (gs i hi hi').Uses S) :
    ∀ i hi hi', ((Gen.castFam hx hy gs).1 i hi hi').Uses S := by
  subst hx; subst hy; exact h

/-- `Gen.baseTuple` produces `base` components. -/
theorem baseTuple_uses {p : Variance} {a b : Value} {σs σs' : List Value}
    (h : SubtypeVT D Δ Γ p a b) (ha : a = .tuple σs) (hb : b = .tuple σs')
    (hnr : h.isReflB = false) {S : GenKinds} :
    ∀ i hi hi', ((Gen.baseTuple h ha hb hnr).2.1 i hi hi').Uses S := by
  subst ha; subst hb; exact fun _ _ _ => trivial

/-- `Gen.baseTupleLe` produces `base` components. -/
theorem baseTupleLe_uses {p : Variance} {a b : Value} {σs σs' : List Value}
    (h : SubtypeVT D Δ Γ p a b) (ha : a = .tuple σs) (hb : b = .tuple σs')
    {S : GenKinds} :
    ∀ i hi hi', ((Gen.baseTupleLe h ha hb).2.1 i hi hi').Uses S := by
  subst ha; subst hb; exact fun _ _ _ => trivial

/-- **The narrow tuple descent preserves the invariant.** -/
theorem asTuple?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hd : g.Uses NDS) :
    ∀ w ∈ g.asTuple? hnr, ∀ i hi hi', (w.2.2.2.2.2.1 i hi hi').Uses NDS := by
  intro w hw
  cases g with
  | base h =>
      simp only [Gen.asTuple?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact baseTuple_uses h v.2.2.1.down v.2.2.2.down
            (Gen.isReflB_of_isRefl?_none hnr)
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | tuple σs₀ =>
          rw [Option.mem_def] at hw
          simp only [Gen.asTuple?] at hw
          injection hw with hw'
          subst hw'
          exact fun i hi hi' => cast_uses _ _ _ trivial
      | _ => simp [Gen.asTuple?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip g₀ => simp [Gen.asTuple?] at hw
  | both g₀ g₁ => simp [Gen.asTuple?] at hw

/-- **The non-strict tuple descent preserves the invariant.** -/
theorem asTupleLe?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) :
    ∀ w ∈ g.asTupleLe?, ∀ i hi hi', (w.2.2.2.2.2.1 i hi hi').Uses NDS := by
  intro w hw
  cases g with
  | base h =>
      simp only [Gen.asTupleLe?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact baseTupleLe_uses h v.2.2.1.down v.2.2.2.down
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | tuple σs₀ =>
          rw [Option.mem_def] at hw
          simp only [Gen.asTupleLe?] at hw
          injection hw with hw'
          subst hw'
          exact fun i hi hi' => cast_uses _ _ _ trivial
      | _ => simp [Gen.asTupleLe?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip g₀ => simp [Gen.asTupleLe?] at hw
  | both g₀ g₁ => simp [Gen.asTupleLe?] at hw

/-- **The tuple descent through one `flip` preserves the invariant.** -/
theorem asTupleF?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hd : g.Uses NDS) :
    ∀ w ∈ g.asTupleF? hnr, ∀ i hi hi', (w.2.2.2.2.2.1 i hi hi').Uses NDS := by
  intro w hw
  cases g with
  | flip g₀ =>
      simp only [Gen.asTupleF?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact fun i hi hi' => ⟨trivial, asTuple?_uses g₀
            (Gen.isRefl?_of_flip_eq_none hnr) hd.2 v (Option.mem_def.mpr hv)
            i hi' hi⟩
  | base h => exact asTuple?_uses _ hnr hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asTuple?_uses _ hnr hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | both _ _ => exact asTuple?_uses _ hnr hd w hw

/-- **The non-strict tuple descent through one `flip`.** -/
theorem asTupleLeF?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) :
    ∀ w ∈ g.asTupleLeF?, ∀ i hi hi', (w.2.2.2.2.2.1 i hi hi').Uses NDS := by
  intro w hw
  cases g with
  | flip g₀ =>
      simp only [Gen.asTupleLeF?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact fun i hi hi' => ⟨trivial, asTupleLe?_uses g₀ hd.2 v
            (Option.mem_def.mpr hv) i hi' hi⟩
  | base h => exact asTupleLe?_uses _ hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asTupleLe?_uses _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | both _ _ => exact asTupleLe?_uses _ hd w hw

/-- **The full tuple element view preserves the invariant.** -/
theorem asTupleB?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hd : g.Uses NDS) :
    ∀ w ∈ g.asTupleB? hnr, ∀ i hi hi', (w.2.2.2.2.2.1 i hi hi').Uses NDS := by
  intro w hw
  cases g with
  | both g₀ g₁ =>
      simp only [Gen.asTupleB?] at hw
      split at hw
      case _ u v hu hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          refine fun i hi hi' => ⟨trivial, ?_, ?_⟩
          · exact asTupleF?_uses g₀ (Gen.isRefl?_of_both_eq_none hnr) hd.2.1 u
              (Option.mem_def.mpr hu) i hi hi'
          · exact castFam_uses _ _ _
              (asTupleLeF?_uses g₁ hd.2.2 v (Option.mem_def.mpr hv)) i hi' hi
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
  | base h => exact asTupleF?_uses _ hnr hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asTupleF?_uses _ hnr hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ => exact asTupleF?_uses _ hnr hd w hw

/-- The chained component families keep their constructors. -/
theorem consTupleAux_allUses {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (c : GenChain D Δ Γ p m b)
    {σs σm σm' σs' : List Value} (hmm : σm = σm')
    (hlen₁ : σs.length = σm.length) (hlen₂ : σm'.length = σs'.length)
    (gs : ∀ i (hi : i < σs.length) (hi' : i < σm.length), Gen D Δ Γ p σs[i] σm[i])
    (hgs) (cs : ∀ i (hi : i < σm'.length) (hi' : i < σs'.length),
      GenChain D Δ Γ p σm'[i] σs'[i]) (hcs) {S : GenKinds}
    (hg : ∀ i hi hi', (gs i hi hi').Uses S)
    (hc : ∀ i hi hi', (cs i hi hi').AllUses S) :
    ∀ i hi hi',
      ((GenChain.consTupleAux g c hmm hlen₁ hlen₂ gs hgs cs hcs).1
        i hi hi').AllUses S := by
  subst hmm
  exact fun i hi hi' => ⟨hg i hi _, hc i _ hi'⟩

/-- **The tuple chain descent preserves the invariant.** -/
theorem chain_asTuple?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → (hnr : c.NoRefl) → c.AllUses NDS →
    ∀ v ∈ c.asTuple? hnr, ∀ i hi hi', (v.2.2.2.2.2.1 i hi hi').AllUses NDS
  | _, _, .single g, hnr, hd, v, hv => by
      simp only [GenChain.asTuple?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact fun i hi hi' =>
            asTupleB?_uses g hnr hd u (Option.mem_def.mpr hu) i hi hi'
  | _, _, .cons g c, hnr, hd, v, hv => by
      simp only [GenChain.asTuple?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          have hmm : u.2.1 = t.1 := by
            have h := (u.2.2.2.1.down).symm.trans t.2.2.1.down
            injection h
          exact consTupleAux_allUses g c hmm u.2.2.2.2.1 t.2.2.2.2.1
            u.2.2.2.2.2.1 u.2.2.2.2.2.2 t.2.2.2.2.2.1 t.2.2.2.2.2.2
            (asTupleB?_uses g hnr.1 hd.1 u (Option.mem_def.mpr hu))
            (chain_asTuple?_uses c hnr.2 hd.2 t (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)



/-! ### The mutable-loan family -/

/-- The chain left-endpoint cast keeps the chain's constructors. -/
theorem castLeft_allUses {p : Variance} {x x' y : Value} (hx : x = x')
    (c : GenChain D Δ Γ p x y) {S : GenKinds} (hc : c.AllUses S) :
    (GenChain.castLeft hx c).1.AllUses S := by
  subst hx; exact hc

/-- **The narrow mutable-loan descent preserves the invariant** — it fires only
    on a `base`, and produces a `base`. -/
theorem asMutLoan?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutLoan?, w.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h =>
      rw [Option.mem_def] at hw
      simp only [Gen.asMutLoan?] at hw
      rcases hh : h.descMutLoan? with _ | v
      · rw [hh] at hw; exact absurd hw (by simp)
      · rw [hh] at hw
        injection hw with hw'
        subst hw'
        exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => simp [Gen.asMutLoan?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ => simp [Gen.asMutLoan?] at hw
  | both _ _ => simp [Gen.asMutLoan?] at hw

/-- **The mutable-loan descent with blocks preserves the invariant.** -/
theorem asMutLoanBlk?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutLoanBlk?, w.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h => exact asMutLoan?_uses _ hd w hw
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | mutLoan α₀ σ₀ =>
          rw [Option.mem_def] at hw
          simp only [Gen.asMutLoanBlk?] at hw
          injection hw with hw'
          subst hw'
          exact trivial
      | _ => simp [Gen.asMutLoanBlk?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ => simp [Gen.asMutLoanBlk?] at hw
  | both _ _ => simp [Gen.asMutLoanBlk?] at hw

/-- **…and through one `flip`.** -/
theorem asMutLoanF?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutLoanF?, w.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | flip g₀ =>
      simp only [Gen.asMutLoanF?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact ⟨trivial, asMutLoanBlk?_uses g₀ hd.2 v (Option.mem_def.mpr hv)⟩
  | base _ => exact asMutLoanBlk?_uses _ hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asMutLoanBlk?_uses _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | both _ _ => exact asMutLoanBlk?_uses _ hd w hw

/-- **…and under one `Gen.both`.** -/
theorem asMutLoanB?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutLoanB?, w.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | both g₀ g₁ =>
      simp only [Gen.asMutLoanB?] at hw
      split at hw
      case _ u v hu hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          refine ⟨trivial, ?_, ?_⟩
          · exact asMutLoanF?_uses g₀ hd.2.1 u (Option.mem_def.mpr hu)
          · exact castEnds_uses _ _ _
              (asMutLoanF?_uses g₁ hd.2.2 v (Option.mem_def.mpr hv))
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
  | base _ => exact asMutLoanF?_uses _ hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asMutLoanF?_uses _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ => exact asMutLoanF?_uses _ hd w hw

/-- **The mutable-loan chain descent preserves the invariant.** -/
theorem chain_asMutLoan?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asMutLoan?, v.2.2.2.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutLoan?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asMutLoanB?_uses g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hd, v, hv => by
      simp only [GenChain.asMutLoan?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨asMutLoanB?_uses g hd.1 u (Option.mem_def.mpr hu), ?_⟩
          exact castLeft_allUses _ _
            (chain_asMutLoan?_uses c hd.2 t (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)



/-! ### The shared-loan family — the exact mirror of the mutable one -/

theorem asShrLoan?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) :
    ∀ w ∈ g.asShrLoan?, w.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h =>
      rw [Option.mem_def] at hw
      simp only [Gen.asShrLoan?] at hw
      rcases hh : h.descShrLoan? with _ | v
      · rw [hh] at hw; exact absurd hw (by simp)
      · rw [hh] at hw
        injection hw with hw'
        subst hw'
        exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => simp [Gen.asShrLoan?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ => simp [Gen.asShrLoan?] at hw
  | both _ _ => simp [Gen.asShrLoan?] at hw

theorem asShrLoanBlk?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) :
    ∀ w ∈ g.asShrLoanBlk?, w.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h => exact asShrLoan?_uses _ hd w hw
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | shrLoan α₀ σ₀ =>
          rw [Option.mem_def] at hw
          simp only [Gen.asShrLoanBlk?] at hw
          injection hw with hw'
          subst hw'
          exact trivial
      | _ => simp [Gen.asShrLoanBlk?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ => simp [Gen.asShrLoanBlk?] at hw
  | both _ _ => simp [Gen.asShrLoanBlk?] at hw

theorem asShrLoanF?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) :
    ∀ w ∈ g.asShrLoanF?, w.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | flip g₀ =>
      simp only [Gen.asShrLoanF?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact ⟨trivial, asShrLoanBlk?_uses g₀ hd.2 v (Option.mem_def.mpr hv)⟩
  | base _ => exact asShrLoanBlk?_uses _ hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asShrLoanBlk?_uses _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | both _ _ => exact asShrLoanBlk?_uses _ hd w hw

theorem asShrLoanB?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) :
    ∀ w ∈ g.asShrLoanB?, w.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | both g₀ g₁ =>
      simp only [Gen.asShrLoanB?] at hw
      split at hw
      case _ u v hu hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          refine ⟨trivial, ?_, ?_⟩
          · exact asShrLoanF?_uses g₀ hd.2.1 u (Option.mem_def.mpr hu)
          · exact castEnds_uses _ _ _
              (asShrLoanF?_uses g₁ hd.2.2 v (Option.mem_def.mpr hv))
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
  | base _ => exact asShrLoanF?_uses _ hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asShrLoanF?_uses _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ => exact asShrLoanF?_uses _ hd w hw

theorem chain_asShrLoan?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asShrLoan?, v.2.2.2.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asShrLoan?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asShrLoanB?_uses g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hd, v, hv => by
      simp only [GenChain.asShrLoan?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨asShrLoanB?_uses g hd.1 u (Option.mem_def.mpr hu), ?_⟩
          exact castLeft_allUses _ _
            (chain_asShrLoan?_uses c hd.2 t (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)



/-! ### The mutable-borrow family — two children, promise and current -/

set_option maxHeartbeats 1000000 in
theorem asMutBorrow?_uses_promise {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutBorrow?, w.2.2.2.2.2.2.2.2.2.1.1.Uses NDS := by
  intro w hw
  cases g with
  | base h =>
      obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw
      subst hw'
      exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asMutBorrow? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ =>
      rw [show Gen.asMutBorrow? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | both _ _ =>
      rw [show Gen.asMutBorrow? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)

set_option maxHeartbeats 1000000 in
theorem asMutBorrow?_uses_current {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutBorrow?, w.2.2.2.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h =>
      obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw
      subst hw'
      exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asMutBorrow? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ =>
      rw [show Gen.asMutBorrow? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | both _ _ =>
      rw [show Gen.asMutBorrow? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)

theorem asMutBorrowB?_uses_promise {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutBorrowB?, w.2.2.2.2.2.2.2.2.2.1.1.Uses NDS := by
  intro w hw
  cases g with
  | both g₀ g₁ =>
      simp only [Gen.asMutBorrowB?] at hw
      split at hw
      case _ u v hu hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          refine ⟨trivial, ⟨trivial, ?_⟩, ⟨trivial, ?_⟩⟩
          · exact castEnds_uses _ _ _
              (asMutBorrow?_uses_promise g₁ hd.2.2 v (Option.mem_def.mpr hv))
          · exact asMutBorrow?_uses_promise g₀ hd.2.1 u (Option.mem_def.mpr hu)
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
  | base _ => exact asMutBorrow?_uses_promise _ hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asMutBorrow?_uses_promise _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip g₀ =>
      -- ⚠ `asMutBorrowB?` on a `flip` now routes through `Gen.asMutBorrowF?`.
      simp only [Gen.asMutBorrowB?, Gen.asMutBorrowF?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ u hu =>
          rw [Option.mem_def, Option.some.injEq] at hw
          subst hw
          exact ⟨trivial,
            asMutBorrow?_uses_promise g₀ hd.2 u (Option.mem_def.mpr hu)⟩

theorem asMutBorrowB?_uses_current {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutBorrowB?, w.2.2.2.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | both g₀ g₁ =>
      simp only [Gen.asMutBorrowB?] at hw
      split at hw
      case _ u v hu hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          refine ⟨trivial, ?_, ?_⟩
          · exact asMutBorrow?_uses_current g₀ hd.2.1 u (Option.mem_def.mpr hu)
          · exact castEnds_uses _ _ _
              (asMutBorrow?_uses_current g₁ hd.2.2 v (Option.mem_def.mpr hv))
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
  | base _ => exact asMutBorrow?_uses_current _ hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asMutBorrow?_uses_current _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip g₀ =>
      -- ⚠ `asMutBorrowB?` on a `flip` now routes through `Gen.asMutBorrowF?`.
      simp only [Gen.asMutBorrowB?, Gen.asMutBorrowF?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ u hu =>
          rw [Option.mem_def, Option.some.injEq] at hw
          subst hw
          exact ⟨trivial,
            asMutBorrow?_uses_current g₀ hd.2 u (Option.mem_def.mpr hu)⟩

/-! ### The mutable-borrow chain lifts

⚠ **§72.5 recorded these two as blocked**, and the block was real: at the time
`GenChain.asMutBorrow?`'s body `obtain`ed the result's two `Subtype`s — `And`
proofs and all — and `subst`ed the three middle-value equations, so `And.rec`
into `Type` (§63) and an `Eq.rec` (§62.5's obstruction 2) between them made the
view impossible to reduce.

**§73 applied the recorded remedy**: the body now *projects* rather than
destructures and *casts* (`GenChain.castLeft`) rather than `subst`s, exactly as
`GenChain.asMutLoan?` always did.  Its signature did not move.  With that, both
lifts are the same nine lines as every other chain lift here. -/

theorem chain_asMutBorrow?_uses_promise {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asMutBorrow?, v.2.2.2.2.2.2.2.2.2.1.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutBorrow?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asMutBorrowB?_uses_promise g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hd, v, hv => by
      simp only [GenChain.asMutBorrow?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨asMutBorrowB?_uses_promise g hd.1 u (Option.mem_def.mpr hu), ?_⟩
          exact castLeft_allUses _ _
            (chain_asMutBorrow?_uses_promise c hd.2 t (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

theorem chain_asMutBorrow?_uses_current {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asMutBorrow?, v.2.2.2.2.2.2.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutBorrow?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asMutBorrowB?_uses_current g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hd, v, hv => by
      simp only [GenChain.asMutBorrow?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨asMutBorrowB?_uses_current g hd.1 u (Option.mem_def.mpr hu), ?_⟩
          exact castLeft_allUses _ _
            (chain_asMutBorrow?_uses_current c hd.2 t (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)



/-! ### §74 — the `BlkF` view's `uses` lemmas, and `AllUses` over `append`

⚠ §114.4: adding `GenChain.Reachable.mutBorrowSplice` obliges
`reachable_allUses_noDeclSub` to discharge `AllUses NDS` of the **spliced**
chain.  Four of the six ingredients already exist; these are the missing ones,
and they must live **upstream of the induction**, i.e. here. -/

/-- **`AllUses` distributes over `GenChain.append`.**  The short induction §114.4
    named as missing. -/
theorem allUses_append {p : Variance} {S : GenKinds} :
    ∀ {a b d : Value} (s : GenChain D Δ Γ p a b) (t : GenChain D Δ Γ p b d),
      s.AllUses S → t.AllUses S → (s.append t).AllUses S
  | _, _, _, .single g, t, hs, ht => ⟨hs, ht⟩
  | _, _, _, .cons g s, t, hs, ht => ⟨hs.1, allUses_append s t hs.2 ht⟩

theorem allUses_left_of_append {p : Variance} {S : GenKinds} :
    ∀ {a b d : Value} (s : GenChain D Δ Γ p a b)
      (t : GenChain D Δ Γ p b d),
      (s.append t).AllUses S → s.AllUses S
  | _, _, _, .single _, _, h => h.1
  | _, _, _, .cons _ s, t, h =>
      ⟨h.1, allUses_left_of_append s t h.2⟩

theorem allUses_right_of_append {p : Variance} {S : GenKinds} :
    ∀ {a b d : Value} (s : GenChain D Δ Γ p a b)
      (t : GenChain D Δ Γ p b d),
      (s.append t).AllUses S → t.AllUses S
  | _, _, _, .single _, _, h => h.2
  | _, _, _, .cons _ s, t, h => allUses_right_of_append s t h.2

/-- ⚠ **The `F`-side block view's promise half preserves `NDS`.**  Five arms:
    the `subst` block over a `.mutBorrow` builds a `Gen.subst` child, so its
    `Uses NDS` is the parent's own `NDS.subst`; `base`/`both` delegate through
    the `.map` to `asMutBorrowB?_uses_promise`; `declSub` is excluded by `hd` and
    `flip` answers `none`. -/
theorem asMutBorrowBlkF?_uses_promise {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutBorrowBlkF?, w.2.2.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | mutBorrow β₀ σp σc =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact hd
      | lit _ => exact absurd hw (Option.not_mem_none w)
      | var _ => exact absurd hw (Option.not_mem_none w)
      | tuple _ => exact absurd hw (Option.not_mem_none w)
      | mutLoan _ _ => exact absurd hw (Option.not_mem_none w)
      | shrBorrow _ _ => exact absurd hw (Option.not_mem_none w)
      | shrLoan _ _ => exact absurd hw (Option.not_mem_none w)
      | box _ => exact absurd hw (Option.not_mem_none w)
      | adt _ _ _ => exact absurd hw (Option.not_mem_none w)
      | cons _ _ _ _ _ => exact absurd hw (Option.not_mem_none w)
      | bot _ => exact absurd hw (Option.not_mem_none w)
  | base h =>
      simp only [Gen.asMutBorrowBlkF?, Option.mem_def,
        Option.map_eq_some_iff] at hw
      obtain ⟨u, hu, hw'⟩ := hw
      subst hw'
      exact asMutBorrowB?_uses_promise _ hd u (Option.mem_def.mpr hu)
  | both g₀ g₁ =>
      simp only [Gen.asMutBorrowBlkF?, Option.mem_def,
        Option.map_eq_some_iff] at hw
      obtain ⟨u, hu, hw'⟩ := hw
      subst hw'
      exact asMutBorrowB?_uses_promise _ hd u (Option.mem_def.mpr hu)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ => exact absurd hw (Option.not_mem_none w)

/-- ⚠ …and its current half, by the same five arms. -/
theorem asMutBorrowBlkF?_uses_current {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutBorrowBlkF?, w.2.2.2.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | mutBorrow β₀ σp σc =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact hd
      | lit _ => exact absurd hw (Option.not_mem_none w)
      | var _ => exact absurd hw (Option.not_mem_none w)
      | tuple _ => exact absurd hw (Option.not_mem_none w)
      | mutLoan _ _ => exact absurd hw (Option.not_mem_none w)
      | shrBorrow _ _ => exact absurd hw (Option.not_mem_none w)
      | shrLoan _ _ => exact absurd hw (Option.not_mem_none w)
      | box _ => exact absurd hw (Option.not_mem_none w)
      | adt _ _ _ => exact absurd hw (Option.not_mem_none w)
      | cons _ _ _ _ _ => exact absurd hw (Option.not_mem_none w)
      | bot _ => exact absurd hw (Option.not_mem_none w)
  | base h =>
      simp only [Gen.asMutBorrowBlkF?, Option.mem_def,
        Option.map_eq_some_iff] at hw
      obtain ⟨u, hu, hw'⟩ := hw
      subst hw'
      exact asMutBorrowB?_uses_current _ hd u (Option.mem_def.mpr hu)
  | both g₀ g₁ =>
      simp only [Gen.asMutBorrowBlkF?, Option.mem_def,
        Option.map_eq_some_iff] at hw
      obtain ⟨u, hu, hw'⟩ := hw
      subst hw'
      exact asMutBorrowB?_uses_current _ hd u (Option.mem_def.mpr hu)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ => exact absurd hw (Option.not_mem_none w)


/-- ⚠ **The chain lift of the promise half**, in the same nine lines as every
    other chain lift here. -/
theorem chain_asMutBorrowBlkF?_uses_promise {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asMutBorrowBlkF?, v.2.2.2.2.2.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutBorrowBlkF?, Option.mem_def,
        Option.map_eq_some_iff] at hv
      obtain ⟨u, hu, hv'⟩ := hv
      subst hv'
      exact asMutBorrowBlkF?_uses_promise g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hd, v, hv => by
      simp only [GenChain.asMutBorrowBlkF?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨asMutBorrowBlkF?_uses_promise g hd.1 u (Option.mem_def.mpr hu),
            ?_⟩
          exact castLeft_allUses _ _
            (chain_asMutBorrowBlkF?_uses_promise c hd.2 t
              (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

/-- ⚠ …and of the current half. -/
theorem chain_asMutBorrowBlkF?_uses_current {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asMutBorrowBlkF?, v.2.2.2.2.2.2.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutBorrowBlkF?, Option.mem_def,
        Option.map_eq_some_iff] at hv
      obtain ⟨u, hu, hv'⟩ := hv
      subst hv'
      exact asMutBorrowBlkF?_uses_current g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hd, v, hv => by
      simp only [GenChain.asMutBorrowBlkF?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨asMutBorrowBlkF?_uses_current g hd.1 u (Option.mem_def.mpr hu),
            ?_⟩
          exact castLeft_allUses _ _
            (chain_asMutBorrowBlkF?_uses_current c hd.2 t
              (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

/-! ### FF-view `AllUses` preservation (laneH1) — negative-reachability re-audit (Coverage). -/
theorem asMutBorrowBlkFF?_uses_promise {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutBorrowBlkFF?, w.2.2.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | flip g₀ =>
      simp only [Gen.asMutBorrowBlkFF?] at hw
      cases hg : g₀.asMutBorrowBlkF? with
      | none => rw [hg] at hw; exact absurd hw (Option.not_mem_none w)
      | some w' =>
          rw [hg, Option.mem_def] at hw
          injection hw with hw'; subst hw'
          exact ⟨hd.1, asMutBorrowBlkF?_uses_promise g₀ hd.2 w' (Option.mem_def.mpr hg)⟩
  | base h => exact asMutBorrowBlkF?_uses_promise (Gen.base h) hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asMutBorrowBlkF?_uses_promise _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | both _ _ => exact asMutBorrowBlkF?_uses_promise _ hd w hw

theorem asMutBorrowBlkFF?_uses_current {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutBorrowBlkFF?, w.2.2.2.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | flip g₀ =>
      simp only [Gen.asMutBorrowBlkFF?] at hw
      cases hg : g₀.asMutBorrowBlkF? with
      | none => rw [hg] at hw; exact absurd hw (Option.not_mem_none w)
      | some w' =>
          rw [hg, Option.mem_def] at hw
          injection hw with hw'; subst hw'
          exact ⟨hd.1, asMutBorrowBlkF?_uses_current g₀ hd.2 w' (Option.mem_def.mpr hg)⟩
  | base h => exact asMutBorrowBlkF?_uses_current (Gen.base h) hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asMutBorrowBlkF?_uses_current _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | both _ _ => exact asMutBorrowBlkF?_uses_current _ hd w hw

theorem chain_asMutBorrowBlkFF?_uses_promise {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asMutBorrowBlkFF?, v.2.2.2.2.2.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutBorrowBlkFF?, Option.mem_def,
        Option.map_eq_some_iff] at hv
      obtain ⟨u, hu, hv'⟩ := hv
      subst hv'
      exact asMutBorrowBlkFF?_uses_promise g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hd, v, hv => by
      simp only [GenChain.asMutBorrowBlkFF?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨asMutBorrowBlkFF?_uses_promise g hd.1 u (Option.mem_def.mpr hu),
            ?_⟩
          exact castLeft_allUses _ _
            (chain_asMutBorrowBlkFF?_uses_promise c hd.2 t
              (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

theorem chain_asMutBorrowBlkFF?_uses_current {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asMutBorrowBlkFF?, v.2.2.2.2.2.2.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutBorrowBlkFF?, Option.mem_def,
        Option.map_eq_some_iff] at hv
      obtain ⟨u, hu, hv'⟩ := hv
      subst hv'
      exact asMutBorrowBlkFF?_uses_current g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hd, v, hv => by
      simp only [GenChain.asMutBorrowBlkFF?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨asMutBorrowBlkFF?_uses_current g hd.1 u (Option.mem_def.mpr hu),
            ?_⟩
          exact castLeft_allUses _ _
            (chain_asMutBorrowBlkFF?_uses_current c hd.2 t
              (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)


/-! ### The loan introduction and elimination families

Four end-of-chain views, all of which fire only on a `base` element and produce a
`base` element.  The chain lifts keep the *rest* of the chain unchanged, so the
invariant travels with it. -/

theorem asMutLoanSameLast?_uses {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutLoanSameLast?, w.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h => obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw; subst hw'; exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asMutLoanSameLast? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ =>
      rw [show Gen.asMutLoanSameLast? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | both _ _ =>
      rw [show Gen.asMutLoanSameLast? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)

theorem asShrLoanRightLast?_uses {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asShrLoanRightLast?, w.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h => obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw; subst hw'; exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asShrLoanRightLast? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ =>
      rw [show Gen.asShrLoanRightLast? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | both _ _ =>
      rw [show Gen.asShrLoanRightLast? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)

theorem asMutLoanDeadLeftFirst?_uses {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutLoanDeadLeftFirst?, w.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h => obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw; subst hw'; exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asMutLoanDeadLeftFirst? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ =>
      rw [show Gen.asMutLoanDeadLeftFirst? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | both _ _ =>
      rw [show Gen.asMutLoanDeadLeftFirst? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)

theorem asShrLoanDeadLeftFirst?_uses {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asShrLoanDeadLeftFirst?, w.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h => obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw; subst hw'; exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asShrLoanDeadLeftFirst? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ =>
      rw [show Gen.asShrLoanDeadLeftFirst? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | both _ _ =>
      rw [show Gen.asShrLoanDeadLeftFirst? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)

/-- The element left-endpoint transport keeps the element's constructors. -/
theorem uses_castLeft {p : Variance} {x x' y : Value} (hx : x = x')
    {g : Gen D Δ Γ p x y} (hgu : g.Uses NDS) :
    (hx ▸ g : Gen D Δ Γ p x' y).Uses NDS := by
  subst hx; exact hgu

/-- **The trailing-block end-read arm preserves the invariant.**  The child chain
    it produces is `cons g_prem (single content)`, where `g_prem` is the
    introduction's premise (`asMutLoanSameLast?`) and `content` is the block's
    content (`asMutLoanBlk?`); both `_uses` lemmas apply directly. -/
theorem endReadArm?_uses {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (blk : Gen D Δ Γ p m b)
    (hg : g.Uses NDS) (hb : blk.Uses NDS) :
    ∀ v ∈ GenChain.endReadArm? g blk, v.2.2.2.2.1.AllUses NDS := by
  intro v hv
  cases p with
  | covariant =>
      simp only [GenChain.endReadArm?] at hv
      split at hv
      case _ wg wb hwg hwb =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          simp only [GenChain.endReadCert2, GenChain.AllUses]
          exact ⟨asMutLoanSameLast?_uses g hg wg (Option.mem_def.mpr hwg),
            uses_castLeft _ (asMutLoanBlk?_uses blk hb wb (Option.mem_def.mpr hwb))⟩
      case _ =>
          rw [Option.mem_def] at hv
          exact absurd hv (by simp)
  | contravariant =>
      simp only [GenChain.endReadArm?, GenChain.endReadArmCon?] at hv
      split at hv
      case _ wg wd wb hwg hwd hwb =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          simp only [GenChain.endReadCert2G, GenChain.AllUses]
          exact ⟨asMutLoanSameLast?_uses g hg wg (Option.mem_def.mpr hwg),
            uses_castLeft _ (asMutLoanBlk?_uses blk hb wb (Option.mem_def.mpr hwb))⟩
      case _ =>
          rw [Option.mem_def] at hv
          exact absurd hv (by simp)
  | invariant =>
      simp only [GenChain.endReadArm?, GenChain.endReadArmInv?] at hv
      split at hv
      case _ wg wd wb hwg hwd hwb =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          simp only [GenChain.endReadCert2G, GenChain.AllUses]
          exact ⟨asMutLoanSameLast?_uses g hg wg (Option.mem_def.mpr hwg),
            uses_castLeft _ (asMutLoanBlk?_uses blk hb wb (Option.mem_def.mpr hwb))⟩
      case _ =>
          rw [Option.mem_def] at hv
          exact absurd hv (by simp)

theorem chain_asMutLoanSame?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asMutLoanSame?, v.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutLoanSame?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asMutLoanSameLast?_uses g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g (.single blk), hd, v, hv => by
      simp only [GenChain.asMutLoanSame?] at hv
      split at hv
      case _ =>
          exact endReadArm?_uses g blk hd.1 hd.2 v hv
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨hd.1,
            chain_asMutLoanSame?_uses (.single blk) hd.2 u (Option.mem_def.mpr hu)⟩
  | _, _, .cons g (.cons g' t), hd, v, hv => by
      simp only [GenChain.asMutLoanSame?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨hd.1,
            chain_asMutLoanSame?_uses (.cons g' t) hd.2 u (Option.mem_def.mpr hu)⟩

/-- **The shared trailing-block end-read arm preserves the invariant.** -/
theorem shrEndReadArm?_uses {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (blk : Gen D Δ Γ p m b)
    (hg : g.Uses NDS) (hb : blk.Uses NDS) :
    ∀ v ∈ GenChain.shrEndReadArm? g blk, v.2.2.2.2.1.AllUses NDS := by
  intro v hv
  cases p with
  | covariant =>
      simp only [GenChain.shrEndReadArm?] at hv
      split at hv
      case _ wg wb hwg hwb =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          simp only [GenChain.shrEndReadCert2, GenChain.AllUses]
          exact ⟨asShrLoanRightLast?_uses g hg wg (Option.mem_def.mpr hwg),
            uses_castLeft _ (asShrLoanBlk?_uses blk hb wb (Option.mem_def.mpr hwb))⟩
      case _ =>
          rw [Option.mem_def] at hv
          exact absurd hv (by simp)
  | contravariant =>
      simp only [GenChain.shrEndReadArm?, GenChain.shrEndReadArmCon?] at hv
      split at hv
      case _ wg wd wb hwg hwd hwb =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          simp only [GenChain.endReadCert2G, GenChain.AllUses]
          exact ⟨asShrLoanRightLast?_uses g hg wg (Option.mem_def.mpr hwg),
            uses_castLeft _ (asShrLoanBlk?_uses blk hb wb (Option.mem_def.mpr hwb))⟩
      case _ =>
          rw [Option.mem_def] at hv
          exact absurd hv (by simp)
  | invariant =>
      simp only [GenChain.shrEndReadArm?, GenChain.shrEndReadArmInv?] at hv
      split at hv
      case _ wg wd wb hwg hwd hwb =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          simp only [GenChain.endReadCert2G, GenChain.AllUses]
          exact ⟨asShrLoanRightLast?_uses g hg wg (Option.mem_def.mpr hwg),
            uses_castLeft _ (asShrLoanBlk?_uses blk hb wb (Option.mem_def.mpr hwb))⟩
      case _ =>
          rw [Option.mem_def] at hv
          exact absurd hv (by simp)

theorem chain_asShrLoanRight?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asShrLoanRight?, v.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asShrLoanRight?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asShrLoanRightLast?_uses g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g (.single blk), hd, v, hv => by
      simp only [GenChain.asShrLoanRight?] at hv
      split at hv
      case _ =>
          -- ⚠ robust to `Step/Loans.lean`'s toggling `shrEndReadArm?` wiring; see
          -- `NoDeclSub.chain_asShrLoanRight?_uses`.
          first
            | exact shrEndReadArm?_uses g blk hd.1 hd.2 v hv
            | exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨hd.1,
            chain_asShrLoanRight?_uses (.single blk) hd.2 u (Option.mem_def.mpr hu)⟩
  | _, _, .cons g (.cons g' t), hd, v, hv => by
      simp only [GenChain.asShrLoanRight?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨hd.1,
            chain_asShrLoanRight?_uses (.cons g' t) hd.2 u (Option.mem_def.mpr hu)⟩

theorem chain_asMutLoanDeadLeft?_uses {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (hd : c.AllUses NDS) :
    ∀ v ∈ c.asMutLoanDeadLeft?, v.2.2.2.2.1.AllUses NDS := by
  intro v hv
  cases c with
  | single g =>
      simp only [GenChain.asMutLoanDeadLeft?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asMutLoanDeadLeftFirst?_uses g hd u (Option.mem_def.mpr hu)
  | cons g rest =>
      simp only [GenChain.asMutLoanDeadLeft?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨asMutLoanDeadLeftFirst?_uses g hd.1 u (Option.mem_def.mpr hu),
            hd.2⟩

theorem chain_asShrLoanDeadLeft?_uses {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (hd : c.AllUses NDS) :
    ∀ v ∈ c.asShrLoanDeadLeft?, v.2.2.2.2.1.AllUses NDS := by
  intro v hv
  cases c with
  | single g =>
      simp only [GenChain.asShrLoanDeadLeft?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asShrLoanDeadLeftFirst?_uses g hd u (Option.mem_def.mpr hu)
  | cons g rest =>
      simp only [GenChain.asShrLoanDeadLeft?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨asShrLoanDeadLeftFirst?_uses g hd.1 u (Option.mem_def.mpr hu),
            hd.2⟩

/-- **The mutable loan-run dead-left descent preserves the invariant.** -/
theorem chain_asMutLoanRunDeadLeft?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asMutLoanRunDeadLeft?, v.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutLoanRunDeadLeft?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asMutLoanDeadLeftFirst?_uses g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g t, hd, v, hv => by
      simp only [GenChain.asMutLoanRunDeadLeft?] at hv
      split at hv
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨asMutLoanDeadLeftFirst?_uses g hd.1 u (Option.mem_def.mpr hu),
            hd.2⟩
      case _ =>
          split at hv
          case _ u t' hu ht =>
              rw [Option.mem_def] at hv
              injection hv with hv'
              subst hv'
              refine ⟨asMutLoanB?_uses g hd.1 u (Option.mem_def.mpr hu), ?_⟩
              exact castLeft_allUses _ _
                (chain_asMutLoanRunDeadLeft?_uses t hd.2 t'
                  (Option.mem_def.mpr ht))
          case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

/-- **The shared loan-run dead-left descent preserves the invariant.** -/
theorem chain_asShrLoanRunDeadLeft?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asShrLoanRunDeadLeft?, v.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asShrLoanRunDeadLeft?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asShrLoanDeadLeftFirst?_uses g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g t, hd, v, hv => by
      simp only [GenChain.asShrLoanRunDeadLeft?] at hv
      split at hv
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨asShrLoanDeadLeftFirst?_uses g hd.1 u (Option.mem_def.mpr hu),
            hd.2⟩
      case _ =>
          split at hv
          case _ u t' hu ht =>
              rw [Option.mem_def] at hv
              injection hv with hv'
              subst hv'
              refine ⟨asShrLoanB?_uses g hd.1 u (Option.mem_def.mpr hu), ?_⟩
              exact castLeft_allUses _ _
                (chain_asShrLoanRunDeadLeft?_uses t hd.2 t'
                  (Option.mem_def.mpr ht))
          case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)



/-! ### Weakening, reversal, and the two gated mutable-loan-introduction views -/

/-- Context weakening keeps an element's constructors. -/
theorem mono_uses {Γ' : LftCtx} {p : Variance} {a b : Value}
    (hΓ : Ctx.Le Γ Γ') : (g : Gen D Δ Γ p a b) → {S : GenKinds} →
    g.Uses S → (g.mono hΓ).Uses S
  | .base _, _, _ => trivial
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ _, _, h => h
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, _, h => h
  | .flip g₀, _, h => ⟨h.1, mono_uses hΓ g₀ h.2⟩
  | .both g₀ g₁, _, h => ⟨h.1, mono_uses hΓ g₀ h.2.1, mono_uses hΓ g₁ h.2.2⟩

/-- …and a chain's. -/
theorem chain_mono_allUses {Γ' : LftCtx} {p : Variance} : {a b : Value} →
    (hΓ : Ctx.Le Γ Γ') → (c : GenChain D Δ Γ p a b) → {S : GenKinds} →
    c.AllUses S → (c.mono hΓ).AllUses S
  | _, _, hΓ, .single g, _, h => mono_uses hΓ g h
  | _, _, hΓ, .cons g t, _, h =>
      ⟨mono_uses hΓ g h.1, chain_mono_allUses hΓ t h.2⟩

/-- Reversal only adds `Gen.flip` wrappers, which `NDS` permits. -/
theorem reverseAux_allUses {p : Variance} {d : Value} : {m b : Value} →
    (t : GenChain D Δ Γ p m b) → (acc : GenChain D Δ Γ p.reverse m d) →
    t.AllUses NDS → acc.AllUses NDS →
    (GenChain.reverseAux t acc).AllUses NDS
  | _, _, .single g, acc, ht, ha => ⟨⟨trivial, ht⟩, ha⟩
  | _, _, .cons g t, acc, ht, ha =>
      reverseAux_allUses t (.cons g.flip acc) ht.2 ⟨⟨trivial, ht.1⟩, ha⟩

/-- …and the top-level reversal, which §114.4 needs for the splice's promise
    half. -/
theorem reverse_allUses {p : Variance} :
    ∀ {a b : Value} (c : GenChain D Δ Γ p a b),
      c.AllUses NDS → c.reverse.AllUses NDS
  | _, _, .single g, h => ⟨trivial, h⟩
  | _, _, .cons g t, h => reverseAux_allUses t (.single g.flip) h.2 ⟨trivial, h.1⟩

theorem asMutLoanRightLast?_uses {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutLoanRightLast?, w.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h => obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw; subst hw'; exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asMutLoanRightLast? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ =>
      rw [show Gen.asMutLoanRightLast? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | both _ _ =>
      rw [show Gen.asMutLoanRightLast? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)

theorem asMutLoanRightFirst?_uses {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutLoanRightFirst?, w.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h => obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw; subst hw'; exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asMutLoanRightFirst? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ =>
      rw [show Gen.asMutLoanRightFirst? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | both _ _ =>
      rw [show Gen.asMutLoanRightFirst? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)

/-- **The front reading of the gated introduction preserves the invariant** —
    the tail is reversed, which only adds `Gen.flip`s. -/
theorem chain_asMutLoanRightFirst?_uses {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (hd : c.AllUses NDS) :
    ∀ v ∈ c.asMutLoanRightFirst?, v.2.2.2.2.1.AllUses NDS := by
  intro v hv
  cases c with
  | single g =>
      simp only [GenChain.asMutLoanRightFirst?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asMutLoanRightFirst?_uses g hd u (Option.mem_def.mpr hu)
  | cons g t =>
      simp only [GenChain.asMutLoanRightFirst?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact reverseAux_allUses _ _ (chain_mono_allUses _ t hd.2)
            (asMutLoanRightFirst?_uses g hd.1 u (Option.mem_def.mpr hu))

/-- **The SCANNING front reading preserves the invariant** (D22-contra landing,
    §434 Option A) — the scanning view `GenChain.asMutLoanRightFirstScan?`
    descends into the tail on the `cons` `none` branch; its `snoc`-shaped child
    keeps `AllUses NDS` via `allUses_append`.  Mirrors
    `NoDeclSub.chain_asMutLoanRightFirstScan?_uses`. -/
theorem chain_asMutLoanRightFirstScan?_uses {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ GenChain.asMutLoanRightFirstScan? c, v.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutLoanRightFirstScan?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asMutLoanRightFirst?_uses g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g t, hd, v, hv => by
      simp only [GenChain.asMutLoanRightFirstScan?] at hv
      split at hv
      case _ =>
          split at hv
          case _ wg wt hwg hwt =>
              split at hv
              case _ => exact absurd hv (Option.not_mem_none v)
              case _ hs =>
                  rw [Option.mem_def] at hv
                  injection hv with hv'
                  subst hv'
                  simp only [GenChain.snoc]
                  refine allUses_append _ _ ?_ ?_
                  · exact chain_mono_allUses _ _
                      (chain_asMutLoanRightFirstScan?_uses t hd.2 wt
                        (Option.mem_def.mpr hwt))
                  · exact castEnds_uses _ _ _
                      (mono_uses _ _ ⟨trivial,
                        asMutLoanB?_uses g hd.1 wg (Option.mem_def.mpr hwg)⟩)
          case _ => exact absurd hv (Option.not_mem_none v)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact reverseAux_allUses _ _ (chain_mono_allUses _ t hd.2)
            (asMutLoanRightFirst?_uses g hd.1 u (Option.mem_def.mpr hu))

/-- **The back reading of the gated introduction preserves the invariant** — both
    alternatives of the `cons` case: recursion into the tail with the front
    weakened, and §64's row-3 alternative reading the loan off the tail's right
    end. -/
theorem chain_asMutLoanRight?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asMutLoanRight?, v.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutLoanRight?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asMutLoanRightLast?_uses g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g t, hd, v, hv => by
      simp only [GenChain.asMutLoanRight?] at hv
      split at hv
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨mono_uses _ g hd.1,
            chain_asMutLoanRight?_uses t hd.2 u (Option.mem_def.mpr hu)⟩
      case _ hn =>
          split at hv
          case _ wg wt hg ht =>
              split at hv
              case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
              case _ hs hhs =>
                  rw [Option.mem_def] at hv
                  injection hv with hv'
                  subst hv'
                  refine ⟨mono_uses _ _
                    (asMutLoanRightLast?_uses g hd.1 wg (Option.mem_def.mpr hg)),
                    ?_⟩
                  exact castLeft_allUses _ _ (chain_mono_allUses _ _
                    (chain_asMutLoan?_uses t hd.2 wt (Option.mem_def.mpr ht)))
          case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)



/-! ### The local-rewrite (loan cancellation) family

Every local rewrite replaces one or two `base` elements by one or two `base`
elements, so it preserves *every* constructor-set invariant unconditionally. -/

theorem gen_castLeft_uses {p : Variance} {x x' y : Value} (hx : x = x')
    (g : Gen D Δ Γ p x y) {S : GenKinds} (h : g.Uses S) :
    (Gen.castLeft hx g).1.Uses S := by
  subst hx; exact h

theorem cancelMut?_uses {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) (hg : g.Uses NDS) (hh : h.Uses NDS) :
    ∀ r ∈ g.cancelMut? h, r.left.Uses NDS ∧ r.right.Uses NDS := by
  intro r hr
  simp only [Gen.cancelMut?] at hr
  split at hr
  case _ wg wh hwg hwh =>
      rw [Option.mem_def] at hr
      injection hr with hr'
      subst hr'
      exact ⟨asMutLoanSameLast?_uses g hg wg (Option.mem_def.mpr hwg),
        gen_castLeft_uses _ _
          (asMutLoanDeadLeftFirst?_uses h hh wh (Option.mem_def.mpr hwh))⟩
  case _ => rw [Option.mem_def] at hr; exact absurd hr (by simp)

theorem cancelShr?_uses {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) (hg : g.Uses NDS) (hh : h.Uses NDS) :
    ∀ r ∈ g.cancelShr? h, r.left.Uses NDS ∧ r.right.Uses NDS := by
  intro r hr
  simp only [Gen.cancelShr?] at hr
  split at hr
  case _ wg wh hwg hwh =>
      rw [Option.mem_def] at hr
      injection hr with hr'
      subst hr'
      exact ⟨asShrLoanRightLast?_uses g hg wg (Option.mem_def.mpr hwg),
        gen_castLeft_uses _ _
          (asShrLoanDeadLeftFirst?_uses h hh wh (Option.mem_def.mpr hwh))⟩
  case _ => rw [Option.mem_def] at hr; exact absurd hr (by simp)

theorem cancel?_uses {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) (hg : g.Uses NDS) (hh : h.Uses NDS) :
    ∀ r ∈ g.cancel? h, r.left.Uses NDS ∧ r.right.Uses NDS := by
  intro r hr
  simp only [Gen.cancel?] at hr
  split at hr
  case _ u hu =>
      rw [Option.mem_def] at hr
      injection hr with hr'
      subst hr'
      exact cancelMut?_uses g h hg hh u (Option.mem_def.mpr hu)
  case _ hn => exact cancelShr?_uses g h hg hh r hr

theorem pairRewriteStep?_uses {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) {S : GenKinds} :
    ∀ r ∈ g.pairRewriteStep? h, r.left.Uses S ∧ r.right.Uses S := by
  intro r hr
  cases g with
  | base hg =>
      cases h with
      | base hh =>
          obtain ⟨v, _, hr'⟩ := Option.mem_map.mp hr
          subst hr'
          exact ⟨trivial, trivial⟩
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          rw [show Gen.pairRewriteStep? _ _ = none from rfl] at hr
          exact absurd hr (Option.not_mem_none r)
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          rw [show Gen.pairRewriteStep? _ _ = none from rfl] at hr
          exact absurd hr (Option.not_mem_none r)
      | flip _ =>
          rw [show Gen.pairRewriteStep? _ _ = none from rfl] at hr
          exact absurd hr (Option.not_mem_none r)
      | both _ _ =>
          rw [show Gen.pairRewriteStep? _ _ = none from rfl] at hr
          exact absurd hr (Option.not_mem_none r)
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.pairRewriteStep? _ _ = none from rfl] at hr
      exact absurd hr (Option.not_mem_none r)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.pairRewriteStep? _ _ = none from rfl] at hr
      exact absurd hr (Option.not_mem_none r)
  | flip _ =>
      rw [show Gen.pairRewriteStep? _ _ = none from rfl] at hr
      exact absurd hr (Option.not_mem_none r)
  | both _ _ =>
      rw [show Gen.pairRewriteStep? _ _ = none from rfl] at hr
      exact absurd hr (Option.not_mem_none r)

theorem pairStep?_uses {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) (hg : g.Uses NDS) (hh : h.Uses NDS) :
    ∀ r ∈ g.pairStep? h, r.left.Uses NDS ∧ r.right.Uses NDS := by
  intro r hr
  simp only [Gen.pairStep?] at hr
  split at hr
  case _ u hu =>
      rw [Option.mem_def] at hr
      injection hr with hr'
      subst hr'
      exact cancel?_uses g h hg hh u (Option.mem_def.mpr hu)
  case _ hn => exact pairRewriteStep?_uses g h r hr

theorem pairContract?_uses {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) {S : GenKinds} :
    ∀ r ∈ g.pairContract? h, r.elem.Uses S := by
  intro r hr
  simp only [Gen.pairContract?] at hr
  split at hr
  case _ hw =>
      cases g with
      | base hg =>
          cases h with
          | base hh =>
              obtain ⟨v, _, hr'⟩ := Option.mem_map.mp hr
              subst hr'
              exact trivial
          | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hr (by simp)
          | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hr (by simp)
          | flip _ => exact absurd hr (by simp)
          | both _ _ => exact absurd hr (by simp)
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hr (by simp)
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hr (by simp)
      | flip _ => exact absurd hr (by simp)
      | both _ _ => exact absurd hr (by simp)
  case _ => exact absurd hr (by simp)

/-- **The local-rewrite chain descent preserves the invariant.** -/
theorem chain_asLoanCancel?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asLoanCancel?, v.1.AllUses NDS
  | _, _, .single _, _, v, hv => by
      rw [show GenChain.asLoanCancel? _ = none from rfl] at hv
      exact absurd hv (Option.not_mem_none v)
  | _, _, .cons g (.single h), hd, v, hv => by
      simp only [GenChain.asLoanCancel?] at hv
      split at hv
      case _ hn =>
          split at hv
          case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
          case _ u hu =>
              rw [Option.mem_def] at hv
              injection hv with hv'
              subst hv'
              exact pairContract?_uses g h u (Option.mem_def.mpr hu)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          have hr := pairStep?_uses g h hd.1 hd.2 u (Option.mem_def.mpr hu)
          exact ⟨hr.1, hr.2⟩
  | _, _, .cons g (.cons h t), hd, v, hv => by
      simp only [GenChain.asLoanCancel?] at hv
      split at hv
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          have hr := pairStep?_uses g h hd.1 hd.2.1 u (Option.mem_def.mpr hu)
          exact ⟨hr.1, hr.2, hd.2.2⟩
      case _ hn =>
          split at hv
          case _ u hu =>
              rw [Option.mem_def] at hv
              injection hv with hv'
              subst hv'
              exact ⟨pairContract?_uses g h u (Option.mem_def.mpr hu), hd.2.2⟩
          case _ hn2 =>
              split at hv
              case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
              case _ u hu =>
                  rw [Option.mem_def] at hv
                  injection hv with hv'
                  subst hv'
                  exact ⟨hd.1, chain_asLoanCancel?_uses (.cons h t) hd.2 u
                    (Option.mem_def.mpr hu)⟩

/-- **The block-reading contraction preserves the invariant, for every `S`.**
    See `NoDeclSub.pairContractBlk?_uses`; the new `Gen.contractShrBlk?` branch
    builds a **`Gen.base`** and carries `∀ S : GenKinds, r.elem.Uses S` as a
    field, so it can only *remove* generalised constructors. -/
theorem pairContractBlk?_uses {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) {S : GenKinds} :
    ∀ r ∈ g.pairContractBlk? h, r.elem.Uses S := by
  intro r hr
  simp only [Gen.pairContractBlk?] at hr
  split at hr
  case _ u hu =>
      rw [Option.mem_def] at hr
      injection hr with hr'
      subst hr'
      exact pairContract?_uses g h u (Option.mem_def.mpr hu)
  case _ hn =>
      split at hr
      case _ hw =>
          obtain ⟨v, _, hr'⟩ := Option.mem_map.mp hr
          subst hr'
          exact v.2 S
      case _ => exact absurd hr (by simp)

/-- **The block-reading chain descent preserves the invariant.** -/
theorem chain_asLoanCancelBlk?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asLoanCancelBlk?, v.1.AllUses NDS
  | _, _, .single _, _, v, hv => by
      rw [show GenChain.asLoanCancelBlk? _ = none from rfl] at hv
      exact absurd hv (Option.not_mem_none v)
  | _, _, .cons g (.single h), hd, v, hv => by
      simp only [GenChain.asLoanCancelBlk?] at hv
      split at hv
      case _ hn =>
          split at hv
          case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
          case _ u hu =>
              rw [Option.mem_def] at hv
              injection hv with hv'
              subst hv'
              exact pairContractBlk?_uses g h u (Option.mem_def.mpr hu)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          have hr := pairStep?_uses g h hd.1 hd.2 u (Option.mem_def.mpr hu)
          exact ⟨hr.1, hr.2⟩
  | _, _, .cons g (.cons h t), hd, v, hv => by
      simp only [GenChain.asLoanCancelBlk?] at hv
      split at hv
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          have hr := pairStep?_uses g h hd.1 hd.2.1 u (Option.mem_def.mpr hu)
          exact ⟨hr.1, hr.2, hd.2.2⟩
      case _ hn =>
          split at hv
          case _ u hu =>
              rw [Option.mem_def] at hv
              injection hv with hv'
              subst hv'
              exact ⟨pairContractBlk?_uses g h u (Option.mem_def.mpr hu), hd.2.2⟩
          case _ hn2 =>
              split at hv
              case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
              case _ u hu =>
                  rw [Option.mem_def] at hv
                  injection hv with hv'
                  subst hv'
                  exact ⟨hd.1, chain_asLoanCancelBlk?_uses (.cons h t) hd.2 u
                    (Option.mem_def.mpr hu)⟩



/-! ### The ADT header family -/

theorem castParts_uses {p : Variance} {x x' y y' : Value} (hx : x = x')
    (hy : y = y') (g : Gen D Δ Γ p x y) {S : GenKinds} (h : g.Uses S) :
    (Gen.castParts hx hy g).1.Uses S := by
  subst hx; subst hy; exact h

theorem chain_castEnds_allUses {p : Variance} {x x' y y' : Value} (hx : x = x')
    (hy : y = y') (c : GenChain D Δ Γ p x y) {S : GenKinds} (h : c.AllUses S) :
    (GenChain.castEnds hx hy c).1.AllUses S := by
  subst hx; subst hy; exact h

/-- **The ADT header of an element preserves the invariant.**  The `declSub` arm
    is the one that would produce a `declSub`, and it is killed by the
    hypothesis. -/
theorem asAdtHeader?_uses {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) → g.Uses NDS →
    ∀ w ∈ g.asAdtHeader?, w.hdr.Uses NDS
  | .base h, _, w, hw => by
      simp only [Gen.asAdtHeader?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact trivial
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ _, _, w, hw => by
      simp only [Gen.asAdtHeader?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact castParts_uses _ _ _ trivial
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, hd, w, hw => absurd hd id
  | .flip g₀, hd, w, hw => by
      simp only [Gen.asAdtHeader?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact ⟨trivial, asAdtHeader?_uses g₀ hd.2 u (Option.mem_def.mpr hu)⟩
  | .both g₀ g₁, hd, w, hw => by
      simp only [Gen.asAdtHeader?] at hw
      split at hw
      case _ u v hu hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          refine ⟨trivial, ?_, ?_⟩
          · exact asAdtHeader?_uses g₀ hd.2.1 u (Option.mem_def.mpr hu)
          · exact castParts_uses _ _ _
              (asAdtHeader?_uses g₁ hd.2.2 v (Option.mem_def.mpr hv))
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)

/-- **The ADT header chain descent preserves the invariant.** -/
theorem chain_asAdtHeader?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asAdtHeader?, v.hdr.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asAdtHeader?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asAdtHeader?_uses g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hd, v, hv => by
      simp only [GenChain.asAdtHeader?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨asAdtHeader?_uses g hd.1 u (Option.mem_def.mpr hu), ?_⟩
          exact chain_castEnds_allUses _ _ _
            (chain_asAdtHeader?_uses c hd.2 t (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)



/-! ### The ADT type-argument family — §73

⚠ §72.4 recorded this descent as "size only".  It was not: `Gen.asAdtArg?`
matched on the *declared type* inside its `subst` and `declSub` arms, so its
pattern set overlapped the catch-all and **no equation lemma could be generated
at all** — not `eq_def`, not `eq_1`, not `.induct`.  §73 restructured the body
(nested the declared-type match; type, signature and every use site unchanged),
after which the family is the same shape as the fifteen descents above. -/

theorem castVariance_uses {v v' : Variance} {a b : Value} (h : v = v')
    (g : Gen D Δ Γ v a b) {S : GenKinds} (hg : g.Uses S) :
    (Gen.castVariance h g).1.Uses S := by
  subst h; exact hg

theorem castRoots_uses {p : Variance} {x x' y y' : Value} (hx : x = x')
    (hy : y = y') (g : Gen D Δ Γ p x y) {S : GenKinds} (hg : g.Uses S) :
    (Gen.castRoots hx hy g).1.Uses S := by
  subst hx; subst hy; exact hg

/-- `Gen.toInvariant` builds a `both` (of the two, or of their flips), or hands
    back its first argument. -/
theorem toInvariant_uses {v : Variance} {x y : Value} {s₁ t₁ s₂ t₂ : Nat}
    (g : Gen D Δ Γ v x y) (g' : Gen D Δ Γ v y x)
    (h₁ : Descends (0, g.declSize, g.mass) (0, s₁, t₁))
    (h₂ : Descends (0, g'.declSize, g'.mass) (0, s₂, t₂))
    (hg : g.Uses NDS) (hg' : g'.Uses NDS) :
    (Gen.toInvariant g g' h₁ h₂).1.Uses NDS := by
  cases v with
  | covariant => exact ⟨trivial, hg, hg'⟩
  | contravariant => exact ⟨trivial, ⟨trivial, hg'⟩, ⟨trivial, hg⟩⟩
  | invariant => exact hg

/-- One type argument of a `subst` block is itself a `subst` block. -/
theorem substArg_uses {p : Variance} {T_d : TypeDecl} {U : String}
    {βs : List (Option Lifetime)} {σs : List Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv : WfVariance D false p T_d (.adt U βs σs))
    (hwf : (Value.adt U βs σs).WellFormed D T_d.boundTyVarCtx)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))
    (j : Nat) (hj : j < (σs.map (Value.substDecl T_d αs τs)).length)
    (hj' : j < (σs.map (Value.substDecl T_d αs' τs')).length) :
    (Gen.substArg hv hwf hα hτsh hok ps j hj hj').1.Uses NDS := by
  simp only [Gen.substArg]
  exact castRoots_uses _ _ _ trivial

/-- The `base` arm's arguments are `base`s. -/
theorem baseAdtArgs_uses {p : Variance} {a b : Value} {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (h : SubtypeVT D Δ Γ p a b) (ha : a = .adt T αs τs)
    (hb : b = .adt T αs' τs') (hnr : h.isReflB = false)
    (j : Nat) (hj : j < τs.length) (hj' : j < τs'.length) :
    ((Gen.baseAdtArgs h ha hb hnr).args j hj hj').Uses NDS := by
  subst ha; subst hb; exact trivial

/-- The `flip` arm's arguments are `flip`s of the child's. -/
theorem adtArgsG_flip_uses {p : Variance} {T : String} {τs τs' : List Value}
    {rs : List (Root D Δ)} {ns : List DerivSkel} {s t : Nat}
    (w : AdtArgsG D Δ Γ p T τs τs' rs ns s t)
    (hw : ∀ j hj hj', (w.args j hj hj').Uses NDS)
    (j : Nat) (hj : j < τs'.length) (hj' : j < τs.length) :
    ((AdtArgsG.flip w).args j hj hj').Uses NDS :=
  castVariance_uses _ _ ⟨trivial, hw j hj' hj⟩

/-- Casting an argument family keeps the invariant. -/
theorem adtArgsG_cast_uses {p : Variance} {T T₂ : String}
    {τs τs₂ τs' τs'₂ : List Value} {rs : List (Root D Δ)}
    {ns : List DerivSkel} {s t : Nat} (hT : T = T₂) (h₁ : τs = τs₂)
    (h₂ : τs' = τs'₂) (w : AdtArgsG D Δ Γ p T τs τs' rs ns s t)
    (hw : ∀ j hj hj', (w.args j hj hj').Uses NDS)
    (j : Nat) (hj : j < τs₂.length) (hj' : j < τs'₂.length) :
    ((AdtArgsG.cast hT h₁ h₂ w).args j hj hj').Uses NDS := by
  subst hT; subst h₁; subst h₂; exact hw j hj hj'

/-- The `both` arm's arguments are `Gen.toInvariant`s. -/
theorem adtArgsG_both_uses {T : String} {τs τs' : List Value}
    {rs₁ rs₂ : List (Root D Δ)} {ns₁ ns₂ : List DerivSkel}
    {s₁ t₁ s₂ t₂ : Nat}
    (w : AdtArgsG D Δ Γ .covariant T τs τs' rs₁ ns₁ s₁ t₁)
    (v : AdtArgsG D Δ Γ .covariant T τs' τs rs₂ ns₂ s₂ t₂)
    (hw : ∀ j hj hj', (w.args j hj hj').Uses NDS)
    (hv : ∀ j hj hj', (v.args j hj hj').Uses NDS)
    (j : Nat) (hj : j < τs.length) (hj' : j < τs'.length) :
    ((AdtArgsG.both w v).args j hj hj').Uses NDS :=
  toInvariant_uses _ _ _ _ (hw j hj hj') (hv j hj' hj)

/-- ✅ **The element-level ADT type-argument descent preserves the invariant.**
    The `declSub` arm is the one that would produce a `declSub`, and it is killed
    by the hypothesis. -/
theorem asAdtArg?_uses {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) → g.Uses NDS →
    ∀ w ∈ g.asAdtArg?, ∀ j hj hj', (w.2.2.2.2.2.2.2.args j hj hj').Uses NDS
  | .base h, _, w, hw, j, hj, hj' => by
      simp only [Gen.asAdtArg?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact baseAdtArgs_uses h u.2.2.2.2.2.1.down u.2.2.2.2.2.2.1.down
            u.2.2.2.2.2.2.2.down j hj hj'
  | .subst T_d σ₀ αs αs' τs τs' hv hwf har hα hτsh hok ps, _, w, hw, j, hj, hj' => by
      cases σ₀ with
      | adt U βs σs =>
          simp only [Gen.asAdtArg?] at hw
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact substArg_uses hv hwf hα hτsh hok ps j hj hj'
      | _ =>
          simp only [Gen.asAdtArg?] at hw
          exact absurd hw (Option.not_mem_none w)
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, hd, w, hw, j, hj, hj' => absurd hd id
  | .flip g₀, hd, w, hw, j, hj, hj' => by
      simp only [Gen.asAdtArg?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact adtArgsG_flip_uses _
            (fun j hj hj' => asAdtArg?_uses g₀ hd.2 u (Option.mem_def.mpr hu) j hj hj')
            j hj hj'
  | .both g₀ g₁, hd, w, hw, j, hj, hj' => by
      simp only [Gen.asAdtArg?] at hw
      split at hw
      case _ u v hu hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact adtArgsG_both_uses _ _
            (fun j hj hj' =>
              asAdtArg?_uses g₀ hd.2.1 u (Option.mem_def.mpr hu) j hj hj')
            (fun j hj hj' => adtArgsG_cast_uses _ _ _ _
              (fun j hj hj' =>
                asAdtArg?_uses g₁ hd.2.2 v (Option.mem_def.mpr hv) j hj hj')
              j hj hj')
            j hj hj'
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)

/-- Casting an argument *chain* family keeps the invariant. -/
theorem adtArgsChain_cast_allUses {p : Variance} {T T₂ : String}
    {αs αs₂ αs' : List (Option Lifetime)} {τs τs₂ τs' : List Value}
    {rs : List (Root D Δ)} {ns : List DerivSkel} {s t : Nat} (hT : T = T₂)
    (hα : αs = αs₂) (hτ : τs = τs₂)
    (w : AdtArgsChain D Δ Γ p T αs αs' τs τs' rs ns s t)
    (hw : ∀ j hj hj', (w.args j hj hj').AllUses NDS)
    (j : Nat) (hj : j < τs₂.length) (hj' : j < τs'.length) :
    ((AdtArgsChain.cast hT hα hτ w).args j hj hj').AllUses NDS := by
  subst hT; subst hα; subst hτ; exact hw j hj hj'

/-- ✅ **The ADT type-argument chain descent preserves the invariant.** -/
theorem chain_asAdtArg?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ w ∈ c.asAdtArg?, ∀ j hj hj', (w.2.2.2.2.2.2.2.args j hj hj').AllUses NDS
  | _, _, .single g, hd, w, hw, j, hj, hj' => by
      simp only [GenChain.asAdtArg?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact asAdtArg?_uses g hd u (Option.mem_def.mpr hu) j hj hj'
  | _, _, .cons g c, hd, w, hw, j, hj, hj' => by
      simp only [GenChain.asAdtArg?] at hw
      split at hw
      case _ u t hu ht =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          refine ⟨asAdtArg?_uses g hd.1 u (Option.mem_def.mpr hu) j hj _, ?_⟩
          exact adtArgsChain_cast_allUses _ _ _ _
            (fun j hj hj' =>
              chain_asAdtArg?_uses c hd.2 t (Option.mem_def.mpr ht) j hj hj')
            j _ hj'
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)


/-! ### The ADT field family — §73

Same story as the type-argument family: `Gen.asAdtField?` matched on the declared
type inside its `subst` arms, so it had no equation lemmas at all until §73
nested that match.  Every definition unfolded below now realizes one. -/

/-- One field of a `Subtype-Adt` block is a `subst` block. -/
theorem fieldBlock_block_uses {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {ctor : Nat}
    (hb : AdtBlockOk D Δ T αs αs' τs τs' ctor)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] (αs'[i]'(by omega)))
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (k : Nat) (hk : k < ((D.lookup T).ctor ctor).fields.length) :
    (Gen.adtBlockField hb hlenα hα hlenτ hτ k hk).1.Uses NDS := by
  simp only [Gen.adtBlockField, Gen.fieldBlock]
  exact trivial

/-- …and at the reverse polarity it is that block under one `flip`. -/
theorem fieldBlockContra_uses {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {ctor : Nat}
    (hb : AdtBlockOk D Δ T αs αs' τs τs' ctor)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] (αs'[i]'(by omega)))
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (k : Nat) (hk : k < ((D.lookup T).ctor ctor).fields.length) :
    (Gen.adtBlockFieldContra hb hlenα hα hlenτ hτ k hk).1.Uses NDS := by
  simp only [Gen.adtBlockFieldContra]
  exact ⟨trivial, fieldBlock_block_uses hb hlenα hα hlenτ hτ k hk⟩

/-- **Block birth at a `Subtype-Adt` element** produces `subst` blocks. -/
theorem adtBlockFields?_uses {p : Variance} {a b : Value} (ctor : Nat) :
    (h : SubtypeVT D Δ Γ p a b) →
    ∀ u ∈ Gen.adtBlockFields? ctor h, ∀ k hk hk',
      ((u.1).fs k hk hk').Uses NDS
  | .covariant h₀, u, hu, k, hk, hk' => by
      cases h₀ with
      | adt hv hv' hlenα hα hlenτ hτ =>
          simp only [Gen.adtBlockFields?] at hu
          split at hu
          case _ hb =>
              rw [Option.mem_def] at hu
              injection hu with hu'
              subst hu'
              exact castParts_uses _ _ _ (fieldBlock_block_uses hb hlenα hα hlenτ hτ k _)
          case _ => exact absurd hu (by simp)
      | _ => exact absurd hu (by simp [Gen.adtBlockFields?])
  | .contravariant h₀, u, hu, k, hk, hk' => by
      cases h₀ with
      | adt hv hv' hlenα hα hlenτ hτ =>
          simp only [Gen.adtBlockFields?] at hu
          split at hu
          case _ hb =>
              rw [Option.mem_def] at hu
              injection hu with hu'
              subst hu'
              exact castParts_uses _ _ _
                (fieldBlockContra_uses hb hlenα hα hlenτ hτ k _)
          case _ => exact absurd hu (by simp)
      | _ => exact absurd hu (by simp [Gen.adtBlockFields?])
  | .invariant _ _, u, hu, k, hk, hk' =>
      absurd hu (by simp [Gen.adtBlockFields?])

/-- **The field view of a real element** produces `base`s, or blocks. -/
theorem baseAdtFields?_uses {p : Variance} {a b : Value} (ctor : Nat)
    (h : SubtypeVT D Δ Γ p a b) :
    ∀ w ∈ Gen.baseAdtFields? ctor h, ∀ k hk hk', (w.fs k hk hk').Uses NDS := by
  intro w hw k hk hk'
  simp only [Gen.baseAdtFields?] at hw
  split at hw
  case _ hq =>
      obtain ⟨u, hu, hw'⟩ := Option.mem_map.mp hw
      subst hw'
      exact adtBlockFields?_uses ctor h u hu k hk hk'
  case _ w₀ hq =>
      split at hw
      case _ hc =>
          subst hc
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact trivial
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)

/-- The `flip` arm's fields are `flip`s. -/
theorem fieldsG_flip_uses {p : Variance} {a b : Value} {ctor n : Nat}
    {rs : List (Root D Δ)} {ns : List DerivSkel}
    (w : AdtFieldsG D Δ Γ p a b ctor n rs ns)
    (hw : ∀ k hk hk', (w.fs k hk hk').Uses NDS)
    (k : Nat) (hk : k < w.right.length) (hk' : k < w.left.length) :
    ((AdtFieldsG.flip w).fs k hk hk').Uses NDS :=
  ⟨trivial, hw k hk' hk⟩

/-- The `both` arm's fields are `both`s. -/
theorem fieldsG_both_uses {a b : Value} {ctor n m : Nat}
    {rs rs' : List (Root D Δ)} {ns ns' : List DerivSkel}
    (w : AdtFieldsG D Δ Γ .covariant a b ctor n rs ns)
    (v : AdtFieldsG D Δ Γ .covariant b a ctor m rs' ns')
    (hw : ∀ k hk hk', (w.fs k hk hk').Uses NDS)
    (hv : ∀ k hk hk', (v.fs k hk hk').Uses NDS)
    (k : Nat) (hk : k < w.left.length) (hk' : k < w.right.length) :
    ((AdtFieldsG.both w v).fs k hk hk').Uses NDS :=
  ⟨trivial, hw k hk hk', castParts_uses _ _ _ (hv k _ _)⟩

/-- ✅ **The element-level ADT field descent preserves the invariant.** -/
theorem asAdtField?_uses {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → (g : Gen D Δ Γ p a b) → g.Uses NDS →
    ∀ w ∈ g.asAdtField? hD ctor, ∀ k hk hk', (w.fs k hk hk').Uses NDS
  | _, _, .base h, _, w, hw, k, hk, hk' => by
      simp only [Gen.asAdtField?] at hw
      exact baseAdtFields?_uses ctor h w hw k hk hk'
  | _, _, .subst T_d σ₀ αs αs' τs τs' hv hwf har hα hτsh hok ps, _,
      w, hw, k, hk, hk' => by
      cases σ₀ with
      | cons U m βs σs υs =>
          simp only [Gen.asAdtField?] at hw
          split at hw
          case _ hc =>
              subst hc
              rw [Option.mem_def] at hw
              injection hw with hw'
              subst hw'
              simp only [Gen.consAdtFields, Gen.fieldCurrent]
              exact castParts_uses _ _ _ trivial
          case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      | adt U βs σs =>
          simp only [Gen.asAdtField?] at hw
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          simp only [Gen.adtAdtFields, Gen.fieldPromote]
          exact castParts_uses _ _ _ trivial
      | var _ => exact absurd hw (by simp [Gen.asAdtField?])
      | lit _ => exact absurd hw (by simp [Gen.asAdtField?])
      | bot _ => exact absurd hw (by simp [Gen.asAdtField?])
      | box _ => exact absurd hw (by simp [Gen.asAdtField?])
      | tuple _ => exact absurd hw (by simp [Gen.asAdtField?])
      | mutBorrow _ _ _ => exact absurd hw (by simp [Gen.asAdtField?])
      | shrBorrow _ _ => exact absurd hw (by simp [Gen.asAdtField?])
      | mutLoan _ _ => exact absurd hw (by simp [Gen.asAdtField?])
      | shrLoan _ _ => exact absurd hw (by simp [Gen.asAdtField?])
  | _, _, .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, hd, w, hw, k, hk, hk' =>
      absurd hd id
  | _, _, .flip g₀, hd, w, hw, k, hk, hk' => by
      simp only [Gen.asAdtField?] at hw
      obtain ⟨u, hu, hw'⟩ := Option.mem_map.mp hw
      subst hw'
      exact fieldsG_flip_uses u
        (fun k hk hk' => asAdtField?_uses hD ctor g₀ hd.2 u hu k hk hk') k hk hk'
  | _, _, .both g₀ g₁, hd, w, hw, k, hk, hk' => by
      simp only [Gen.asAdtField?] at hw
      split at hw
      case _ u v hu hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact fieldsG_both_uses u v
            (fun k hk hk' =>
              asAdtField?_uses hD ctor g₀ hd.2.1 u (Option.mem_def.mpr hu) k hk hk')
            (fun k hk hk' =>
              asAdtField?_uses hD ctor g₁ hd.2.2 v (Option.mem_def.mpr hv) k hk hk')
            k hk hk'
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)

/-- ✅ **The ADT field chain descent preserves the invariant.** -/
theorem chain_asAdtField?_uses {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ w ∈ c.asAdtField? hD ctor, ∀ k hk hk', (w.fs k hk hk').AllUses NDS
  | _, _, .single g, hd, w, hw, k, hk, hk' => by
      simp only [GenChain.asAdtField?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact asAdtField?_uses hD ctor g hd u (Option.mem_def.mpr hu) k hk hk'
  | _, _, .cons g c, hd, w, hw, k, hk, hk' => by
      simp only [GenChain.asAdtField?] at hw
      split at hw
      case _ u t hu ht =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          refine ⟨asAdtField?_uses hD ctor g hd.1 u (Option.mem_def.mpr hu) k hk _,
            ?_⟩
          exact chain_castEnds_allUses _ _ _
            (chain_asAdtField?_uses hD ctor c hd.2 t (Option.mem_def.mpr ht) k _ _)
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)


/-! ### The vacuity theorem, assembled

`GenChain.Reachable` has nineteen constructors.  **Fifteen are discharged
above** — and the one that mattered, `normalise`, is discharged by §72's *new*
`Normalised` clause, which is exactly what §71.4 said was missing.

The remaining four are collected as an explicit obligation rather than assumed
silently, so that what is proved and what is not is visible in the statement. -/

/-- ⚠ **EMPTY as of §73.**  All nineteen `Reachable` descents are discharged.

    Its four members were: `mutBorrowPromise` / `mutBorrowCurrent` — closed by
    §73's body repair to `GenChain.asMutBorrow?` (§72.5's recorded remedy); and
    `adtArg` / `adtField` — closed once §73 nested the declared-type match in
    `Gen.asAdtArg?` and `Gen.asAdtField?`, which is what made their equation
    lemmas generate at all (§73.2, §73.9).

    It is kept, empty, so that `reachable_allUses_noDeclSub`'s **statement does
    not change** and the supersession is visible rather than silent. -/
structure RemainingDescents (D : DeclCtx) (Δ : TyVarCtx) : Prop where

/-- ✅ **Every reachable chain uses no `declSub` element** — modulo the four
    descents of `RemainingDescents`.

    ⚠ The `normalise` case is the point of §72: it is discharged by
    `w.2.2.2.2.2.2.2`, the constructor-set clause `Normalised` now carries.
    Before §72 that case was **unprovable** (§71.4), and no amount of view work
    would have changed that. -/
theorem reachable_allUses_noDeclSub (H : RemainingDescents D Δ)
    {Γ : LftCtx} {p : Variance} {a b : Value} {c : GenChain D Δ Γ p a b}
    (hr : c.Reachable) : c.AllUses NDS := by
  induction hr with
  | entry h₀ h₁ => exact ⟨trivial, trivial⟩
  | normalise ch hr w ih => exact w.2.2.2.2.2.2.2 NDS ih
  | box ch hr hnr r hr' ih => exact chain_asBox?_uses ch hnr ih r hr'
  | mutLoan ch hr r hr' ih => exact chain_asMutLoan?_uses ch ih r hr'
  | adtField ch hr hD ctor w hw k hk hk' ih =>
      exact chain_asAdtField?_uses hD ctor ch ih w hw k hk hk'
  | tuple ch hr hnr v hv i hi hi' ih =>
      exact chain_asTuple?_uses ch hnr ih v hv i hi hi'
  | adtHeader ch hr hd hh ih => exact chain_asAdtHeader?_uses ch ih hd hh
  | adtArg ch hr ar ha j hj hj' ih => exact chain_asAdtArg?_uses ch ih ar ha j hj hj'
  | shrLoan ch hr v hv ih => exact chain_asShrLoan?_uses ch ih v hv
  | mutBorrowPromise ch hr v hv ih => exact chain_asMutBorrow?_uses_promise ch ih v hv
  | mutBorrowCurrent ch hr v hv ih => exact chain_asMutBorrow?_uses_current ch ih v hv
  | mutBorrowPromiseBlkF ch hr v hv ih =>
      exact chain_asMutBorrowBlkF?_uses_promise ch ih v hv
  | mutBorrowCurrentBlkF ch hr v hv ih =>
      exact chain_asMutBorrowBlkF?_uses_current ch ih v hv
  | mutBorrowPromiseBlkFF ch hr v hv ih =>
      exact chain_asMutBorrowBlkFF?_uses_promise ch ih v hv
  | mutBorrowCurrentBlkFF ch hr v hv ih =>
      exact chain_asMutBorrowBlkFF?_uses_current ch ih v hv
  | mutLoanSameInterior ch hr d ih =>
      have happ :
          (d.split.left.append d.split.right).AllUses NDS := by
        rw [d.split.whole]
        exact ih
      have hleft := allUses_left_of_append d.split.left d.split.right happ
      have hright := allUses_right_of_append d.split.left d.split.right happ
      exact allUses_append _ _
        (chain_asMutLoanSame?_uses d.split.left hleft d.leftPayload
          d.leftPayload_mem)
        (castLeft_allUses _ _
          (chain_asMutLoan?_uses d.split.right hright d.rightPayload
            d.rightPayload_mem))
  | shrLoanRightInterior ch hr d ih =>
      have happ :
          (d.split.left.append d.split.right).AllUses NDS := by
        rw [d.split.whole]
        exact ih
      have hleft := allUses_left_of_append d.split.left d.split.right happ
      have hright := allUses_right_of_append d.split.left d.split.right happ
      exact allUses_append _ _
        (chain_asShrLoanRight?_uses d.split.left hleft d.leftPayload
          d.leftPayload_mem)
        (castLeft_allUses _ _
          (chain_asShrLoan?_uses d.split.right hright d.rightPayload
            d.rightPayload_mem))
  | loanCancelInterior ch hr d ih =>
      cases d with
      | mutable d =>
          have happ :
              (d.split.left.append d.split.right).AllUses NDS := by
            rw [d.split.whole]
            exact ih
          have hleft := allUses_left_of_append d.split.left d.split.right happ
          have hright := allUses_right_of_append d.split.left d.split.right happ
          exact allUses_append _ _
            (chain_asMutLoanSame?_uses d.split.left hleft d.leftPayload
              d.leftPayload_mem)
            (castLeft_allUses _ _
              (chain_asMutLoanRunDeadLeft?_uses d.split.right hright
                d.rightPayload d.rightPayload_mem))
      | shared d =>
          have happ :
              (d.split.left.append d.split.right).AllUses NDS := by
            rw [d.split.whole]
            exact ih
          have hleft := allUses_left_of_append d.split.left d.split.right happ
          have hright := allUses_right_of_append d.split.left d.split.right happ
          exact allUses_append _ _
            (chain_asShrLoanRight?_uses d.split.left hleft d.leftPayload
              d.leftPayload_mem)
            (castLeft_allUses _ _
              (chain_asShrLoanRunDeadLeft?_uses d.split.right hright
                d.rightPayload d.rightPayload_mem))
      | mutRight d =>
          have happ :
              (d.split.left.append d.split.right).AllUses NDS := by
            rw [d.split.whole]
            exact ih
          have hleft := allUses_left_of_append d.split.left d.split.right happ
          have hright := allUses_right_of_append d.split.left d.split.right happ
          exact allUses_append _ _
            (chain_mono_allUses _ _
              (chain_asMutLoanRight?_uses d.split.left hleft d.leftPayload
                d.leftPayload_mem))
            (castLeft_allUses _ _
              (chain_asMutLoanRunDeadLeft?_uses d.split.right hright
                d.rightPayload d.rightPayload_mem))
  | mutLoanSame ch hr v hv ih => exact chain_asMutLoanSame?_uses ch ih v hv
  | shrLoanRight ch hr v hv ih => exact chain_asShrLoanRight?_uses ch ih v hv
  | mutLoanDeadLeft ch hr v hv ih => exact chain_asMutLoanDeadLeft?_uses ch ih v hv
  | mutLoanRunDeadLeft ch hr v hv ih =>
      exact chain_asMutLoanRunDeadLeft?_uses ch ih v hv
  | shrLoanDeadLeft ch hr v hv ih => exact chain_asShrLoanDeadLeft?_uses ch ih v hv
  | mutLoanRight ch hr v hv ih => exact chain_asMutLoanRight?_uses ch ih v hv
  | mutLoanRightFront ch hr v hv ih =>
      exact chain_asMutLoanRightFirstScan?_uses ch ih v hv
  | loanCancel ch hr v hv ih => exact chain_asLoanCancel?_uses ch ih v hv
  | loanCancelBlk ch hr v hv ih => exact chain_asLoanCancelBlk?_uses ch ih v hv
  | mutBorrowSplice ch hr v hv hk h ih =>
      exact allUses_append _ _
        (chain_mono_allUses hk _ (chain_asMutBorrowBlkF?_uses_current ch ih v hv))
        ⟨trivial, chain_mono_allUses hk _
          (reverse_allUses _ (chain_asMutBorrowBlkF?_uses_promise ch ih v hv))⟩
  | mutBorrowSpliceEnd ch hr v hv h ih =>
      exact allUses_append _ _
        (chain_asMutBorrowBlkF?_uses_current ch ih v hv)
        ⟨trivial, reverse_allUses _
          (chain_asMutBorrowBlkF?_uses_promise ch ih v hv)⟩
  | covHalfMutLoanRight ch hr v hv ih =>
      -- Lane C (H4): the invariant covariant-half `mutLoanRight` descent.
      exact chain_asMutLoanRight?_uses _
        (InvSplit.GenChain.covHalfS_uses trivial ch ih) v hv
  | conHalfMutLoanDeadLeft ch hr v hv ih =>
      exact chain_asMutLoanDeadLeft?_uses _
        (InvSplit.GenChain.conHalfS_uses trivial ch ih) v hv
  | covHalfMutLoanDeadLeft ch hr v hv ih =>
      exact chain_asMutLoanDeadLeft?_uses _
        (InvSplit.GenChain.covHalfS_uses trivial ch ih) v hv
  | conHalfMutLoanRight ch hr v hv ih =>
      exact chain_asMutLoanRight?_uses _
        (InvSplit.GenChain.conHalfS_uses trivial ch ih) v hv
  | covHalfMutBorrowPromise ch hr v hv ih =>
      exact chain_asMutBorrow?_uses_promise _
        (InvSplit.GenChain.covHalfS_uses trivial ch ih) v hv
  | covHalfMutBorrowCurrent ch hr v hv ih =>
      exact chain_asMutBorrow?_uses_current _
        (InvSplit.GenChain.covHalfS_uses trivial ch ih) v hv
  | conHalfMutBorrowPromise ch hr v hv ih =>
      exact chain_asMutBorrow?_uses_promise _
        (InvSplit.GenChain.conHalfS_uses trivial ch ih) v hv
  | conHalfMutBorrowCurrent ch hr v hv ih =>
      exact chain_asMutBorrow?_uses_current _
        (InvSplit.GenChain.conHalfS_uses trivial ch ih) v hv

/-- ✅✅ **§71.4's `declSub` vacuity, UNCONDITIONALLY** — every reachable chain
    uses no `declSub` element, with **no** hypothesis.

    §72.4 proved this modulo four descents; §73 closed all four.  The residue row
    "a `declSub` block over any loan/borrow" is therefore **vacuous** on reachable
    chains.

    ⚠ This does *not* close the `sorry`: it shows one of the blocking rows can
    never occur, which is not the same as showing the fallback unreachable. -/
theorem reachable_allUses_noDeclSub_uncond {Γ : LftCtx} {p : Variance}
    {a b : Value} {c : GenChain D Δ Γ p a b} (hr : c.Reachable) :
    c.AllUses NDS :=
  reachable_allUses_noDeclSub ⟨⟩ hr

/-- ⚠ **The `normalise` case, isolated** — the single fact §72 added, and the
    single fact §71.4 proved could not be had before it.  Compare
    `declSubFree_of_reachable_forces_normalised` in §11, which is the statement
    that this was *impossible* while `Normalised` was silent about
    constructors. -/
theorem normalise_preserves_allUses {p : Variance} {a b : Value}
    {ch : GenChain D Δ Γ p a b} (w : Normalised ch) (S : GenKinds)
    (h : ch.AllUses S) : w.1.AllUses S := w.2.2.2.2.2.2.2 S h


end DeclSubVacuity13

end Coverage
end BorrowCheck.BC
