/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.BlockAdjacency —
  **was a scratch experiment; now load-bearing.**

  ⛔ **STALE AS OF THE PROMOTION — this module IS now in the shipped `BC`
  closure** (`lake build BC`, via `BC/Proofs/Transitivity.lean` →
  `Scratch/Assembly.lean`).  It stays under `Scratch/` and stays registered in
  `Scratch.lean`, so it is now checked by **both** targets; but it is no longer
  "outside the construction", and a change here can redden `lake build BC`.

  Item (d), the reachability question left open by
  `reports/report-d-investigation.md` §D.2.4:

  > Is a `Gen.subst` block ever **reachably** adjacent to a special element (an
  > introduction, an elimination or a gate)?

  `Scratch/BlockComparison.lean` §8 shows that if it is, the two walks of
  `Scratch/ChainCombination.lean` cannot be generalised to blocks, because their
  three dispatch rows conclude that a pair redex fires and no pair containing a
  block is ever a redex.

  The answer proved here is **yes**, in **one descent from the compose entry**,
  and the mechanism is a *fork inside one view*:

  > `Gen.asAdtField?` treats the four ADT rules **asymmetrically**.
  > `Subtype-Adt` is folded on both sides and has no field premises, so the view
  > manufactures a **block** for it (`Gen.adtBlockFields?`).  The other three
  > state their fields **as premises**, so the view hands back those premises
  > **verbatim** (`Gen.baseAdtFields?`) — and a premise is an arbitrary
  > derivation, so it may be an introduction, an elimination or a gate.

  A two-element entry chain `Subtype-Cons-Adt` then `Subtype-Adt` therefore
  descends, in one step, to a field chain whose **head is a special** and whose
  **tail is a block**.  Both elements are forced: nothing in `AdtBlockOk`, in
  `Gen.baseAdtFields?`'s constructor-index guard, or in `Normalised` separates
  them.

  ⚠ This is the opposite of the (b) outcome, where a guard immediately in front
  of the analogous configuration (`splice?`'s `Fresh` demand) made it vacuous.
  Here the guards were looked for and are **absent**: §1 records the three that
  were checked and what each fails to exclude.

  Nothing here is imported by `BorrowCheck.BC`.  It contains **no `sorry`** and
  **no `axiom`**.  ⚠ Every declaration is **new**; no existing declaration is
  modified.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.BlockComparison
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace Coverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the guards that were checked, and what each fails to exclude

Per the standing instruction to look for a guard *in front of* the adjacency
rather than for a construction that produces it, three were examined:

| guard | what it demands | does it separate block from special? |
|---|---|---|
| `AdtBlockOk` (`Step/Fields.lean:1511`) | `D.WellFormed`, both endpoints well formed, `ctor` in range | ⚠ **no** — all four are already carried by `composeFuel` |
| `Gen.baseAdtFields?`'s `dite` (`:1852`) | the element's own constructor index equals the dispatched `ctor` | ⚠ **no** — it constrains *which* fields, not *what shape* they are |
| `Normalised` / `GenChain.Normal` | no block over `.var`, `.lit` or `.bot` | ⚠ **no** — a block over any other declared type survives |

⚠ A fourth was checked and *is* a real restriction, but not one that helps:
`GenChain.Reachable.normalise` transfers constructor sets **forwards only**
(`ch.AllUses S → c'.AllUses S`), so normalisation can never *introduce* a block.
That is why the adjacency has to come from a descent, and §4 is the descent. -/

/-! ## §2 — the two casts, transported

Both are `subst`-defined (`Step/Shapes.lean:862`, `Step/Adt.lean:492`), so they
change no constructor and every constructor-set predicate transports. -/

theorem Gen.castParts_uses {p : Variance} {x x' y y' : Value} (hx : x = x')
    (hy : y = y') (g : Gen D Δ Γ p x y) (S : GenKinds) :
    (Gen.castParts hx hy g).1.Uses S ↔ g.Uses S := by
  subst hx
  subst hy
  exact Iff.rfl

theorem GenChain.castEnds_allUses {p : Variance} {x x' y y' : Value}
    (hx : x = x') (hy : y = y') (c : GenChain D Δ Γ p x y) (S : GenKinds) :
    (GenChain.castEnds hx hy c).1.AllUses S ↔ c.AllUses S := by
  subst hx
  subst hy
  exact Iff.rfl

/-! ## §3 — the fork, at the element level

The whole answer is that one view sends two of the four ADT rules to different
kinds of object. -/

/-- ✅ **`Subtype-Cons-Adt` hands its field premises back verbatim.**  The field
    element *is* `Gen.base` of the rule's own premise, so whatever class the
    premise has, the field element has.

    ⚠ This is the decisive fact: the premise is an **arbitrary** `SubtypeT`, so
    it may be `Subtype-MutableLoan-Same` (an introduction),
    `Subtype-MutableLoan-Dead-Left` (an elimination) or `Subtype-Bot` (a
    gate). -/
theorem consAdt_field_cls
    {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs τf : List Value} {a b : Value}
    (s : Nat) (hv : a = .cons T n αs τs υs) (hv' : b = .adt T αs' τs')
    (hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlenυ : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k])
    (c : Cls) (hcls : ∀ k (hk : k < υs.length), (hf k hk).cls? = some c) :
    ∀ w ∈ Gen.baseAdtFields? (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant) n
      (SubtypeVT.covariant (SubtypeT.consAdt s hv hv' hadt hn hft hlenυ hf)),
      ∀ k hk hk', (w.fs k hk hk').cls? = some c := by
  intro w hw k hk hk'
  simp only [Gen.baseAdtFields?, SubtypeVT.adtFields?, SubtypeT.adtFields?] at hw
  simp only [dite_true, Option.mem_def, Option.some.injEq] at hw
  subst hw
  exact hcls k hk

/-- …and the same fact in the form §4 consumes: a special premise gives a field
    element with **no family**, so the field chain is not all-comparison. -/
theorem consAdt_field_famB
    {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs τf : List Value} {a b : Value}
    (s : Nat) (hv : a = .cons T n αs τs υs) (hv' : b = .adt T αs' τs')
    (hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlenυ : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k])
    (hfam : ∀ k (hk : k < υs.length), (hf k hk).fam? = none) :
    ∀ w ∈ Gen.baseAdtFields? (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant) n
      (SubtypeVT.covariant (SubtypeT.consAdt s hv hv' hadt hn hft hlenυ hf)),
      ∀ k hk hk', (w.fs k hk hk').famB? = none := by
  intro w hw k hk hk'
  simp only [Gen.baseAdtFields?, SubtypeVT.adtFields?, SubtypeT.adtFields?] at hw
  simp only [dite_true, Option.mem_def, Option.some.injEq] at hw
  subst hw
  exact hfam k hk

/-- ✅ **`Subtype-Adt` manufactures a block instead.**  It is folded on both
    sides and has no field premises at all, so the view supplies
    `Gen.adtBlockField` — which is not a `base`
    (`ForgetCoverage.adtBlockField_not_uses_allBase`). -/
theorem adt_field_not_allBase
    {T : String} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    {a b : Value} {ctor : Nat}
    (hv : a = .adt T αs τs) (hv' : b = .adt T αs' τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] (αs'[i]'(by omega)))
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (hb : AdtBlockOk D Δ T αs αs' τs τs' ctor) :
    ∀ w ∈ Gen.baseAdtFields? (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant) ctor
      (SubtypeVT.covariant (SubtypeT.adt hv hv' hlenα hα hlenτ hτ)),
      ∀ k hk hk', ¬ (w.fs k hk hk').Uses GenKinds.allBase := by
  intro w hw k hk hk'
  simp only [Gen.baseAdtFields?, SubtypeVT.adtFields?, SubtypeT.adtFields?,
    Gen.adtBlockFields?, dif_pos hb, Option.map_some, Option.mem_def,
    Option.some.injEq] at hw
  subst hw
  rw [Gen.castParts_uses]
  exact adtBlockField_not_uses_allBase hb hlenα hα hlenτ hτ k
    (by simpa [TypeDecl.fieldTypes] using hk)

/-! ## §4 — the chain assembly

`GenChain.asAdtField?` on `.cons g t` builds each field chain as
`.cons (g's field) (castEnds (t's field))` (`Step/Fields.lean:2314-2328`).  So
the head of every field chain is the head element's field, **uncast**, and the
tail is the tail's field chain under a `subst`-defined cast. -/

/-- ✅ A special at the head of the parent puts a **classless** element at the
    head of every field chain — so the field chain is not all-comparison. -/
theorem fieldChain_cons_not_allComparisonB {p : Variance} {a m b : Value}
    (hD : D.WellFormed) (ctor : Nat) (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b)
    (hg : ∀ w₀ ∈ g.asAdtField? hD ctor, ∀ k hk hk',
      (w₀.fs k hk hk').famB? = none) :
    ∀ w ∈ (GenChain.cons g t).asAdtField? hD ctor, ∀ k hk hk',
      ¬ GenChain.AllComparisonB (w.fs k hk hk') := by
  intro w hw k hk hk' hall
  simp only [GenChain.asAdtField?] at hw
  cases hgf : Gen.asAdtField? hD ctor g with
  | none =>
      rw [hgf] at hw
      exact absurd hw (by simp)
  | some w₀ =>
      cases hvf : GenChain.asAdtField? hD ctor t with
      | none =>
          rw [hgf, hvf] at hw
          exact absurd hw (by simp)
      | some v =>
          rw [hgf, hvf, Option.mem_def, Option.some.injEq] at hw
          subst hw
          have hhead := hall.1
          rw [hg w₀ (by rw [hgf]; rfl) k hk _] at hhead
          exact absurd hhead (by simp)

/-- ✅ …and a block anywhere in the tail keeps the field chain off the all-`base`
    domain, the cast notwithstanding. -/
theorem fieldChain_cons_not_allBase {p : Variance} {a m b : Value}
    (hD : D.WellFormed) (ctor : Nat) (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b)
    (ht : ∀ v ∈ GenChain.asAdtField? hD ctor t, ∀ k hk hk',
      ¬ (v.fs k hk hk').AllUses GenKinds.allBase) :
    ∀ w ∈ (GenChain.cons g t).asAdtField? hD ctor, ∀ k hk hk',
      ¬ (w.fs k hk hk').AllUses GenKinds.allBase := by
  intro w hw k hk hk' hall
  simp only [GenChain.asAdtField?] at hw
  cases hgf : Gen.asAdtField? hD ctor g with
  | none =>
      rw [hgf] at hw
      exact absurd hw (by simp)
  | some w₀ =>
      cases hvf : GenChain.asAdtField? hD ctor t with
      | none =>
          rw [hgf, hvf] at hw
          exact absurd hw (by simp)
      | some v =>
          rw [hgf, hvf, Option.mem_def, Option.some.injEq] at hw
          subst hw
          have htail := hall.2
          rw [GenChain.castEnds_allUses] at htail
          exact ht v (by rw [hvf]; rfl) k _ hk' htail

/-- A one-element parent: the field chain is the element's field. -/
theorem fieldChain_single_not_allBase {p : Variance} {a b : Value}
    (hD : D.WellFormed) (ctor : Nat) (g : Gen D Δ Γ p a b)
    (hg : ∀ w₀ ∈ g.asAdtField? hD ctor, ∀ k hk hk',
      ¬ (w₀.fs k hk hk').Uses GenKinds.allBase) :
    ∀ w ∈ (GenChain.single g).asAdtField? hD ctor, ∀ k hk hk',
      ¬ (w.fs k hk hk').AllUses GenKinds.allBase := by
  intro w hw k hk hk' hall
  simp only [GenChain.asAdtField?] at hw
  cases hgf : Gen.asAdtField? hD ctor g with
  | none =>
      rw [hgf] at hw
      exact absurd hw (by simp)
  | some w₀ =>
      rw [hgf, Option.mem_def, Option.some.injEq] at hw
      subst hw
      exact hg w₀ (by rw [hgf]; rfl) k hk hk' hall

/-! ## §5 — ⚠⚠ THE VERDICT: the adjacency is reachable, one descent from the
     compose entry

`GenChain.Reachable.entry` (`SubtypeTReachable.lean:70`) admits **any** two
composable covariant `base` elements.  Take the first to be `Subtype-Cons-Adt`
and the second `Subtype-Adt`: they compose, because the first ends folded
(`.cons T n ... -> .adt T ...`) and the second is folded on both sides.

One `GenChain.Reachable.adtField` descent then produces a field chain whose head
is the first rule's own field premise — **arbitrary, hence possibly a special** —
and whose tail is the second rule's manufactured **block**. -/

/-- ⚠⚠ **A reachable chain that holds a special next to a block**, obtained in a
    single descent from the compose entry.

    The conclusion is stated in the two predicates that matter rather than as a
    shape: the chain is **not** all-comparison (so `allComparisonB_covered` of
    `Scratch/BlockComparison.lean` does not apply to it) and **not** all-`base`
    (so `covBase_coveredOrLastGate` of `Scratch/ChainCombination.lean` does not
    apply either).  Together with the fact that both come from *adjacent*
    elements of a two-element chain, that is the adjacency.

    ⚠ The premises are the rules' own premises, left as hypotheses — so this is
    a statement about **every** declaration admitting the shape, not about a
    contrived one. -/
theorem block_special_adjacency_reachable
    {T : String} {n : Nat}
    {αs αs' αs'' : List (Option Lifetime)} {τs τs' τs'' υs τf : List Value}
    {a b c : Value} (hD : D.WellFormed) (st : Nat)
    (hv : a = .cons T n αs τs υs) (hv' : b = .adt T αs' τs')
    (hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlenυ : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k])
    (hfam : ∀ k (hk : k < υs.length), (hf k hk).fam? = none)
    (hw' : c = .adt T αs'' τs'')
    (hlenα : αs'.length = αs''.length)
    (hα : ∀ i (hi : i < αs'.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs'[i] (αs''[i]'(by omega)))
    (hlenτ : τs'.length = τs''.length)
    (hτ : ∀ j (hj : j < τs'.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs'[j] (τs''[j]'(by omega)))
    (hbk : AdtBlockOk D Δ T αs' αs'' τs' τs'' n) :
    ∀ w ∈ (GenChain.cons
        (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
          (.covariant (SubtypeT.consAdt st hv hv' hadt hn hft hlenυ hf)))
        (GenChain.single (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
          (.covariant (SubtypeT.adt hv' hw' hlenα hα hlenτ hτ))))).asAdtField?
        hD n,
      ∀ k hk hk',
        GenChain.Reachable (w.fs k hk hk') ∧
        ¬ GenChain.AllComparisonB (w.fs k hk hk') ∧
        ¬ (w.fs k hk hk').AllUses GenKinds.allBase := by
  intro w hw k hk hk'
  refine ⟨?_, ?_, ?_⟩
  case refine_1 =>
      exact GenChain.Reachable.adtField _ (GenChain.Reachable.entry _ _) hD n w
        hw k hk hk'
  case refine_2 =>
      refine fieldChain_cons_not_allComparisonB hD n _ _ ?_ w hw k hk hk'
      exact consAdt_field_famB st hv hv' hadt hn hft hlenυ hf hfam
  case refine_3 =>
      refine fieldChain_cons_not_allBase hD n _ _ ?_ w hw k hk hk'
      refine fieldChain_single_not_allBase hD n _ ?_
      exact adt_field_not_allBase hv' hw' hlenα hα hlenτ hτ hbk

/-! ## §6 — ⚠ anti-vacuity for §5 itself

§5's hypothesis `hfam` is **negative** ("the field premises have no family"),
and a negative hypothesis can be satisfied for the wrong reason — by there being
no field premises at all.  §6 replaces it by a **positive** one and exhibits a
rule that meets it, so the theorem cannot be vacuous in that way. -/

/-- An introduction has no family: the two are disjoint readings of the same
    nineteen-row table. -/
theorem SubtypeT.fam?_none_of_cls_intro {x y : Value} (h : SubtypeT D Δ Γ x y)
    (hc : h.cls? = some Cls.intro) : h.fam? = none := by
  cases h with
  | mutLoanSame _ _ _ => rfl
  | shrLoanRight _ _ _ => rfl
  | refl _ => rfl
  | box _ _ _ => exact absurd hc (by simp [SubtypeT.cls?])
  | tuple _ _ _ _ => exact absurd hc (by simp [SubtypeT.cls?])
  | mutLoan _ _ _ _ => exact absurd hc (by simp [SubtypeT.cls?])
  | shrLoan _ _ _ _ => exact absurd hc (by simp [SubtypeT.cls?])
  | mutBorrow _ _ _ _ _ => exact absurd hc (by simp [SubtypeT.cls?])
  | shrBorrow _ _ _ _ => exact absurd hc (by simp [SubtypeT.cls?])
  | adt _ _ _ _ _ _ => exact absurd hc (by simp [SubtypeT.cls?])
  | cons _ _ _ _ _ => exact absurd hc (by simp [SubtypeT.cls?])
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hc (by simp [SubtypeT.cls?])
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hc (by simp [SubtypeT.cls?])
  | mutLoanDeadLeft _ _ _ _ => rfl
  | shrLoanDeadLeft _ _ _ _ => rfl
  | bot _ _ _ _ => rfl
  | mutBorrowDeadRight _ _ _ _ _ => rfl
  | shrBorrowDeadRight _ _ _ _ => rfl
  | mutLoanRight _ _ _ _ => rfl

/-- ⚠ **The positive hypothesis is met by an actual rule.**
    `Subtype-MutableLoan-Same` is an introduction, so §6's hypothesis is not
    vacuous: it is discharged whenever a declared field type instantiates to a
    mutable loan. -/
theorem mutLoanSame_cls_intro {x y τ τ' : Value} {α : Option Lifetime}
    (hv : x = τ) (hv' : y = .mutLoan α τ') (hin : SubtypeT D Δ Γ τ τ') :
    (SubtypeT.mutLoanSame hv hv' hin).cls? = some Cls.intro := rfl

/-- ⚠⚠ **§5 with the hypothesis made positive.**  Every field premise of the
    `Subtype-Cons-Adt` element is an **introduction**; the reachable field chain
    therefore holds an introduction at its head and a block in its tail.

    ⚠ Non-vacuity has two parts and both are discharged: the hypothesis is met
    by `Subtype-MutableLoan-Same` (`mutLoanSame_cls_intro`), and the conclusion
    is non-empty exactly when the constructor has at least one field — which is
    the hypothesis `hne` below. -/
theorem block_intro_adjacency_reachable
    {T : String} {n : Nat}
    {αs αs' αs'' : List (Option Lifetime)} {τs τs' τs'' υs τf : List Value}
    {a b c : Value} (hD : D.WellFormed) (st : Nat)
    (hv : a = .cons T n αs τs υs) (hv' : b = .adt T αs' τs')
    (hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlenυ : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k])
    (hintro : ∀ k (hk : k < υs.length), (hf k hk).cls? = some Cls.intro)
    (hw' : c = .adt T αs'' τs'')
    (hlenα : αs'.length = αs''.length)
    (hα : ∀ i (hi : i < αs'.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs'[i] (αs''[i]'(by omega)))
    (hlenτ : τs'.length = τs''.length)
    (hτ : ∀ j (hj : j < τs'.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs'[j] (τs''[j]'(by omega)))
    (hbk : AdtBlockOk D Δ T αs' αs'' τs' τs'' n) :
    ∀ w ∈ (GenChain.cons
        (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
          (.covariant (SubtypeT.consAdt st hv hv' hadt hn hft hlenυ hf)))
        (GenChain.single (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
          (.covariant (SubtypeT.adt hv' hw' hlenα hα hlenτ hτ))))).asAdtField?
        hD n,
      ∀ k hk hk',
        GenChain.Reachable (w.fs k hk hk') ∧
        ¬ GenChain.AllComparisonB (w.fs k hk hk') ∧
        ¬ (w.fs k hk hk').AllUses GenKinds.allBase :=
  block_special_adjacency_reachable hD st hv hv' hadt hn hft hlenυ hf
    (fun k hk => SubtypeT.fam?_none_of_cls_intro (hf k hk) (hintro k hk))
    hw' hlenα hα hlenτ hτ hbk

/-- ✅ …and the head really is a special, not merely classless: the field
    element's class is the premise's class, `Cls.intro`. -/
theorem block_intro_adjacency_head_is_intro
    {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs τf : List Value} {a b : Value} (st : Nat)
    (hv : a = .cons T n αs τs υs) (hv' : b = .adt T αs' τs')
    (hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlenυ : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k])
    (hintro : ∀ k (hk : k < υs.length), (hf k hk).cls? = some Cls.intro) :
    ∀ w ∈ Gen.baseAdtFields? (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant) n
      (SubtypeVT.covariant (SubtypeT.consAdt st hv hv' hadt hn hft hlenυ hf)),
      ∀ k hk hk', (w.fs k hk hk').cls? = some Cls.intro :=
  consAdt_field_cls st hv hv' hadt hn hft hlenυ hf Cls.intro hintro

/-! ## §7 — ⚠⚠ crossing the boundary: does the adjacency reach the FALL-THROUGH?

§5 shows the adjacency is reachable.  That is **not** the same as the
fall-through being reachable: `composeFuel` tries nineteen guards in order, and
an earlier one may claim the chain first.  This section walks all nineteen.

The chain is the reachable shape of §5 in its own right: an introduction
(`Subtype-MutableLoan-Same`) followed by a **mutable-loan block**.  Its middle
value is the block's left endpoint, so the two compose.

⚠ Two things make the walk sound rather than a transcription exercise:

* `normaliseFullFlip` is checked to be the **identity** on this chain
  (`introBlock_normalises_to_itself`), so the guards really do run on it.  Every
  fuel argument in `normaliseFull` / `dropRefls` / `pushFlips` has the syntactic
  form `_ + 1`, and none of the three passes fires here, so this reduces even
  though the fuel is symbolic and the declaration is not concrete.
* Each `composeX` is `match <view> with | none => none | some => …`, so a
  declining view makes the guard decline definitionally.  **Seventeen** of the
  nineteen conjuncts are `rfl` — counted off the `refine` term of
  `introBlock_reaches_fallthrough` itself, which is
  `⟨rfl ×8, ?_, rfl ×9, ?_⟩` — the ninth being R1's positive
  `asMutLoanSame?` fact, and only `composeLoanCancel` needing the two block-redex
  lemmas of `Scratch/BlockComparison.lean` §8, because `Gen.pairContract?` hides
  its answer behind a classical `dite`.  ⛔ This said *"Eighteen of the nineteen
  are `rfl`"*: correct before R1's fold, off by one since.

⚠⚠ **CONJUNCT ORDER ≠ DISPATCH ORDER IN THIS SECTION — do not read positions off it.**
All six `…_reaches_fallthrough` theorems in this file state their nineteenth arm,
`composeMutLoanRightInv`, as the **fifteenth** conjunct — immediately after
`composeMutLoanRightContra` and before `composeForgetGate`.  `composeFuel` dispatches it
at **position 18**, between `composeForgetGateInv` and `composeLoanCancel`
(read off `composeFuel`'s own `match` cascade).  ⭐ Nothing is weaker for it: a
conjunction is order-insensitive, all nineteen arms are present, and each theorem's
`refine` term lines up with the order actually written.  ⛔ Recorded and deliberately
NOT tidied (`DOSSIER-comment-decay` §H/§P: preserve-don't-tidy) — reordering the
conjuncts would be a statement edit with no gain in strength, and the conjunct indices
are cited from other reports. -/

section FallThrough
variable {T_d : TypeDecl} {α₀ : Option Lifetime} {σ₀ : Value}
  {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {x : Value}

/-- ⚠⚠ **THE ANSWER — ⭐ NOW SUPERSEDED IN ITS NINTH CONJUNCT BY `lanefg2`'s R1 FOLD.**

    On the reachable shape of §5 — an introduction (`Subtype-MutableLoan-Same`)
    followed by a **mutable-loan block** — normalisation is the identity, and
    every one of `composeFuel`'s nineteen guards *used to* decline, so the chain
    reached the fall-through.  **That is exactly the gap R1 was written to
    close.**  `GenChain.asMutLoanSame?`'s new trailing-block arm
    `GenChain.endReadArm?` fires on precisely this `[introduction, mutable-loan
    block]` shape, so the introduction view no longer declines here.

    The theorem is therefore restated: the ninth conjunct — which asserted
    `composeMutLoanSame … = none` — is replaced by the positive fact
    `(GenChain.asMutLoanSame? c).isSome = true`, i.e. **the introduction guard's
    view now FIRES on the fall-through witness.**  Every other conjunct is
    unchanged, so what the theorem now says is: *eighteen guards still decline
    on this shape, and the nineteenth no longer does — the fall-through is
    closed at exactly one place, the one R1 targeted.*

    Seventeen of the remaining guards are `rfl`; only `composeLoanCancel` needs the
    two block-redex lemmas of `Scratch/BlockComparison.lean` §8, because
    `Gen.pairContract?` hides its answer behind a classical `dite`. -/
theorem introBlock_reaches_fallthrough
    {hv : WfVariance D false .covariant T_d (.mutLoan α₀ σ₀)}
    {hwf : (Value.mutLoan α₀ σ₀).WellFormed D T_d.boundTyVarCtx}
    {har : (Value.mutLoan α₀ σ₀).ArityOk D}
    {hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)}
    {hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))}
    {hok : SubstWfOk D T_d Δ τs τs'}
    {ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))}
    (hin : SubtypeT D Δ Γ x (σ₀.substDecl T_d αs τs)) :
    letI blk : Gen D Δ Γ .covariant
        ((Value.mutLoan α₀ σ₀).substDecl T_d αs τs)
        ((Value.mutLoan α₀ σ₀).substDecl T_d αs' τs') :=
      Gen.subst T_d (.mutLoan α₀ σ₀) αs αs' τs τs' hv hwf har hα hτsh hok ps
    letI gIntro : Gen D Δ Γ .covariant x
        ((Value.mutLoan α₀ σ₀).substDecl T_d αs τs) :=
      Gen.base (.covariant (SubtypeT.mutLoanSame (v₀ := x) rfl
        (by rw [Value.substDecl]) hin))
    letI c : GenChain D Δ Γ .covariant x
        ((Value.mutLoan α₀ σ₀).substDecl T_d αs' τs') :=
      GenChain.cons gIntro (GenChain.single blk)
    (∃ h, GenChain.normaliseFullFlip (c.decl + 1) c (Nat.lt_succ_self _)
        = .inr ⟨c, h⟩) ∧
    ∀ (hD : D.WellFormed) (hwa : x.WellFormed D Δ)
      (hwb : ((Value.mutLoan α₀ σ₀).substDecl T_d αs' τs').WellFormed D Δ)
      (hr : c.Reachable) (hf : c.Fresh)
      (hn : MLe c.measure c.measure ∧ c.Normal ∧ c.NoRefl ∧
        (∀ s ∈ c.roots, Roots.Covers c.roots s) ∧ c.nodes.Subperm c.nodes ∧
        c.FlipFree ∧ ∀ S : GenKinds, c.AllUses S → c.AllUses S)
      (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
      composeBox hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeTuple hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeAdt hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeField hD hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoan hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrLoan hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutBorrow hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrBorrow hD hwa c ⟨c, hn⟩ = none ∧
      (GenChain.asMutLoanSame? c).isSome = true ∧
      composeShrLoanRight hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanDeadLeft hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrLoanDeadLeft hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanRight hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanRightContra hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanRightInv hD hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeForgetGate hD hwa c ⟨c, hn⟩ rec = none ∧
      composeForgetGateContra hD hwb c ⟨c, hn⟩ rec = none ∧
      composeForgetGateInv hD hwa hwb c ⟨c, hn⟩ rec = none ∧
      composeLoanCancel hwa hwb c hr hf ⟨c, hn⟩ rec = none := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  intro hD hwa hwb hr hf hn rec
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, ?_⟩
  · -- ⭐ R1's trailing-block arm fires on the `[introduction, mutable-loan
    -- block]` witness: the head is a `Subtype-MutableLoan-Same` introduction and
    -- the block is a `subst` over a `.mutLoan` declared type.
    exact GenChain.asMutLoanSame?_cons_single_isSome_of_arm _ _
      (GenChain.endReadArm?_isSome _ _
        (Gen.asMutLoanSameLast?_isSome_mutLoanSame rfl
          (by rw [Value.substDecl]) hin) rfl)
  have hb : Gen.IsBlock (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      T_d (.mutLoan α₀ σ₀) αs αs' τs τs' hv hwf har hα hτsh hok ps) := trivial
  have hlc : GenChain.asLoanCancelBlk?
      (GenChain.cons
        (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
          (.covariant (SubtypeT.mutLoanSame (v₀ := x) rfl
            (by rw [Value.substDecl]) hin)))
        (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ)
          (p := .covariant) T_d (.mutLoan α₀ σ₀) αs αs' τs τs'
          hv hwf har hα hτsh hok ps))) = none := by
    -- ⚠ after the block-reading repoint the guard is `asLoanCancelBlk?`; it is
    -- still `none` because the block is over a **`mutLoan`**, which
    -- `Gen.asShrBorrowBlk?` cannot match, so `Gen.contractShrBlk?` never fires.
    simp only [GenChain.asLoanCancelBlk?, pairStep_none_of_blockR _ _ hb,
      Gen.pairContractBlk?_eq_none_of_noShrBorrow_base _ _
        (pairContract_none_of_blockR _ _ hb)
        (Gen.asShrBorrowF?_eq_none_of_src_ne _
          (by intro α τ; rw [Value.substDecl]; simp)) rfl]
  simp only [composeLoanCancel]
  split
  case h_1 => rfl
  case h_2 hsome => rw [hlc] at hsome; exact absurd hsome (by simp)

end FallThrough

/-! ## §7b — ⭐⭐ THE SHARED MIRROR OF §7: established here, then CLOSED by the
shared fold

⛔ RETIRED — this banner used to read *"R1 did **not** close it"*, and to say that
the shared-loan half *"was left as it was"* and that on the shared witness *"**all
nineteen guards still decline**"*.  ⭐ **That was true when it was written and is
FALSE now** — see `shrIntroBlock_reaches_fallthrough`'s docstring below, whose
**tenth** conjunct is the positive fact `(GenChain.asShrLoanRight? c).isSome =
true`.  ⚠ Do not quote this section as an all-guards-decline result.

What the section settled is still worth reading.  R1 folded the trailing-block end
read into `GenChain.asMutLoanSame?` only, leaving the shared-loan half —
`GenChain.asShrLoanRight?` / guard #10 `composeShrLoanRight` — as it was, and the
question was whether that asymmetry was **deliberate** (the shared half is never
in this position) or an **oversight** (the same fall-through exists on the shared
side).

The answer was the second, proved the same way §7 proves its mutable twin: on the
concrete `[Subtype-SharedLoan-Right introduction, shared-loan block]` chain,
normalisation is the identity and every guard declined.  ⭐ **On exactly that
evidence `GenChain.shrEndReadArm?` was folded into `GenChain.asShrLoanRight?`
(`Step/Loans.lean:2551`), so the tenth guard's view now FIRES here**: eighteen of
the nineteen still decline, and the tenth no longer does.

⚠ The two theorems are deliberately stated side by side so the symmetry — broken
by R1, restored by the shared fold — is readable off the conclusions alone:

| | `introBlock_reaches_fallthrough` (§7) | `shrIntroBlock_reaches_fallthrough` (here) |
|---|---|---|
| head | `Subtype-MutableLoan-Same` | `Subtype-SharedLoan-Right` |
| block declared type | `.mutLoan α₀ σ₀` | `.shrLoan α₀ σ₀` |
| guard #9 `asMutLoanSame?` | **`isSome = true`** (R1's arm fires) | `= none` |
| guard #10 `asShrLoanRight?` | `= none` (`composeShrLoanRight` declines) | **`isSome = true`** (the shared arm fires) |
| verdict | closed by R1 | ✅ **closed by the shared fold** |

⚠ Reachability is not re-derived here: §5's `block_intro_adjacency_reachable`
constrains its head only by `(hf k hk).cls? = some Cls.intro`, and
`shrLoanRight_cls_intro` below discharges that for the shared rule exactly as
`mutLoanSame_cls_intro` does for the mutable one.  So the shared adjacency is
reachable by the *identical* one-descent-from-entry route. -/

section FallThroughShared
variable {T_d : TypeDecl} {α₀ : Option Lifetime} {σ₀ : Value}
  {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {x : Value}

/-- ✅ **Non-vacuity of §5's head hypothesis on the shared side.**  The mirror of
    `mutLoanSame_cls_intro`: `Subtype-SharedLoan-Right` is an introduction too,
    so `block_intro_adjacency_reachable` admits it as a field premise. -/
theorem shrLoanRight_cls_intro {y τ τ' : Value} {α : Option Lifetime}
    (hv : x = τ) (hv' : y = .shrLoan α τ') (hin : SubtypeT D Δ Γ τ τ') :
    (SubtypeT.shrLoanRight hv hv' hin).cls? = some Cls.intro := rfl

/-- ✅⭐⭐ **THE SHARED FALL-THROUGH — ESTABLISHED HERE, THEN CLOSED BY THE SHARED FOLD.**
    The exact mirror of `introBlock_reaches_fallthrough`, with `.mutLoan` replaced by
    `.shrLoan` throughout: an introduction (`Subtype-SharedLoan-Right`) followed by a
    **shared-loan block**.  Normalisation is the identity.

    ⛔ RETIRED — this docstring used to open *"⚠⚠ **THE SHARED FALL-THROUGH IS STILL
    OPEN** … **every one of `composeFuel`'s nineteen guards declines** — the ninth
    included, because R1's arm reads `Gen.asMutLoanSameLast?` of the head and a
    shared-loan introduction answers `none` there."*  ⭐ **That was true when it was
    written and is FALSE now**, and the theorem below has been restated accordingly: its
    **tenth** conjunct is the positive fact `(GenChain.asShrLoanRight? c).isSome = true`.
    ⚠ Do not quote this theorem as an all-guards-decline result.

    ⭐⭐ **The evidence did its job — this is the R1 pattern repeating.**  This chain was
    the evidence that R1's mutable/shared asymmetry was an *oversight*, not a semantic
    distinction: both ingredients already existed on the shared side
    (`Gen.asShrLoanRightLast?`, `Gen.asShrLoanBlk?`), the coercion rebuild is the mirror
    rule, and `GenChain.Reachable.shrLoanRight` already covered the child a shared arm
    would return.  `GenChain.shrEndReadArm?` was subsequently folded into
    `GenChain.asShrLoanRight?` (`Step/Loans.lean`) on the strength of exactly that
    argument, and **the guard now claims this chain**.  So what the theorem says today is:
    *the other eighteen guards still decline on this shape, and the tenth no longer does —
    the fall-through is closed at exactly one place, the one the shared fold targeted.*

    Seventeen of the remaining guards are `rfl`; only `composeLoanCancel` needs the
    block-redex lemmas of `Scratch/BlockComparison.lean` §8, because `Gen.pairContract?`
    hides its answer behind a classical `dite`. -/
theorem shrIntroBlock_reaches_fallthrough
    {hv : WfVariance D false .covariant T_d (.shrLoan α₀ σ₀)}
    {hwf : (Value.shrLoan α₀ σ₀).WellFormed D T_d.boundTyVarCtx}
    {har : (Value.shrLoan α₀ σ₀).ArityOk D}
    {hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)}
    {hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))}
    {hok : SubstWfOk D T_d Δ τs τs'}
    {ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))}
    (hin : SubtypeT D Δ Γ x (σ₀.substDecl T_d αs τs)) :
    letI blk : Gen D Δ Γ .covariant
        ((Value.shrLoan α₀ σ₀).substDecl T_d αs τs)
        ((Value.shrLoan α₀ σ₀).substDecl T_d αs' τs') :=
      Gen.subst T_d (.shrLoan α₀ σ₀) αs αs' τs τs' hv hwf har hα hτsh hok ps
    letI gIntro : Gen D Δ Γ .covariant x
        ((Value.shrLoan α₀ σ₀).substDecl T_d αs τs) :=
      Gen.base (.covariant (SubtypeT.shrLoanRight (v₀ := x) rfl
        (by rw [Value.substDecl]) hin))
    letI c : GenChain D Δ Γ .covariant x
        ((Value.shrLoan α₀ σ₀).substDecl T_d αs' τs') :=
      GenChain.cons gIntro (GenChain.single blk)
    (∃ h, GenChain.normaliseFullFlip (c.decl + 1) c (Nat.lt_succ_self _)
        = .inr ⟨c, h⟩) ∧
    ∀ (hD : D.WellFormed) (hwa : x.WellFormed D Δ)
      (hwb : ((Value.shrLoan α₀ σ₀).substDecl T_d αs' τs').WellFormed D Δ)
      (hr : c.Reachable) (hf : c.Fresh)
      (hn : MLe c.measure c.measure ∧ c.Normal ∧ c.NoRefl ∧
        (∀ s ∈ c.roots, Roots.Covers c.roots s) ∧ c.nodes.Subperm c.nodes ∧
        c.FlipFree ∧ ∀ S : GenKinds, c.AllUses S → c.AllUses S)
      (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
      composeBox hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeTuple hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeAdt hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeField hD hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoan hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrLoan hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutBorrow hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrBorrow hD hwa c ⟨c, hn⟩ = none ∧
      composeMutLoanSame hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      (GenChain.asShrLoanRight? c).isSome = true ∧
      composeMutLoanDeadLeft hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrLoanDeadLeft hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanRight hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanRightContra hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanRightInv hD hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeForgetGate hD hwa c ⟨c, hn⟩ rec = none ∧
      composeForgetGateContra hD hwb c ⟨c, hn⟩ rec = none ∧
      composeForgetGateInv hD hwa hwb c ⟨c, hn⟩ rec = none ∧
      composeLoanCancel hwa hwb c hr hf ⟨c, hn⟩ rec = none := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  intro hD hwa hwb hr hf hn rec
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, ?_⟩
  · -- ⭐⭐ THE SHARED ARM FIRES ON THIS WITNESS.  When §7b was written the tenth
    -- guard declined here and the shape reached the fall-through; `lanefg3` then
    -- folded `GenChain.shrEndReadArm?` into `asShrLoanRight?` on the strength of
    -- exactly that evidence, and the guard now claims the chain.  This conjunct
    -- is the machine-checked confirmation that the shared fold closes the gap
    -- this theorem established — the exact mirror of §7's ninth conjunct.
    exact GenChain.asShrLoanRight?_cons_single_isSome_of_arm _ _
      (GenChain.shrEndReadArm?_isSome _ _
        (Gen.asShrLoanRightLast?_isSome_shrLoanRight rfl
          (by rw [Value.substDecl]) hin) rfl)
  have hb : Gen.IsBlock (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      T_d (.shrLoan α₀ σ₀) αs αs' τs τs' hv hwf har hα hτsh hok ps) := trivial
  have hlc : GenChain.asLoanCancelBlk?
      (GenChain.cons
        (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
          (.covariant (SubtypeT.shrLoanRight (v₀ := x) rfl
            (by rw [Value.substDecl]) hin)))
        (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ)
          (p := .covariant) T_d (.shrLoan α₀ σ₀) αs αs' τs τs'
          hv hwf har hα hτsh hok ps))) = none := by
    -- the block is over a **`shrLoan`**, which `Gen.asShrBorrowBlk?` cannot
    -- match (it wants a `shrBorrow`), so `Gen.contractShrBlk?` never fires.
    simp only [GenChain.asLoanCancelBlk?, pairStep_none_of_blockR _ _ hb,
      Gen.pairContractBlk?_eq_none_of_noShrBorrow_base _ _
        (pairContract_none_of_blockR _ _ hb)
        (Gen.asShrBorrowF?_eq_none_of_src_ne _
          (by intro α τ; rw [Value.substDecl]; simp)) rfl]
  simp only [composeLoanCancel]
  split
  case h_1 => rfl
  case h_2 hsome => rw [hlc] at hsome; exact absurd hsome (by simp)

/-- ⭐⭐ **The shared fall-through witness lives in the `decl > 0` region.**

    `laneguard3` localised §458: `MLt` is lexicographic and tests `decl` first,
    and `rec`'s output provably cannot move `decl` (`spliceChain_decl_eq` — the
    gate output enters only under `Gen.base`, and `Gen.declSize (.base _) = 0`).
    So **every `rec`-driven decline has `decl = 0`**, and the `decl > 0` region is
    immune to that mechanism.

    This chain contains a `Gen.subst` block, and
    `Gen.declSize (.subst _ σ …) = sizeOf σ > 0`, so its `decl` is strictly
    positive.  ⇒ ⭐ **The shared-loan gap is NOT of H3's kind and the gate-walk
    redesign will not reach it**; it is a shape-driven decline in precisely the
    region where `rec` cannot operate.  Together with §7's mutable twin — same
    region, already fixed by R1 — this shows the region was never empty and was
    repaired on one half only. -/
theorem shrIntroBlock_decl_pos
    {hv : WfVariance D false .covariant T_d (.shrLoan α₀ σ₀)}
    {hwf : (Value.shrLoan α₀ σ₀).WellFormed D T_d.boundTyVarCtx}
    {har : (Value.shrLoan α₀ σ₀).ArityOk D}
    {hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)}
    {hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))}
    {hok : SubstWfOk D T_d Δ τs τs'}
    {ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))}
    (hin : SubtypeT D Δ Γ x (σ₀.substDecl T_d αs τs)) :
    0 < (GenChain.cons
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.shrLoanRight (v₀ := x) rfl
          (by rw [Value.substDecl]) hin)))
      (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        T_d (.shrLoan α₀ σ₀) αs αs' τs τs' hv hwf har hα hτsh hok ps))).decl := by
  simp only [GenChain.decl, Gen.declSize, Value.shrLoan.sizeOf_spec]
  omega

end FallThroughShared

/-! ## §8 — ⚠⚠ ROW 2, re-examined: it fails for the **same** reason as row 3

`reports/report-d-investigation.md` §D.5 rejected extending `Gen.pairStep?` to
blocks, but argued it for **row 3** (comparison-then-elimination).  The
*reachable* failure of §7 is **row 2** (introduction-then-comparison), whose
replacement moves the introduction rightwards and might not have needed the
block's content at all.  So the argument was re-run.

Row 2 at the `base` level (`Gen.pairStep?_isSome_row2`, `Step/Loans.lean:3711`)
takes `Subtype-MutableLoan-Same` then `Subtype-MutableLoan`, and rebuilds the
pair as

* `left`  := the introduction's own premise, and
* `right` := `Subtype-MutableLoan-Same` applied to **the comparison's premise**
  `hin' : SubtypeT D Δ Γ τ₂ τ₃`.

So the replacement *does* consume the second element's premise — as a
**`SubtypeT`**.  And a block's "premise" is its **content**, which
`Gen.asMutLoanBlk?` supplies as a `Gen`.  The lemma below is the crux: that
content is itself a **block**, never a rule.

> ⚠⚠ **Row 2 therefore fails exactly as row 3 does.**  `SubtypeT.mutLoanSame`
> demands a `SubtypeT` premise; a mutable-loan block hands back a `Gen.subst`.
> The only bridge is `Gen.denote`, and `Gen.mass (.base h) = h.size` against
> `Gen.mass (.subst … σ …) = Value.declOccW …` is precisely the unbounded
> quantity `Gen` exists to keep symbolic.
>
> **My §D.5 refutation was argued about the wrong row but is right about this
> one too, and for the same reason.** -/

/-- ⚠⚠ **The content of a mutable-loan block is itself a block.**  This is what
    row 2 would need as a `SubtypeT` premise and cannot have. -/
theorem mutLoanBlock_content_isBlock {p : Variance} {T_d : TypeDecl}
    {α₀ : Option Lifetime} {σ₀ : Value} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value} {hv hwf har hα hτsh hok ps} :
    ∀ w ∈ (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p)
        T_d (.mutLoan α₀ σ₀) αs αs' τs τs' hv hwf har hα hτsh hok
        ps).asMutLoanBlk?,
      Gen.IsBlock w.2.2.2.2.2.2.2.1 := by
  intro w hw
  rw [Option.mem_def] at hw
  injection hw with e
  subst e
  exact trivial

/-! ## §9 — the weld's transport lemmas

§7's guard walk is stated on the clean chain [introduction, mutable-loan block];
§5's reachable object is the **field chain** of an `adtField` descent, whose tail
sits under a `GenChain.castEnds` and whose block sits under a `Gen.castParts`.
Both casts are `subst`-defined, so they change no constructor.  ⚠ These are the
two lemmas the identification needs; the identification itself is **not** made
here — see the report. -/

/-- A chain that is a single mutable-loan block. -/
def _root_.BorrowCheck.BC.GenChain.IsSingleMutLoanBlock {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => Gen.IsMutLoanBlock g
  | _, _, .cons _ _ => False

theorem Gen.castParts_isMutLoanBlock {p : Variance} {x x' y y' : Value}
    (hx : x = x') (hy : y = y') (g : Gen D Δ Γ p x y) :
    Gen.IsMutLoanBlock (Gen.castParts hx hy g).1 ↔ Gen.IsMutLoanBlock g := by
  subst hx
  subst hy
  exact Iff.rfl

theorem GenChain.castEnds_isSingleMutLoanBlock {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (c : GenChain D Δ Γ p x y) :
    (GenChain.castEnds hx hy c).1.IsSingleMutLoanBlock ↔
      c.IsSingleMutLoanBlock := by
  subst hx
  subst hy
  exact Iff.rfl

/-! ## §10 — the weld: the guard walk over a SHAPE, not a term

§7 states the walk on the concrete chain
`.cons (Gen.base (.covariant (mutLoanSame …))) (.single (Gen.subst …))`.  §5's
reachable object has the same shape but its tail sits under a `GenChain.castEnds`
and its block under a `Gen.castParts`.  §10 restates the walk over two **shape
predicates**, so the casts of §9 transport it.

⚠ The obstacle, hit three times in this session and worked around the same way
each time: `cases` on a `Gen` at a **fixed** `.covariant` fails dependent
elimination, because `Gen.flip` concludes at `p.reverse` and
`covariant = p.reverse` has no solution.  So the element profile is stated at
**general `p`**, where `cases` goes through, and instantiated afterwards. -/

/-- A `base` element applying `Subtype-MutableLoan-Same` — the introduction the
    reachable field chain puts at its head. -/
def _root_.BorrowCheck.BC.Gen.IsMutLoanSameBase {p : Variance} {a b : Value} :
    Gen D Δ Γ p a b → Prop
  | .base (.covariant (.mutLoanSame _ _ _)) => True
  | _ => False

/-- ⭐ **The shared mirror**: a `base` element applying `Subtype-SharedLoan-Right`
    — the introduction the *shared* fall-through's reachable field chain puts at
    its head.  Used by `shrFallthrough_reachable_fresh` (§19b) to discharge the
    reachability obligation for the shared-loan `[intro, block]` shape. -/
def _root_.BorrowCheck.BC.Gen.IsShrLoanRightBase {p : Variance} {a b : Value} :
    Gen D Δ Γ p a b → Prop
  | .base (.covariant (.shrLoanRight _ _ _)) => True
  | _ => False

/-- ✅ **The introduction's element profile**, at general `p`.  Eleven views,
    every one `none`: an introduction is read by no comparison view, no
    elimination view, no gate view and no ADT view. -/
theorem mutLoanSameBase_elemProfile {p : Variance} {a b : Value}
    (hD : D.WellFormed) (ctor : Nat) (g : Gen D Δ Γ p a b)
    (hg : Gen.IsMutLoanSameBase g) :
    (∀ h, (g.asBoxB? h) = none) ∧ (∀ h, (g.asTupleB? h) = none) ∧
    g.asMutLoanB? = none ∧ g.asShrLoanB? = none ∧
    g.asMutBorrowB? = none ∧ g.asShrBorrowB? = none ∧
    g.asAdtHeader? = none ∧ Gen.asAdtField? hD ctor g = none ∧
    g.asMutLoanDeadLeftFirst? = none ∧ g.asShrLoanDeadLeftFirst? = none ∧
    g.asMutLoanRightLast? = none := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | flip _ => exact absurd hg id
  | both _ _ => exact absurd hg id
  | base h =>
      cases h with
      | contravariant _ => exact absurd hg id
      | invariant _ _ => exact absurd hg id
      | covariant h₀ =>
          cases h₀ with
          | mutLoanSame _ _ _ =>
              exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                rfl, rfl, rfl⟩
          | refl _ => exact absurd hg id
          | box _ _ _ => exact absurd hg id
          | tuple _ _ _ _ => exact absurd hg id
          | mutLoan _ _ _ _ => exact absurd hg id
          | shrLoan _ _ _ _ => exact absurd hg id
          | mutBorrow _ _ _ _ _ => exact absurd hg id
          | shrBorrow _ _ _ _ => exact absurd hg id
          | adt _ _ _ _ _ _ => exact absurd hg id
          | cons _ _ _ _ _ => exact absurd hg id
          | consAdt _ _ _ _ _ _ _ _ => exact absurd hg id
          | adtStruct _ _ _ _ _ _ _ _ => exact absurd hg id
          | shrLoanRight _ _ _ => exact absurd hg id
          | mutLoanDeadLeft _ _ _ _ => exact absurd hg id
          | shrLoanDeadLeft _ _ _ _ => exact absurd hg id
          | mutLoanRight _ _ _ _ => exact absurd hg id
          | bot _ _ _ _ => exact absurd hg id
          | mutBorrowDeadRight _ _ _ _ _ => exact absurd hg id
          | shrBorrowDeadRight _ _ _ _ => exact absurd hg id

/-- ✅ **The block's remaining views**, from the tree's own
    `elevenViews_none_of_notBase`: a non-`base` is read by none of them. -/
theorem mutLoanBlock_notBase {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : Gen.IsMutLoanBlock g) : NotBase g := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact trivial
  | base _ => exact absurd hg id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | flip _ => exact absurd hg id
  | both _ _ => exact absurd hg id

theorem isBlock_notBase {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : Gen.IsBlock g) : NotBase g := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact trivial
  | base _ => exact absurd hg id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | flip _ => exact absurd hg id
  | both _ _ => exact absurd hg id

theorem isBlock_isRefl {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : Gen.IsBlock g) : g.isRefl? = none := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | base _ => exact absurd hg id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | flip _ => exact absurd hg id
  | both _ _ => exact absurd hg id

/-- Head inversion at general `p` — the re-concretisation route.  ⚠ `HEq`,
    because the `covariant` arm of `SubtypeVT` fixes the variance index. -/
theorem isMutLoanSameBase_inv {p : Variance} {a b : Value} {g : Gen D Δ Γ p a b}
    (hg : Gen.IsMutLoanSameBase g) :
    ∃ (τ τ' : Value) (α : Option Lifetime) (hv : a = τ)
      (hv' : b = .mutLoan α τ') (hin : SubtypeT D Δ Γ τ τ'),
      HEq g (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.mutLoanSame hv hv' hin))) := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | flip _ => exact absurd hg id
  | both _ _ => exact absurd hg id
  | base h =>
      cases h with
      | contravariant _ => exact absurd hg id
      | invariant _ _ => exact absurd hg id
      | covariant h₀ =>
          cases h₀ with
          | mutLoanSame hv hv' hin => exact ⟨_, _, _, hv, hv', hin, HEq.rfl⟩
          | refl _ => exact absurd hg id
          | box _ _ _ => exact absurd hg id
          | tuple _ _ _ _ => exact absurd hg id
          | mutLoan _ _ _ _ => exact absurd hg id
          | shrLoan _ _ _ _ => exact absurd hg id
          | mutBorrow _ _ _ _ _ => exact absurd hg id
          | shrBorrow _ _ _ _ => exact absurd hg id
          | adt _ _ _ _ _ _ => exact absurd hg id
          | cons _ _ _ _ _ => exact absurd hg id
          | consAdt _ _ _ _ _ _ _ _ => exact absurd hg id
          | adtStruct _ _ _ _ _ _ _ _ => exact absurd hg id
          | shrLoanRight _ _ _ => exact absurd hg id
          | mutLoanDeadLeft _ _ _ _ => exact absurd hg id
          | shrLoanDeadLeft _ _ _ _ => exact absurd hg id
          | mutLoanRight _ _ _ _ => exact absurd hg id
          | bot _ _ _ _ => exact absurd hg id
          | mutBorrowDeadRight _ _ _ _ _ => exact absurd hg id
          | shrBorrowDeadRight _ _ _ _ => exact absurd hg id

/-- ⚠⚠ **THE WELD.**  Head concrete (re-concretised), tail an **abstract**
    mutable-loan block: every one of `composeFuel`'s nineteen guards declines.

    ✅ The re-concretisation route works and is cheaper than predicted:
    **thirteen guards are `rfl` with only the HEAD concrete**, because each reads
    the head's element view and short-circuits before touching the tail.  The
    block's thirteen-component existential is **not needed at all** — only four
    of the remaining guards read the tail, and those take the block's views from
    the tree's own `elevenViews_none_of_notBase` through the `split` pattern.

    ⚠⚠ **Nineteen of nineteen.**  The two that resisted at first were not the
    obstacles diagnosed: `composeMutLoanRight` matches on
    `GenChain.mutLoanRightForget?` **before** `asMutLoanRight?`, so it needs a
    *nested* `split`; and `GenChain.forgetGateBack?` reduces under `split` on its
    own recursion, where `simp only` could not rewrite.

    ⚠⚠ **NARROWED BY `lanefg2`'s R1 FOLD (`lanefg2` §88 [R7] predicted this).**
    `GenChain.asMutLoanSame?` now also reads a trailing **mutable-loan** block
    (`GenChain.endReadArm?`), and this shape's head *is* a
    `Subtype-MutableLoan-Same` introduction — so the ninth guard no longer
    declines when `blk` is a mutable-loan block.  The hypothesis `hnb` records
    exactly that exclusion; on a mutable-loan block the shape is now **served**,
    which is what `introBlock_reaches_fallthrough` above now states positively. -/

theorem introBlockShape_reaches_fallthrough {m b : Value} {τ τ' : Value}
    {α : Option Lifetime} (hD : D.WellFormed)
    (hin : SubtypeT D Δ Γ τ τ') (hv' : m = .mutLoan α τ')
    (blk : Gen D Δ Γ .covariant m b) (hbk : Gen.IsBlock blk)
    (hnb : blk.asMutLoanBlk? = none) :
    letI gI : Gen D Δ Γ .covariant τ m :=
      Gen.base (.covariant (SubtypeT.mutLoanSame (v₀ := τ) rfl hv' hin))
    letI c : GenChain D Δ Γ .covariant τ b :=
      GenChain.cons gI (GenChain.single blk)
    ∀ (hwa : τ.WellFormed D Δ) (hwb : b.WellFormed D Δ)
      (hr : c.Reachable) (hf : c.Fresh)
      (hn : MLe c.measure c.measure ∧ c.Normal ∧ c.NoRefl ∧
        (∀ s ∈ c.roots, Roots.Covers c.roots s) ∧ c.nodes.Subperm c.nodes ∧
        c.FlipFree ∧ ∀ S : GenKinds, c.AllUses S → c.AllUses S)
      (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
      composeBox hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeTuple hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeAdt hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeField hD hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoan hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrLoan hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutBorrow hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrBorrow hD hwa c ⟨c, hn⟩ = none ∧
      composeMutLoanSame hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrLoanRight hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanDeadLeft hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrLoanDeadLeft hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanRight hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanRightContra hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanRightInv hD hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeForgetGate hD hwa c ⟨c, hn⟩ rec = none ∧
      composeForgetGateContra hD hwb c ⟨c, hn⟩ rec = none ∧
      composeForgetGateInv hD hwa hwb c ⟨c, hn⟩ rec = none ∧
      composeLoanCancel hwa hwb c hr hf ⟨c, hn⟩ rec = none := by
  intro hwa hwb hr hf hn rec
  have d3 : blk.isRefl? = none := isBlock_isRefl blk hbk
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ :=
    elevenViews_none_of_notBase blk (isBlock_notBase blk hbk) d3
  have hbb : Gen.IsBlock blk := hbk
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, ?_, rfl,
    rfl, ?_, rfl, rfl, ?_⟩
  case refine_1 =>
      have hv : GenChain.asMutLoanSame? (GenChain.cons
          (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
            (.covariant (SubtypeT.mutLoanSame (v₀ := τ) rfl hv' hin)))
          (GenChain.single blk)) = none :=
        GenChain.asMutLoanSame?_cons_single_eq_none _ blk q5
          (GenChain.endReadArm?_eq_none_of_blk _ blk hnb)
      simp only [composeMutLoanSame]
      split
      case h_1 => rfl
      case h_2 hs => exact absurd (hv.symm.trans hs) (by simp)
  case refine_2 =>
      have hv : GenChain.asShrLoanRight? (GenChain.cons
          (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
            (.covariant (SubtypeT.mutLoanSame (v₀ := τ) rfl hv' hin)))
          (GenChain.single blk)) = none := by
        -- ⚠ survives the SHARED fold too: the head is a *mutable*-loan
        -- introduction, so `Gen.asShrLoanRightLast?` declines on it and the
        -- shared arm never fires.  Robust to the wiring toggling.
        exact GenChain.asShrLoanRight?_cons_single_eq_none _ blk q6
          (GenChain.shrEndReadArm?_eq_none_of_head _ blk rfl)
      simp only [composeShrLoanRight]
      split
      case h_1 => rfl
      case h_2 hs => exact absurd (hv.symm.trans hs) (by simp)
  case refine_3 =>
      have hv : GenChain.asMutLoanRight? (GenChain.cons
          (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
            (.covariant (SubtypeT.mutLoanSame (v₀ := τ) rfl hv' hin)))
          (GenChain.single blk)) = none := by
        have hg11 : (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
            (.covariant (SubtypeT.mutLoanSame (v₀ := τ) rfl hv'
              hin))).asMutLoanRightLast? = none := rfl
        simp only [GenChain.asMutLoanRight?, q9, hg11]
      simp only [composeMutLoanRight]
      split
      case h_1 => rfl
      case h_2 =>
          split
          case h_1 => rfl
          case h_2 hs => exact absurd (hv.symm.trans hs) (by simp)
  case refine_4 =>
      have hv : ∀ gc hwa', GenChain.forgetGateBackOr? hD gc (GenChain.cons
          (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
            (.covariant (SubtypeT.mutLoanSame (v₀ := τ) rfl hv' hin)))
          (GenChain.single blk)) hwa' = none := by
        intro gc hwa'
        simp only [GenChain.forgetGateBackOr?, GenChain.forgetGateBack?,
          GenChain.forgetGateBackWalk?, q10]
      simp only [composeForgetGate]
      split
      case h_1 => rfl
      case h_2 hs => exact absurd ((hv _ _).symm.trans hs) (by simp)
  case refine_5 =>
      have hm : blk.asMutBorrowBlkFF? = none := by
        cases hq : blk.asMutBorrowBlkFF? with
        | none => rfl
        | some v =>
            exact Value.noConfusion
              (v.2.2.2.2.2.2.1.down.symm.trans hv')
      have hv : GenChain.asLoanCancelBlk? (GenChain.cons
          (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
            (.covariant (SubtypeT.mutLoanSame (v₀ := τ) rfl hv' hin)))
          (GenChain.single blk)) = none := by
        -- the block starts at `m`, which `hv'` pins to a loan, not a shared
        -- borrow — so the new `Gen.contractShrBlk?` arm cannot fire either.
        simp only [GenChain.asLoanCancelBlk?,
          pairStep_none_of_blockR _ _ hbb,
          Gen.pairContractBlk?_eq_none_of_noShrBorrow_base _ _
            (pairContract_none_of_blockR _ _ hbb)
            (Gen.asShrBorrowF?_eq_none_of_src_ne blk
              (by intro α τ; rw [hv']; simp)) hm]
      simp only [composeLoanCancel]
      split
      case h_1 => rfl
      case h_2 hs => exact absurd (hv.symm.trans hs) (by simp)

/-- ⚠⚠ **THE MIRROR.**  The same nineteen guards, with the head applying
    `Subtype-SharedLoan-Right` instead of `Subtype-MutableLoan-Same`.

    ✅ The two rules are structurally identical apart from `.mutLoan` / `.shrLoan`
    (`SubtypeT.lean`), and — checked rather than assumed — **the walk never
    mentions the block's declared type**: it uses only `NotBase` and `isRefl?`,
    both of which hold of *any* `Gen.subst`.  So the hypothesis was generalised
    from `IsMutLoanBlock` to `Gen.IsBlock`, and the mirror is a pure head
    swap.

    ⛔ **NARROWED BY THE SHARED FOLD (the mirror of `introBlockShape`'s `hnb`).**
    `GenChain.asShrLoanRight?` now also reads a trailing **shared-loan** block via
    `GenChain.shrEndReadArm?`, and this shape's head *is* a
    `Subtype-SharedLoan-Right` introduction — so the tenth guard no longer
    declines when `blk` is a shared-loan block.  `hnsb` records exactly that
    exclusion.  ⭐ The mutable and shared welds are now **symmetric** in the
    source: each carries the exclusion its own fold created. -/
theorem shrIntroBlockShape_reaches_fallthrough {m b : Value} {τ τ' : Value}
    {α : Option Lifetime} (hD : D.WellFormed)
    (hin : SubtypeT D Δ Γ τ τ') (hv' : m = .shrLoan α τ')
    (blk : Gen D Δ Γ .covariant m b) (hbk : Gen.IsBlock blk)
    (hnsb : blk.asShrLoanBlk? = none) :
    letI gI : Gen D Δ Γ .covariant τ m :=
      Gen.base (.covariant (SubtypeT.shrLoanRight (v₀ := τ) rfl hv' hin))
    letI c : GenChain D Δ Γ .covariant τ b :=
      GenChain.cons gI (GenChain.single blk)
    ∀ (hwa : τ.WellFormed D Δ) (hwb : b.WellFormed D Δ)
      (hr : c.Reachable) (hf : c.Fresh)
      (hn : MLe c.measure c.measure ∧ c.Normal ∧ c.NoRefl ∧
        (∀ s ∈ c.roots, Roots.Covers c.roots s) ∧ c.nodes.Subperm c.nodes ∧
        c.FlipFree ∧ ∀ S : GenKinds, c.AllUses S → c.AllUses S)
      (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
      composeBox hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeTuple hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeAdt hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeField hD hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoan hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrLoan hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutBorrow hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrBorrow hD hwa c ⟨c, hn⟩ = none ∧
      composeMutLoanSame hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrLoanRight hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanDeadLeft hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrLoanDeadLeft hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanRight hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanRightContra hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanRightInv hD hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeForgetGate hD hwa c ⟨c, hn⟩ rec = none ∧
      composeForgetGateContra hD hwb c ⟨c, hn⟩ rec = none ∧
      composeForgetGateInv hD hwa hwb c ⟨c, hn⟩ rec = none ∧
      composeLoanCancel hwa hwb c hr hf ⟨c, hn⟩ rec = none := by
  intro hwa hwb hr hf hn rec
  have d3 : blk.isRefl? = none := isBlock_isRefl blk hbk
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ :=
    elevenViews_none_of_notBase blk (isBlock_notBase blk hbk) d3
  have hbb : Gen.IsBlock blk := hbk
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, ?_, rfl,
    rfl, ?_, rfl, rfl, ?_⟩
  case refine_1 =>
      have hv : GenChain.asMutLoanSame? (GenChain.cons
          (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
            (.covariant (SubtypeT.shrLoanRight (v₀ := τ) rfl hv' hin)))
          (GenChain.single blk)) = none :=
        -- ⚠ Survives R1 unchanged: the head is a *shared*-loan introduction, so
        -- `Gen.asMutLoanSameLast?` declines on it and the new arm never fires.
        GenChain.asMutLoanSame?_cons_single_eq_none _ blk q5
          (GenChain.endReadArm?_eq_none_of_head _ blk rfl)
      simp only [composeMutLoanSame]
      split
      case h_1 => rfl
      case h_2 hs => exact absurd (hv.symm.trans hs) (by simp)
  case refine_2 =>
      have hv : GenChain.asShrLoanRight? (GenChain.cons
          (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
            (.covariant (SubtypeT.shrLoanRight (v₀ := τ) rfl hv' hin)))
          (GenChain.single blk)) = none := by
        -- ⛔ NARROWED BY THE SHARED FOLD, exactly as its mutable twin was by R1:
        -- the head IS a shared-loan introduction, so the arm fires whenever the
        -- trailing element is a shared-loan block.  `hnsb` records the exclusion.
        exact GenChain.asShrLoanRight?_cons_single_eq_none _ blk q6
          (GenChain.shrEndReadArm?_eq_none_of_blk _ blk hnsb)
      simp only [composeShrLoanRight]
      split
      case h_1 => rfl
      case h_2 hs => exact absurd (hv.symm.trans hs) (by simp)
  case refine_3 =>
      have hv : GenChain.asMutLoanRight? (GenChain.cons
          (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
            (.covariant (SubtypeT.shrLoanRight (v₀ := τ) rfl hv' hin)))
          (GenChain.single blk)) = none := by
        have hg11 : (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
            (.covariant (SubtypeT.shrLoanRight (v₀ := τ) rfl hv'
              hin))).asMutLoanRightLast? = none := rfl
        simp only [GenChain.asMutLoanRight?, q9, hg11]
      simp only [composeMutLoanRight]
      split
      case h_1 => rfl
      case h_2 =>
          split
          case h_1 => rfl
          case h_2 hs => exact absurd (hv.symm.trans hs) (by simp)
  case refine_4 =>
      have hv : ∀ gc hwa', GenChain.forgetGateBackOr? hD gc (GenChain.cons
          (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
            (.covariant (SubtypeT.shrLoanRight (v₀ := τ) rfl hv' hin)))
          (GenChain.single blk)) hwa' = none := by
        intro gc hwa'
        simp only [GenChain.forgetGateBackOr?, GenChain.forgetGateBack?,
          GenChain.forgetGateBackWalk?, q10]
      simp only [composeForgetGate]
      split
      case h_1 => rfl
      case h_2 hs => exact absurd ((hv _ _).symm.trans hs) (by simp)
  case refine_5 =>
      have hm : blk.asMutBorrowBlkFF? = none := by
        cases hq : blk.asMutBorrowBlkFF? with
        | none => rfl
        | some v =>
            exact Value.noConfusion
              (v.2.2.2.2.2.2.1.down.symm.trans hv')
      have hv : GenChain.asLoanCancelBlk? (GenChain.cons
          (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
            (.covariant (SubtypeT.shrLoanRight (v₀ := τ) rfl hv' hin)))
          (GenChain.single blk)) = none := by
        -- the block starts at `m`, which `hv'` pins to a loan, not a shared
        -- borrow — so the new `Gen.contractShrBlk?` arm cannot fire either.
        simp only [GenChain.asLoanCancelBlk?,
          pairStep_none_of_blockR _ _ hbb,
          Gen.pairContractBlk?_eq_none_of_noShrBorrow_base _ _
            (pairContract_none_of_blockR _ _ hbb)
            (Gen.asShrBorrowF?_eq_none_of_src_ne blk
              (by intro α τ; rw [hv']; simp)) hm]
      simp only [composeLoanCancel]
      split
      case h_1 => rfl
      case h_2 hs => exact absurd (hv.symm.trans hs) (by simp)

/-! ## §11 — ⚠⚠ INPUT vs OUTPUT: the field route rejects an introduction, and
     that does **not** make §5 vacuous

The Rust model observes that in its generator a field chain never carries an
introduction, because `children_adt` fires only when every head is ADT-family.
**That property does hold in Lean** — §11.1 — but it constrains what the field
route **accepts**, and §5's introduction is in what the route **produces**.

`GenChain.asAdtField?` is applied to a *parent* whose elements must all be ADT
rules; the *child* it returns has one element per parent element, and those
elements are the parent rules' **own premises**, which are arbitrary
derivations (`consAdt_field_cls`, §3).  Nothing requires the child to be
acceptable to `asAdtField?` again — indeed §10 proves it is not
(`composeField` is one of the nineteen guards that decline). -/

/-- ✅ **The INPUT half: the field route rejects an introduction.**  A chain
    whose head is a `Subtype-MutableLoan-Same` is declined by
    `GenChain.asAdtField?`, because `Gen.baseAdtFields?` finds no `adtFields?`
    and its fallback `Gen.adtBlockFields?` accepts only `Subtype-Adt`.

    ⚠ So the model's property is **confirmed in Lean**, not merely analogous. -/
theorem introHead_not_adtField {p : Variance} {a m b : Value} (hD : D.WellFormed)
    (ctor : Nat) (g : Gen D Δ Γ p a m) (hg : Gen.IsMutLoanSameBase g)
    (t : GenChain D Δ Γ p m b) :
    GenChain.asAdtField? hD ctor (GenChain.cons g t) = none := by
  simp only [GenChain.asAdtField?,
    (mutLoanSameBase_elemProfile hD ctor g hg).2.2.2.2.2.2.2.1]

/-- ✅ …and the same for a one-element chain, so the rejection is not an
    artefact of the `cons` arm. -/
theorem introSingle_not_adtField {p : Variance} {a b : Value} (hD : D.WellFormed)
    (ctor : Nat) (g : Gen D Δ Γ p a b) (hg : Gen.IsMutLoanSameBase g) :
    GenChain.asAdtField? hD ctor (GenChain.single g) = none := by
  simp only [GenChain.asAdtField?,
    (mutLoanSameBase_elemProfile hD ctor g hg).2.2.2.2.2.2.2.1]

/-! ## §12 — ⚠⚠ LINK 3, `Fresh`, discharged as a THEOREM

The Rust model established empirically (601/601, including 48 chains carrying an
unfolding node) that the field chain of §5 is `Fresh`.  It is in fact a
**theorem**, and the tree already contains its proof: `composeField`
(`SubtypeTCompose.lean:1295`) must supply `Fresh` for its own recursive call,
and does so from the node clause `GenChain.asAdtField?` already carries.

> **`Fresh` descends the field route because every field element's node list is
> a `Sublist` of the parent chain's.**  No disjointness argument is needed — which
> is why the obstruction that defeated (b) does not arise here, and it is the
> structural counterpart of the model's reason (one child per parent element,
> each its own distinct premise, nothing concatenated with itself). -/

/-- ✅✅ **Link 3.**  Every field chain of a `Fresh` chain is `Fresh`. -/
theorem fieldChain_fresh {p : Variance} {a b : Value} (hD : D.WellFormed)
    (ctor : Nat) (c : GenChain D Δ Γ p a b) (hf : c.Fresh) :
    ∀ w ∈ c.asAdtField? hD ctor, ∀ k hk hk', (w.fs k hk hk').Fresh :=
  fun w _ k hk hk' => GenChain.Fresh.of_sublist (w.hnodes k hk hk') hf

/-! ## §13 — link 1, and link 2's core

Both casts are `subst`-defined, so `subst` eliminates the equations and the
transports are one line each.  ⚠ The `castEnds` lemma is stated **existentially**
so that the `.single` structure comes out as an equation rather than having to
be matched under the cast — that is the form link 2 consumes. -/

/-- A chain that is a single block, at any declared type. -/
def _root_.BorrowCheck.BC.GenChain.IsSingleBlock {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => Gen.IsBlock g
  | _, _, .cons _ _ => False

/-- ⚠ **Introduced by `lanefg2`'s R1 fold.**  A single-element chain whose
    element is invisible to `Gen.asMutLoanBlk?` — i.e. a block that is *not* a
    mutable-loan block.  `GenChain.asMutLoanSame?`'s new trailing-block arm reads
    exactly that view, so this is the hypothesis a `[introduction, block]`
    fall-through claim now needs. -/
def _root_.BorrowCheck.BC.GenChain.SingleNotMutLoanBlock {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.asMutLoanBlk? = none
  | _, _, .cons _ _ => False

theorem Gen.castParts_isBlock {p : Variance} {x x' y y' : Value}
    (hx : x = x') (hy : y = y') (g : Gen D Δ Γ p x y) :
    Gen.IsBlock (Gen.castParts hx hy g).1 ↔ Gen.IsBlock g := by
  subst hx
  subst hy
  exact Iff.rfl

theorem GenChain.castEnds_isSingleBlock {p : Variance} {x x' y y' : Value}
    (hx : x = x') (hy : y = y') (c : GenChain D Δ Γ p x y) :
    (GenChain.castEnds hx hy c).1.IsSingleBlock ↔ c.IsSingleBlock := by
  subst hx
  subst hy
  exact Iff.rfl

/-- ✅ **Link 2's core.**  A cast one-element chain **is** a one-element chain,
    and its element is still a block.  This is what turns the field chain's
    tail — `(GenChain.castEnds … (.single (Gen.castParts … blk))).1` — into the
    literal `.single _` that §10's walk requires. -/
theorem GenChain.castEnds_single {p : Variance} {x x' y y' : Value}
    (hx : x = x') (hy : y = y') (g : Gen D Δ Γ p x y) :
    ∃ g' : Gen D Δ Γ p x' y',
      (GenChain.castEnds hx hy (GenChain.single g)).1 = GenChain.single g' ∧
        (Gen.IsBlock g → Gen.IsBlock g') := by
  subst hx
  subst hy
  exact ⟨g, rfl, id⟩

/-! ## §14 — link 2's assembly, half landed

⚠⚠ **The blocking cause of §D.19 is confirmed and exploited.**  §4's
destructuring works when the tail is an **abstract** `t`, because `simp only
[GenChain.asAdtField?]` cannot unfold what it cannot see; it failed on a literal
`GenChain.single h` precisely because simp *could* unfold that.  Keeping the tail
abstract restores it. -/

/-- ✅ **Link 2, structural half.**  The field chain of a `cons` parent **is** a
    `cons`: its head is the head element's field and its tail is the tail's field
    chain (under a `castEnds`, which `GenChain.castEnds_isSingleBlock` transports).

    ⚠ Proved with the tail **abstract** — the direct exploitation of §D.19's
    diagnosis that the extra concreteness was the obstacle. -/
theorem fieldChain_cons_shape {p : Variance} {a m b : Value}
    (hD : D.WellFormed) (ctor : Nat)
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b) :
    ∀ w ∈ (GenChain.cons g t).asAdtField? hD ctor, ∀ k hk hk',
      ∃ (mid : Value) (gh : Gen D Δ Γ p (w.left[k]'hk) mid)
        (tl : GenChain D Δ Γ p mid (w.right[k]'hk')),
        w.fs k hk hk' = GenChain.cons gh tl := by
  intro w hw k hk hk'
  simp only [GenChain.asAdtField?] at hw
  cases hgf : Gen.asAdtField? hD ctor g with
  | none => rw [hgf] at hw; exact absurd hw (by simp)
  | some w₀ =>
      cases hvf : GenChain.asAdtField? hD ctor t with
      | none => rw [hgf, hvf] at hw; exact absurd hw (by simp)
      | some v =>
          rw [hgf, hvf, Option.mem_def, Option.some.injEq] at hw
          subst hw
          exact ⟨_, _, _, rfl⟩

/-- ✅✅ **LINK 2.**  The field chain of a `cons` parent is a `cons`, **and** its
    tail is a single block whenever the tail's own field chain is — the clause
    §10's walk consumes.

    ⚠ The earlier failure was **not** a phrasing problem: `cases hvf : …`
    generalises the scrutinee **in the goal as well**, so by that point the goal
    reads `some v = some v` and the right proof is `rfl`, not `hvf`.  I had been
    supplying a correct fact for a goal that no longer existed. -/
theorem fieldChain_cons_shape' {p : Variance} {a m b : Value}
    (hD : D.WellFormed) (ctor : Nat)
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b) :
    ∀ w ∈ (GenChain.cons g t).asAdtField? hD ctor, ∀ k hk hk',
      ∃ (mid : Value) (gh : Gen D Δ Γ p (w.left[k]'hk) mid)
        (tl : GenChain D Δ Γ p mid (w.right[k]'hk')),
        w.fs k hk hk' = GenChain.cons gh tl ∧
        ∃ v, GenChain.asAdtField? hD ctor t = some v ∧
          ∃ hk2 hk2', ((v.fs k hk2 hk2').IsSingleBlock → tl.IsSingleBlock) := by
  intro w hw k hk hk'
  simp only [GenChain.asAdtField?] at hw
  cases hgf : Gen.asAdtField? hD ctor g with
  | none => rw [hgf] at hw; exact absurd hw (by simp)
  | some w₀ =>
      cases hvf : GenChain.asAdtField? hD ctor t with
      | none => rw [hgf, hvf] at hw; exact absurd hw (by simp)
      | some v =>
          rw [hgf, hvf, Option.mem_def, Option.some.injEq] at hw
          subst hw
          exact ⟨_, _, _, rfl, v, rfl, _, hk',
            (GenChain.castEnds_isSingleBlock _ _ _).mpr⟩

/-! ## §16 — link 4 as a TRANSPORT, not a computation

⚠ §D.21 refuted the `rfl` route: the field chain's tail arrives as a `castEnds`
application, never a literal `single`, and §7's normalisation `rfl` needed a
literal.  The fix is the move that discharged link 2 — **transport the property
instead of recovering the term**.

**What each normalisation pass inspects, checked before writing anything:**
`GenChain.handOut` reads each element's `handOut?`, `dropRefls` reads
`isRefl?`, and `pushFlips` reads `pushFlip?` / `flipCount`.  All three case on
the **element constructor** and nothing else — and `GenChain.castEnds` is
`subst`-defined, hence *literally the identity* once its equations are
eliminated.  So the transport is unconditional, not a case analysis. -/

/-- The general transport: `GenChain.castEnds` IS the identity. -/
theorem castEnds_heq {p : Variance} {x x' y y' : Value}
    (hx : x = x') (hy : y = y') (c : GenChain D Δ Γ p x y) :
    HEq (GenChain.castEnds hx hy c).1 c := by
  subst hx
  subst hy
  exact HEq.rfl

/-- …and likewise for the element-level cast. -/
theorem castParts_heq {p : Variance} {x x' y y' : Value}
    (hx : x = x') (hy : y = y') (g : Gen D Δ Γ p x y) :
    HEq (Gen.castParts hx hy g).1 g := by
  subst hx
  subst hy
  exact HEq.rfl

/-- Link 4 as a TRANSPORT: any property of chains that respects `HEq` holds of
    the cast chain iff it holds of the original.  Instantiated at "normalisation
    is the identity", this is link 4. -/
theorem castEnds_transport {p : Variance} {x x' y y' : Value}
    (hx : x = x') (hy : y = y') (c : GenChain D Δ Γ p x y)
    (P : {u v : Value} → GenChain D Δ Γ p u v → Prop) :
    P (GenChain.castEnds hx hy c).1 ↔ P c := by
  subst hx
  subst hy
  exact Iff.rfl

/-- …and the `cons` form link 4 actually needs: a cast tail under a `cons`. -/
theorem cons_castEnds_transport {p : Variance} {a m m' b b' : Value}
    (hx : m' = m) (hy : b = b') (gh : Gen D Δ Γ p a m')
    (c : GenChain D Δ Γ p m' b)
    (P : {u v : Value} → GenChain D Δ Γ p u v → Prop) :
    P (GenChain.cons (hx ▸ gh) (GenChain.castEnds hx hy c).1) ↔
      P (GenChain.cons gh c) := by
  subst hx
  subst hy
  exact Iff.rfl

/-! ## §17 — the walk restated over `IsSingleBlock`

⚠ Written because the **assembly** demanded it, not in anticipation: link 2
delivers `GenChain.IsSingleBlock`, never a literal `GenChain.single`.  Writing
the target statement first is what surfaced the mismatch. -/

/-- ✅ §10's walk with the tail given by its **property** rather than its shape.
    ⚠ `hnb` is the R1-era hypothesis (see `introBlockShape_reaches_fallthrough`). -/
theorem introBlockShape_reaches_fallthrough_isb {m b : Value} {τ τ' : Value}
    {α : Option Lifetime} (hD : D.WellFormed)
    (hin : SubtypeT D Δ Γ τ τ') (hv' : m = .mutLoan α τ')
    (t : GenChain D Δ Γ .covariant m b) (ht : t.IsSingleBlock)
    (hnb : t.SingleNotMutLoanBlock) :
    letI gI : Gen D Δ Γ .covariant τ m :=
      Gen.base (.covariant (SubtypeT.mutLoanSame (v₀ := τ) rfl hv' hin))
    letI c : GenChain D Δ Γ .covariant τ b := GenChain.cons gI t
    ∀ (hwa : τ.WellFormed D Δ) (hwb : b.WellFormed D Δ)
      (hr : c.Reachable) (hf : c.Fresh)
      (hn : MLe c.measure c.measure ∧ c.Normal ∧ c.NoRefl ∧
        (∀ s ∈ c.roots, Roots.Covers c.roots s) ∧ c.nodes.Subperm c.nodes ∧
        c.FlipFree ∧ ∀ S : GenKinds, c.AllUses S → c.AllUses S)
      (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
      composeBox hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeTuple hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeAdt hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeField hD hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoan hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrLoan hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutBorrow hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrBorrow hD hwa c ⟨c, hn⟩ = none ∧
      composeMutLoanSame hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrLoanRight hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanDeadLeft hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrLoanDeadLeft hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanRight hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanRightContra hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanRightInv hD hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeForgetGate hD hwa c ⟨c, hn⟩ rec = none ∧
      composeForgetGateContra hD hwb c ⟨c, hn⟩ rec = none ∧
      composeForgetGateInv hD hwa hwb c ⟨c, hn⟩ rec = none ∧
      composeLoanCancel hwa hwb c hr hf ⟨c, hn⟩ rec = none := by
  cases t with
  | cons _ _ => exact absurd ht id
  | single blk =>
      exact introBlockShape_reaches_fallthrough hD hin hv' blk ht hnb

/-! ## §18 — the head requirement, converted to a PROPERTY

⚠ Checked before building, as with link 4: **do the nineteen guards read the
`mutLoanSame` premises, or only the outer constructors?**  They read the *rule* —
`composeBox` fires on a `box` `base`, so `Gen.base` alone is not enough — but
they read it **only through the eleven element views**, which
`mutLoanSameBase_elemProfile` already pins to `none`.

So the head requirement converts to `Gen.IsMutLoanSameBase`, by the same
currency conversion that worked for link 2's tail, link 4, and §17's walk.  The
concrete term is recovered inside the proof by inversion, so the walk is reused
rather than re-proved: §18 discharges its nineteen conjuncts by applying §17,
hence §10's `introBlockShape_reaches_fallthrough`, whose `refine` term is
`⟨rfl ×8, ?_, ?_, rfl ×2, ?_, rfl ×2, ?_, rfl ×2, ?_⟩` — **fourteen** `rfl`s and
five guards that need their views.  ⛔ This said *"§7's eighteen `rfl`s"*: §7's
own proof has **seventeen** `rfl`s since R1's fold made its ninth conjunct
positive, and in any case what is reused here is §10's walk, not §7's. -/

/-- At `.covariant` the head inversion is an `Eq`, not an `HEq`: both sides
    already live at the same type, so `eq_of_heq` applies. -/
theorem isMutLoanSameBase_inv_cov {a b : Value}
    {g : Gen D Δ Γ .covariant a b} (hg : Gen.IsMutLoanSameBase g) :
    ∃ (τ τ' : Value) (α : Option Lifetime) (hv : a = τ)
      (hv' : b = .mutLoan α τ') (hin : SubtypeT D Δ Γ τ τ'),
      g = Gen.base (.covariant (SubtypeT.mutLoanSame hv hv' hin)) := by
  obtain ⟨τ, τ', α, hv, hv', hin, h⟩ := isMutLoanSameBase_inv hg
  exact ⟨τ, τ', α, hv, hv', hin, eq_of_heq h⟩


/-- ✅✅ **The walk over BOTH properties**: head given by `IsMutLoanSameBase`,
    tail by `IsSingleBlock`.  This is the form the assembly can apply, since
    link 2 delivers exactly these two properties and never a term. -/
theorem introBlockShape_reaches_fallthrough_prop {a m b : Value}
    (hD : D.WellFormed) (g : Gen D Δ Γ .covariant a m)
    (hg : Gen.IsMutLoanSameBase g)
    (t : GenChain D Δ Γ .covariant m b) (ht : t.IsSingleBlock)
    (hnb : t.SingleNotMutLoanBlock) :
    letI c : GenChain D Δ Γ .covariant a b := GenChain.cons g t
    ∀ (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
      (hr : c.Reachable) (hf : c.Fresh)
      (hn : MLe c.measure c.measure ∧ c.Normal ∧ c.NoRefl ∧
        (∀ s ∈ c.roots, Roots.Covers c.roots s) ∧ c.nodes.Subperm c.nodes ∧
        c.FlipFree ∧ ∀ S : GenKinds, c.AllUses S → c.AllUses S)
      (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
      composeBox hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeTuple hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeAdt hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeField hD hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoan hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrLoan hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutBorrow hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrBorrow hD hwa c ⟨c, hn⟩ = none ∧
      composeMutLoanSame hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrLoanRight hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanDeadLeft hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrLoanDeadLeft hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanRight hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanRightContra hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanRightInv hD hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeForgetGate hD hwa c ⟨c, hn⟩ rec = none ∧
      composeForgetGateContra hD hwb c ⟨c, hn⟩ rec = none ∧
      composeForgetGateInv hD hwa hwb c ⟨c, hn⟩ rec = none ∧
      composeLoanCancel hwa hwb c hr hf ⟨c, hn⟩ rec = none := by
  obtain ⟨τ, τ', α, rfl, hv', hin, rfl⟩ := isMutLoanSameBase_inv_cov hg
  exact introBlockShape_reaches_fallthrough_isb hD hin hv' t ht hnb

/-- ✅ **The head side of the assembly**: if the `Subtype-Cons-Adt` element's
    field premises are `Subtype-MutableLoan-Same`, then every field element
    satisfies `Gen.IsMutLoanSameBase` — the property §18's walk now asks for.

    ⚠ Same destructuring as `consAdt_field_cls`; only the conclusion changed,
    from a class to the property the consumer demands. -/
theorem consAdt_field_isMutLoanSameBase
    {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs τf : List Value} {a b : Value}
    (s : Nat) (hv : a = .cons T n αs τs υs) (hv' : b = .adt T αs' τs')
    (hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlenυ : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k])
    (hms : ∀ k (hk : k < υs.length),
      Gen.IsMutLoanSameBase (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
        (p := .covariant) (.covariant (hf k hk)))) :
    ∀ w ∈ Gen.baseAdtFields? (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant) n
      (SubtypeVT.covariant (SubtypeT.consAdt s hv hv' hadt hn hft hlenυ hf)),
      ∀ k hk hk', Gen.IsMutLoanSameBase (w.fs k hk hk') := by
  intro w hw k hk hk'
  simp only [Gen.baseAdtFields?, SubtypeVT.adtFields?, SubtypeT.adtFields?] at hw
  simp only [dite_true, Option.mem_def, Option.some.injEq] at hw
  subst hw
  exact hms k hk

/-- ⭐ **The shared mirror of `consAdt_field_isMutLoanSameBase`.**  Identical
    proof: the field element *is* the field premise under `Gen.base`, so the head
    property passes through the `adtFields?` read unchanged. -/
theorem consAdt_field_isShrLoanRightBase
    {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs τf : List Value} {a b : Value}
    (s : Nat) (hv : a = .cons T n αs τs υs) (hv' : b = .adt T αs' τs')
    (hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlenυ : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k])
    (hsr : ∀ k (hk : k < υs.length),
      Gen.IsShrLoanRightBase (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
        (p := .covariant) (.covariant (hf k hk)))) :
    ∀ w ∈ Gen.baseAdtFields? (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant) n
      (SubtypeVT.covariant (SubtypeT.consAdt s hv hv' hadt hn hft hlenυ hf)),
      ∀ k hk hk', Gen.IsShrLoanRightBase (w.fs k hk hk') := by
  intro w hw k hk hk'
  simp only [Gen.baseAdtFields?, SubtypeVT.adtFields?, SubtypeT.adtFields?] at hw
  simp only [dite_true, Option.mem_def, Option.some.injEq] at hw
  subst hw
  exact hsr k hk

/-! ## §20 — ⚠⚠ `htail` PROVED: the conjunction loses its hypothesis

⚠ Demand checked before supply, as instructed: `fallthrough_reachable_fresh`
feeds `htail`'s output into `(v.fs k …).IsSingleBlock → tl.IsSingleBlock`, and
the walk's **terminal** demand is `tl.IsSingleBlock`.  So `IsSingleBlock` is the
required currency and no weaker property suffices — the fifth currency check,
and the first to come back *negative*. -/

theorem adtBlockField_isBlock {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {ctor : Nat}
    (hb : AdtBlockOk D Δ T αs αs' τs τs' ctor)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] (αs'[i]'(by omega)))
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (k : Nat) (hk : k < ((D.lookup T).ctor ctor).fields.length) :
    Gen.IsBlock (Gen.adtBlockField hb hlenα hα hlenτ hτ k hk).1 := by
  simp only [Gen.adtBlockField, Gen.fieldBlock]
  exact trivial

theorem adt_field_isBlock
    {T : String} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    {a b : Value} {ctor : Nat}
    (hv : a = .adt T αs τs) (hv' : b = .adt T αs' τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] (αs'[i]'(by omega)))
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (hb : AdtBlockOk D Δ T αs αs' τs τs' ctor) :
    ∀ w ∈ Gen.baseAdtFields? (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant) ctor
      (SubtypeVT.covariant (SubtypeT.adt hv hv' hlenα hα hlenτ hτ)),
      ∀ k hk hk', Gen.IsBlock (w.fs k hk hk') := by
  intro w hw k hk hk'
  simp only [Gen.baseAdtFields?, SubtypeVT.adtFields?, SubtypeT.adtFields?,
    Gen.adtBlockFields?, dif_pos hb, Option.map_some, Option.mem_def,
    Option.some.injEq] at hw
  subst hw
  rw [Gen.castParts_isBlock]
  exact adtBlockField_isBlock hb hlenα hα hlenτ hτ k
    (by simpa [TypeDecl.fieldTypes] using hk)

/-- `htail`, proved: the `.single` arm wraps the element's field in a `single`. -/
theorem single_adt_fieldChain_isSingleBlock
    {T : String} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    {a b : Value} {ctor : Nat} (hD : D.WellFormed)
    (hv : a = .adt T αs τs) (hv' : b = .adt T αs' τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] (αs'[i]'(by omega)))
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (hb : AdtBlockOk D Δ T αs αs' τs τs' ctor) :
    ∀ v ∈ GenChain.asAdtField? (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        hD ctor (GenChain.single (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
          (p := .covariant)
          (.covariant (SubtypeT.adt hv hv' hlenα hα hlenτ hτ)))),
      ∀ k hk hk', (v.fs k hk hk').IsSingleBlock := by
  intro v hv0 k hk hk'
  simp only [GenChain.asAdtField?] at hv0
  cases hgf : Gen.asAdtField? hD ctor (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
      (p := .covariant) (.covariant (SubtypeT.adt hv hv' hlenα hα hlenτ hτ)))
    with
  | none => rw [hgf] at hv0; exact absurd hv0 (by simp)
  | some w₀ =>
      rw [hgf, Option.mem_def, Option.some.injEq] at hv0
      subst hv0
      exact adt_field_isBlock hv hv' hlenα hα hlenτ hτ hb w₀ hgf k hk hk'



/-! ## §19 — ⚠⚠ THE CONJUNCTION

Every input is a Lean fact.  This is the single statement that composes them:
a chain that is **reachable**, **`Fresh`**, and on which **all nineteen of
`composeFuel`'s guards decline**. -/

/-- Link 2 with BOTH transport clauses: head property and tail property. -/
theorem fieldChain_cons_shape'' {p : Variance} {a m b : Value}
    (hD : D.WellFormed) (ctor : Nat)
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b) :
    ∀ w ∈ (GenChain.cons g t).asAdtField? hD ctor, ∀ k hk hk',
      ∃ (mid : Value) (gh : Gen D Δ Γ p (w.left[k]'hk) mid)
        (tl : GenChain D Δ Γ p mid (w.right[k]'hk')),
        w.fs k hk hk' = GenChain.cons gh tl ∧
        (∃ w₀, Gen.asAdtField? hD ctor g = some w₀ ∧ ∃ hk1 hk1',
          (Gen.IsMutLoanSameBase (w₀.fs k hk1 hk1') →
            Gen.IsMutLoanSameBase gh)) ∧
        (∃ v, GenChain.asAdtField? hD ctor t = some v ∧ ∃ hk2 hk2',
          ((v.fs k hk2 hk2').IsSingleBlock → tl.IsSingleBlock)) := by
  intro w hw k hk hk'
  simp only [GenChain.asAdtField?] at hw
  cases hgf : Gen.asAdtField? hD ctor g with
  | none => rw [hgf] at hw; exact absurd hw (by simp)
  | some w₀ =>
      cases hvf : GenChain.asAdtField? hD ctor t with
      | none => rw [hgf, hvf] at hw; exact absurd hw (by simp)
      | some v =>
          rw [hgf, hvf, Option.mem_def, Option.some.injEq] at hw
          subst hw
          exact ⟨_, _, _, rfl, ⟨w₀, rfl, _, _, id⟩,
            ⟨v, rfl, _, hk', (GenChain.castEnds_isSingleBlock _ _ _).mpr⟩⟩


/-- ⚠⚠ **THE CONJUNCTION.**  For a `Subtype-Cons-Adt` element whose field
    premises are `Subtype-MutableLoan-Same`, followed by a `Subtype-Adt` element,
    every field chain of the `adtField` descent is **reachable**, **`Fresh`**,
    and **declines all nineteen guards**. -/
theorem fallthrough_reachable_fresh
    {T : String} {n : Nat}
    {αs αs' αs'' : List (Option Lifetime)} {τs τs' τs'' υs τf : List Value}
    {a b c₂ : Value} (hD : D.WellFormed) (st : Nat)
    (hv : a = .cons T n αs τs υs) (hv' : b = .adt T αs' τs')
    (hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlenυ : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k])
    (hms : ∀ k (hk : k < υs.length),
      Gen.IsMutLoanSameBase (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
        (p := .covariant) (.covariant (hf k hk))))
    (hw' : c₂ = .adt T αs'' τs'')
    (hlenα : αs'.length = αs''.length)
    (hα : ∀ i (hi : i < αs'.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs'[i] (αs''[i]'(by omega)))
    (hlenτ : τs'.length = τs''.length)
    (hτ : ∀ j (hj : j < τs'.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs'[j] (τs''[j]'(by omega)))
    (hentryFresh : (GenChain.cons
        (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
          (.covariant (SubtypeT.consAdt st hv hv' hadt hn hft hlenυ hf)))
        (GenChain.single (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
          (p := .covariant)
          (.covariant (SubtypeT.adt hv' hw' hlenα hα hlenτ hτ))))).Fresh)
    (hbk : AdtBlockOk D Δ T αs' αs'' τs' τs'' n) :
    ∀ w ∈ (GenChain.cons
        (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
          (.covariant (SubtypeT.consAdt st hv hv' hadt hn hft hlenυ hf)))
        (GenChain.single (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
          (p := .covariant)
          (.covariant (SubtypeT.adt hv' hw' hlenα hα hlenτ hτ))))).asAdtField?
        hD n,
      ∀ k hk hk',
        (w.fs k hk hk').Reachable ∧ (w.fs k hk hk').Fresh ∧
        ∃ (mid : Value) (gh : Gen D Δ Γ .covariant (w.left[k]'hk) mid)
          (tl : GenChain D Δ Γ .covariant mid (w.right[k]'hk')),
          w.fs k hk hk' = GenChain.cons gh tl ∧
          Gen.IsMutLoanSameBase gh ∧ tl.IsSingleBlock := by
  intro w hw k hk hk'
  refine ⟨?_, ?_, ?_⟩
  case refine_1 =>
      exact GenChain.Reachable.adtField _ (GenChain.Reachable.entry _ _) hD n w
        hw k hk hk'
  case refine_2 => exact fieldChain_fresh hD n _ hentryFresh w hw k hk hk'
  case refine_3 =>
      obtain ⟨mid, gh, tl, heq, ⟨w₀, hw₀, hk1, hk1', hhd⟩,
        ⟨v, hv0, hk2, hk2', htl⟩⟩ :=
        fieldChain_cons_shape'' hD n _ _ w hw k hk hk'
      refine ⟨mid, gh, tl, heq, hhd ?_, htl ?_⟩
      case refine_1 =>
          exact consAdt_field_isMutLoanSameBase st hv hv' hadt hn hft hlenυ hf
            hms w₀ hw₀ k hk1 hk1'
      case refine_2 =>
          exact single_adt_fieldChain_isSingleBlock hD hv' hw' hlenα hα hlenτ hτ
            hbk v hv0 k hk2 hk2'

/-! ## §19b — ⭐⭐ THE SHARED CONJUNCTION: the reachability obligation, DISCHARGED

⚠ The supervisor's crux: a `decl > 0` chain is **not** an entry chain, so
`GenChain.Reachable.entry` does not hand it over and its `Reachable`ness is a
real obligation.  ⭐ It is discharged here exactly as the mutable side discharges
it — and note **why it transfers for free**: `fallthrough_reachable_fresh`'s
reachability and freshness halves (`Reachable.adtField (Reachable.entry _ _)`,
`fieldChain_fresh`) mention **neither the head rule nor the block's declared
type**.  The descent makes the field chain reachable whatever sits in it.  Only
the head-shape half is rule-specific, and `consAdt_field_isShrLoanRightBase`
mirrors it.

⇒ The shared-loan `[introduction, block]` chain is **`Reachable`**, **`Fresh`**,
and of the shape `cons gh tl` with `gh` a `Subtype-SharedLoan-Right` base and
`tl` a single block — at *exactly* the evidential level at which the mutable
shape was certified when R1 was authorised. -/

/-- Link 2 for the shared head: the `cons` shape with the head property
    transported.  Same proof as `fieldChain_cons_shape''` — the head component of
    the field chain *is* the head element's own field, so the property passes by
    `id`. -/
theorem fieldChain_cons_shape_shr {p : Variance} {a m b : Value}
    (hD : D.WellFormed) (ctor : Nat)
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b) :
    ∀ w ∈ (GenChain.cons g t).asAdtField? hD ctor, ∀ k hk hk',
      ∃ (mid : Value) (gh : Gen D Δ Γ p (w.left[k]'hk) mid)
        (tl : GenChain D Δ Γ p mid (w.right[k]'hk')),
        w.fs k hk hk' = GenChain.cons gh tl ∧
        (∃ w₀, Gen.asAdtField? hD ctor g = some w₀ ∧ ∃ hk1 hk1',
          (Gen.IsShrLoanRightBase (w₀.fs k hk1 hk1') →
            Gen.IsShrLoanRightBase gh)) ∧
        (∃ v, GenChain.asAdtField? hD ctor t = some v ∧ ∃ hk2 hk2',
          ((v.fs k hk2 hk2').IsSingleBlock → tl.IsSingleBlock)) := by
  intro w hw k hk hk'
  simp only [GenChain.asAdtField?] at hw
  cases hgf : Gen.asAdtField? hD ctor g with
  | none => rw [hgf] at hw; exact absurd hw (by simp)
  | some w₀ =>
      cases hvf : GenChain.asAdtField? hD ctor t with
      | none => rw [hgf, hvf] at hw; exact absurd hw (by simp)
      | some v =>
          rw [hgf, hvf, Option.mem_def, Option.some.injEq] at hw
          subst hw
          exact ⟨_, _, _, rfl, ⟨w₀, rfl, _, _, id⟩,
            ⟨v, rfl, _, hk', (GenChain.castEnds_isSingleBlock _ _ _).mpr⟩⟩

/-- ⭐⭐ **THE SHARED CONJUNCTION.**  For a `Subtype-Cons-Adt` element whose field
    premises are `Subtype-SharedLoan-Right`, followed by a `Subtype-Adt` element,
    every field chain of the `adtField` descent is **reachable**, **`Fresh`**,
    and has the shared `[introduction, block]` shape.

    ⭐ This discharges the load-bearing obligation for the shared fall-through:
    the shape is **in the domain**, not an out-of-domain witness (RULE 59).
    Combined with `shrIntroBlock_reaches_fallthrough` (§7b), the shared-loan gap
    was established on the same footing as the mutable one was — and, like the
    mutable one, it is now **closed at one guard**.  ⛔ This sentence cited §7b as
    *"all nineteen guards decline, for every `rec`"*; that was true when it was
    written and is FALSE since the shared fold: §7b's theorem declines **eighteen**
    of the nineteen for every `rec`, and its tenth conjunct is the positive
    `(GenChain.asShrLoanRight? c).isSome = true`.  ⚠ What this theorem contributes
    is unchanged — the shape is reachable and `Fresh`, i.e. in the domain. -/
theorem shrFallthrough_reachable_fresh
    {T : String} {n : Nat}
    {αs αs' αs'' : List (Option Lifetime)} {τs τs' τs'' υs τf : List Value}
    {a b c₂ : Value} (hD : D.WellFormed) (st : Nat)
    (hv : a = .cons T n αs τs υs) (hv' : b = .adt T αs' τs')
    (hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlenυ : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k])
    (hsr : ∀ k (hk : k < υs.length),
      Gen.IsShrLoanRightBase (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
        (p := .covariant) (.covariant (hf k hk))))
    (hw' : c₂ = .adt T αs'' τs'')
    (hlenα : αs'.length = αs''.length)
    (hα : ∀ i (hi : i < αs'.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs'[i] (αs''[i]'(by omega)))
    (hlenτ : τs'.length = τs''.length)
    (hτ : ∀ j (hj : j < τs'.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs'[j] (τs''[j]'(by omega)))
    (hentryFresh : (GenChain.cons
        (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
          (.covariant (SubtypeT.consAdt st hv hv' hadt hn hft hlenυ hf)))
        (GenChain.single (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
          (p := .covariant)
          (.covariant (SubtypeT.adt hv' hw' hlenα hα hlenτ hτ))))).Fresh)
    (hbk : AdtBlockOk D Δ T αs' αs'' τs' τs'' n) :
    ∀ w ∈ (GenChain.cons
        (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
          (.covariant (SubtypeT.consAdt st hv hv' hadt hn hft hlenυ hf)))
        (GenChain.single (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
          (p := .covariant)
          (.covariant (SubtypeT.adt hv' hw' hlenα hα hlenτ hτ))))).asAdtField?
        hD n,
      ∀ k hk hk',
        (w.fs k hk hk').Reachable ∧ (w.fs k hk hk').Fresh ∧
        ∃ (mid : Value) (gh : Gen D Δ Γ .covariant (w.left[k]'hk) mid)
          (tl : GenChain D Δ Γ .covariant mid (w.right[k]'hk')),
          w.fs k hk hk' = GenChain.cons gh tl ∧
          Gen.IsShrLoanRightBase gh ∧ tl.IsSingleBlock := by
  intro w hw k hk hk'
  refine ⟨?_, ?_, ?_⟩
  case refine_1 =>
      exact GenChain.Reachable.adtField _ (GenChain.Reachable.entry _ _) hD n w
        hw k hk hk'
  case refine_2 => exact fieldChain_fresh hD n _ hentryFresh w hw k hk hk'
  case refine_3 =>
      obtain ⟨mid, gh, tl, heq, ⟨w₀, hw₀, hk1, hk1', hhd⟩,
        ⟨v, hv0, hk2, hk2', htl⟩⟩ :=
        fieldChain_cons_shape_shr hD n _ _ w hw k hk hk'
      refine ⟨mid, gh, tl, heq, hhd ?_, htl ?_⟩
      case refine_1 =>
          exact consAdt_field_isShrLoanRightBase st hv hv' hadt hn hft hlenυ hf
            hsr w₀ hw₀ k hk1 hk1'
      case refine_2 =>
          exact single_adt_fieldChain_isSingleBlock hD hv' hw' hlenα hα hlenτ hτ
            hbk v hv0 k hk2 hk2'

/-! ## §21 — stamp-agnosticism, checked before re-deriving anything

⚠ `SubtypeT.stampAt` is constructor-preserving **and recursive**: it re-stamps
every premise (`SubtypeTMeasure.lean:237`).  So restating the conjunction over
`entry_fresh`'s stamped entries replaces `hf k hk` by `(hf k hk).stampAt _`
throughout.  Whether that is mechanical or a re-derivation turns on four
questions, asked **before** any rewriting:

| # | question | answer |
|---|---|---|
| 1 | does `stampAt` preserve `Gen.IsMutLoanSameBase`? | ✅ **proved below** |
| 2 | is `consAdt_field_isMutLoanSameBase` stamp-agnostic? | ✅ it quantifies over an **arbitrary** `hf`, and `(consAdt st … hf).stampAt 0` is a `consAdt` with `hf' := fun k hk => (hf k hk).stampAt _` — so it applies at `hf'` |
| 3 | is `fieldChain_cons_shape''` stamp-agnostic? | ✅ stated for arbitrary `g`, `t`; it mentions no rule at all |
| 4 | is `single_adt_fieldChain_isSingleBlock` stamp-agnostic? | ✅ stated for an arbitrary `SubtypeT.adt hv hv' …`, and `stampAt` preserves `.adt` with stamped premises |

⚠ Rows 2–4 are read from the **statements** of those lemmas, not machine-checked
by instantiation; row 1 is proved. -/

/-- ✅ **Check 1: stamping preserves the head property.** -/
theorem stampAt_isMutLoanSameBase {a b : Value} (h : SubtypeT D Δ Γ a b)
    (n : Nat)
    (hg : Gen.IsMutLoanSameBase (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
      (p := .covariant) (.covariant h))) :
    Gen.IsMutLoanSameBase (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
      (p := .covariant) (.covariant (h.stampAt n))) := by
  cases h with
  | mutLoanSame _ _ _ => exact trivial
  | refl _ => exact absurd hg id
  | box _ _ _ => exact absurd hg id
  | tuple _ _ _ _ => exact absurd hg id
  | mutLoan _ _ _ _ => exact absurd hg id
  | shrLoan _ _ _ _ => exact absurd hg id
  | mutBorrow _ _ _ _ _ => exact absurd hg id
  | shrBorrow _ _ _ _ => exact absurd hg id
  | adt _ _ _ _ _ _ => exact absurd hg id
  | cons _ _ _ _ _ => exact absurd hg id
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hg id
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hg id
  | shrLoanRight _ _ _ => exact absurd hg id
  | mutLoanDeadLeft _ _ _ _ => exact absurd hg id
  | shrLoanDeadLeft _ _ _ _ => exact absurd hg id
  | mutLoanRight _ _ _ _ => exact absurd hg id
  | bot _ _ _ _ => exact absurd hg id
  | mutBorrowDeadRight _ _ _ _ _ => exact absurd hg id
  | shrBorrowDeadRight _ _ _ _ => exact absurd hg id

/-! ## §22 — ⚠⚠ `hentryFresh` DISCHARGED: the conjunction is unconditional

The entry is restated in the **stamped** form `GenChain.entry_fresh` demands, so
`Fresh` comes from the tree's own lemma rather than from a hypothesis.
`SubtypeT.stampAt` computes on a literal constructor, so the stamped entry is
**definitionally** a `consAdt` / `adt` and §19–§21's lemmas apply unchanged —
confirming checks 2–4 by instantiation rather than by reading. -/

/-- ⚠⚠ **THE CONJUNCTION, UNCONDITIONAL.**  Every field chain of the `adtField`
    descent from a stamped two-element entry is **reachable**, **`Fresh`**, and
    carries the two properties `introBlockShape_reaches_fallthrough_prop`
    consumes — hence declines all nineteen of `composeFuel`'s guards. -/
theorem fallthrough_reachable_fresh_stamped
    {T : String} {n : Nat}
    {αs αs' αs'' : List (Option Lifetime)} {τs τs' τs'' υs τf : List Value}
    {a b c₂ : Value} (hD : D.WellFormed) (st : Nat)
    (hv : a = .cons T n αs τs υs) (hv' : b = .adt T αs' τs')
    (hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlenυ : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k])
    (hms : ∀ k (hk : k < υs.length),
      Gen.IsMutLoanSameBase (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
        (p := .covariant) (.covariant (hf k hk))))
    (hw' : c₂ = .adt T αs'' τs'')
    (hlenα : αs'.length = αs''.length)
    (hα : ∀ i (hi : i < αs'.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs'[i] (αs''[i]'(by omega)))
    (hlenτ : τs'.length = τs''.length)
    (hτ : ∀ j (hj : j < τs'.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs'[j] (τs''[j]'(by omega)))
    (hbk : AdtBlockOk D Δ T αs' αs'' τs' τs'' n) :
    ∀ w ∈ (GenChain.cons
        (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
          (.covariant ((SubtypeT.consAdt st hv hv' hadt hn hft hlenυ
            hf).stampAt 0)))
        (GenChain.single (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
          (p := .covariant)
          (.covariant ((SubtypeT.adt hv' hw' hlenα hα hlenτ hτ).stampAt
            (SubtypeT.consAdt st hv hv' hadt hn hft hlenυ
              hf).npromo))))).asAdtField? hD n,
      ∀ k hk hk',
        (w.fs k hk hk').Reachable ∧ (w.fs k hk hk').Fresh ∧
        ∃ (mid : Value) (gh : Gen D Δ Γ .covariant (w.left[k]'hk) mid)
          (tl : GenChain D Δ Γ .covariant mid (w.right[k]'hk')),
          w.fs k hk hk' = GenChain.cons gh tl ∧
          Gen.IsMutLoanSameBase gh ∧ tl.IsSingleBlock := by
  intro w hw k hk hk'
  refine ⟨?_, ?_, ?_⟩
  case refine_1 =>
      exact GenChain.Reachable.adtField _ (GenChain.Reachable.entry _ _) hD n w
        hw k hk hk'
  case refine_2 =>
      exact fieldChain_fresh hD n _ (GenChain.entry_fresh _ _) w hw k hk hk'
  case refine_3 =>
      obtain ⟨mid, gh, tl, heq, ⟨w₀, hw₀, hk1, hk1', hhd⟩,
        ⟨v, hv0, hk2, hk2', htl⟩⟩ :=
        fieldChain_cons_shape'' hD n _ _ w hw k hk hk'
      refine ⟨mid, gh, tl, heq, hhd ?_, htl ?_⟩
      case refine_1 =>
          exact consAdt_field_isMutLoanSameBase 0 hv hv' _ hn hft hlenυ _
            (fun k hk => stampAt_isMutLoanSameBase (hf k hk) _ (hms k hk))
            w₀ hw₀ k hk1 hk1'
      case refine_2 =>
          exact single_adt_fieldChain_isSingleBlock hD hv' hw' hlenα hα hlenτ _
            hbk v hv0 k hk2 hk2'

/-! ## §23 — ⚠⚠ THE WITNESS: a well-formed declaration with a loan-shaped field

§D.26.2 left one assumption: *that some well-formed declaration has a
constructor field whose instantiated type is a mutable loan.*  Four independent
readings said nothing forbids it (`Value.WellFormed` recurses into `.mutLoan`,
`WfVariance.mutLoan` exists, `WellFormedCtors` imposes only `WellFormed`, and
`Value.WellFormed.mutLoan_iff` is a **used** `@[simp]` inversion that would
otherwise be vacuous).  This section replaces those readings with a
**construction**.

⚠ **No obligation came back false.**  All six conditions of
`TypeDecl.WellFormed` hold at `loanDecl`. -/

def loanDecl : TypeDecl where
  lifetimes := [⟨⟨"a"⟩, .invariant⟩]
  typeVars := []
  constructors := [⟨[.mutLoan (some ⟨"a"⟩) (.tuple [])]⟩]
  move := none
  forget := none
  «end» := []
  lifetimeConstraints := ∅

def loanCtx : DeclCtx := ⟨fun T => if T = "T" then some loanDecl else none⟩

theorem loanDecl_consistent : loanDecl.Consistent := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_1 =>
      intro C hC τ hτ
      simp only [loanDecl, List.mem_singleton] at hC
      subst hC
      simp only [List.mem_singleton] at hτ
      subst hτ
      simp [loanDecl, Value.allLifetimes, Value.typeVars,
        TypeDecl.boundLifetimes, TypeDecl.boundTypeVars]
  case refine_2 =>
      intro C hC τ hτ
      simp only [loanDecl, List.mem_singleton] at hC
      subst hC
      simp only [List.mem_singleton] at hτ
      subst hτ
      simp [Value.noEmptyLifetime]
  case refine_3 => intro c hc; exact absurd hc (by simp [loanDecl])
  case refine_4 => simp [loanDecl]
  case refine_5 => simp [loanDecl]
  case refine_6 =>
      intro C hC
      simp [loanDecl] at hC
  case refine_7 =>
      intro C hC
      simp [loanDecl] at hC
  case refine_8 => simp [loanDecl]

theorem loanDecl_ctors : loanDecl.WellFormedCtors loanCtx := by
  intro C hC i hi
  simp only [loanDecl, List.mem_singleton] at hC
  subst hC
  have h0 : i = 0 := by simp only [List.length_singleton] at hi; omega
  subst h0
  simp [loanDecl]

theorem loanDecl_variance : loanDecl.WfVarianceCond loanCtx := by
  intro C hC τ hτ
  simp only [loanDecl, List.mem_singleton] at hC
  subst hC
  simp only [List.mem_singleton] at hτ
  subst hτ
  exact WfVariance.mutLoan (i := 0) (by simp [loanDecl]) rfl rfl
    (by simp [loanDecl, LE.le, Variance.Le])
    (WfVariance.tuple rfl (fun i hi => absurd hi (by simp)))

theorem loanDecl_lft : loanDecl.WfLftConstraints loanCtx := by
  intro C hC τ hτ
  simp only [loanDecl, List.mem_singleton] at hC
  subst hC
  simp only [List.mem_singleton] at hτ
  subst hτ
  simp only [WfEndable, WfEndables]

/-- ⚠⚠ **THE WITNESS.**  A well-formed declaration with a loan-shaped
    constructor field — the single assumption of §D.26.2, discharged. -/
theorem loanDecl_wf : loanDecl.WellFormed loanCtx :=
  ⟨loanDecl_consistent, loanDecl_ctors, loanDecl_variance,
    (by intro C hC; simp [loanDecl] at hC),
    ⟨by intro C hC; simp [loanDecl] at hC,
      by intro C hC; simp [loanDecl] at hC⟩,
    loanDecl_lft⟩

theorem loanCtx_wf : loanCtx.WellFormed := by
  intro T hT
  simp only [DeclCtx.lookup, loanCtx]
  split
  case isTrue => exact loanDecl_wf
  case isFalse h =>
      exact absurd hT (by simp [DeclCtx.Mem, loanCtx, h])

end Coverage

/-! ## §24 — axiom audit -/

#print axioms BorrowCheck.BC.Coverage.consAdt_field_cls
#print axioms BorrowCheck.BC.Coverage.consAdt_field_famB
#print axioms BorrowCheck.BC.Coverage.adt_field_not_allBase
#print axioms BorrowCheck.BC.Coverage.fieldChain_cons_not_allComparisonB
#print axioms BorrowCheck.BC.Coverage.fieldChain_cons_not_allBase
#print axioms BorrowCheck.BC.Coverage.block_special_adjacency_reachable
#print axioms BorrowCheck.BC.Coverage.block_intro_adjacency_reachable
#print axioms BorrowCheck.BC.Coverage.block_intro_adjacency_head_is_intro
#print axioms BorrowCheck.BC.Coverage.mutLoanSame_cls_intro
#print axioms BorrowCheck.BC.Coverage.introBlock_reaches_fallthrough
#print axioms BorrowCheck.BC.Coverage.shrLoanRight_cls_intro
#print axioms BorrowCheck.BC.Coverage.shrIntroBlock_reaches_fallthrough
#print axioms BorrowCheck.BC.Coverage.shrFallthrough_reachable_fresh
#print axioms BorrowCheck.BC.Coverage.shrIntroBlock_decl_pos
#print axioms BorrowCheck.BC.Coverage.consAdt_field_isShrLoanRightBase
#print axioms BorrowCheck.BC.Coverage.mutLoanBlock_content_isBlock
#print axioms BorrowCheck.BC.Coverage.Gen.castParts_isMutLoanBlock
#print axioms BorrowCheck.BC.Coverage.GenChain.castEnds_isSingleMutLoanBlock
#print axioms BorrowCheck.BC.Coverage.isMutLoanSameBase_inv
#print axioms BorrowCheck.BC.Coverage.introBlockShape_reaches_fallthrough
#print axioms BorrowCheck.BC.Coverage.shrIntroBlockShape_reaches_fallthrough
#print axioms BorrowCheck.BC.Coverage.introHead_not_adtField
#print axioms BorrowCheck.BC.Coverage.introSingle_not_adtField
#print axioms BorrowCheck.BC.Coverage.fieldChain_fresh
#print axioms BorrowCheck.BC.Coverage.GenChain.castEnds_single
#print axioms BorrowCheck.BC.Coverage.fieldChain_cons_shape
#print axioms BorrowCheck.BC.Coverage.fieldChain_cons_shape'
#print axioms BorrowCheck.BC.Coverage.castEnds_transport
#print axioms BorrowCheck.BC.Coverage.cons_castEnds_transport
#print axioms BorrowCheck.BC.Coverage.introBlockShape_reaches_fallthrough_isb
#print axioms BorrowCheck.BC.Coverage.introBlockShape_reaches_fallthrough_prop
#print axioms BorrowCheck.BC.Coverage.consAdt_field_isMutLoanSameBase
#print axioms BorrowCheck.BC.Coverage.fieldChain_cons_shape''
#print axioms BorrowCheck.BC.Coverage.single_adt_fieldChain_isSingleBlock
#print axioms BorrowCheck.BC.Coverage.fallthrough_reachable_fresh
#print axioms BorrowCheck.BC.Coverage.stampAt_isMutLoanSameBase
#print axioms BorrowCheck.BC.Coverage.fallthrough_reachable_fresh_stamped
#print axioms BorrowCheck.BC.Coverage.loanDecl_wf
#print axioms BorrowCheck.BC.Coverage.loanCtx_wf

end BorrowCheck.BC
