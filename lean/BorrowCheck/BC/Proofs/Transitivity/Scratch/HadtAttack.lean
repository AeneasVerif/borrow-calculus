import BorrowCheck.BC.Proofs.Transitivity.Scratch.Assembly

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.HadtAttack —
  **Lane F**: the attack on the `Hadt` (`AdtResidual`) hypothesis of
  `Assembly.globalCoverageA`.

  ## Verdict (see `reports/report-lanefa-hadt.md`)

  `AdtResidual` (`Assembly.lean:229`) says: whenever the ADT header view
  (`GenChain.asAdtHeader?`) or the ADT field view (`asAdtField?`) fires on the
  dispatched chain `w.1`, then `composeAdt` or `composeField` succeeds.

  It is **neither refuted nor proved**.  Its truth reduces to two genuinely open
  obligations, both sitting on §78's reachability wall:

  * **HOLE 15b** (`HoleGuards.Hole15b`) — `composeHeader` always succeeds when the
    header view fires.  `composeHeader` declines **iff** the header sub-chain
    `hd.hdr` does not collapse under `normaliseFull` **and** `asAdtArg? hd.hdr =
    none`.  The latter, given that `hd.hdr` has FOLDED (`.adt`) endpoints **by
    construction**, forces an *internal* header element whose carried `adt ≤ adt`
    derivation is the `refl` constructor (not `Subtype.adt`).  Combined with
    non-collapse (≥ 2 surviving `Subtype.adt` elements), this needs a
    reachable+fresh+Normalised chain of **length ≥ 3** — which no witness in the
    tree exhibits.

  * **HOLE 15a** (`HoleGuards.Hole15a`) — `composeHeader` succeeds ⇒ `composeAdt`
    or `composeField`.  `composeAdt` additionally requires **both endpoints
    folded**; otherwise `composeField` must fire, whose `hsp` `dite` is a
    measure/reachability side-condition (`composeField_mlt`).

  ## Correction to the master report (§294.2)

  The report claims HOLE 15's counterexample class *is* §36.2's wall.  It is not:
  the §36.2 / `WallReach.wallShape_reachable` witness is a
  `(Subtype-MutableLoan-Right, Subtype-MutableLoan-Dead-Left)` **loan** chain, and
  loan rules do **not** fire the ADT header view.  Hence that wall — the one
  `composeLoanCancel` claims (§309) — is **not** a counterexample to
  `AdtResidual`; `guardsOfViewFires` routes it through the gate residual, never
  through `Hadt`.  The lemmas below establish this at source.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace HadtAttack

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## The §36.2 loan wall does not fire the ADT header view -/

/-- `Subtype-MutableLoan-Right` is not an ADT header rule: `SubtypeT.adtHeader?`
    reaches its `| _ => none` catch-all. -/
theorem mutLoanRight_adtHeader?_none {v₀ v₁ : Value} {α : Option Lifetime}
    {τ τ' : Value} (hv : v₀ = τ) (hv' : v₁ = .mutLoan α τ')
    (hin : SubtypeT D Δ (Γ.kill α) τ τ') (hfg : ForgettableT D Δ Γ true τ) :
    (SubtypeT.mutLoanRight hv hv' hin hfg).adtHeader? = none := rfl

/-- `Subtype-MutableLoan-Dead-Left` is not an ADT header rule either. -/
theorem mutLoanDeadLeft_adtHeader?_none {v₀ v₁ : Value} {α : Option Lifetime}
    {τ τ' : Value} (hv : v₀ = .mutLoan α τ) (hv' : v₁ = τ')
    (hd : LftDead Γ α) (hsub : SubtypeT D Δ Γ τ τ') :
    (SubtypeT.mutLoanDeadLeft hv hv' hd hsub).adtHeader? = none := rfl

/-- Lifted to `Gen`: a covariant `base` over `Subtype-MutableLoan-Right` has no
    ADT header view. -/
theorem gen_mutLoanRight_asAdtHeader?_none {v₀ v₁ : Value} {α : Option Lifetime}
    {τ τ' : Value} (hv : v₀ = τ) (hv' : v₁ = .mutLoan α τ')
    (hin : SubtypeT D Δ (Γ.kill α) τ τ') (hfg : ForgettableT D Δ Γ true τ) :
    (Gen.base (SubtypeVT.covariant
      (SubtypeT.mutLoanRight hv hv' hin hfg))).asAdtHeader? = none := rfl

/-- Lifted to `Gen`: a covariant `base` over `Subtype-MutableLoan-Dead-Left` has
    no ADT header view. -/
theorem gen_mutLoanDeadLeft_asAdtHeader?_none {v₀ v₁ : Value}
    {α : Option Lifetime} {τ τ' : Value} (hv : v₀ = .mutLoan α τ) (hv' : v₁ = τ')
    (hd : LftDead Γ α) (hsub : SubtypeT D Δ Γ τ τ') :
    (Gen.base (SubtypeVT.covariant
      (SubtypeT.mutLoanDeadLeft hv hv' hd hsub))).asAdtHeader? = none := rfl

/-- **The §36.2 loan wall does not fire the ADT header view.**  The exact chain
    `WallReach.wallShape_reachable` proves reachable — a `mutLoanRight` head over
    a `mutLoanDeadLeft` tail — has `GenChain.asAdtHeader? = none`, so it never
    reaches `AdtResidual`'s antecedent through the header disjunct.  It is
    `composeLoanCancel` residue (§309), not `composeAdt`/`composeField` residue. -/
theorem loanWall_asAdtHeader?_none
    {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs : List Value} {α : Option Lifetime} {τ τ' : Value}
    (hv : (Value.cons T n αs τs υs) = τ)
    (hv' : (Value.mutLoan α τ') = .mutLoan α τ')
    (hin : SubtypeT D Δ (Γ.kill α) τ τ')
    (hfg : ForgettableT D Δ Γ true τ)
    (hd : LftDead Γ α)
    (hsub : SubtypeT D Δ Γ τ' (.adt T αs' τs')) :
    GenChain.asAdtHeader?
      (GenChain.cons
        (Gen.base (SubtypeVT.covariant (SubtypeT.mutLoanRight hv hv' hin hfg)))
        (GenChain.single (Gen.base (SubtypeVT.covariant
          (SubtypeT.mutLoanDeadLeft hv' rfl hd hsub))))) = none := rfl

/-! ## The field-view disjunct of `AdtResidual` is redundant

  `AdtResidual`'s antecedent is `asAdtHeader? ∨ asAdtField?`.  The field view is a
  strict refinement of the header view (`HoleField.genChain_asAdtField?_imp_
  asAdtHeader?`), so the second disjunct never adds anything: proving the
  header-only implication proves the whole residual.  This isolates the real work
  to a single view. -/

variable {p : Variance} {a b : Value}

/-- The header-only form of `AdtResidual`'s per-chain obligation. -/
abbrev HeaderResidualAt (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) : Prop :=
  (GenChain.asAdtHeader? w.1).isSome = true →
    (composeAdt hwa hwb c hr hf w rec).isSome = true ∨
      (composeField hD hwa hwb c hr hf w rec).isSome = true

/-- ✅ **`AdtResidual` reduces to its header-only form.**  Given the header-view
    implication at every reachable/fresh/normalised chain, the full residual
    follows: the `asAdtField?` disjunct is discharged through
    `HoleField.genChain_asAdtField?_imp_asAdtHeader?`, which turns a field view
    into a header view.  So `Hadt` is provable **iff** `HeaderResidualAt` is —
    the field disjunct carries no extra obligation. -/
theorem adtResidual_of_header (hD : D.WellFormed)
    (H : ∀ {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
      (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
      (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
      HeaderResidualAt hD hwa hwb c hr hf w rec) :
    Assembly.AdtResidual D Δ Γ p hD := by
  intro a b hwa hwb c hr hf w rec ctor hview
  rcases hview with hhdr | hfield
  · exact H hwa hwb c hr hf w rec hhdr
  · exact H hwa hwb c hr hf w rec
      (HoleField.genChain_asAdtField?_imp_asAdtHeader? hD ctor w.1 hfield)

/-! ## Hole15b — `NoRefl` does NOT exclude the refl-`hadt` wall, and does NOT
       transport across the `asAdtHeader?` extraction

  The `Hole15b` residue (`composeHeader` declines on a header-firing chain) needs
  `asAdtArg? hd.hdr = none`, whose sole route is an internal REFLEXIVE `hadt` (a
  `Subtype.refl` in the `adt ≤ adt` slot of a `cons`/`consAdt`/`adtStruct`
  element — `SubtypeVT.asAdt?` answers `none` on `Subtype-Refl`, `Step/Adt.lean:818`).

  A supervisor bulletin conjectured that `Normalised`'s `NoRefl` component
  excludes this — via a transport `w.1.NoRefl → hd.hdr.NoRefl`.  ⚠ **Both halves
  are false, machine-checked below:**

  * `Gen.isRefl?` (`Step/Normalise.lean:486`) fires only on a *top-level*
    `Subtype.refl` (or `declSub` with equal decls), NOT on a nested
    `hadt = Subtype.refl`.  So a `consAdt`-with-refl-`hadt` element is
    `NoRefl`-admissible (`consAdt_refl_hadt_isRefl?_none`).
  * `asAdtHeader?` **extracts** that nested `hadt` and lifts it to the TOP LEVEL
    of `hd.hdr` (`SubtypeT.adtHeader?` consAdt case sets `hdr := hadt`,
    `Step/Adt.lean:123`), where `asAdtArg?` rejects it.  So the extraction
    MANUFACTURES a refl: `w.1.NoRefl` does NOT give `hd.hdr.NoRefl`, and
    `asAdtArg? hd.hdr = none` IS reachable on a `NoRefl` chain
    (`noRefl_not_transported_to_header`).

  ⇒ `Hole15b` is NOT provable via `NoRefl`.  No `Normalised` component excludes
  the length-≥3 refl-`hadt` wall, and `GenChain.Reachable` has no length bound.
  `Hole15b` stays open on the length-≥3 reachability question. -/

/-- ⚠ **The `Hole15b` wall element is `NoRefl`-admissible.**  A `Subtype-Cons-Adt`
    element whose carried `adt ≤ adt` derivation is `Subtype.refl` has
    `Gen.isRefl? = none` — `isRefl?` does not look inside the rule's premises. -/
theorem consAdt_refl_hadt_isRefl?_none
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs υs τf : List Value}
    (s : Nat)
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs τs = τf)
    (hlen : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k]) :
    (Gen.base (SubtypeVT.covariant
      (SubtypeT.consAdt (D := D) (Δ := Δ) (Γ := Γ)
        (T := T) (n := n) (αs := αs) (αs' := αs) (τs := τs) (τs' := τs)
        (υs := υs) (τf := τf)
        s rfl rfl (SubtypeT.refl rfl) hn hft hlen hf))).isRefl? = none := rfl

/-- The refl header element that `asAdtHeader?` extracts from a
    `consAdt`-with-refl-`hadt` fails `asAdt?` — the element-level source of
    `asAdtArg? hd.hdr = none`. -/
theorem refl_asAdt?_none {T : String} {αs : List (Option Lifetime)}
    {τs : List Value} :
    SubtypeVT.asAdt? (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (SubtypeT.refl (v₀ := .adt T αs τs) (τ := .adt T αs τs) rfl))
      = none := rfl

/-- ⭐ **The transport `w.1.NoRefl → hd.hdr.NoRefl` FAILS (machine-checked).**  On
    the single `consAdt`-with-refl-`hadt` chain — `NoRefl`-admissible by
    `consAdt_refl_hadt_isRefl?_none` — `asAdtHeader?` succeeds (the `.map` lands on
    `some`) yet the extracted header chain has `asAdtArg? hd.hdr = none` (isSome =
    `false`).  So `asAdtArg? = none` is reachable on a `NoRefl` chain: `NoRefl`
    does not close `Hole15b`.  (This single chain is not itself a full wall —
    `composeHeader` still collapses a length-1 header — but it refutes the
    transport the free-win argument needed; the length-≥3 wall reuses the same
    manufactured refl.) -/
theorem noRefl_not_transported_to_header
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs υs τf : List Value}
    (s : Nat)
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs τs = τf)
    (hlen : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k]) :
    (GenChain.asAdtHeader? (GenChain.single (Gen.base (SubtypeVT.covariant
      (SubtypeT.consAdt (D := D) (Δ := Δ) (Γ := Γ)
        (T := T) (n := n) (αs := αs) (αs' := αs) (τs := τs) (τs' := τs)
        (υs := υs) (τf := τf)
        s rfl rfl (SubtypeT.refl rfl) hn hft hlen hf))))).map
      (fun hd => (GenChain.asAdtArg? hd.hdr).isSome) = some false := rfl

section Audit
#print axioms loanWall_asAdtHeader?_none
#print axioms adtResidual_of_header
#print axioms consAdt_refl_hadt_isRefl?_none
#print axioms noRefl_not_transported_to_header
end Audit

end HadtAttack
end BorrowCheck.BC
