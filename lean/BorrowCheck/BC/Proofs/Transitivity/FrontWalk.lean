/-
  BorrowCheck.BC.Proofs.Transitivity.FrontWalk —
  **the contravariant gate's transport, done one element at a time.**

  `forgetBack` is handed a **multi-element** chain at exactly two places, and both
  are contravariant:

  * `GenChain.forgetGateFront?`         (`ForgetBack.lean`) — `forgetBack t.reverse`
  * `GenChain.mutLoanRightForgetFront?` (`ForgetBack.lean`) — `forgetBack t.reverse`

  Their covariant twins, `GenChain.forgetGateBack?` and
  `GenChain.mutLoanRightForget?`, never do that: they **recurse**, and hand
  `forgetBack` a `GenChain.single` one element at a time.

  That asymmetry is expensive.  The `F` side has no chain-level coverage
  statement at all — `Coverage.ForgetCoverageOn` is quantified over a **`Gen`**
  and instantiated only at `GenChain.single` — and a chain of length `≥ 2` in the
  ADT family with a non-folded endpoint is claimed by no `F`-side guard:
  `Subtype-Adt`'s argument view demands a folded ADT at *both* endpoints, and the
  three front-only views refuse a chain of length `≥ 2` outright.

  ## The construction

  The reversed tail is only ever *transported across*, and transport composes.
  So it need not be handed over whole: for `t = .cons g t'` at `contravariant`,
  `g` read backwards is a **covariant single element**, and `forgetBack` on it
  moves the premise one place along.  Recursing on the tail walks `t`
  left-to-right with an accumulator, so no `snoc` is needed — `GenChain` has
  none.

  ⚠ The backward reading is `Gen.frontStep`, **not** `Gen.flip`.  `Gen.flip`
  would put a flip on every step, and a flip is forbidden by the `F`-side
  coverage domain and cannot be normalised away (a flip over a substitution block
  is not a `Gen.pushFlip?` redex).  `Gen.frontStep` takes the *denotation*
  instead, so every step is a plain `Gen.base` and lands in the all-`base`
  domain the one-element coverage result is already stated in.

  ⚠ `Gen.denote` is not measure preserving, and that is why this is admissible
  here and nowhere else.  `GenChain.covHalf`'s docstring (`SubtypeTGen.lean`)
  states the side condition and names this very consumer: the projection *"costs
  nothing here because the consumers (`forgetBack`, `GenChain.compat`) make no
  recursive `composeFuel` call and so impose no measure obligation"*.  Both hold:
  `composeForgetGateContra` and `composeMutLoanRightContra` add no
  `decreasing_by` goal from the gate view, and `forgetBack` computes its own fuel
  from the chain it is given.  `composeForgetGateInv` already relies on exactly
  this, passing `w.1.covHalf` and `w.1.reverse.covHalf` to
  `GenChain.forgetGateBack?`.

  ## Completeness

  The walk alone is **not** a substitute: `forgetBackFuel` short-circuits on
  `forgetShape?` at the chain's left endpoint, which for `t.reverse` is the whole
  chain's right end — the end the walk reaches *last*
  (`forgetBack_isSome_of_forgetShape` against
  `GenChain.forgetFrontWalk?_cons_eq_none`).  So the two are dispatched:
  `GenChain.forgetFrontWalkOr?` tries the original first and falls back to the
  walk, which is the `Option` discipline the rest of `ForgetBack.lean` follows
  and makes the replacement **complete by construction** —
  `GenChain.forgetFrontWalkOr?_isSome_of_orig`.
-/
import BorrowCheck.BC.Proofs.Transitivity.ForgetBack

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## One element, read backwards, as a `base` -/

/-- **One element of a chain, read backwards, materialised as a `base`.**

    Definitionally the denotation of `Gen.flip`: `Gen.denote`'s own `flip` case is
    `g.denote.reverseVariance` (`SubtypeTGen.lean`).  So this is `g.flip` with its
    block structure discarded — which is what puts it in the all-`base` domain. -/
noncomputable def Gen.frontStep {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) : Gen D Δ Γ p.reverse b a :=
  Gen.base g.denote.reverseVariance

/-- ✅ `Gen.frontStep` and `Gen.flip` have the same denotation — the backward
    reading is unchanged, only its representation. -/
theorem Gen.frontStep_denote {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    (Gen.frontStep g).denote = (Gen.flip g).denote := rfl

/-- ✅ **A `frontStep` is a `base`**, hence in every constructor-set invariant. -/
theorem Gen.frontStep_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (S : GenKinds) : (Gen.frontStep g).Uses S := trivial

/-- **One element, materialised as a `base`, in place** (no reversal). -/
noncomputable def Gen.materialise {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) : Gen D Δ Γ p a b :=
  Gen.base g.denote

/-- ✅ `Gen.frontStep` *is* materialisation composed with `Gen.flip`. -/
theorem Gen.frontStep_eq_materialise_flip {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) :
    Gen.frontStep g = Gen.materialise (Gen.flip g) := rfl

/-- ✅ A materialised element is a `base`, hence in every constructor set. -/
theorem Gen.materialise_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (S : GenKinds) : (Gen.materialise g).Uses S := trivial

/-! ## The walk

A contravariant chain `m → b` denotes `b ≤ … ≤ m`.  Reading its **first**
element backwards gives a covariant single element `m₁ → m`, which is what
`forgetBack` takes, and the answer is a forgettability at `m₁` — one place
further right.  Recursing on the tail walks the chain **left to right**, the
direction a `GenChain` can be consumed in.
-/

/-- **Transport a forgettability premise from a contravariant chain's left end to
    its right end, one element at a time.** -/
noncomputable def GenChain.forgetFrontWalk? {ins : Bool} (gc : FrozenGC D Δ) :
    {m b : Value} → GenChain D Δ Γ .contravariant m b →
    ForgettableT D Δ Γ ins m → Option (ForgettableT D Δ Γ ins b)
  | _, _, .single g, hf => forgetBack (GenChain.single g.frontStep) hf gc
  | _, _, .cons g t, hf =>
      match forgetBack (GenChain.single g.frontStep) hf gc with
      | none => none
      | some hf₁ => GenChain.forgetFrontWalk? gc t hf₁

/-! ## ⚠ Completeness: the walk alone is not a substitute -/

/-- ⚠⚠ **The original's unconditional exit.**  Whatever the chain, `forgetBack`
    answers `some` as soon as its left endpoint is forget-immediate —
    `Forgettable-Bot`, `Forgettable-Literal`, `Forgettable-SharedBorrow`. -/
theorem forgetBack_isSome_of_forgetShape {ins : Bool} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (hf : ForgettableT D Δ Γ ins b)
    (gc : FrozenGC D Δ) (r : ForgettableT D Δ Γ ins a)
    (h : forgetShape? (D := D) (Δ := Δ) (Γ := Γ) (ins := ins) a = some r) :
    (forgetBack c hf gc).isSome = true := by
  unfold forgetBack
  rw [forgetBackFuel, h]
  rfl

/-- ⚠⚠ **The walk has no such exit.**  If its first step fails it answers `none`,
    whatever the chain's right endpoint is.  Against the theorem above, this is
    why the walk must be *dispatched with* the original rather than replace
    it. -/
theorem GenChain.forgetFrontWalk?_cons_eq_none {ins : Bool} (gc : FrozenGC D Δ)
    {m m₁ b : Value} (g : Gen D Δ Γ .contravariant m m₁)
    (t : GenChain D Δ Γ .contravariant m₁ b) (hf : ForgettableT D Δ Γ ins m)
    (h : forgetBack (GenChain.single g.frontStep) hf gc = none) :
    GenChain.forgetFrontWalk? gc (GenChain.cons g t) hf = none := by
  simp only [GenChain.forgetFrontWalk?, h]

/-- **The two, dispatched.**  Try the whole reversed chain exactly as
    `GenChain.forgetGateFront?` does today; fall back to the element-wise walk. -/
noncomputable def GenChain.forgetFrontWalkOr? {ins : Bool} (gc : FrozenGC D Δ)
    {m b : Value} (t : GenChain D Δ Γ .contravariant m b)
    (hf : ForgettableT D Δ Γ ins m) : Option (ForgettableT D Δ Γ ins b) :=
  match forgetBack t.reverse hf gc with
  | some r => some r
  | none => GenChain.forgetFrontWalk? gc t hf

/-- ✅✅ **Complete by construction**: never weaker than what the two call sites do
    today, so re-aiming them can only ever *add* coverage. -/
theorem GenChain.forgetFrontWalkOr?_isSome_of_orig {ins : Bool}
    (gc : FrozenGC D Δ) {m b : Value} (t : GenChain D Δ Γ .contravariant m b)
    (hf : ForgettableT D Δ Γ ins m)
    (h : (forgetBack t.reverse hf gc).isSome = true) :
    (GenChain.forgetFrontWalkOr? gc t hf).isSome = true := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
  simp only [GenChain.forgetFrontWalkOr?, hr]
  rfl

/-! ## The two replacements

Both keep `GenChain.compat` on the reversed tail exactly as the originals do.
That half was never the problem: `GenChain.compat` is a **theorem**, it composes
by `Compat-Trans` at any chain length, and it carries no `Option`.  The only
thing replaced is the transport.
-/

/-- **`GenChain.forgetGateFront?`, with the transport dispatched.**  Same type,
    same head match, same builder, same compatibility argument.

    The head match reads `Subtype-Bot`, `Subtype-MutableBorrow-Dead-Right` or
    `Subtype-SharedBorrow-Dead-Right` at the chain's first element. -/
noncomputable def GenChain.forgetGateFrontWalk? (hD : D.WellFormed)
    (gc : FrozenGC D Δ) :
    {a b : Value} → (c : GenChain D Δ Γ .contravariant a b) → b.WellFormed D Δ →
    Option ((({x : Value} → ForgettableT D Δ Γ false x → Compat D x b →
        SubtypeVT D Δ Γ .contravariant a x)) ×' ForgettableT D Δ Γ false b)
  | _, _, .single g, _ => g.asForgetGateFirst?
  | _, _, .cons g t, hwb =>
      match g.asForgetGateFirst? with
      | none => none
      | some v =>
          match GenChain.forgetFrontWalkOr? gc t v.2 with
          | none => none
          | some hfb =>
              some ⟨fun {_} hfx hcx =>
                v.1 hfx (Compat.trans hcx (GenChain.compat hD t.reverse hwb)),
                hfb⟩

/-- **`GenChain.mutLoanRightForgetFront?`, with the transport dispatched.**
    `Subtype-MutableLoan-Right` read at the chain's head; its forgettability
    premise sits at the head element's right end and is moved to the chain's
    right end. -/
noncomputable def GenChain.mutLoanRightForgetFrontWalk? (gc : FrozenGC D Δ) :
    {a b : Value} → (c : GenChain D Δ Γ .contravariant a b) →
    Option (ForgettableT D Δ Γ true b)
  | _, _, .single g =>
      match g.asMutLoanRightFirst? with
      | none => none
      | some w => some w.2.2.2.2.1
  | _, _, .cons g t =>
      match g.asMutLoanRightFirst? with
      | none => none
      | some w => GenChain.forgetFrontWalkOr? gc t w.2.2.2.2.1

/-! ## ⚠ The covariant sites need the dispatch, not the materialisation

`GenChain.forgetGateBack?` and `GenChain.mutLoanRightForget?` are already
per-element, so they hand `forgetBack` a `GenChain.single g` for `g` an element
of the normalised chain.  That `g` may be a **substitution block**, and three of
`forgetDispatch`'s fourteen arms exist precisely to read blocks — the
mutable-borrow block view, `Forgettable-Struct` read at the front, and the
unfolding view.  Materialising would destroy exactly what they read.

Contravariantly the objection does not arise, because the element is a backward
reading and those views decline it already.  So the covariant side gets the
dispatch and keeps the block first.
-/

/-- **The covariant one-element step, dispatched.**  The element as it stands
    first — so no block view is lost — then its materialisation, which is in the
    all-`base` domain. -/
noncomputable def Gen.forgetStepOr? {ins : Bool} (gc : FrozenGC D Δ)
    {a b : Value} (g : Gen D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) : Option (ForgettableT D Δ Γ ins a) :=
  match forgetBack (GenChain.single g) hf gc with
  | some r => some r
  | none => forgetBack (GenChain.single g.materialise) hf gc

/-- ✅ Never weaker than the element-wise call the covariant sites make today. -/
theorem Gen.forgetStepOr?_isSome_of_orig {ins : Bool} (gc : FrozenGC D Δ)
    {a b : Value} (g : Gen D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b)
    (h : (forgetBack (GenChain.single g) hf gc).isSome = true) :
    (Gen.forgetStepOr? gc g hf).isSome = true := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
  simp only [Gen.forgetStepOr?, hr]
  rfl


/-! ## The covariant walks

`GenChain.forgetGateBack?` and `GenChain.mutLoanRightForget?` already recurse
per element; what they lack is the fallback.  These are those two functions with
`Gen.forgetStepOr?` in place of the bare `forgetBack (GenChain.single g)`, and
then each is **dispatched with its original** so that completeness is again by
construction rather than by an argument about intermediate values (the two
recursions may return *different* `ForgettableT`s at the same chain, so a
pointwise comparison is not available — the dispatch sidesteps that entirely).
-/

/-- **`GenChain.forgetGateBack?` with the fallback step.**  Walks to the chain's
    last element, then transports back one element at a time, keeping the block
    reading first at every step. -/
noncomputable def GenChain.forgetGateBackWalk? (hD : D.WellFormed)
    (gc : FrozenGC D Δ) :
    {a b : Value} → (c : GenChain D Δ Γ .covariant a b) → a.WellFormed D Δ →
    Option ((({x : Value} → ForgettableT D Δ Γ false x → Compat D x a →
        SubtypeVT D Δ Γ .covariant x b)) ×' ForgettableT D Δ Γ false a)
  | _, _, .single g, _ => g.asForgetGate?
  | _, _, .cons g t, hwa =>
      match GenChain.forgetGateBackWalk? hD gc t
          ((Subtype.wellFormed_compat hD g.denote.out_cov.toProp).1.mp hwa) with
      | none => none
      | some v =>
          match Gen.forgetStepOr? gc g v.2 with
          | none => none
          | some hfa =>
              some ⟨fun {_} hfx hcx =>
                v.1 hfx (Compat.trans hcx
                  (GenChain.compat hD (GenChain.single g) hwa)),
                hfa⟩

/-- **The covariant gate view, dispatched.**  The shipped view first, then the
    walk. -/
noncomputable def GenChain.forgetGateBackOr? (hD : D.WellFormed)
    (gc : FrozenGC D Δ) {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (hwa : a.WellFormed D Δ) :
    Option ((({x : Value} → ForgettableT D Δ Γ false x → Compat D x a →
        SubtypeVT D Δ Γ .covariant x b)) ×' ForgettableT D Δ Γ false a) :=
  match GenChain.forgetGateBack? hD gc c hwa with
  | some v => some v
  | none => GenChain.forgetGateBackWalk? hD gc c hwa

/-- ✅✅ Complete by construction: never weaker than the shipped view. -/
theorem GenChain.forgetGateBackOr?_isSome_of_orig (hD : D.WellFormed)
    (gc : FrozenGC D Δ) {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (hwa : a.WellFormed D Δ)
    (h : (GenChain.forgetGateBack? hD gc c hwa).isSome = true) :
    (GenChain.forgetGateBackOr? hD gc c hwa).isSome = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  simp only [GenChain.forgetGateBackOr?, hv]
  rfl

/-- **`GenChain.mutLoanRightForget?` with the fallback step.**
    `Subtype-MutableLoan-Right`'s forgettability premise, moved to the chain's
    left end. -/
noncomputable def GenChain.mutLoanRightForgetWalk? (gc : FrozenGC D Δ) :
    {a b : Value} → (c : GenChain D Δ Γ .covariant a b) →
    Option (ForgettableT D Δ Γ true a)
  | _, _, .single g =>
      match g.asMutLoanRightLast? with
      | none => none
      | some w => some w.2.2.2.2.1
  | _, _, .cons g t =>
      match GenChain.mutLoanRightForgetWalk? gc t with
      | some hfm => Gen.forgetStepOr? gc g hfm
      | none =>
          match g.asMutLoanRightLast? with
          | none => none
          | some w => some w.2.2.2.2.1

/-- **The covariant `Subtype-MutableLoan-Right` transport, dispatched.** -/
noncomputable def GenChain.mutLoanRightForgetOr? (gc : FrozenGC D Δ)
    {a b : Value} (c : GenChain D Δ Γ .covariant a b) :
    Option (ForgettableT D Δ Γ true a) :=
  match GenChain.mutLoanRightForget? gc c with
  | some v => some v
  | none => GenChain.mutLoanRightForgetWalk? gc c

/-- ✅✅ Complete by construction: never weaker than the shipped view. -/
theorem GenChain.mutLoanRightForgetOr?_isSome_of_orig (gc : FrozenGC D Δ)
    {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (h : (GenChain.mutLoanRightForget? gc c).isSome = true) :
    (GenChain.mutLoanRightForgetOr? gc c).isSome = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  simp only [GenChain.mutLoanRightForgetOr?, hv]
  rfl

/-- **The chain's last element applies a forget-back-gated rule.**  What the
    covariant gate walk needs in order to find something. -/
def GenChain.EndsInGate : {a b : Value} → GenChain D Δ Γ .covariant a b → Prop
  | _, _, .single g => g.asForgetGate?.isSome = true
  | _, _, .cons _ t => GenChain.EndsInGate t

/-- **Some element applies `Subtype-MutableLoan-Right`**, in the shape the walk's
    recursion reads it. -/
def GenChain.HoldsMutLoanRight :
    {a b : Value} → GenChain D Δ Γ .covariant a b → Prop
  | _, _, .single g => g.asMutLoanRightLast?.isSome = true
  | _, _, .cons g t =>
      GenChain.HoldsMutLoanRight t ∨ g.asMutLoanRightLast?.isSome = true

/-! ## The `invariant` gate site is already all-`base`

`composeForgetGateInv` reads `w.1.covHalf` **and** `w.1.reverse.covHalf`.  The
second looks like a third backward-reading site.  It is not: `GenChain.covHalf`
rebuilds every element as a `base` — the same move `Gen.frontStep` makes, and
the precedent for it.
-/

/-- ✅ **`GenChain.covHalf` produces an all-`base` chain**, at any length. -/
theorem GenChain.covHalf_allUses_allBase :
    ∀ {a b : Value} (c : GenChain D Δ Γ .invariant a b),
      (GenChain.covHalf c).AllUses GenKinds.allBase
  | _, _, .single _ => trivial
  | _, _, .cons _ t => ⟨trivial, GenChain.covHalf_allUses_allBase t⟩

end BorrowCheck.BC
