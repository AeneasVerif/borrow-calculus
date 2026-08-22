/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetDispatchR2 —
  **a scratch experiment, not part of the construction.**

  `forgetDispatch`'s copy of R2, priced from the **consumer** side.

  ## The R2 problem, and why `forgetDispatch` has its own

  > **"A view fires" does not imply "the arm answers `some`."**

  `Coverage.GenChain.ForgetGuardFires` (`Scratch/ForgetCoverage.lean`) is the
  fourteen-fold disjunction item (a) discharges.  Coverage needs the *arms*, not
  the views, so every row where the arm can still decline after its view has
  fired is a gap — and a gap needs **sufficiency**, which (unlike necessity) is
  not free.

  This module classifies the fourteen rows by **what stands between the view and
  the answer**, from the position of someone who has built and wired both gate
  walks (`Transitivity/FrontWalk.lean`) and therefore knows which rows the
  consumers actually exercise.

  ## The classification, in the dispatch's own order

  | # | arm | view in `ForgetGuardFires` | what stands between |
  |---|---|---|---|
  | 1 | `forgetFront` | `asForgetGate?` | ✅ **nothing** — returns `some` outright |
  | 2 | `forgetBox` | `asBox?` | one `rec` |
  | 3 | `forgetTuple` | `asTuple?` | `rec` at every component (classical `dite`) |
  | 4 | `forgetMutLoan` | `asMutLoan?` | one `rec` |
  | 5 | `forgetShrLoan` | `asShrLoan?` | one `rec` |
  | 6 | `forgetMutLoanSame` | `asMutLoanSame?` | ✅ **the `rec` IS the answer** — no wrapper |
  | 7 | `forgetShrLoanRight` | `asShrLoanRight?` | ✅ **the `rec` IS the answer** |
  | 8 | `forgetMutBorrow` | `asMutBorrowBlkF?` | ⚠⚠ **the splice** — `FrozenGC.splice?`'s five-part `dite` |
  | 9 | `forgetMutLoanDeadLeft` | `asMutLoanDeadLeft? ∧ mutLoanDeadLeftDead?` | ✅ one `rec` — the side condition is **already in the disjunct** |
  | 10 | `forgetShrLoanDeadLeft` | `asShrLoanDeadLeft? ∧ shrLoanDeadLeftDead?` | ✅ one `rec` — same |
  | 11 | `forgetMutLoanRightFront` | `asMutLoanRightFront?` | ✅ **nothing at `ins = true`**; one `rec` at `ins = false` |
  | 12 | `forgetAdt` | `asAdtArg?` | ⚠⚠ `hf.adtView` must be `.adt`, **and** every selected type variable of `D.lookup T` covariant |
  | 13 | `forgetStructFront` | `asAdtStructFront?` | ⚠⚠ `hf.adtView` must be `.struct` |
  | 14 | `forgetUnfoldFront` | `asUnfoldFront?` | ⚠⚠ `hf.adtView` must be `.struct` |

  ✅ **Seven of fourteen — rows 1, 6, 7, 9, 10, 11 and (at `ins = true`) 11 again —
  have no obstacle at all beyond the recursive call**, and rows 1 and 11-`true`
  have not even that.  ⚠ Rows 9 and 10 are the ones worth noticing: their side
  condition (`LftDead` on the peeled loan) was **written into
  `ForgetGuardFires` as a conjunction**, so R2's lesson is already applied there.
  That is the shape the other rows would need.

  ## The irreducible row

  Rows 12 and 13/14 are **complementary halves of a total view**:
  `ForgettableT.adtView` (`Step/Fields.lean`) is a total function into
  `ForgettableT.AdtView`, which has exactly two constructors (asked of Lean, not
  counted by eye — see `adtView_dichotomy` below).  Row 12 needs `.adt`; rows
  13/14 need `.struct`.  So the `adtView` condition is a **dichotomy, not a
  gap** — *within* the derivation.  It becomes a gap only where the **chain**
  side and the **derivation** side disagree, and there it is irreducible:

  > ⚠⚠ **The irreducible row: an *unfolding* chain (`Subtype-Cons`,
  > `Subtype-Cons-Adt`, `Subtype-Adt-Struct`) carried under a
  > `Forgettable-Adt` target.**  Row 14's view fires, row 14 declines, and no
  > other row's view fires.

  It is named in the source, at `ForgettableT.unfoldFields?`
  (`ForgetBack.lean`):

  > ⚠ *"`Subtype-Cons-Adt` under a `Forgettable-Adt` target is declined.  There
  > the target's fields are forgettable only through
  > `TypeDecl.fieldTypes_forgettable`, whose derivation is unbounded in the
  > inputs — **that is what `FGen` exists for and it needs the third, `FG`
  > function.**  The `Forgettable-Struct` target is served."*

  ✅ **And this is the same obstruction the model found from the other side**:
  §32.6 of `report-rust-model-agent.md` reports the covariant wall claimed
  **only via `children_FG` (78/78)** — `FGen`.  Two methods, one row.

  ⚠ **A mirror the source does not name**, predicted by the dichotomy and
  **not** verified reachable here: an *argument* chain (`asAdtArg?`) carried
  under a `Forgettable-Struct` target.  Row 12 declines and rows 13/14's chain
  views need a struct-shaped chain.  Whether that combination arises is a
  reachability question and is **not** attempted.

  ## What this does NOT cover

  ⚠ Row 8 (the splice) is item (b)'s, and is priced there.  ⚠ Nothing here is
  wired; this module adds no definition the construction uses.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.FrontWalk

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — ✅ Row 1 has no gap, and it is the row the gate walks exercise

`forgetFront` reads the head element in **both** its arms and returns the gate's
own `ForgettableT` outright — no `rec`, no side condition.  The dispatch tries
it first, so the row is gap-free at the dispatch level; that is
`forgetDispatch_isSome_of_front`, which already exists in `ForgetBack.lean`.

What is worth adding is the *consumer* reading: within
`GenChain.forgetGateBackWalk?` and `GenChain.forgetFrontWalk?` every
`forgetBack` call is on a **one-element** chain, where head and last coincide —
so on the gate element itself the walks land exactly on this gap-free row.
-/

/-- ✅ **Row 1, restated at the one-element chain the walks pass.** -/
theorem forgetFront_isSome_single {ins : Bool} {a b : Value}
    (g : Gen D Δ Γ .covariant a b) (hg : g.asForgetGate?.isSome = true) :
    (forgetFront (ins := ins) (GenChain.single g)).isSome = true := by
  simp only [forgetFront]
  cases hc : g.asForgetGate? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some _ => rfl

/-- ✅ …and therefore the whole dispatch answers `some` there, with **no**
    recursive obligation and **no** side condition. -/
theorem forgetDispatch_isSome_single_gate {ins : Bool} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (g : Gen D Δ Γ .covariant a b)
    (hnr : (GenChain.single g).NoRefl) (hf : ForgettableT D Δ Γ ins b)
    (hle : MLe (GenChain.single g).measure c.measure)
    (hnd : (GenChain.single g).nodes.Sublist c.nodes) (gc : FrozenGC D Δ)
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass))
    (hg : g.asForgetGate?.isSome = true) :
    (forgetDispatch c (GenChain.single g) hnr hf hle hnd gc rec).isSome = true :=
  forgetDispatch_isSome_of_front c (GenChain.single g) hnr hf hle hnd gc rec
    (forgetFront_isSome_single g hg)

/-! ## §2 — ✅ Row 11 has no gap at `ins = true`

`Subtype-MutableLoan-Right` read at the front returns the rule's **own**
`ForgettableT D Δ Γ true a`.  When the flag asked for is `true` that premise is
already the answer, so the arm returns `some` with no recursive call: the
`by_cases` on `ins` takes its first branch.
-/

/-- ✅ **Row 11 at `ins = true`: the view firing is the whole story.** -/
theorem forgetMutLoanRightFront_isSome_of_ins_true {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (nc : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ true b) (hle : MLe nc.measure c.measure)
    (hnd : nc.nodes.Sublist c.nodes)
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass))
    (hv : (GenChain.asMutLoanRightFront? nc).isSome = true) :
    (forgetMutLoanRightFront c nc hf hle hnd rec).isSome = true := by
  obtain ⟨v, hvv⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨α, τ', ⟨hb⟩, hsrc, ⟨c', hd, hn⟩⟩ := v
  subst hb
  simp only [forgetMutLoanRightFront, hvv]
  rfl


/-! ## §2b — ✅✅ How the `And.rec` obstruction was defeated, on a **sufficiency** row

The audit's own finding is that for `obtain`-style arms *necessity* is free
(`split at h`) but **sufficiency is not** — the arm's body compiles through
`And.rec` on the view payload's subtype proof, and `rfl` cannot see through it.

Row 11 above **is** a sufficiency statement, and it goes through.  The technique,
stated so it can be reused:

> **Destructure the view's payload — including the subtype's `And` — in the
> *hypothesis*, and only then rewrite with the equation.**
>
> ```lean
> obtain ⟨v, hvv⟩ := Option.isSome_iff_exists.mp hv
> obtain ⟨α, τ', ⟨hb⟩, hsrc, ⟨c', hd, hn⟩⟩ := v   -- ← before the rewrite
> subst hb
> simp only [forgetMutLoanRightFront, hvv]
> rfl
> ```

The order is the whole trick.  Rewriting first substitutes an **opaque** `v`, so
the `And.rec` in the body has a non-constructor scrutinee and is stuck;
destructuring first substitutes a **constructor application**, and `And.rec`
reduces definitionally.  ⚠ The same proof with the two `obtain`s swapped fails
with exactly the reported `And.rec` goal — I hit it before fixing it, which is
why the order is stated rather than assumed.

⚠ **What this does and does not price.**  It removes the *elaboration* obstacle
from sufficiency on an `obtain`-style arm.  It does **not** discharge any row
whose remaining obstacle is a `rec` call or a genuine side condition — rows 2–5,
8, 12, 13, 14.  So it converts rows 1, 6, 7, 9, 10 and 11 from "blocked on
`And.rec`" to "blocked on the induction hypothesis, or on nothing".
-/

/-! ## §3 — ⚠⚠ Rows 12 vs 13/14: a dichotomy, not a gap

`ForgettableT.adtView` is a **total** function — no `Option` — into
`ForgettableT.AdtView`, and that inductive has exactly **two** constructors.
Row 12 (`forgetAdt`) matches `.struct => none`, so it needs `.adt`; rows 13
(`forgetStructFront`) and 14 (`forgetUnfoldFront`, through
`ForgettableT.unfoldFields?`) match `.adt => none`, so they need `.struct`.
-/

/-- ✅ **The dichotomy, machine-checked.**  Every carried derivation with ADT
    shape presents exactly one of the two views, so the `adtView` guard can never
    be *strengthened away* — it partitions.  It is a gap only where the chain
    side and the derivation side disagree. -/
theorem adtView_dichotomy {ins : Bool} {T : String}
    {αs : List (Option Lifetime)} {τs : List Value} {n s : Nat}
    {ns : List DerivSkel} (v : ForgettableT.AdtView D Δ Γ ins T αs τs n s ns)
    (Padt Pstruct : Prop)
    (hadt : ∀ C hlenα hlenτ hC hins hlft qs hn hsz hqnd,
      v = .adt C hlenα hlenτ hC hins hlft qs hn hsz hqnd → Padt)
    (hstruct : ∀ τf a₁ a₂ a₃ hft fsf a₄ hsz hndF,
      v = .struct τf a₁ a₂ a₃ hft fsf a₄ hsz hndF → Pstruct) :
    Padt ∨ Pstruct := by
  cases v with
  | adt C hlenα hlenτ hC hins hlft qs hn hsz hqnd =>
      exact Or.inl (hadt C hlenα hlenτ hC hins hlft qs hn hsz hqnd rfl)
  | struct τf a₁ a₂ a₃ hft fsf a₄ hsz hndF =>
      exact Or.inr (hstruct τf a₁ a₂ a₃ hft fsf a₄ hsz hndF rfl)

/-! ## §4 — ⚠ What is NOT here

* **Rows 2–5 and the `ins = false` half of 11** are "one `rec`", and rows 3, 12,
  13 are "`rec` at every component through a classical `dite`".  ⚠ Those are the
  **induction hypothesis**, not extra side conditions — in a well-founded
  induction on the `F` measure they are discharged by the IH.  ⚠ **I did not
  build that induction**; I claim only that nothing *else* stands in those rows.
* **Row 8 (the splice) is not priced here** — it is item (b)'s.
* **Row 12's variance condition** — every selected type variable of
  `D.lookup T` covariant — is a statement about the **declaration context**.  ⚠
  Verified at source (`forgetAdt`'s first `dite`); **not** attacked.
* ⚠ **The mirror of the irreducible row** (an argument chain under a
  `Forgettable-Struct` target) is predicted by §3's dichotomy and **not**
  verified reachable.
* ⚠ **A `forgetBack`-level gap, distinct from all fourteen.**  `forgetBackFuel`
  dispatches on `GenChain.normaliseFull`'s output, not on the chain it was
  given, so "the view fires on `g`" and "the view fires on the element
  `forgetDispatch` actually sees" are different statements.  On a `Gen.base`
  element normalisation is the identity — `Gen.handOut?` has no `base` redex and
  `GenChain.dropRefls` returns a one-element chain unchanged — so the gap is
  **empty on item (a)'s domain**.  ⚠ Read from the two definitions; **not
  proved here.**
-/

end BorrowCheck.BC
