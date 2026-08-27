import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBridge2
import BorrowCheck.BC.Proofs.Transitivity.Scratch.AndRecWall

/-! # ⭐⭐⭐ THE MISSING CASCADE ARM, STATED — `composeMutLoanRight`'s view without its walk

`composeFuel`'s arm cascade declines on a state it is handed at **entry**.  This
module states the missing case as a **rec-free, parameterised** proposition, and
identifies where in the cascade the arm would be consulted.

## The shape of the gap, read off the shipped arm

`composeMutLoanRight` (`SubtypeTCompose.lean`, neighbours `composeShrLoanDeadLeft`
before it and `composeMutLoanRightContra` after it) is gated on **two**
independent things:

* `GenChain.asMutLoanRight? w.1` — the **view**, which locates a
  `Subtype-MutableLoan-Right` gate in the chain and hands back the content chain
  `a → τ'` at `Γ.kill α` together with the rule's re-application builder.
  ⚠ It has **two** alternatives, and they differ in *where* the gate sits: the
  `cons` case first recurses into the **tail** (gate at the chain's last
  element), and only if that declines does it read the gate at the **head** with
  a structural `Subtype-MutableLoan` tail behind it
  (`MutLoanRight.lean`, `Gen.mutLoanRightShift?`);
* `GenChain.mutLoanRightForgetOr? ⟨…, rec⟩ w.1` — the **walk**, whose only job is
  to produce `ForgettableT D Δ Γ true a`, the rule's forgettability premise
  carried to the *chain's* left end.  ⚠ In the **head-gate** alternative the
  rule's own premise is *already* at `a`, so nothing has to move; it is the
  **tail-gate** alternative — the one the entry witness takes — where the
  premise sits at a **midpoint** and the transport is what declines.

`GenChain.asMutLoanRight?`'s own docstring is explicit that it does not carry the
forgettability premise: *"The rule's `ForgettableT` premise is **not** returned
here — it sits at the gate element's left end, and moving it to the chain's is
`forgetBack`'s job"*.

⇒ **The missing case is exactly: the view fires and the walk declines.**  It is
*not* a missing rule — the composite is still `Subtype-MutableLoan-Right`, and
the builder that concludes it is already returned by the view.  The one thing
the cascade cannot obtain is `ForgettableT D Δ Γ true a`.

## Why this is the specification and not the witness

⛔ The gap is **not** stated as "an ADT congruence followed by a mutable-loan
right".  That is `GateBridge2.LaneGate.chainW2`'s shape — a *witness*.  The
reason the walk declines there is one clause deep inside `forgetBack`
(`ForgettableT.unfoldFields?` answers `none` when the target is a folded `.adt`
at a constructor index `≠ 0`, `GateBridge2.unfoldFields?_none_of_ctor_ne_zero`),
and stating the residue at the witness's shape would fix the leaf to the shape of
the producer that happens to fail.  The residue is stated at the **gate**: view
fires, forgettability of the chain's *source* missing.

## Rec-free

⭐ Nothing below invokes `composeFuel` or any composition it is part of.  The
recursive result enters exactly as it does in every shipped arm — as the explicit
parameter `rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)`.  The one genuinely
open ingredient enters as the explicit parameter `hfa`.

⚠ `MutLoanRightSourceForgettable` carries **every** hypothesis the arm's row
supplies (`hD`, `hwa`, `hwb`, `hr`, `hf`, and the normalisation `w`), including
those a proof might not read.  A hypothesis the arm never reads is not removable:
it may be the sole barrier against a witness, and dropping it strengthens the
statement into refuted territory.
-/

namespace BorrowCheck.BC
namespace MissingArmMutLoanRight

/-! ## §1 — THE RESIDUE

The single open ingredient, stated at the obligation rather than at any producer.

⭐ **Binder lists, side by side** (quantifier depth · scope · polarity index):

| | the arm's obligation | this statement |
|---|---|---|
| context | `Γ` (⛔ *not* `Γ.kill α`) | `Γ` |
| value | `a` — the **chain's** source | `a` — the chain's source |
| flag | `inside = true` | `true` |
| polarity | covariant row only | `.covariant` fixed |

⚠ `a` is unambiguous between `c` and `w.1`: `Normalised c` keeps the endpoints,
so `w.1 : GenChain D Δ Γ .covariant a b` has the same `a`.  This is the
which-chain check (`s.c` vs `s.w.1`) discharged rather than assumed.

⛔ What this is **not**: it is *not* `ForgettableT D Δ Γ true τ` for the gate
element's own source `τ`.  That one the rule already carries.  ⚠ Whether the two
differ depends on which alternative of `GenChain.asMutLoanRight?` fired: in the
**head-gate** alternative `τ` *is* `a` and the residue is free; in the
**tail-gate** alternative `τ` is a **midpoint** and the difference is the whole
residue (a head-vs-chain scope difference).  ⭐ The statement is written at the
obligation — `a` — so it covers both alternatives without case-splitting on
something the arm never observes.

⭐⭐ **`rec` IS a parameter here, and that is deliberate.**  The shipped walk is
handed the budget — `GenChain.mutLoanRightForgetOr? ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1`
— so a residue *without* `rec` would be strictly **stronger** than what the row
asks for, and a leaf shaped harder than its obligation is as wrong as one shaped
softer.  ⚠ It matters concretely: an element-wise backward transport of
`Forgettable` is **not** available unconditionally (`Forgettable-MutableBorrow`
carries a subtyping premise that has to be composed, which is why
`Forgettable.of_subtype` is proved *after* `Subtype.trans` and uses it).  The
⭐⭐ **The walk-decline premise is part of the statement.**  The missing case is
the *fall-through* row, where `composeMutLoanRight` has already declined; given
that the view fires, the arm declines **iff** the walk does
(`AndRecWall.composeMutLoanRight_isSome_of_view_of_walk` one way,
`GateBridge2.composeMutLoanRight_eq_none_of_walk` the other).  ⛔ Omitting it
would demand source forgettability on states the shipped walk **already serves**
— strictly stronger than the obligation, and the same error as omitting `rec`. -/
def MutLoanRightSourceForgettable :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value},
    D.WellFormed → a.WellFormed D Δ → b.WellFormed D Δ →
    ∀ (c : GenChain D Δ Γ .covariant a b), c.Reachable → c.Fresh →
      ∀ (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
        GenChain.mutLoanRightForgetOr?
          ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 = none →
        (GenChain.asMutLoanRight? w.1).isSome = true →
        ForgettableT D Δ Γ true a

/-! ## §2 — THE ARM

`composeMutLoanRight`'s `some hfa` branch with the **outer walk match removed**
and `hfa` supplied as a parameter instead.  ⚠ Precisely: the shipped arm matches
the walk first, declines on its `none`, binds `some hfa`, and only then evaluates
the view; here the view is the outer match and `hfa` is a binder.  The
view-success branch is byte-identical — the `Reachable` descent, the `Fresh`
sublist, the endpoint well-formedness and the `MLt` measure argument are
unchanged, which is the point: the shipped arm already knows how to finish. -/

/-- **The missing arm.**  Covariant only, exactly like `composeMutLoanRight`:
    at the other two variances `GenChain.asMutLoanRightLast?` is `none` anyway. -/
noncomputable def composeMutLoanRightOfSource {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hfa : ForgettableT D Δ Γ true a) :
    Option (SubtypeVT D Δ Γ p a b) := by
  cases p with
  | covariant =>
      exact match hmlr : GenChain.asMutLoanRight? w.1 with
        | none => none
        | some v => by
            have hrc' : (v.2.2.2.2.1).Reachable :=
              GenChain.Reachable.mutLoanRight w.1 (.normalise c hr w) v
                (Option.mem_def.mpr hmlr)
            obtain ⟨α, τ', build, hb, c', hdesc, hnodes⟩ := v
            exact some (build
              (rec c' hrc'
                (GenChain.Fresh.of_sublist hnodes (Normalised.fresh w hf)) hwa
                (Value.WellFormed.mutLoan_iff.mp (hb.down ▸ hwb))
                (MLt.of_card_le_of_descends_normalised
                  (Nat.le_trans (m := (w.1).comp₁)
                    (DerivSkel.card_le_card_of_subset hnodes.subset)
                    (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
                  hdesc w.2.1))
              hfa)
  | contravariant => exact none
  | invariant => exact none

/-! ## §3 — WHAT THE ARM BUYS

The arm fires on **every** covariant state whose view fires.  ⭐ This is the
separating fact: the shipped arm additionally needs the walk, and the walk is
where the decline lives. -/

/-- ⭐ **The arm's coverage: the view alone is enough, once `hfa` is supplied.**

⚠ Proved in the `show`-the-reduced-match style, not `unfold`-then-destructure:
the latter hits `AndRecWall`'s `And.rec` wall (the view's payload carries
`Descends ∧ Sublist`, an opaque `Prop` the recursor cannot iota-reduce). -/
theorem composeMutLoanRightOfSource_isSome_of_view {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ .covariant a b)
    (hr : c.Reachable) (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hfa : ForgettableT D Δ Γ true a)
    (hv : (GenChain.asMutLoanRight? w.1).isSome = true) :
    (composeMutLoanRightOfSource hwa hwb c hr hf w rec hfa).isSome = true := by
  show (match hmlr : GenChain.asMutLoanRight? w.1 with
    | none => none
    | some v => _).isSome = true
  split
  · rename_i h; rw [h] at hv; exact absurd hv (by simp)
  · rename_i v h
    obtain ⟨α, τ', build, hb, c', hdesc, hnodes⟩ := v
    rfl

/-! ## §4 — THE CASCADE-LEVEL STATEMENT

The proposition a widening would have to establish: *given the residue, the row
is served.*  ⭐ Stated as a `def` that the theorem below **consumes**, so the
parameter is load-bearing rather than decorative.

⭐⭐ **The arm has exactly TWO obligations, and only one of them is open:**

| | obligation | status |
|---|---|---|
| O1 | `SubtypeVT D Δ (Γ.kill α) .covariant a τ'` — the composed premise on the **shortened** chain `c'` the view hands back | ✅ **discharged**, by `rec` at a strictly smaller measure; the `MLt` witness is assembled from the view's own `Descends`/`Sublist` payload and `w`'s normalisation bounds.  ⛔ Rec-free in the *statement*: `rec` is a parameter, never a recursive call. |
| O2 | `ForgettableT D Δ Γ true a` | ⛔ **the residue** — §1 |

⇒ §2 elaborating at all is the machine-checked form of *"O1 needs nothing new"*:
the arm compiles with `rec` as its only recursive input. -/

/-- The claim the missing arm makes about the cascade: on every covariant row
    whose view fires, the arm of §2 — fed by the residue of §1 — produces a
    derivation. -/
def MissingArmCovers (H : MutLoanRightSourceForgettable) : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hwalk : GenChain.mutLoanRightForgetOr?
      ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 = none)
    (hv : (GenChain.asMutLoanRight? w.1).isSome = true),
    (composeMutLoanRightOfSource hwa hwb c hr hf w rec
      (H hD hwa hwb c hr hf w rec hwalk hv)).isSome = true

/-- ⭐⭐ **THE MISSING CASE, AT THE CASCADE.**  The residue of §1 is *exactly* what
    the row needs: nothing else is added, and the arm fires everywhere the view
    does — in particular on every state where `composeMutLoanRight` declines
    *through its walk*. -/
theorem missingArm_covers (H : MutLoanRightSourceForgettable) :
    MissingArmCovers H := fun _hD hwa hwb c hr hf w rec _hwalk hv =>
  composeMutLoanRightOfSource_isSome_of_view hwa hwb c hr hf w rec _ hv

/-- ⭐⭐⭐ **THE WHOLE VIEW-FIRING ROW IS SERVED**, conditionally on §1 and on
    nothing else: the shipped arm takes the states whose walk succeeds, the arm
    of §2 takes the rest.

    ⭐ `H` is genuinely load-bearing here — in the walk-declining branch there is
    no other source of `ForgettableT D Δ Γ true a`, and by
    `inhabited_is_not_returned` the shipped arm cannot be rescued in it. -/
theorem viewFiringRow_served (H : MutLoanRightSourceForgettable)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (GenChain.asMutLoanRight? w.1).isSome = true) :
    Nonempty (SubtypeVT D Δ Γ .covariant a b) := by
  by_cases hwalk : GenChain.mutLoanRightForgetOr?
      ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 = none
  · exact ⟨(composeMutLoanRightOfSource hwa hwb c hr hf w rec
      (H hD hwa hwb c hr hf w rec hwalk hv)).get
        (composeMutLoanRightOfSource_isSome_of_view hwa hwb c hr hf w rec _ hv)⟩
  · exact ⟨(composeMutLoanRight hwa hwb c hr hf w rec).get
      (AndRecWall.composeMutLoanRight_isSome_of_view_of_walk hwa hwb c hr hf w rec
        (Option.isSome_iff_ne_none.mpr hwalk) hv)⟩

/-! ## §4b — ⭐⭐⭐ INHABITED ≠ RETURNED — why a **supply** cannot rescue the shipped arm

⚠ A tempting reading of the residue is: *"`ForgettableT D Δ Γ true a` is
inhabited at the entry state, so the shipped arm's premise is available and the
arm should fire."*  ⛔ **That reading is false, and the falsity is
machine-checked.**  `composeMutLoanRight` consults the walk's **return value**,
not its payload type's inhabitance — and `Option`'s payload type being inhabited
says nothing about the `Option` being `some`.

⇒ **No supply of the premise can make the shipped arm fire.**  That is exactly
why the case needs either a new arm (§2) or a widened *walk*, and not merely a
lemma. -/

/-- ⭐⭐⭐ **The separation at full generality** — ⛔ no witness, no `chainW2`.
    Wherever the walk declines while the view fires, the shipped arm declines
    *even when the premise is in hand*, and the arm of §2 fires. -/
theorem inhabited_is_not_returned {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hwalk : GenChain.mutLoanRightForgetOr?
      ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 = none)
    (hv : (GenChain.asMutLoanRight? w.1).isSome = true)
    (hfa : ForgettableT D Δ Γ true a) :
    composeMutLoanRight hwa hwb c hr hf w rec = none ∧
      (composeMutLoanRightOfSource hwa hwb c hr hf w rec hfa).isSome = true :=
  ⟨GateBridge2.composeMutLoanRight_eq_none_of_walk hwa hwb c hr hf w rec hwalk,
   composeMutLoanRightOfSource_isSome_of_view hwa hwb c hr hf w rec hfa hv⟩

/-! ## §7 — ⚠⚠ THE OBLIGATION A **FIELD-LESS** SOURCE HIDES

⭐ §1 is stated at the arm's obligation, `ForgettableT D Δ Γ true a`, and is
therefore ⛔ **not** narrowed to any particular shape of `a`.  But when `a` is a
constructor value and the transport has to cross a `Subtype-Cons-Adt` element,
the only rule that concludes `Forgettable` at a `cons` is **`Forgettable-Cons`**,
whose premise is *"every field value is forgettable"* — ⛔ and
`Subtype-Cons-Adt` supplies only `υ_k ≤ τf_k`, which does **not** transport
forgettability by itself.

⚠⚠ **A witness whose constructor has no fields discharges that premise
VACUOUSLY** and is therefore **no evidence at all** for the general case.  Since
the `sorry` is a *fall-through*, the arm must serve **every** chain that reaches
it.  So the per-field obligation is written out here as an **explicit
parameter**, not assumed away.

⚠ Where the two parameters would come from, stated as pointers and ⛔ **not
proved here**:

* the **target** family: `TypeDecl.fieldTypes_forgettable`
  (`Proofs/Substitution.lean`) — *"a folded ADT that is forgettable hands down
  forgettability to each of its instantiated field types"*.  ⚠ It is a
  **two-stage** route, not a plain substitution: `Forgettable.substDecl`
  (`Proofs/Substitution.lean`) lands at the clause's own witness arguments and
  `Forgettable.substDeclTrans` (`Proofs/SubtypeTransport.lean`) pulls the result
  back across the header comparison.  `TypeDecl.WfForgettable`
  (`DeclWellFormed.lean`) is what makes the declared field types forgettable in
  the first place;
* the **source well-formedness** family: from the constructor value's own
  `Value.WellFormed`, via `Value.WellFormed.cons_iff`.

⚠ Reference: `doc/BC/14-adt.typ` — `Forgettable-Cons` deliberately does **not**
consult the forget clause, *"as in the constructor case we can directly inspect
the fields"*. -/

/-- ⚠⚠ **The field-level residue, with the per-field obligation EXPLICIT.**

    Given `Subtype-Cons-Adt`'s own field premises, the **source** fields'
    well-formedness, and forgettability of the **target** field types, conclude
    forgettability of the **source** field values.  ⇒ this is backward transport
    along subtyping, applied pointwise at the fields — i.e. the same obligation
    as §1, one level down, which is why the transport has to recurse rather than
    terminate.

    ⚠ The source well-formedness family is **not decorative**: the shipped
    backward transport reads it at every field (`Proofs/Transitivity.lean`,
    `Forgettable.ofSubtypeT`'s `consAdt` case, which destructures `hwa` through
    `Value.WellFormed.cons_iff` and passes `hwυ _ (List.getElem_mem hk)` into the
    recursive call).  Omitting it would make this residue strictly stronger than
    the cascade's own obligation. -/
def ConsAdtSourceFieldsForgettable :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool}
    {υs τf : List Value},
    D.WellFormed →
    ∀ (hlen : υs.length = τf.length),
      (∀ k (hk : k < υs.length), (υs[k]).WellFormed D Δ) →
      (∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k]) →
      (∀ k (hk : k < τf.length), ForgettableT D Δ Γ inside τf[k]) →
      ∀ k (hk : k < υs.length), ForgettableT D Δ Γ inside υs[k]

/-- ⭐ **§7 ⇒ §1 at a `cons` source.**  The per-field parameter is the only thing
    added; the arity facts are `Forgettable-Cons`'s own and come from the value's
    well-formedness. -/
def consSourceForgettable_of_fields (H : ConsAdtSourceFieldsForgettable)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {τs υs τf : List Value}
    (hD : D.WellFormed)
    (hlenα : (D.lookup T).lifetimes.length = αs.length)
    (hlenτ : (D.lookup T).typeVars.length = τs.length)
    (hn : n < (D.lookup T).constructors.length)
    (hlenc : υs.length = ((D.lookup T).ctor n).fields.length)
    (hlen : υs.length = τf.length)
    (hwυ : ∀ k (hk : k < υs.length), (υs[k]).WellFormed D Δ)
    (hsub : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k])
    (htgt : ∀ k (hk : k < τf.length), ForgettableT D Δ Γ inside τf[k]) :
    ForgettableT D Δ Γ inside (.cons T n αs τs υs) :=
  ForgettableT.cons rfl hlenα hlenτ hn hlenc (H hD hlen hwυ hsub htgt)

/-! ## §8 — ⭐⭐⭐ WHICH RULE THE ARM MUST IMPLEMENT — and it is **forced**

Two rules conclude at a `&mut`-loan right endpoint from a non-loan left one:

* **`Subtype-MutableLoan-Same`** — premise `Subtype D Δ Γ τ τ'`, at the **full**
  `Γ`; ⛔ no forgettability premise at all;
* **`Subtype-MutableLoan-Right`** — premise `Subtype D Δ (Γ.kill α) τ τ'`, at the
  **killed** context, **plus** `Forgettable D Δ Γ true τ`.

A re-wrap by `Subtype-MutableLoan-Same` looks strictly cheaper — it incurs *no*
forget-back obligation, so it would make §1 and §7 disappear.  ⛔ **It is not
available to the arm.**

`GenChain.asMutLoanRight?` hands back its content chain at
`{ c' : GenChain D Δ (Γ.kill α) p a τ' // … }` — the prefix having been weakened
by `Ctx.Le.kill_self` — so `rec c'` yields `SubtypeVT D Δ (Γ.kill α) .covariant a τ'`.
`Subtype-MutableLoan-Same` needs that judgement at **`Γ`**, and
`Γ.kill α ⊢ … ≤ …` does **not** give `Γ ⊢ … ≤ …`: killing a lifetime *enables*
comparisons (that is the whole point of `Subtype-MutableLoan-Dead-Left`).

⇒ ⭐⭐ **The arm must implement `Subtype-MutableLoan-Right`, and therefore must
incur the forget-back obligation** — ⚠ *unless* a **reverse weakening**
`Ctx.Le (Γ.kill α) Γ` is available, which the view does not supply.  Precisely,
the re-wrap becomes available in exactly two situations:

* `α = none`, where the two contexts are **definitionally** equal (`kill_none`
  below) — ⚠ this is `chainW2`'s situation, i.e. **a property of the witness, not
  of the case**;
* `LftDead Γ α`, via `Ctx.Le.kill_dead` (`Proofs/Subtyping.lean`) composed with
  `SubtypeVT.mono` (`Transitivity/SubtypeT.lean`).  ⚠ Neither the view nor the
  row supplies that premise, so this is a **sub-row**, not a route for the arm —
  ⛔ and it is **not built here**.

⇒ choosing the rule from the witness's `α = none` would be the producer-level
error exactly: letting the available rule choose the statement of the residue. -/

/-- ⭐ The coincidence that makes a `Subtype-MutableLoan-Same` re-wrap look
    available: it holds **only** at `α = none`. -/
theorem kill_none (Γ : LftCtx) : Γ.kill none = Γ := rfl

end MissingArmMutLoanRight
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.MissingArmMutLoanRight.composeMutLoanRightOfSource
#print axioms
  BorrowCheck.BC.MissingArmMutLoanRight.composeMutLoanRightOfSource_isSome_of_view
#print axioms BorrowCheck.BC.MissingArmMutLoanRight.missingArm_covers
#print axioms BorrowCheck.BC.MissingArmMutLoanRight.viewFiringRow_served
#print axioms BorrowCheck.BC.MissingArmMutLoanRight.inhabited_is_not_returned
#print axioms
  BorrowCheck.BC.MissingArmMutLoanRight.consSourceForgettable_of_fields
#print axioms BorrowCheck.BC.MissingArmMutLoanRight.kill_none
end Audit

namespace BorrowCheck.BC
namespace MissingArmMutLoanRight

/-! ## §5 — POSITIVE CONTROL (⚠ the witness appears **only** here)

⭐ *A check that cannot fail is worse than none.*  §1–§4 are conditional, and this
section is the control that the gate is reachable and the arm's *conclusion*
obtainable there: it exhibits `ForgettableT DW Δ Γ true aW` on a chain the shipped
arm provably declines on, so the characterisation is machine-checked rather than
read.

⛔⛔ **What it does NOT do, stated so it cannot be relayed as more than it is.**
It ⛔ **does not inhabit `MutLoanRightSourceForgettable`** — that proposition is
universally quantified over every declaration context, chain and budget, and
nothing below constructs an inhabitant of it.  One instance of the *conclusion*
is not satisfiability of the *residue*; it only refutes the sharper worry that
the missing ingredient is unobtainable at the very state that reaches the
`sorry`.  ⚠ The separation theorem also still quantifies over `rec`; ⛔ no
axiom-clean `ComposeRec` is exhibited anywhere here.

⛔ Nothing in §1–§4 mentions `chainW2`; the specification is the gate, and this
section is the control that the gate is inhabited. -/

namespace Witness

open GateBridge2 GateBridge2.LaneGate

variable {Δ : TyVarCtx} {Γ : LftCtx}

/-- ⭐ **The residue's payload exists at the witness** — by `Forgettable-Cons`,
    with no unfolding of the target `.adt` anywhere.

    ⚠ This is precisely what `forgetBack` cannot find: its front-element arm
    reaches `ForgettableT.unfoldFields?`, which answers `none` because the
    element's right endpoint is a *folded* `.adt` at constructor index `1 ≠ 0`
    (`GateBridge2.unfoldFields?_none_of_ctor_ne_zero`).  The proposition is true;
    the shipped **transport** is what does not reach it. -/
def aW_forgettable : ForgettableT DW Δ Γ true aW :=
  ForgettableT.cons (v := aW) (T := "T") (n := 1) (αs := []) (τs := []) (υs := [])
    rfl (by rw [DW_lookup]; rfl) (by rw [DW_lookup]; rfl)
    (by rw [DW_lookup]; simp [tdW])
    (by rw [DW_lookup]; rfl)
    (fun _ hk => absurd hk (by simp))

/-- The view fires on the witness — through the tail, then lifted over `cons`. -/
theorem chainW2_asMutLoanRight_isSome :
    (GenChain.asMutLoanRight? (chainW2 (Δ := Δ) (Γ := Γ))).isSome = true :=
  GenChain.asMutLoanRight?_isSome_cons _ _
    (GenChain.asMutLoanRight?_isSome_single _
      (Gen.asMutLoanRightLast?_isSome_mutLoanRight rfl rfl _ _))

/-- ⭐⭐⭐ **THE SEPARATION, MACHINE-CHECKED.**  On one and the same state:

* the shipped `composeMutLoanRight` returns `none` — for **every** `rec`
  (`GateBridge2.LaneGate.chainW2_composeMutLoanRight_none`, its walk declining);
* the missing arm of §2 returns `some` — for **every** `rec`.

⇒ the arm of §2 is not a restatement of the shipped one: it strictly covers a
state the cascade currently hands to the `sorry`. -/
theorem missingArm_fires_where_shipped_declines
    (hr : (chainW2 (Δ := Δ) (Γ := Γ)).Reachable)
    (hf : (chainW2 (Δ := Δ) (Γ := Γ)).Fresh)
    (rec : ComposeRec DW Δ ((chainW2 (Δ := Δ) (Γ := Γ)).comp₁,
      (chainW2 (Δ := Δ) (Γ := Γ)).decl, (chainW2 (Δ := Δ) (Γ := Γ)).mass)) :
    composeMutLoanRight aW_wellFormed bW2_wellFormed
        (chainW2 (Δ := Δ) (Γ := Γ)) hr hf wW2 rec = none ∧
      (composeMutLoanRightOfSource aW_wellFormed bW2_wellFormed
        (chainW2 (Δ := Δ) (Γ := Γ)) hr hf wW2 rec aW_forgettable).isSome
        = true :=
  ⟨chainW2_composeMutLoanRight_none aW_wellFormed bW2_wellFormed hr hf rec,
   composeMutLoanRightOfSource_isSome_of_view aW_wellFormed bW2_wellFormed _
     hr hf wW2 rec aW_forgettable
     (by rw [wW2_val]; exact chainW2_asMutLoanRight_isSome)⟩

end Witness

/-! ## §6 — ⭐⭐ THE COMPOSITE **IS** DERIVABLE AT THE WITNESS

⚠ **Scope, stated before the result.**  This is the deciding question of the
supervisor's plan §65.3 answered **at one witness only** — laneFR2 owns the
general question, and nothing here bears on chains other than this one.  It is
recorded because it is a one-line construction and because a *widening* is only
warranted if the composite exists.

⭐ Note what the construction uses: `Subtype-MutableLoan-Right` again, with the
prefix element `gW` serving as the subtyping premise (`Γ.kill none = Γ`, so no
weakening is needed) and `Forgettable-Cons` serving as the forgettability
premise.  ⇒ **the composite is built by the very rule the missing arm rebuilds**,
which is the independent confirmation that §2 is the right arm and not merely
*an* arm that happens to fire. -/

namespace Witness2

open GateBridge2 GateBridge2.LaneGate Witness

variable {Δ : TyVarCtx} {Γ : LftCtx}

/-- ⭐⭐⭐ **YES at the witness**: a `SubtypeT` derivation for `chainW2`'s
    endpoints exists, and it is `Subtype-MutableLoan-Right` over
    `Subtype-Cons-Adt` plus `Forgettable-Cons`. -/
def compositeW2 : SubtypeT DW Δ Γ aW bW2 :=
  SubtypeT.mutLoanRight (v₀ := aW) (v₁ := bW2) (α := none) (τ := aW) (τ' := mW)
    rfl rfl (gW (Δ := Δ) (Γ := Γ)) (aW_forgettable (Δ := Δ) (Γ := Γ))

/-- The composite at the variance the chain carries. -/
def compositeVW2 : SubtypeVT DW Δ Γ .covariant aW bW2 :=
  .covariant (compositeW2 (Δ := Δ) (Γ := Γ))

end Witness2

/-! ## §7b — ⚠⚠ THE WITNESS IS **NO EVIDENCE** FOR §7

`aW = .cons "T" 1 [] [] []` has **zero** fields, so `Forgettable-Cons`'s per-field
premise there is satisfied by an **arbitrary** family — it carries no information
whatever.  ⇒ `Witness.aW_forgettable` and `Witness2.compositeW2` establish §1's
residue **at this chain**, and establish ⛔ **nothing** about
`ConsAdtSourceFieldsForgettable`. -/

namespace Witness3

open GateBridge2 GateBridge2.LaneGate

/-- ⚠⚠ **The witness's field premise is vacuous** — any family inhabits it. -/
def witness_fieldPremise_vacuous.{u}
    (P : (k : Nat) → k < ([] : List Value).length → Sort u) :
    ∀ k hk, P k hk := fun _ hk => absurd hk (by simp)

/-- ⚠ And that `[]` really is the witness's field list. -/
theorem aW_fields_nil : aW = Value.cons "T" 1 [] [] [] := rfl

end Witness3

end MissingArmMutLoanRight
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.MissingArmMutLoanRight.Witness3.witness_fieldPremise_vacuous
#print axioms BorrowCheck.BC.MissingArmMutLoanRight.Witness3.aW_fields_nil
end Audit

section Audit
#print axioms BorrowCheck.BC.MissingArmMutLoanRight.Witness.aW_forgettable
#print axioms
  BorrowCheck.BC.MissingArmMutLoanRight.Witness.chainW2_asMutLoanRight_isSome
#print axioms
  BorrowCheck.BC.MissingArmMutLoanRight.Witness.missingArm_fires_where_shipped_declines
#print axioms BorrowCheck.BC.MissingArmMutLoanRight.Witness2.compositeW2
#print axioms BorrowCheck.BC.MissingArmMutLoanRight.Witness2.compositeVW2
end Audit
