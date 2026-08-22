/-
  Scratch — §78.6: `Subtype-Cons-Adt` under `Forgettable-Adt`, and why the §78
  phase grading does **not** arm it.

  **What this module is for.**  The brief for §78 says of the second remaining
  rule: *"Its arm can already be built — `fieldTypesT_forgettable` and
  `adtTargetFieldsT`, six lines via `Forgettable.nonemptyT`.  It was only ever
  blocked on ordering, which the phase grading should supply."*

  ⚠ **The second sentence is wrong, and this module machine-checks why.**  The
  grading of §78 freezes the `GC` prefix; it says nothing about the `F` phase's
  own components, and the obstruction at this rule is entirely inside them.
  §77.6⑥ says so correctly — *"under P1 that is no longer fatal at the crossing
  — but it IS still fatal at the arm"* — and the brief's task list contradicts
  the very correction it carries.

  **The shape of the obstruction** (all read at the source):

  * `forgetUnfoldFront` (`ForgetBack.lean`) descends an unfolding element into
    its field premises: `rec (GenChain.single (fs k …)) (u.1 k …)`, paid with
    `FLt.of_card_le_of_size_lt` — a `comp₁` bound and a **strict drop of the
    carried derivation's size**.
  * `ForgettableT.unfoldFields?` supplies both, for a `Forgettable-Cons` and a
    `Forgettable-Struct` target, out of `descCons` / `adtView`: in each case the
    field derivations are literal **children** of the carried one.
  * At a `Forgettable-Adt` target they are not children of anything.  The only
    route is `TypeDecl.fieldTypes_forgettable` (`Proofs/Substitution.lean:833`),
    a `Prop`, reified by `Forgettable.nonemptyT.some` — `Classical.choice`.  A
    chosen derivation has **no size and no nodes** relative to the carried one.

  So the arm can be *built* and cannot be *paid for*, and §1 below shows the
  payment is not merely unproved but arithmetically false in the only regime
  that matters.

  **The successor, and it is cheaper than `FGen`.**  §2–§4 give a *second* phase
  digit — the same manoeuvre §77.4 used for `GC` versus `F`, applied inside `F`.
  A "chosen" sub-phase drops `comp₁` and `hf.size` from the comparison entirely
  and runs on the chain's `(decl, mass)` alone, which **eleven of the twelve
  arms already supply** and which `forgetStructFront` — the one arm that raises
  the chain's mass — provably does not.  The chosen phase never returns to the
  normal one, so the grading is well founded.

  ⚠ No `sorry`, no `axiom`, no `all_goals`, no `<;>`.  Nothing tracked is
  changed by this module.
-/
import BorrowCheck.BC.Proofs.Transitivity.ForgetBack

namespace BorrowCheck.BC
namespace ChosenPhase

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the obstruction, arithmetically

`forgetUnfoldFront`'s payment is `FLt.of_card_le_of_size_lt`: `comp₁` must not
rise and the carried derivation's size must strictly drop.  At a
`Forgettable-Adt` target the second is exactly what `Classical.choice` cannot
give, and the first is exactly what a chain of nodeless elements makes tie. -/

/-- **The step is `FLt`-false whenever the chosen derivation is strictly
    larger.**  Not "unproved" — *false*, on the nose, as soon as `comp₁` ties.
    And `comp₁` ties on precisely the chains row 4 is about:
    `ForgetState.comp₁` is the card of the chain's nodes together with the
    derivation's, so a tie in both halves is a tie here.

    ⚠ Note the hypothesis is `s < s'`, a **strict** rise, not `s ≤ s'`: at an
    exact tie the chain's own `decl`/`mass` drop can still pay.  §77/§76 state
    this family of refutations with `≤` in prose; with `≤` the statement is
    false, and that is worth having on the record. -/
theorem FLt_fails_of_size_gt {k s s' d d' m m' : Nat} (h : s < s') :
    ¬ FLt (k, s', d', m') (k, s, d, m) := by
  simp only [FLt, MLt]
  omega

/-- **…and it is false even when the chain half strictly shrinks.**  This is the
    sharp form: the field premise `fs k` really is a strictly smaller chain than
    the unfolding element it came from, and that buys nothing, because the
    carried derivation's size outranks `decl` and `mass` both (§75.3's
    reordering, which `forgetStructFront` needs and this arm is the victim
    of). -/
theorem FLt_fails_of_size_gt_of_chain_drop {k s s' d d' m m' : Nat}
    (h : s < s') (_hd : d' < d) (_hm : m' < m) :
    ¬ FLt (k, s', d', m') (k, s, d, m) := by
  simp only [FLt, MLt]
  omega

/-- **The bound the arm would need**, named so that a successor can discharge or
    refute it.  ⚠ It is a statement about `Classical.choice`'s output and there
    is no reason whatever to expect it: `TypeDecl.fieldTypes_forgettable` builds
    its derivation by substituting the *declaration's* forgettability derivation
    for the declared field type, whose size is a function of the declaration,
    not of `hf`.  §6 below builds the derivation and confirms it carries no such
    relation. -/
def ChosenSizeBound (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Prop :=
  ∀ {ins : Bool} {v : Value} (hf hf' : ForgettableT D Δ Γ ins v),
    hf'.size < hf.size

/-- ⚠ …and it is **refuted outright**, by taking the same derivation twice —
    which is exactly the regime `Classical.choice` leaves open, since nothing
    relates the chosen derivation to the carried one at all. -/
theorem chosenSizeBound_false : ¬ ChosenSizeBound D Δ Γ := by
  intro H
  have h := H (ins := false) (v := .lit .i32)
    (ForgettableT.lit rfl) (ForgettableT.lit rfl)
  omega

/-! ## §2 — the successor: a second phase digit, inside `F`

⚠⚠ **UNMOTIVATED as of 2026-08-21** — see §7's retraction.  The only evidence for
this digit was the model's `F → FG` warning, which was mis-keyed (it dropped
`ForgetState.comp₁` from the `F` phase).  With the real key the edge is ordered
9 045/9 045, and the model now recommends a **merged, digit-free** `FG`.  The
construction below is kept because it is correct and machine-checked, not because
anything currently asks for it.

    Ψ(F-normal X (c, hf)) = (X₁, X₂, X₃, 0, 1, comp₁ c hf, hf.size, c.decl, c.mass)
    Ψ(F-chosen X (c, hf)) = (X₁, X₂, X₃, 0, 0, 0,          0,        c.decl, c.mass)

The `GC` prefix and its digit are §78's, unchanged.  What is new is the fifth
component: `1` while the carried derivation is a **child** of the one the phase
was entered with, `0` once it has been replaced by a chosen one.  In the chosen
sub-phase `comp₁` and `hf.size` are **not compared at all** — they are pinned to
`0` — so nothing about the chosen derivation can be required.

Only the two `F`-local digits are modelled here; the `GC` prefix ties across
every `F → F` step, so it plays no part. -/

/-- The `F`-local state: `(phase, comp₁, size, decl, mass)`. -/
abbrev GState : Type := Nat × Nat × Nat × Nat × Nat

/-- The chosen sub-phase's own order: the chain's `(decl, mass)`, lexicographic.
    This is exactly `MLt` with the first component discarded. -/
def CLt (u v : Nat × Nat) : Prop := u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2)

/-- The graded `F` order. -/
def GLt (u v : GState) : Prop :=
  u.1 < v.1 ∨ (u.1 = v.1 ∧ FLt u.2 v.2)

/-- The normal state. -/
def ΨN (k s d m : Nat) : GState := (1, k, s, d, m)

/-- The chosen state — `comp₁` and `size` pinned. -/
def ΨC (d m : Nat) : GState := (0, 0, 0, d, m)

/-! ## §3 — the four transitions -/

/-- **`F`-normal → `F`-normal is unchanged.**  Every existing payment is still
    exactly `FLt`, so no arm moves a line. -/
theorem normStep {k k' s s' d d' m m' : Nat}
    (h : FLt (k', s', d', m') (k, s, d, m)) :
    GLt (ΨN k' s' d' m') (ΨN k s d m) := Or.inr ⟨rfl, h⟩

/-- The `F`-normal state's payment is *literally* the one already landed. -/
theorem normStep_iff {k k' s s' d d' m m' : Nat} :
    GLt (ΨN k' s' d' m') (ΨN k s d m) ↔ FLt (k', s', d', m') (k, s, d, m) := by
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (by simp only [ΨN]; omega)
    · exact h
  · exact normStep

/-- **`F`-normal → `F`-chosen is FREE.**  ⚠ No bound of any kind: the chosen
    derivation's size and nodes are entirely arbitrary.  That is the whole
    point, and it is what §77.4's grading does one level up. -/
theorem normToChosen {k s d m d' m' : Nat} :
    GLt (ΨC d' m') (ΨN k s d m) := Or.inl (by simp only [ΨC, ΨN]; omega)

/-- **`F`-chosen → `F`-chosen costs the chain's `(decl, mass)`** — and nothing
    else. -/
theorem chosenStep {d d' m m' : Nat} (h : CLt (d', m') (d, m)) :
    GLt (ΨC d' m') (ΨC d m) :=
  Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩⟩

/-- **`F`-chosen never returns to `F`-normal.**  It does not have to: once the
    carried derivation is chosen, every derivation below it is a child of a
    chosen one.  ⚠ Machine-checked as an impossibility, so that a successor
    cannot accidentally rely on the reverse edge. -/
theorem chosen_no_return {k s d m d' m' : Nat} : ¬ GLt (ΨN k s d m) (ΨC d' m') := by
  simp only [GLt, ΨN, ΨC, FLt, MLt]
  omega

/-- **The bridge to `termination_by`.**  Five `Nat`s, lexicographic — exactly
    what `termination_by (a, b, c, d, e)` compiles to. -/
theorem lex5 {a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : Nat}
    (h : a₁ < b₁ ∨ (a₁ = b₁ ∧ (a₂ < b₂ ∨ (a₂ = b₂ ∧ (a₃ < b₃ ∨ (a₃ = b₃ ∧
      (a₄ < b₄ ∨ (a₄ = b₄ ∧ a₅ < b₅)))))))) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·)
      (· < ·)))) (a₁, a₂, a₃, a₄, a₅) (b₁, b₂, b₃, b₄, b₅) := by
  rcases h with h | ⟨he, h⟩
  · exact Prod.Lex.left _ _ h
  subst he; refine Prod.Lex.right _ ?_
  rcases h with h | ⟨he, h⟩
  · exact Prod.Lex.left _ _ h
  subst he; refine Prod.Lex.right _ ?_
  rcases h with h | ⟨he, h⟩
  · exact Prod.Lex.left _ _ h
  subst he; refine Prod.Lex.right _ ?_
  rcases h with h | ⟨he, h⟩
  · exact Prod.Lex.left _ _ h
  subst he; exact Prod.Lex.right _ h

theorem GLt.toLex {u v : GState} (h : GLt u v) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·)
      (· < ·)))) u v := by
  refine lex5 ?_
  simp only [GLt, FLt, MLt] at h
  omega

/-! ## §4 — what the chosen sub-phase costs the twelve arms

⚠ **Eleven of the twelve already supply it, and they supply it in the arguments
they already take.**  `MLt.forget_step_card` and `MLt.forget_step_card_le` both
receive `hd : Descends m m'` and `hn : MLe m' m''`; §75.3's reordering made them
redundant *in the conclusion* and they were kept "so that no call site moves".
They are exactly the chosen sub-phase's payment. -/

/-- **The ten strict arms pay the chosen step out of arguments they already
    pass.**  Same hypotheses as `MLt.forget_step_card`, minus the two it uses. -/
theorem chosenStep_of_descends {m m' m'' : Nat × Nat × Nat}
    (hd : Descends m m') (hn : MLe m' m'') :
    CLt (m.2.1, m.2.2) (m''.2.1, m''.2.2) := by
  simp only [Descends] at hd
  simp only [MLe] at hn
  simp only [CLt]
  omega

/-- **…and so do the two dead-loan peels**, whose whole strictness is already the
    chain's own `Descends`. -/
theorem chosenStep_of_descends_le {m m' m'' : Nat × Nat × Nat}
    (hd : Descends m m') (hn : MLe m' m'') :
    CLt (m.2.1, m.2.2) (m''.2.1, m''.2.2) := chosenStep_of_descends hd hn

/-- ⚠ **`forgetStructFront` is the one arm that cannot**, and it must therefore
    be **declined** in the chosen sub-phase.  Its recursive call is on a
    `Gen.subst` **block**, whose `declSize` is a positive `sizeOf σ` where the
    element it came from had `0` (`StructArmNodes.decl_rises_at_block`, §75.2);
    a strict rise in the chosen order's first component is fatal whatever the
    mass does. -/
theorem chosen_fails_at_block {d d' m m' : Nat} (h : d < d') :
    ¬ CLt (d', m') (d, m) := by
  simp only [CLt]
  omega

/-- ⚠ …and declining it is **sound and cheap**: `forgetBack` is `Option`-valued,
    so an arm that answers `none` in the chosen sub-phase only shrinks that
    sub-phase's coverage — and the sub-phase's current coverage is *nothing at
    all*, because `ForgettableT.unfoldFields?` answers `none` on a
    `Forgettable-Adt` target today.  Stated as the trivial fact it is, so the
    claim is on the record rather than in prose. -/
theorem declining_is_a_gain {α : Type} (r : Option α) :
    (Option.none : Option α) = none ∧ (r.isSome = true → r ≠ none) :=
  ⟨rfl, fun h he => by rw [he] at h; exact absurd h (by simp)⟩

/-! ## §5 — the one signature that has to change

`AdtUnfoldFieldsG` (`ForgetBack.lean`) carries **only** a node bound:

> *"Only the node bound is carried: under the §75.3 measure the chain's mass is
> free, so `AdtFieldsT`'s `hsize` and `hnpromo` are not needed here."*

⚠ Under the chosen sub-phase the chain's mass is **not** free — it is the whole
payment — so `AdtUnfoldFieldsG` has to carry the `Descends` that
`SubtypeVT.adtFields?` already proves.  That is the only structural change §78.6
identifies, and it is recovering a field that was deliberately dropped, not
proving something new.

**The full recipe, for a successor:**

1. add `hdesc` to `AdtUnfoldFieldsG` and `Gen.asUnfoldFields?`, out of
   `AdtFieldsT`'s `hsize`;
2. give `forgetBackFuel` the fifth fuel component and a `chosen : Bool`, with
   the state measure `ΨN`/`ΨC` above;
3. give `ForgetRec` the `GLt` hypothesis in place of `FLt`; `normStep` turns
   every existing `MLt.forget_step_card` payment into it, so — exactly as in
   §75.5 and §78.1 — **no arm body moves**;
4. `forgetDispatch` declines `forgetStructFront` when `chosen`;
5. `ForgettableT.unfoldFields?`'s `.adt` branch calls
   `TypeDecl.fieldTypes_forgettable … .nonemptyT.some` and returns *without* the
   size/node clauses, and `forgetUnfoldFront` routes that branch through the
   chosen recursion with `normToChosen`.

⚠ Step 3 is the only one with real risk, and it is the same manoeuvre that cost
zero call sites twice already. -/

/-! ## §6 — the CONSTRUCTION half, verified

§76.5 claims the arm "can already be built" in six lines through
`TypeDecl.fieldTypes_forgettable` and `Forgettable.nonemptyT`.  ⚠ **That claim
is inherited, so it is checked here rather than repeated.**  It is *correct*,
and the check turns up one cost §76.5 does not record. -/

/-- **The target's declared field types are forgettable**, out of a
    `Forgettable-Adt` derivation at the folded target.  The whole of §76.5's
    `fieldTypesT_forgettable` + `adtTargetFieldsT`, and it compiles.

    ⚠ **Two hypotheses §76.5 does not mention.**  `TypeDecl.fieldTypes_forgettable`
    asks for `D.Mem T` and for the type arguments' well-formedness, and
    `forgetBack` threads **no endpoint well-formedness at all** — `composeFuel`
    holds `hwa`/`hwb`, `forgetBack` does not.  So arming this rule needs a
    well-formedness thread through `forgetBackFuel` *as well as* the chosen
    sub-phase of §2.  (§62.7's reduction applies — every value in a chain is well
    formed as soon as one end is — so it is a threading job, not a proof
    obligation, but it is not nothing.)

    ⚠ And note what the result type does **not** say: nothing relates these
    derivations' `size` or `nodes` to `hf`'s.  That is §1, and it is why the
    construction is not the arm. -/
noncomputable def adtTargetFieldsT (hD : D.WellFormed) {ins : Bool} {T : String}
    {αs : List (Option Lifetime)} {τs : List Value} (hmem : D.Mem T)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ)
    (hf : ForgettableT D Δ Γ ins (.adt T αs τs)) (n : Nat) :
    Option ((τ : Value) → τ ∈ (D.lookup T).fieldTypes n αs τs →
      ForgettableT D Δ Γ ins τ) :=
  match hf.adtView with
  | .struct _ _ _ _ _ _ _ _ _ => none
  | .adt _C _ hlenτ hC hins hlft qs _ _ _ =>
      some (fun _ hτ =>
        (TypeDecl.fieldTypes_forgettable hD hmem hC hlenτ.symm hargs hlft
          (fun j hj ij hij => (qs j hj ij hij).toProp) n hτ).nonemptyT.some.mono_inside
          hins)

/-! ## §7 — ⚠ the model agent's `F → FG` finding, machine-checked, and why §2
survives it

**Reported live by the parallel model agent, after it became able to emit
`F`-side block births for the first time** (no generator in the project had ever
produced a `Forgettable-Struct`; `children_F`'s `fstruct` branch was dead code,
which is why §76.4 measured **zero** of them).  Scored over 23 181 `F`-side
births, 48 086 gate steps, 38 771 `F → GC` and 124 841 `GC → GC` transitions:

| shape | `F→F` birth | `GC→F` gate | `F→GC` | `GC→GC` |
|---|---|---|---|---|
| `size` below `decl` (pre-§75) | ✗ 23181 | ✅ | ✅ | ✅ |
| `size` above `decl` (§75.5, landed) | ✅ | ✗ 47836 | ✅ | ✅ |
| **the §78 grading** | ✅ **0** | ✅ **0** | ✅ **0** | ✅ **0** |

…and then the warning:

> **The grading fails 6 482 / 6 482 `F → FG` steps.**  The natural `FGen` size
> analogue is `1 + Σ dsize(qbar) = dsize(hb)` — it **ties identically, always**
> — while `decl` rises.  **`FGen` must not reuse the `F` phase's size slot.**

⚠⚠ **RETRACTED BY THE MODEL, 2026-08-21 — the `F → FG` warning above is WRONG.**

The model's key for the `F` phase was transcribed from §133's **module comment**
for Ψ, which omits `ForgetState.comp₁` from the `F` phase.  The real key does not:
`ForgetRec` (`ForgetBack.lean:309`) and `FLt` (`:94`) compare

    (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)

with `comp₁` **first**.  Verified at source by the §82 agent, independently of any
prose.  With `comp₁` live, **`F → FG` is ordered 9 045 / 9 045**: `size` does tie
definitionally, but `comp₁` **strictly drops** one component earlier, because the
`fadt` branch consumes the unfolding node.

**The model's negative controls were green throughout.**  Controls test whether
the *probe* is live, not whether the *key matches the Lean*.  Prose drifted and
the model faithfully scored the drifted prose.

**Consequences, re-scoped rather than retracted:**

* The three theorems in §7 below are **true arithmetic** and stay.  But they are
  **vacuous at the edge they were landed for**: each assumes `comp₁` *tied* on
  both sides (`k` on the left and the right), and at `F → FG` it is not tied — it
  strictly drops.  They do **not** motivate a second phase digit.
* The model now recommends **merging** `FG` into one phase with **no second
  digit**: that scores 0 on all six transition classes, including the 1 784
  `FG → F` edge the *pinned* digit was breaking.  What orders `FG → F` is the
  **shared** `size` slot (`dsize(qbar[j]) < 1 + Σ dsize(qbar)`, definitionally).
  **The digit created the problem it was introduced to solve.**
* So §2's fifth component should be treated as **unmotivated** until something
  other than this warning asks for it.

⚠ **It does not touch anything landed.**  `F → FG` is target 2's transition and
target 2 is **not implemented**; the four classes the §78 grading actually
carries score `0` failures each. -/

/-- **True arithmetic; ⚠ VACUOUS at `F → FG`.**  If `comp₁` **ties** (`k` on both
    sides) then a size tie with a `decl` rise is not an `FLt`.  That is correct
    and is kept.

    ⚠ But the model's retraction (§7 header) shows `comp₁` does **not** tie at
    `F → FG` — it strictly drops, because the `fadt` branch consumes the
    unfolding node — so this theorem's hypothesis is never met there.  It does
    **not** motivate a second phase digit. -/
theorem FLt_fails_of_size_tie_of_decl_rise {k s d d' m m' : Nat} (h : d < d') :
    ¬ FLt (k, s, d', m') (k, s, d, m) := by
  simp only [FLt, MLt]
  omega

/-- ⚠ …and, **at a tied `comp₁`**, not rescued by anything the chain can do:
    `mass` sits below `decl`.  Same standing as the previous theorem: true, kept,
    and vacuous at `F → FG`, where `comp₁` is not tied. -/
theorem FLt_fails_of_size_tie_of_decl_rise_even_with_mass_drop
    {k s d d' m m' : Nat} (h : d < d') (_hm : m' < m) :
    ¬ FLt (k, s, d', m') (k, s, d, m) := by
  simp only [FLt, MLt]
  omega

/-- ✅ **§2's grading survives it, and survives it for the right reason.**  The
    entry into the chosen/`FG` sub-phase is free *at exactly the configuration
    the model reports failing* — an identical size tie together with an
    arbitrary `decl` rise — because the phase digit is compared **before** either
    of them.  This is `normToChosen` with the failing configuration written out,
    so that the two are visibly the same transition. -/
theorem normToChosen_at_size_tie_and_decl_rise {k s d d' m m' : Nat}
    (_htie : s = s) (_hrise : d < d') :
    GLt (ΨC d' m') (ΨN k s d m) := normToChosen

/-- ⚠ **The sharp statement of what the fifth component buys**: the entry is free
    for *every* `comp₁`, *every* size and *every* `decl`/`mass` on both sides.
    Nothing about the `FGen` can be required of it — which is the whole content
    of "`FGen` must not reuse the `F` phase's size slot". -/
theorem normToChosen_unconditional (k s d m d' m' : Nat) :
    GLt (ΨC d' m') (ΨN k s d m) := normToChosen

/-- ⚠ **True, and — per the §7 retraction — the shared slot is now the
    RECOMMENDED design, not the refuted one.**  `GLt` at a tied digit **is** `FLt`
    (`normStep_iff`), so this says a shared-slot `FG` fails *when `comp₁` and
    `size` both tie and `decl` rises*.  With `comp₁` live that configuration does
    not arise at `F → FG`, and the model scores the merged, digit-free `FG` at 0
    failures on all six classes.  Kept as arithmetic; **no longer evidence
    against the shared slot**. -/
theorem sharedSlot_FG_fails {k s d d' m m' : Nat} (h : d < d') :
    ¬ GLt (ΨN k s d' m') (ΨN k s d m) := by
  rw [normStep_iff]
  exact FLt_fails_of_size_tie_of_decl_rise h

/-! ### §7.1 For the model agent — the candidate to score next

The `F → FG` edge is settled (free, `normToChosen_unconditional`).  What is
**not** settled, and what a run would settle, is the `FG` phase's *internal*
order.  §2 pins `comp₁` and `size` to `0` inside the sub-phase and runs it on the
chain's `(decl, mass)` alone, which forces `forgetStructFront` to be **declined**
there (`chosen_fails_at_block`).  Stated to be measured:

> **State** = `("GC", chain)` | `("F", X, chain, hb)` | `("FG", X, chain, hb)`.
> * `key(GC c)      = (comp1(c), decl(c), mass(c), 1, 0, 0, 0, 0)`
> * `key(F  X c hb) = (X[0], X[1], X[2], 0, 1, comp1(c,hb), dsize(hb), decl(c), mass(c))`
> * `key(FG X c hb) = (X[0], X[1], X[2], 0, 0, 0,           0,         decl(c), mass(c))`
>
> Pad the `GC` key to the same width with trailing zeros.  `F → FG` sets the
> digit to `0` and never returns; `FG → FG` carries `X` and the digit through.
>
> **The three counters that decide it:**
> 1. `FG → FG` violations under `(decl, mass)` — predicted **0**, because every
>    arm but `forgetStructFront` reports a `Descends`
>    (`chosenStep_of_descends`).  ⚠ This is the number I have least evidence
>    for.
> 2. **`FG → FG` block births** — how often a `Forgettable-Struct` block birth is
>    reached from an `FG` state.  §2 *declines* those, so this counter is the
>    exact coverage cost of the design.  If it is **0**, declining costs nothing
>    and §2 is complete as written.  If it is large, `FG` needs a live `dsize`
>    slot of its own (below the digit, above `decl`) rather than a pinned `0`,
>    and counter 1 must be re-scored with `dsize` live.
> 3. `FG → GC` — does the mutable-borrow splice occur from an `FG` state?  §78's
>    `splice_iff` residue was scored only from `F`; if `FG → GC` happens, the
>    same `MLt (gcM c'', X)` obligation needs scoring there too.
>
> A fourth, cheap and worth having: re-run the **`F → GC` splice** counter with
> `F`-side block births now enabled.  §78's 20 181/20 181 predates them, and
> §77.5 says block birth is precisely what raises the `F` chain's mass relative
> to the frozen `X` — so that zero may not survive, and it is the one number the
> landed `forgetMutBorrow` arm depends on.

⚠ If counter 2 is large **and** a live `dsize` slot cannot order counter 1, then
the `FG` phase needs a design change rather than a slot, and §78.5's recipe
should be stopped and re-derived rather than implemented. -/

end ChosenPhase
end BorrowCheck.BC
