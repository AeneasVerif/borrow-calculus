/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ContraScan —
  **PROPOSAL: a SCANNING contravariant `Subtype-MutableLoan-Right` arm.**

  ⛔ RETIRED — this header opened *"⛔ **Proposal only.**  Nothing shipped is edited.  The
  proposed view is a *new* declaration, `GenChain.asMutLoanRightFirstScan?`, with the **same
  return type** as the shipped `GenChain.asMutLoanRightFirst?`, so it can be swapped in by
  repointing `composeMutLoanRightContra`'s guard and nothing else."*
  ✅ **The proposal was ACCEPTED and the swap was made.**  `GenChain.asMutLoanRightFirstScan?`
  now lives in the **main** tree (`MutLoanRight.lean`), `composeMutLoanRightContra` guards on it,
  `GlobalCoverage.GenChain.ViewFires`' contravariant arm reads it,
  `NoDeclSub.chain_asMutLoanRightFirstScan?_uses` is proved and `GenChain.Reachable` carries its
  child.  ⚠ Read what follows as **the argument that justified a landed change**, not as an open
  design pitch — but note that the argument's own warrant is weaker than it claims (below).

  ## Answer to the design question: **SCAN, not mirror.**

  ⛔⛔ **WARRANT CORRECTION — read before using the four facts below.**  This block
  used to open *"Not a preference — four facts, all machine-checked, three of them
  already in the tree (`Scratch/ReverseSubsumptionCheck.lean`, merged §76)."*
  ⛔ RETIRED — **`Scratch/ReverseSubsumptionCheck.lean` has never existed in any
  commit on any branch** (`git log --all` on the path is empty), and neither has
  `reverse_witness_all_views_none`.  ⭐ **What died is the WARRANT, not the claims.**
  The conclusion "scan, not mirror" may well still be right; it is simply **not
  machine-checked** in the way this header asserted.  Per-fact status is now marked
  inline.  ⚠ Do not quote fact 1 as an established all-views-decline result — an
  all-views-decline claim is the shape that decides whether new arms are needed, and
  this one currently has no proof behind it.

  1. ⚠ **UNWARRANTED, PENDING RE-DERIVATION.**  The claim: the mirror is
     "head-only in disguise" — in fact *all-views-decline* in disguise, because
     reversing **this exact witness** makes **all six** views answer `none`,
     `asMutLoanRight?` among them.  ⛔ Its cited support,
     `reverse_witness_all_views_none` (§76), **does not exist**.
     ⭐ What *is* independently checkable, at source and today, is the structural
     reason offered: `GenChain.reverse (cons g t)` reduces to
     `GenChain.reverseAux t (.single g.flip)` (`SubtypeTGen.lean`), and
     `GenChain.reverseAux` prepends `g.flip` at every step, so **every element of
     the reversed chain is a `Gen.flip`**, while every base-only element view ends
     `| flip _ => exact none`.  The tail `mutLoanRight` *does* become the head —
     wrapped in a `flip` that no view reads.  ⚠ That argues the *mechanism*; it does
     **not** by itself establish "all six views, on this witness".  Someone must
     re-derive the enumeration at the guards before it is quoted as a result.
  2. The mirror therefore needs a **flip-push between reverse and dispatch**.
     `Normalised` does demand `FlipFree`, so the push exists — but that turns a
     coverage question into an **ordering requirement**: `composeFuel` must
     normalise `c.reverse`, **not** `c`.  Unstated anywhere.
  3. ⚠⚠ **Reversal is EXACTLY measure-flat.**  ✅ This one *is* in the tree, in
     `MutLoanRight.lean`: `GenChain.reverse_measure_flat` (`:551`, the whole
     measure equal) and `GenChain.reverse_comp₁_flat` (`:536`), resting on
     `GenChain.reverse_npromoAt`, `GenChain.reverse_decl`, `GenChain.reverse_mass`
     (all three components **equal**) and `GenChain.reverse_nodes_perm` (nodes only
     permuted).  So a reversing step **cannot be ordered by `MLt`** and needs a
     fourth (polarity-rank) measure component.
  4. ⚠ **ARGUED, not machine-checked.**  That rank cannot be shown to fall
     monotonically: `GenChain.Reachable.mutBorrowPromise`'s child sits at
     `p.reverse` and `GenChain.Reachable.adtArg`'s at
     `p.compose ((D.lookup T).tyVarVariance j)` (both in `SubtypeTReachable.lean`) —
     both *raise* it at a covariant parent.  It would have to be the **last** lex
     component, with a per-constructor obligation across every `Reachable`
     constructor.  No such obligation has been discharged anywhere.

  Against that, the scan costs: **one `cons` arm**, plus `GenChain.snoc` and its
  four exact lemmas — which are **already shipped** (`GenChain.snoc_npromoAt`,
  `snoc_decl`, `snoc_mass` and `GenChain.snoc` itself, in `MutLoanRight.lean`,
  merged §76) — plus the fact that the **`F` half already scans** since §78
  (`GenChain.mutLoanRightForgetFront?`'s `| none => …ForgetFront? gc t`).

  ⚠⚠ **Conservation of difficulty, applied to my own record.**  I built this
  scanning arm once (§75) and it was green — `…_isSome_compareThenGate` by
  `rfl`.  It was **retired** on the strength of the mirror route.  §76 then
  showed the mirror needs a flip-push *and* a fourth measure component.  **The
  retirement rested on a route strictly more expensive than the arm it
  retired.**  This file un-retires it.

  ⚠ And §78 now pays off.  When the `F` half was fixed I measured **0 / 146**
  newly claimed, because the `GC` half was head-only and is the tighter
  constraint.  With the `GC` half scanning, the pair matches and the residue
  class is claimed.  That is the "two independent gaps become one" prediction
  coming due.

  ## ⛔⛔ The endpoint-swap check — DONE, not assumed

  `SubtypeVT.contravariant` exchanges endpoints, so a mirror-flavoured
  construction is maximally exposed.  **I checked the two views this arm reads,
  in their source, and both absorb the swap in their own payload** (§2 below
  records the evidence and re-derives it as Lean).  Neither this file nor the
  shipped view I extend ever reads an endpoint off a *rule*; every endpoint
  comes out of a view payload.  ⚠ The two views the brief's table names
  (`descMutLoanSame?`, `descMutLoanDeadLeft?`) are **not used here at all**.
-/
import BorrowCheck.BC.Proofs.Transitivity.MutLoanRight
import BorrowCheck.BC.Proofs.Transitivity.ForgetBack
import BorrowCheck.BC.Proofs.Transitivity.NoDeclSub

namespace BorrowCheck.BC
namespace ContraScan

open NoDeclSub (NDS castEnds_uses asMutLoanB?_uses mono_uses chain_mono_allUses
  allUses_append reverseAux_allUses asMutLoanRightFirst?_uses)

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §1 — the witness, and what the SHIPPED arm does with it

The Rust model's candidate: `[base(mutLoan …), base(mutLoanRight …)]` at
`contravariant` — comparison first, gate in the tail. -/

/-- The head: a contravariant `Subtype-MutableLoan` comparison. -/
noncomputable def cmpElem {σ₁ σ₂ : Value} {α₁ α₂ : Option Lifetime}
    (hle : LftLe Γ α₂ α₁) (hin : SubtypeT D Δ Γ σ₂ σ₁) :
    Gen D Δ Γ .contravariant (.mutLoan α₁ σ₁) (.mutLoan α₂ σ₂) :=
  Gen.base (.contravariant
    (SubtypeT.mutLoan (v₀ := .mutLoan α₂ σ₂) (v₁ := .mutLoan α₁ σ₁)
      rfl rfl hle hin))

/-- The tail: the contravariant `Subtype-MutableLoan-Right` gate. -/
noncomputable def gateElem {b σ₂ : Value} {α₂ : Option Lifetime}
    (hsub : SubtypeT D Δ (Γ.kill α₂) b σ₂) (hfrg : ForgettableT D Δ Γ true b) :
    Gen D Δ Γ .contravariant (.mutLoan α₂ σ₂) b :=
  Gen.base (.contravariant
    (SubtypeT.mutLoanRight (v₀ := b) (v₁ := .mutLoan α₂ σ₂) rfl rfl hsub hfrg))

/-- The candidate chain. -/
noncomputable def witness {b σ₁ σ₂ : Value} {α₁ α₂ : Option Lifetime}
    (hle : LftLe Γ α₂ α₁) (hin : SubtypeT D Δ Γ σ₂ σ₁)
    (hsub : SubtypeT D Δ (Γ.kill α₂) b σ₂) (hfrg : ForgettableT D Δ Γ true b) :
    GenChain D Δ Γ .contravariant (.mutLoan α₁ σ₁) b :=
  .cons (cmpElem hle hin) (.single (gateElem hsub hfrg))

/-! # §2 — ⛔⛔ the endpoint-swap evidence, as Lean

`SubtypeVT.contravariant h₀` with `h₀ : SubtypeT D Δ Γ b a` denotes
`SubtypeVT D Δ Γ .contravariant a b`: the rule's `v₀` is the element's **right**
end and its `v₁` is the element's **left** end.  Both views this arm reads
absorb that.

* `SubtypeVT.descMutLoan?` (`Step/Loans.lean:479`) fills its `a`-slot with
  `⟨hv⟩` at `covariant` and with **`⟨hv'⟩` at `contravariant`** — the swap is
  in the view, so `w.2.2.2.2.1 : PLift (a = .mutLoan α τ)` is correct at *both*
  variances.
* `SubtypeVT.descMutLoanRightFirst?` (`MutLoanRight.lean`) exists **only** at
  `contravariant` and fills its `a`-slot with `⟨hv'⟩`, i.e. the rule's `v₁` —
  again the element's left end.

The two theorems below are that, machine-checked on the witness: the loan the
*comparison* presents at its left end is `α₁ σ₁` (the rule's `v₁`, **not** its
`v₀`), and the loan the *gate* presents at its left end is `α₂ σ₂`. -/

/-- ⛔ **Swap check 1.**  The comparison's `a`-slot is the rule's `v₁`. -/
theorem cmp_left_is_v₁ {σ₁ σ₂ : Value} {α₁ α₂ : Option Lifetime}
    (hle : LftLe Γ α₂ α₁) (hin : SubtypeT D Δ Γ σ₂ σ₁) :
    ∀ w ∈ (cmpElem (D := D) (Δ := Δ) hle hin).asMutLoanB?,
      Value.mutLoan α₁ σ₁ = Value.mutLoan w.1 w.2.1 := by
  intro w hw
  exact w.2.2.2.2.1.down

/-- ⛔ **Swap check 2.**  The gate's `a`-slot is the rule's `v₁` too — so the
    gate's loan sits at the element's **left** end, which is why the shipped
    view is a *front* reader at all. -/
theorem gate_left_is_v₁ {b σ₂ : Value} {α₂ : Option Lifetime}
    (hsub : SubtypeT D Δ (Γ.kill α₂) b σ₂) (hfrg : ForgettableT D Δ Γ true b) :
    ∀ w ∈ (gateElem (D := D) (Δ := Δ) hsub hfrg).asMutLoanRightFirst?,
      Value.mutLoan α₂ σ₂ = Value.mutLoan w.1 w.2.1 := by
  intro w hw
  exact w.2.2.2.1.down

/-! # §3 — the SHIPPED arm declines the witness -/

/-- ⛔ **The head is not the gate**, so the shipped head-only `cons` arm
    declines. -/
theorem shipped_head_declines {σ₁ σ₂ : Value} {α₁ α₂ : Option Lifetime}
    (hle : LftLe Γ α₂ α₁) (hin : SubtypeT D Δ Γ σ₂ σ₁) :
    (cmpElem (D := D) (Δ := Δ) hle hin).asMutLoanRightFirst? = none := rfl

/-- ⛔⛔ **The shipped chain view declines the whole witness** — the capability
    gap, on the model's own term. -/
theorem shipped_declines {b σ₁ σ₂ : Value} {α₁ α₂ : Option Lifetime}
    (hle : LftLe Γ α₂ α₁) (hin : SubtypeT D Δ Γ σ₂ σ₁)
    (hsub : SubtypeT D Δ (Γ.kill α₂) b σ₂) (hfrg : ForgettableT D Δ Γ true b) :
    (witness hle hin hsub hfrg).asMutLoanRightFirst? = none := rfl

/-! # §4 — the PROPOSED scanning view

Same return type as the shipped view.  The `single` arm and the `some w` branch
of the `cons` arm are **reproduced verbatim** from
`GenChain.asMutLoanRightFirst?`, so the proposal is *pointwise ⊒* the shipped
view by construction (§5).  The only addition is the `| none =>` branch.

**How the new branch works.**  Head `g` a `Subtype-MutableLoan` comparison
`a = &mut^α₁ σ₁ → m = &mut^α₂ σ₂`, tail `t` already scanning to a gate.  The
recursive call hands back the gate's premise as a chain `b → σ₂` at
`Γ.kill α₂`; the head contributes its *content* comparison `σ₁ → σ₂` at `Γ`,
flipped to `σ₂ → σ₁` because the child runs at `p.reverse`.  The two meet at
`Γ.kill α₁`:

* `Ctx.Le.kill_le` carries the gate's premise from `Γ.kill α₂` to `Γ.kill α₁`.
  ⚠ At `p = contravariant`, `LftComp Γ p.reverse α₁ α₂` **is** `LftGe Γ α₁ α₂`
  **is** `LftLe Γ α₂ α₁`, so `Ctx.Le.kill_le` applies with a `show` and no
  massaging — the *opposite* direction from the covariant shift, which is
  exactly what `Gen.mutLoanRightFirstShift?` records.
* `Ctx.Le.kill_self` carries the head's content from `Γ` to `Γ.kill α₁`.

⚠⚠ The flipped content lands to the **RIGHT** of the gate's premise, so the
assembly is a **`snoc`** — which is the one structural difference from §64's
covariant row-3 arm, and the reason `GenChain.snoc` had to exist. -/

/-! # §4 — the PROPOSED scanning view — PROMOTED

⚠⚠ **The scanning view `GenChain.asMutLoanRightFirstScan?` and its helper
`Gen.mutLoanRightFirstShift?` now live in `MutLoanRight.lean` (§69b)** — moved
upstream so `Scratch/GlobalCoverage`'s `gatedAtClaimedEnd` marker can name the
view.  The theorems below reference the promoted definitions. -/

/-! # §5 — ⚠ monotonicity: the proposal never loses a shipped claim

Both branches in which the shipped view can answer `some` are reproduced
verbatim, so the two agree there **definitionally**.  The theorems below are
equations, not `isSome` implications. -/

/-- ✅ The `single` arm is unchanged. -/
theorem scan_single_eq {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    GenChain.asMutLoanRightFirstScan? (GenChain.single g)
      = GenChain.asMutLoanRightFirst? (GenChain.single g) := rfl

/-- ✅ …and so is the `cons` branch the shipped view answers `some` on. -/
theorem scan_cons_head_gate_eq {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b) (w)
    (hg : g.asMutLoanRightFirst? = some w) :
    GenChain.asMutLoanRightFirstScan? (GenChain.cons g t)
      = GenChain.asMutLoanRightFirst? (GenChain.cons g t) := by
  simp only [GenChain.asMutLoanRightFirstScan?,
    GenChain.asMutLoanRightFirst?, hg]

/-- ✅ **…and the only branch the proposal changes is one the shipped view
    answers `none` on.**  With the two above, the proposal is strictly
    monotone. -/
theorem scan_cons_head_not_gate {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hg : g.asMutLoanRightFirst? = none) :
    GenChain.asMutLoanRightFirst? (GenChain.cons g t) = none := by
  simp only [GenChain.asMutLoanRightFirst?, hg]

/-! # §6 — ⚠⚠ FIRE / DECLINE ON THE SAME TERM

House style: shipped declines, proposal fires, same chain, `rfl`. -/

/-- ⚠⚠ **THE PAIR.**  On the model's candidate the shipped view answers `none`
    and the proposal answers `some`. -/
theorem fire_decline_pair {b σ₁ σ₂ : Value} {α₁ α₂ : Option Lifetime}
    (hle : LftLe Γ α₂ α₁) (hin : SubtypeT D Δ Γ σ₂ σ₁)
    (hsub : SubtypeT D Δ (Γ.kill α₂) b σ₂) (hfrg : ForgettableT D Δ Γ true b) :
    (witness hle hin hsub hfrg).asMutLoanRightFirst? = none ∧
      (GenChain.asMutLoanRightFirstScan?
        (witness hle hin hsub hfrg)).isSome = true :=
  ⟨rfl, rfl⟩

/-- ✅ **…and it scans to arbitrary depth**, not just one.  Two comparisons
    before the gate. -/
theorem fires_at_depth_two {b σ₁ σ₂ σ₃ : Value} {α₁ α₂ α₃ : Option Lifetime}
    (hle : LftLe Γ α₂ α₁) (hin : SubtypeT D Δ Γ σ₂ σ₁)
    (hle' : LftLe Γ α₃ α₂) (hin' : SubtypeT D Δ Γ σ₃ σ₂)
    (hsub : SubtypeT D Δ (Γ.kill α₃) b σ₃) (hfrg : ForgettableT D Δ Γ true b) :
    (GenChain.asMutLoanRightFirstScan? (D := D) (Δ := Δ) (Γ := Γ)
      (p := .contravariant)
      (.cons (cmpElem hle hin)
        (.cons (cmpElem hle' hin')
          (.single (gateElem hsub hfrg))))).isSome = true := rfl

/-! # §7 — ⚠ the `F` half already scans, so the pair now matches

`composeMutLoanRightContra` consults **both** halves.  Its `F` half,
`GenChain.mutLoanRightForgetFront?`, gained its own scanning fallback in §78
(shipped).  When that landed I measured **0 / 146** newly claimed, because the
`GC` half was head-only and therefore the tighter constraint.  With this
proposal the two domains coincide:

| half | before §78 | after §78 | with this proposal |
|---|---|---|---|
| `F` (transport) | head only | **scans** | scans |
| `GC` (dispatch) | head only | head only | **scans** |
| intersection | head | head | **scans** |

The theorem below is the `F` half firing on the same witness, so both guards of
`composeMutLoanRightContra` are `some` on it. -/

/-- ✅ **The `F` half fires on the witness too** (shipped, §78). -/
theorem forget_half_fires {b σ₁ σ₂ : Value} {α₁ α₂ : Option Lifetime}
    (hle : LftLe Γ α₂ α₁) (hin : SubtypeT D Δ Γ σ₂ σ₁)
    (hsub : SubtypeT D Δ (Γ.kill α₂) b σ₂) (hfrg : ForgettableT D Δ Γ true b)
    (gc : FrozenGC D Δ) :
    (GenChain.mutLoanRightForgetFront? gc (witness hle hin hsub hfrg)).isSome
      = true := rfl

/-! # §8 — how to land it

⛔ Not landed here.  The swap-in is **one line** in
`composeMutLoanRightContra` (`ComposeArms.lean`): repoint

```lean
    match hmlr : GenChain.asMutLoanRightFirst? w.1 with
```

at `GenChain.asMutLoanRightFirstScan?`.  ⚠ It also needs
`GenChain.Reachable.mutLoanRightFront`'s `hv` to name the scanning view, since
`Reachable` quantifies over membership in the view — a **signature-preserving**
edit (same payload type), so no other constructor moves.

⚠ Two follow-ups the owner should expect, neither blocking:

* `Coverage.chain_asMutLoanRightFirst?_uses` `split`s on the view's definition
  and will need the extra branch.  The `NDS` obligation for the new child is
  discharged from lemmas that already exist — `allUses_append`,
  `chain_mono_allUses`, `castEnds_uses`, `mono_uses`, `asMutLoanB?_uses`, and
  `NDS.flip = trivial`.  I did this once in §75; it is ~15 lines.
* ⚠ The measure obligation is paid by **`comp₃` on all-`base` chains** and by
  **`comp₂`** when the head is a `subst` block over a loan declared type.  The
  strict disjunct is supplied **independently by each of the two summands**, so
  there is a full unit of slack: either could degrade to non-strict and the arm
  would still close.  No `+1` wrapper anywhere — `snoc_*` are exact equalities
  and `mono`/`castEnds`/`flip` are exactly measure-preserving.
-/

/-! # §8b — ⚠⚠ THE MEASURE OBLIGATION, as standalone auditable theorems

§4's `asMutLoanRightFirstScan?` proves the recursion's decrease *inline*, inside
its own payload: its return type carries
`Descends c'.measure c.measure ∧ c'.nodes.Subperm c.nodes`, and the `| none =>`
scanning arm discharges both (the `omega` block and the `snoc_nodes`/`Subperm`
block).  But a decrease buried in a `def`'s payload is not, by itself, the thing
`composeFuel` consumes, and it is not independently auditable.  This section
lifts it out.

The precedent is `composeLoanCancel` (`SubtypeTCompose.lean:1770`), the one other
handler that **scans** rather than reading an end.  It turns its view's
`Descends`/`Subperm` payload into the `MLt` its `rec` demands via exactly

```lean
    MLt.of_card_le_of_descends_normalised
      (Nat.le_trans (DerivSkel.card_le_card_of_subset v.2.2.subset)
        (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
      v.2.1 w.2.1
```

and `composeMutLoanRightContra` (`SubtypeTCompose.lean:1622`) — the very handler
this scanning view is meant to repoint — builds its `MLt` the *same* way, off the
front view's `Descends`/`Subperm`.  The two theorems below are that construction,
proved for the scanning view, with nothing named that its statement does not
say. -/

/-- ⚠ **The `MLt`-glue lemma, restated locally.**  Byte-identical body to
    `MLt.of_card_le_of_descends_normalised` (`SubtypeTCompose.lean:111`), copied
    here only so this scratch file need not import the `sorry`-bearing
    `SubtypeTCompose`.  Discards `comp₁` of the `Descends`/`MLe` it is handed and
    takes the card bound separately; one `omega`. -/
theorem mlt_of_card_le_of_descends_normalised
    {c₁ n₁ x dd dm y nd nm z gd gm : Nat} (hc1 : c₁ ≤ n₁)
    (hd : Descends (x, dd, dm) (y, nd, nm))
    (hn : MLe (y, nd, nm) (z, gd, gm)) :
    MLt (c₁, dd, dm) (n₁, gd, gm) := by
  simp only [Descends] at hd
  simp only [MLe] at hn
  simp only [MLt]
  omega

/-- ⚠ **The raw obligation.**  Whenever the scanning view fires on a chain `c`,
    the child chain it returns is `Descends`-below `c` **and** its node multiset
    is a `Subperm` of `c`'s — the two facts `MLt.of_card_le_of_descends_normalised`
    and `GenChain.comp₁_le_of_nodes_subperm` consume.  (Every inhabitant of the
    payload type carries this; the theorem exposes it as a first-class,
    `#print axioms`-checkable statement about the view's output.) -/
theorem scan_child_descends {p : Variance} {a b : Value}
    {c : GenChain D Δ Γ p a b} {v}
    (hv : GenChain.asMutLoanRightFirstScan? c = some v) :
    Descends v.2.2.2.2.1.measure c.measure ∧
      v.2.2.2.2.1.nodes.Subperm c.nodes :=
  v.2.2.2.2.2

/-- ⚠⚠ **THE MEASURE ARGUMENT.**  The exact `MLt` `composeFuel`'s `decreasing_by`
    consumes for the scanning contravariant arm.  Given the state `c` and its
    normalisation `w : Normalised c`, when the scanning view fires on the
    normalised chain `w.1` the recursive call's triple
    `(c'.comp₁, c'.decl, c'.mass)` is `MLt`-below the state's own
    `(c.comp₁, c.decl, c.mass)`.

    Built identically to `composeLoanCancel`'s and `composeMutLoanRightContra`'s
    inline discharge: the `card` bound comes from the view's `Subperm` composed
    (`Nat.le_trans`) with normalisation's `Subperm` through
    `GenChain.comp₁_le_of_nodes_subperm`; the `comp₂`/`comp₃` strictness comes
    from the view's `Descends` composed with normalisation's `MLe` (`w.2.1`).
    No `+1` wrapper, no fresh measure component — the scan is measure-flat except
    for the descent the gate element pays. -/
theorem scan_recursion_mlt {p : Variance} {a b : Value}
    {c : GenChain D Δ Γ p a b} (w : Normalised c) {v}
    (hv : GenChain.asMutLoanRightFirstScan? w.1 = some v) :
    MLt (v.2.2.2.2.1.comp₁, v.2.2.2.2.1.decl, v.2.2.2.2.1.mass)
        (c.comp₁, c.decl, c.mass) :=
  mlt_of_card_le_of_descends_normalised
    (Nat.le_trans (m := (w.1).comp₁)
      (DerivSkel.card_le_card_of_subset v.2.2.2.2.2.2.subset)
      (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
    v.2.2.2.2.2.1 w.2.1

/-! # §8c — ⚠⚠ THE NDS CONSUMER, extended to the scanning view

The lesson the assembly taught: a proved theorem is worth nothing if its
*consumer* cannot apply it.  The scan view has one consumer that does **not**
survive type-identity: `chain_asMutLoanRightFirst?_uses` (`NoDeclSub.lean:1154`)
`split`s on the view's definition and closes the head-declines branch with
`absurd hv (by simp)` — sound only because the shipped `| none =>` arm *is*
`none`.  The scan view's `| none =>` arm scans, so that branch can be `some` and
the shipped proof **breaks**.  This section supplies the extended proof: same
statement (`AllUses NDS` transports to the child), new scanning arm discharged
from the ingredients ContraScan §8 named — `allUses_append`, `chain_mono_allUses`,
`castEnds_uses`, `mono_uses`, `asMutLoanB?_uses`, and `NDS.flip = trivial`. -/

/-- ⚠⚠ **The NDS coverage obligation the swap-in actually needs.**  Whenever the
    scanning view fires, the child chain it returns keeps `AllUses NDS`.  Proved
    by the same recursion the view performs; the `snoc`-shaped scanning child is
    handled by `allUses_append` over the reversed tail child and the flipped,
    monotoned, cast head content. -/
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
          exact NoDeclSub.asMutLoanRightFirst?_uses g hd u (Option.mem_def.mpr hu)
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
                  refine NoDeclSub.allUses_append _ _ ?_ ?_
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
          exact NoDeclSub.reverseAux_allUses _ _ (chain_mono_allUses _ t hd.2)
            (NoDeclSub.asMutLoanRightFirst?_uses g hd.1 u (Option.mem_def.mpr hu))

/-! # §9 — axiom audit, in file -/

#print axioms ContraScan.cmpElem
#print axioms ContraScan.gateElem
#print axioms ContraScan.witness
#print axioms ContraScan.cmp_left_is_v₁
#print axioms ContraScan.gate_left_is_v₁
#print axioms ContraScan.shipped_head_declines
#print axioms ContraScan.shipped_declines
#print axioms BorrowCheck.BC.Gen.mutLoanRightFirstShift?
#print axioms BorrowCheck.BC.GenChain.asMutLoanRightFirstScan?
#print axioms ContraScan.scan_single_eq
#print axioms ContraScan.scan_cons_head_gate_eq
#print axioms ContraScan.scan_cons_head_not_gate
#print axioms ContraScan.fire_decline_pair
#print axioms ContraScan.fires_at_depth_two
#print axioms ContraScan.mlt_of_card_le_of_descends_normalised
#print axioms ContraScan.scan_child_descends
#print axioms ContraScan.scan_recursion_mlt
#print axioms ContraScan.chain_asMutLoanRightFirstScan?_uses
#print axioms ContraScan.forget_half_fires

end ContraScan
end BorrowCheck.BC
