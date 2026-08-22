/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ContraScan —
  **PROPOSAL: a SCANNING contravariant `Subtype-MutableLoan-Right` arm.**

  ⛔ **Proposal only.**  Nothing shipped is edited.  The proposed view is a *new*
  declaration, `GenChain.asMutLoanRightFirstScan?`, with the **same return type**
  as the shipped `GenChain.asMutLoanRightFirst?`, so it can be swapped in by
  repointing `composeMutLoanRightContra`'s guard and nothing else.

  ## Answer to the design question: **SCAN, not mirror.**

  Not a preference — four facts, all machine-checked, three of them already in
  the tree (`Scratch/ReverseSubsumptionCheck.lean`, merged §76):

  1. ⛔⛔ **The mirror is "head-only in disguise" — in fact it is
     *all-views-decline* in disguise.**  `reverse_witness_all_views_none` (§76)
     reverses **this exact witness** and finds **all six** views answer `none`,
     `asMutLoanRight?` among them.  Reason: `GenChain.reverse (cons g t)` is
     `reverseAux t (.single g.flip)`, so **every element of the reversed chain
     is a `Gen.flip`**, and every base-only element view ends
     `| flip _ => exact none`.  The tail `mutLoanRight` *does* become the head —
     wrapped in a `flip` that no view reads.
  2. The mirror therefore needs a **flip-push between reverse and dispatch**.
     `Normalised` does demand `FlipFree`, so the push exists — but that turns a
     coverage question into an **ordering requirement**: `composeFuel` must
     normalise `c.reverse`, **not** `c`.  Unstated anywhere.
  3. ⚠⚠ **Reversal is EXACTLY measure-flat.**  `GenChain.reverse_measure_flat`
     and `reverse_comp₁_flat` (§76, merged into `MutLoanRight.lean`): all three
     components **equal**, nodes only permuted.  So a reversing step **cannot be
     ordered by `MLt`** and needs a fourth (polarity-rank) measure component.
  4. And that rank **cannot be shown to fall monotonically**:
     `mutBorrowPromise`'s child sits at `p.reverse` (`Step/Loans.lean:1452`) and
     `adtArg`'s at `p.compose (tyVarVariance j)` (`Step/Adt.lean:1495`) — both
     *raise* it at a covariant parent.  It must be the **last** lex component,
     with a per-constructor obligation across every `Reachable` constructor.

  Against that, the scan costs: **one `cons` arm**, plus `GenChain.snoc` and its
  four exact lemmas — which are **already shipped** (`MutLoanRight.lean:431–471`,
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

namespace BorrowCheck.BC
namespace ContraScan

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

/-- **Re-applying the rule at the chain's own left end.**  `some` at
    `contravariant` only.  Returns the context weakening supplied by
    `Ctx.Le.kill_le` together with the builder. -/
noncomputable def Gen.mutLoanRightFirstShift? {p : Variance} {a : Value}
    (α β : Option Lifetime) (σ : Value) (ha : a = .mutLoan α σ)
    (hlc : LftComp Γ p.reverse α β) :
    Option (PLift (Ctx.Le (Γ.kill β) (Γ.kill α)) ×'
      ({x : Value} → SubtypeVT D Δ (Γ.kill α) p.reverse x σ →
        ForgettableT D Δ Γ true x → SubtypeVT D Δ Γ p a x)) := by
  cases p with
  | covariant => exact none
  | contravariant =>
      exact some ⟨⟨Ctx.Le.kill_le (show LftLe Γ β α from hlc)⟩, fun {_} hx hfx =>
        (SubtypeVT.castEnds ha.symm rfl
          (.contravariant (.mutLoanRight rfl rfl hx.out_cov hfx))).1⟩
  | invariant => exact none

/-- ⚠⚠ **THE PROPOSAL.**  `GenChain.asMutLoanRightFirst?` extended from
    HEAD-ONLY to SCANNING.  Identical return type; identical behaviour wherever
    the shipped view answers `some` (§5). -/
noncomputable def GenChain.asMutLoanRightFirstScan? {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ (Γ.kill α) p.reverse x τ' →
        ForgettableT D Δ Γ true x → SubtypeVT D Δ Γ p a x) ×'
      PLift (a = .mutLoan α τ') ×'
      { c' : GenChain D Δ (Γ.kill α) p.reverse b τ' //
        Descends c'.measure c.measure ∧ c'.nodes.Subperm c.nodes })
  | _, _, .single g =>
      match g.asMutLoanRightFirst? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, .single w.2.2.2.2.2.1,
            w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.subperm⟩
  | _, _, .cons g t =>
      match g.asMutLoanRightFirst? with
      | none =>
          -- ⚠⚠ THE NEW ARM: the gate is deeper in the chain.
          match g.asMutLoanB?, GenChain.asMutLoanRightFirstScan? t with
          | some wg, some wt => by
              have hmid : Value.mutLoan wg.2.2.1 wg.2.2.2.1
                  = Value.mutLoan wt.1 wt.2.1 :=
                wg.2.2.2.2.2.1.down.symm.trans wt.2.2.2.1.down
              have hα : wg.2.2.1 = wt.1 := by injection hmid
              have hτ : wg.2.2.2.1 = wt.2.1 := by injection hmid
              exact match Gen.mutLoanRightFirstShift? (D := D) (Δ := Δ) (Γ := Γ)
                  (p := p) (a := _) wg.1 wt.1 wg.2.1 wg.2.2.2.2.1.down
                  (by rw [← hα]; exact wg.2.2.2.2.2.2.1.down) with
                | none => none
                | some hs =>
                    some ⟨wg.1, wg.2.1, hs.2, wg.2.2.2.2.1,
                      GenChain.snoc (wt.2.2.2.2.1.mono hs.1.down)
                        (Gen.castEnds hτ rfl
                          ((wg.2.2.2.2.2.2.2.1.flip).mono
                            (Ctx.Le.kill_self Γ wg.1))).1,
                      by
                        have hdt := wt.2.2.2.2.2.1
                        have hdg := wg.2.2.2.2.2.2.2.2.1
                        simp only [Descends, GenChain.measure, Gen.measure,
                          GenChain.snoc_npromoAt, GenChain.snoc_decl,
                          GenChain.snoc_mass, GenChain.npromoAt_mono,
                          GenChain.decl_mono, GenChain.mass_mono,
                          GenChain.npromoAt, GenChain.decl, GenChain.mass,
                          (Gen.castEnds hτ rfl
                            ((wg.2.2.2.2.2.2.2.1.flip).mono
                              (Ctx.Le.kill_self Γ wg.1))).2.2.2.2.1,
                          (Gen.castEnds hτ rfl
                            ((wg.2.2.2.2.2.2.2.1.flip).mono
                              (Ctx.Le.kill_self Γ wg.1))).2.2.2.2.2.1,
                          (Gen.castEnds hτ rfl
                            ((wg.2.2.2.2.2.2.2.1.flip).mono
                              (Ctx.Le.kill_self Γ wg.1))).2.2.2.2.2.2,
                          Gen.npromoAt_mono, Gen.declSize_mono, Gen.mass_mono,
                          Gen.npromoAt, Gen.declSize, Gen.mass] at hdt hdg ⊢
                        omega,
                      by
                        rw [GenChain.snoc_nodes]
                        simp only [GenChain.nodes, GenChain.nodes_mono,
                          (Gen.castEnds hτ rfl
                            ((wg.2.2.2.2.2.2.2.1.flip).mono
                              (Ctx.Le.kill_self Γ wg.1))).2.2.2.1,
                          Gen.nodes_mono, Gen.nodes]
                        exact List.Subperm.trans
                          (List.Subperm.append wt.2.2.2.2.2.2
                            wg.2.2.2.2.2.2.2.2.2.subperm)
                          List.perm_append_comm.subperm⟩
          | _, _ => none
      | some w => by
          refine some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1,
            GenChain.reverseAux (t.mono (Ctx.Le.kill_self Γ w.1))
              (.single w.2.2.2.2.2.1), ?_, ?_⟩
          · have hd := w.2.2.2.2.2.2.1
            simp only [Descends, GenChain.measure,
              Gen.measure, GenChain.reverseAux_npromoAt, GenChain.reverseAux_decl,
              GenChain.reverseAux_mass, GenChain.npromoAt_mono,
              GenChain.decl_mono, GenChain.mass_mono, GenChain.npromoAt,
              GenChain.decl, GenChain.mass] at hd ⊢
            omega
          · refine List.Subperm.trans
              (GenChain.reverseAux_nodes_perm
                (t.mono (Ctx.Le.kill_self Γ w.1)) _).subperm ?_
            simp only [GenChain.nodes, GenChain.nodes_mono]
            refine List.Subperm.trans
              (List.Subperm.append (List.Subperm.refl _)
                (w.2.2.2.2.2.2.2.subperm)) ?_
            exact List.perm_append_comm.subperm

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

/-! # §9 — axiom audit, in file -/

#print axioms ContraScan.cmpElem
#print axioms ContraScan.gateElem
#print axioms ContraScan.witness
#print axioms ContraScan.cmp_left_is_v₁
#print axioms ContraScan.gate_left_is_v₁
#print axioms ContraScan.shipped_head_declines
#print axioms ContraScan.shipped_declines
#print axioms ContraScan.Gen.mutLoanRightFirstShift?
#print axioms ContraScan.GenChain.asMutLoanRightFirstScan?
#print axioms ContraScan.scan_single_eq
#print axioms ContraScan.scan_cons_head_gate_eq
#print axioms ContraScan.scan_cons_head_not_gate
#print axioms ContraScan.fire_decline_pair
#print axioms ContraScan.fires_at_depth_two
#print axioms ContraScan.forget_half_fires

end ContraScan
end BorrowCheck.BC
