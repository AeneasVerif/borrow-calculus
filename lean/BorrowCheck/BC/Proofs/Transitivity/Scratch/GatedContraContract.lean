import BorrowCheck.BC.Proofs.Transitivity.Scratch.GatedShrBlockDecline

/-!
  Scratch.GatedContraContract — **laneH1's UNREGISTERED WORKING MODULE (2).**

  ⛔ `GatedEndpoints`, `GatedReduce`, `GatedBorrowRow`, `GatedWire` and
  `GatedShrBlockDecline` are registered and **FROZEN**.  New work lives here.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ **No main-tree file edited.**

  ## What this is

  §18 of `reports/report-laneH1-hgated.md` specifies the missing
  **order**-axis row of the contraction family.  This module **builds and proves
  its shared half** — the cell `contravariant, [block, gate], SHARED` — the one
  `GatedShrBlockDecline.gateResidual_false` proves is a residue today.

  ⭐ It is built here, off the main tree, so that landing it in
  `Step/BlockCancel.lean` becomes a **verified copy** rather than an edit made
  under a write-hold.

  ⛔ **Scope, restated so this file cannot be misread** (§18.4): this closes the
  **order** axis for the **shared** kind only.
  * the **mutable** kind is gated on PREREQUISITE M — `Gen.asMutBorrowF?` routes
    to `Gen.asMutBorrow?`, which is `none` on every `.subst`, and there is no
    `Gen.asMutBorrowBlk?` in the main tree at all;
  * the **invariant** cells are a *symmetric* hole and are **not** reachable by
    any order-or-kind generalisation — that is a separate polarity-axis change
    at `SubtypeVT.pairContract?`.
-/

namespace BorrowCheck.BC
namespace GatedContraContract

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- ⭐⭐ **THE MISSING ROW: the contravariant `[block, gate]` shared contraction.**

    Exact mirror of `Gen.contractShrBlk?` (`Step/BlockCancel.lean`) with the
    three axis parameters instantiated at *the other* order:

    | axis | `Gen.contractShrBlk?` | here |
    |---|---|---|
    | block side | **right** (`dite (0 < h.declSize)`) | **left** (`dite (0 < g.declSize)`) |
    | gate polarity | `.covariant` | **`.contravariant`** |
    | borrow kind | shared | shared (unchanged) |

    ⭐ The `LftDead` step is **strictly cheaper than the covariant original**:
    `LftComp` is *definitionally* `LftLe` at contravariant
    (`BC/Subtyping.lean`), which is exactly what `LftDead.leDead` consumes, so
    no `LftComp.of_le` detour is needed
    (`GatedShrBlockDecline.lftDead_transfer_contra`).

    ⛔ The `∀ S : GenKinds, r.elem.Uses S` field is **kept deliberately**: it is
    the entire soundness argument for `GenChain.Reachable.loanCancelBlk`
    (`chain_asLoanCancelBlk?_uses`), and it survives here for the same reason it
    does there — the contraction's output is a `Gen.base`. -/
noncomputable def contractShrBlkContra? {p : Variance} {a m b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) :
    Option { r : PairContract D Δ Γ p a b g.measure h.measure
        g.nodes h.nodes // ∀ S : GenKinds, r.elem.Uses S } := by
  -- ⚠ the **left** element must be the block: that is what makes `comp₂` strict
  refine dite (0 < g.declSize) (fun hpos => ?_) (fun _ => none)
  -- the block's shared-borrow shape, through one `Gen.flip` if present
  refine Option.bind g.asShrBorrowF? (fun w => ?_)
  cases h with
  | base hh =>
      cases hh with
      | contravariant hht =>
          cases hht with
          | shrBorrowDeadRight hvm hd hf hc =>
              -- the gate's middle shape and the block's must agree
              have heq := w.2.2.2.2.2.1.down.symm.trans hvm
              injection heq with hα hτ
              subst hα; subst hτ
              refine some ⟨⟨.base (.contravariant
                (.shrBorrowDeadRight w.2.2.2.2.1.down ?_ hf ?_)), ?_, ?_⟩, ?_⟩
              · -- ⭐ LftDead transfers along the block's own `LftComp`, on the nose
                exact GatedShrBlockDecline.lftDead_transfer_contra hd
                  w.2.2.2.2.2.2.1.down
              · have hwm : m.WellFormed D Δ :=
                  (Subtype.wellFormed_iff hD g.denote.out_contra.toProp).mpr hwa
                have hcm : Compat D m a :=
                  Subtype.toCompat hD g.denote.out_contra.toProp hwm
                rw [w.2.2.2.2.2.1.down] at hcm
                exact w.2.2.2.2.1.down ▸ Compat.trans hc hcm
              · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass,
                  Descends, SubtypeVT.npromo, SubtypeVT.size, SubtypeT.npromo,
                  SubtypeT.size]
                exact ⟨Nat.le_add_left _ _, Nat.le_add_left _ _,
                  Nat.le_add_left _ _, Or.inl (by omega)⟩
              · simp only [Gen.nodes, SubtypeVT.nodes_contravariant,
                  SubtypeT.nodes, SubtypeT.skel,
                  DerivSkel.nodes_ordinary .shrBorrowDeadRight rfl,
                  List.map_cons, List.map_nil, List.flatten_cons,
                  List.flatten_nil, List.append_nil]
                exact (List.Sublist.refl _).trans (List.sublist_append_right _ _)
              · intro S
                simp only [Gen.Uses]
          | _ => exact none
      | covariant _ => exact none
      | invariant _ _ => exact none

  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-! ## §2a — ⭐ **IT FIRES.**  (laneShr: §19.2 of the laneH1 report, CLOSED.)

laneH1 left "the row fires on the residue pair" **UNPROVED**, having attempted it
twice on the *concrete* witness and once over bare variables.  ⭐ The route it
missed is already in the tree for the **covariant** original:
`Hole11Fuse.contractShrBlk?_isSome_gate` proves exactly the mirror statement, and
its device is to **destructure the block reader's payload with `obtain` first**,
so that every component (`β`, `τ_b`) is a *free local* rather than a projection
of `w` — which is precisely why laneH1's `subst` "failed the other way".

⛔ Note what this does **not** do: it never reduces the definition on a closed
term.  The `Tw.lftArg`/`List.findIdx?` obstruction laneH1 hit is irrelevant here
because the gate is matched **syntactically**, over variables. -/

/-- ⭐⭐ **THE FIRING LEMMA — the contravariant `[block, gate]` row FIRES.**

    Exact mirror of `Hole11Fuse.contractShrBlk?_isSome_gate` at the other order:
    there the gate is `g` and the block is `h`; here the **block is `g`** and the
    **gate is `h`**, and the gate is matched at `.contravariant`.

    As in the covariant original the block is **abstract** — read only through
    `Gen.asShrBorrowF?.isSome`, so `subst`, `declSub` and one `flip` all qualify;
    no per-shape casing. -/
theorem contractShrBlkContra?_isSome_gate {a m b : Value}
    {α : Option Lifetime} {τ_p : Value}
    (hvm : m = .shrBorrow α τ_p) (hd : LftDead Γ α)
    (hf : ForgettableT D Δ Γ false b) (hc : Compat D b (.shrBorrow α τ_p))
    (head : Gen D Δ Γ .contravariant a m) (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hpos : 0 < head.declSize)
    (hbf : head.asShrBorrowF?.isSome = true) :
    (contractShrBlkContra? hD hwa head
      (Gen.base (Γ := Γ) (p := .contravariant)
        (SubtypeVT.contravariant
          (SubtypeT.shrBorrowDeadRight (v₀ := b) hvm hd hf hc)))).isSome
      = true := by
  simp only [contractShrBlkContra?]
  rw [dif_pos hpos]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hbf
  obtain ⟨α', τ_a, β, τ_b, ha', ⟨hm⟩, hlc, hss⟩ := v
  rw [hv]
  simp only [Option.bind_some]
  subst hvm
  injection hm with hαe hτe
  subst hαe; subst hτe
  rfl

/-! ## §2b — ⭐⭐ **AND IT FIRES ON THE RESIDUE WITNESS ITSELF.**

laneH1's `GatedShrBlockDecline.gateResidual_false` refutes `Hgated` on the
*inhabited* pair `⟨blockW, gateW⟩`.  ⭐ **That is exactly the pair this row was
built for**, so the honest completeness claim is not "the row fires on some pair"
but "the row fires on **the** pair the refutation is built from".  Both side
conditions are `rfl`; the gate's shape is `gateW`'s *definition*. -/

open GatedShrBlockDecline

theorem blockW_declSize_pos (hD : D.WellFormed) :
    0 < (blockW (D := D) (Δ := Δ) (Γ := Γ) hD).declSize := by
  simp [blockW, Gen.declSize, σw]

theorem blockW_asShrBorrowF (hD : D.WellFormed) :
    (blockW (D := D) (Δ := Δ) (Γ := Γ) hD).asShrBorrowF?.isSome = true := rfl

/-- ⭐⭐ **THE CELL IS CLOSED.**  The contravariant `[block, gate]` shared
    contraction fires on the very pair `GatedShrBlockDecline.gateResidual_false`
    uses to prove the *current* tree incomplete.

    ⇒ that witness is now an **obituary**, not a refutation of the repair. -/
theorem contractShrBlkContra?_isSome_W (hD : D.WellFormed) :
    (contractShrBlkContra? (Δ := Δ) (Γ := Γ) hD aw_wellFormed
      (blockW hD) gateW).isSome = true :=
  contractShrBlkContra?_isSome_gate substDecl_σw LftDead.empty
    (ForgettableT.shrBorrow substDecl_σw)
    (by rw [substDecl_σw]; exact Compat.refl' aw)
    (blockW hD) hD aw_wellFormed (blockW_declSize_pos hD) (blockW_asShrBorrowF hD)

/-! ## §2c — ⭐⭐ **STRICT WIDENING ON THE RESIDUE PAIR — AND NOT ONE TERM REDUCED.**

⛔ *A stuck term is not a verdict.*  So the fact that the **shipped**
`Gen.pairContractBlk?` declines this pair is **not** established by trying to
reduce it (laneH1's two failed attempts); it is established by **refuting its
proposition**, through laneH1's own `ceChain_viewFires_false`:

* if the shipped view fired on `⟨blockW, gateW⟩` then `asLoanCancelBlk?` would
  fire on the chain (`GatedBorrowRow.loanCancelBlk_cons`), hence `ViewFires`
  disjunct **14** would hold (`GatedBorrowRow.viewFires_of_loanCancelBlk`);
* `ceChain_viewFires_false` says it does not.

⇒ `pairContractBlk?_none_W`, ⭐ **by contraposition, on an inhabited chain.**
Set beside `pairContractBlk2?_isSome_W` (§3), that is a machine-checked
**strict** widening: `none` before, `some` after, on the residue cell itself. -/

theorem viewFires_W_of_pairContractBlk? (hD : D.WellFormed) (ctor : Nat)
    (hp : ((blockW (D := D) (Δ := Δ) (Γ := Γ) hD).pairContractBlk?
      gateW).isSome = true) :
    (GenChain.cons (blockW (D := D) (Δ := Δ) (Γ := Γ) hD)
      (GenChain.single gateW)).ViewFires (noRefl_W hD) hD ctor :=
  GatedBorrowRow.viewFires_of_loanCancelBlk _ (noRefl_W hD) hD ctor
    (GatedBorrowRow.loanCancelBlk_cons _ (GenChain.single gateW) hp)

/-- ⭐ **The shipped view really does decline the residue pair** — by refuting
    the proposition, never by reducing the `dite`. -/
theorem pairContractBlk?_none_W (hD : D.WellFormed) :
    (blockW (D := D) (Δ := Δ) (Γ := Γ) hD).pairContractBlk? gateW = none := by
  cases hc : (blockW (D := D) (Δ := Δ) (Γ := Γ) hD).pairContractBlk? gateW with
  | none => rfl
  | some r =>
      exact absurd (viewFires_W_of_pairContractBlk? hD 0 (by rw [hc]; rfl))
        (ceChain_viewFires_false hD 0)

/-! ## §2 — ⚠ laneH1's OPEN ITEM, AND HOW laneShr CLOSED IT

⛔⛔ **SUPERSEDED (laneShr).**  laneH1 left the paragraph below standing as
"the row fires on the residue pair is UNPROVED".  ⭐ **It is now PROVED** —
`contractShrBlkContra?_isSome_gate` (§2a), `contractShrBlkContra?_isSome_W`
(§2b) and `pairContractBlk?_none_W` ✕ `pairContractBlk2?_isSome_W` (§2c/§3).
The historical diagnosis is kept verbatim because **its conclusion was wrong in
a way worth recording**: laneH1 concluded the obstruction was intrinsic to the
definition and proposed rewriting `Gen.contractShrBlk?` itself.  ⭐ **No such
rewrite was needed.**  The covariant original's own firing lemma
(`Hole11Fuse.contractShrBlk?_isSome_gate`) was already in the tree and already
solved it — by `obtain`-destructuring the block payload *before* `subst`, so
`β`/`τ_b` are free locals rather than projections of `w`.
⭐ **A sixth sighting of "grep the name you are about to declare, not just the
area": the fix for laneH1's blocker was one `grep` away.**

─── laneH1's original text, retained ───

⛔ **The "it fires on the residue pair" lemma is NOT proved.**  I attempted it
twice and removed both attempts rather than leave them.

* On the concrete witness (`GatedShrBlockDecline.blockW`/`gateW`) it does not
  reduce — ⛔ **not for a semantic reason**: `Tw.lftArg [] ⟨"w"⟩` goes through
  `List.findIdx?` with a `String`-equality predicate, which does not whnf, so
  the `injection`/`subst` inside the definition (**copied verbatim from
  `Gen.contractShrBlk?`, which has the same shape**) leaves a stuck
  `Value.noConfusion`.  ⭐ *A stuck term is not a verdict* — the supervisor's own
  rule, catching me a second time.
* Stated over variables, `subst` fails the other way: after `subst hvm` the
  block payload `w`'s **type** mentions `α`, so neither orientation of the
  middle-shape equation can be eliminated.

⚠⚠ **AND THE FIRST ATTEMPT LEFT A `sorryAx`.**  The failed `subst` was recorded
by Lean as an axiom, **not** as an error — `contractShrBlkContra?_isSome`
audited as `[propext, sorryAx, Classical.choice, Quot.sound]` while the build
reported the failure only as a tactic error on a *different* line.  ⭐ **My own
per-declaration audit caught it; a top-line "Build completed" would not have.**
That is the fleet standard doing its job on the lane that proposed it.

⇒ ⭐ **Status, stated to the standard I adopted in §11: the row is BUILT and
type-checks (which discharges its `Descends` and `nodes` obligations); that it
FIRES on the residue pair is UNPROVED.**  The cheapest next step is to restate
the middle-shape agreement with `Value.shrBorrow_inj2` and `▸` instead of
`injection`+`subst` — ⭐ **a change that would improve `Gen.contractShrBlk?`
itself, since the reduction obstruction is inherited from it.**

─── laneShr's verdict on that plan ───

⛔ **The proposed `shrBorrow_inj2`+`▸` rewrite of `Gen.contractShrBlk?` is NOT
required and should NOT be scheduled.**  The definition is fine as written; only
the *proof strategy* was wrong.  ⭐ That matters for the landing: it keeps the
edit **purely additive**, so the 156 downstream declarations that reduce
`Gen.contractShrBlk?` are untouched. -/

/-! ## §3 — the proposed drop-in, verified additively

⭐ `Gen.pairContractBlk?` (`Step/BlockCancel.lean`) currently reads

```lean
match g.pairContract? h with
| some r => some r
| none => dite (D.WellFormed ∧ a.WellFormed D Δ)
            (fun hw => (Gen.contractShrBlk? hw.1 hw.2 g h).map (·.1)) (fun _ => none)
```

The landing edit is **one alternative**: try `contractShrBlkContra?` when
`contractShrBlk?` declines.  Modelled here so the main-tree change is a verified
copy rather than an edit made blind. -/

/-- The proposed widened `Gen.pairContractBlk?`. -/
noncomputable def pairContractBlk2? {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) :
    Option (PairContract D Δ Γ p a b g.measure h.measure g.nodes h.nodes) :=
  match g.pairContractBlk? h with
  | some r => some r
  | none =>
      @dite _ (D.WellFormed ∧ a.WellFormed D Δ) (Classical.propDecidable _)
        (fun hw => (contractShrBlkContra? hw.1 hw.2 g h).map (·.1))
        (fun _ => none)

/-- ✅ **Never weaker than the shipped view** — the same guarantee
    `Gen.pairContractBlk?_isSome_of_pairContract?` gives one level down, so the
    landing is additive by construction. -/
theorem pairContractBlk2?_isSome_of_pairContractBlk? {p : Variance}
    {a m b : Value} (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hgh : (g.pairContractBlk? h).isSome = true) :
    (pairContractBlk2? g h).isSome = true := by
  simp only [pairContractBlk2?]
  cases hc : g.pairContractBlk? h with
  | none => rw [hc] at hgh; exact absurd hgh (by simp)
  | some r => rfl

/-- …and therefore the proposed widened view fires on it too. -/
theorem pairContractBlk2?_isSome_W (hD : D.WellFormed) :
    (pairContractBlk2? (Δ := Δ) (Γ := Γ) (blockW hD) gateW).isSome = true := by
  simp only [pairContractBlk2?]
  cases hc : (blockW (D := D) (Δ := Δ) (Γ := Γ) hD).pairContractBlk? gateW with
  | some r => rfl
  | none =>
      rw [dif_pos (And.intro hD (aw_wellFormed (D := D) (Δ := Δ)))]
      have := contractShrBlkContra?_isSome_W (D := D) (Δ := Δ) (Γ := Γ) hD
      cases hcc : contractShrBlkContra? (Δ := Δ) (Γ := Γ) hD aw_wellFormed
          (blockW hD) gateW with
      | none => rw [hcc] at this; exact absurd this (by simp)
      | some r => rfl

/-- ⭐⭐⭐ **THE RESIDUE CELL `con [block, gate] ShrB`, CLOSED — in one statement.**

    `none` before the landing, `some` after, on the *inhabited* pair that
    `GatedShrBlockDecline.gateResidual_false` is built from.

    ⛔ This is the claim acceptance-criterion 5 should be checked against, and it
    is the **only** cell laneShr claims. -/
theorem widening_strict_W (hD : D.WellFormed) :
    (blockW (D := D) (Δ := Δ) (Γ := Γ) hD).pairContractBlk? gateW = none
      ∧ (pairContractBlk2? (Δ := Δ) (Γ := Γ) (blockW hD) gateW).isSome = true :=
  ⟨pairContractBlk?_none_W hD, pairContractBlk2?_isSome_W hD⟩

/-- ⭐ **And what the landing buys at the chain level.**  The hypothesis is
    exactly what the landing edit makes true *definitionally* (`pairContractBlk?`
    gains `pairContractBlk2?`'s extra alternative), so after the edit
    `GatedShrBlockDecline.ceChain_viewFires_false` becomes **unprovable** — which
    is the obituary, not a counter-argument. -/
theorem viewFires_W_after_landing (hD : D.WellFormed) (ctor : Nat)
    (hland : ((blockW (D := D) (Δ := Δ) (Γ := Γ) hD).pairContractBlk? gateW).isSome
      = (pairContractBlk2? (Δ := Δ) (Γ := Γ) (blockW hD) gateW).isSome) :
    (GenChain.cons (blockW (D := D) (Δ := Δ) (Γ := Γ) hD)
      (GenChain.single gateW)).ViewFires (noRefl_W hD) hD ctor :=
  viewFires_W_of_pairContractBlk? hD ctor
    (hland.trans (pairContractBlk2?_isSome_W hD))

/-! ## §4 — ⛔⛔ **RULE 63: THE BLAST RADIUS, ENUMERATED BY IDIOM — AND ONE
    UNBUDGETED CASUALTY IN THE MAIN TREE.**

laneShr's idiom sweep of `Gen.pairContractBlk?` (112 name mentions, but only
**21 decline-asserting sites**) found that almost every decline routes through
**one** main-tree lemma, `Gen.pairContractBlk?_eq_none_of_noShrBorrow`
(`Step/BlockCancel.lean`), whose shared-borrow hypothesis is about the **RIGHT**
element:

```lean
(hpc : g.pairContract? h = none) (hs : h.asShrBorrowF? = none) →
  g.pairContractBlk? h = none
```

⛔ **This row keys on the LEFT element**, so that hypothesis no longer implies
the conclusion.  ⚠ It is in neither GROUP 1 nor GROUP 2 of the landing
protocol — it is an **unbudgeted** casualty, and it must be arbitrated.

⭐ Below: the casualty is *proved*, and the *repair* is supplied, so the
arbitration has a fix in hand rather than a question. -/

/-- The gate is invisible to the shared-borrow **block** reader: it is a
    forget-gate rule, not the structural congruence.  (⚠ RULE 39: read off the
    view's own `none`-branch, not its name.) -/
theorem gateW_asShrBorrowF_none :
    (gateW (D := D) (Δ := Δ) (Γ := Γ)).asShrBorrowF? = none := rfl

/-- ⛔⛔ **`Gen.pairContractBlk?_eq_none_of_noShrBorrow` DOES NOT SURVIVE THE
    LANDING.**  Its two hypotheses both hold on `⟨blockW, gateW⟩` — and the
    widened view fires there anyway.

    ⭐ Note this is proved **without** landing anything: `pairContractBlk2?` is
    the landed definition, modelled. -/
theorem eq_none_of_noShrBorrow_dies (hD : D.WellFormed) :
    ¬ (∀ {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
        (h : Gen D Δ Γ p m b), g.pairContract? h = none →
        h.asShrBorrowF? = none → pairContractBlk2? g h = none) := by
  intro hall
  have hn := hall (blockW (D := D) (Δ := Δ) (Γ := Γ) hD) gateW
    (pairContract_none_of_block hD aw_wellFormed _ _
      (blockW_asShrBorrowB hD) (blockW_asShrBorrow hD))
    gateW_asShrBorrowF_none
  have hs := pairContractBlk2?_isSome_W (D := D) (Δ := Δ) (Γ := Γ) hD
  rw [hn] at hs
  exact absurd hs (by simp)

/-! ### §4.1 ⭐ THE REPAIR — one extra hypothesis, symmetric to the existing one -/

/-- The contravariant row's mirror of
    `Gen.contractShrBlk?_eq_none_of_noShrBorrow`: it binds the **left**
    element's reader, so that is the side its decline fact must name. -/
theorem contractShrBlkContra?_eq_none_of_noShrBorrow {p : Variance}
    {a m b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hs : g.asShrBorrowF? = none) :
    contractShrBlkContra? hD hwa g h = none := by
  simp only [contractShrBlkContra?]
  split
  · rw [hs]; rfl
  · rfl

/-- ⭐⭐ **THE REPAIRED DECLINE LEMMA.**  Identical to the shipped
    `Gen.pairContractBlk?_eq_none_of_noShrBorrow` plus the **symmetric**
    hypothesis on the left element.

    ⇒ the 21 decline sites are repaired by supplying one more `= none`, which is
    the *same* fact they already supply for the other side — no restructuring,
    and no `Reachable` or caller-signature change. -/
theorem pairContractBlk2?_eq_none_of_noShrBorrow {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hpc : g.pairContract? h = none)
    (hsR : h.asShrBorrowF? = none) (hsL : g.asShrBorrowF? = none) :
    pairContractBlk2? g h = none := by
  simp only [pairContractBlk2?,
    Gen.pairContractBlk?_eq_none_of_noShrBorrow g h hpc hsR]
  split
  · next hw =>
      rw [contractShrBlkContra?_eq_none_of_noShrBorrow hw.1 hw.2 g h hsL]; rfl
  · rfl

/-! ## §5 — ⭐ **GROUP 1, MACHINE-CHECKED.**  The intended deaths, proved rather
    than asserted — each as a refutation of the declaration's *own statement*
    with `Gen.pairContractBlk?` replaced by the landed `pairContractBlk2?`.

    ⭐ Every one of them is a statement that the tree is INCOMPLETE.  They are
    **obituaries**, not counter-arguments to the repair. -/

/-- ⛔ **OBITUARY 1 — `GatedShrBlockDecline.pairContractBlk_none_of_block`.**
    laneH1's own general decline lemma for the residue shape. -/
theorem pairContractBlk_none_of_block_dies (hD : D.WellFormed) :
    ¬ (∀ {a m x : Value} (g : Gen D Δ Γ .contravariant a m)
        (h : Gen D Δ Γ .contravariant m x), a.WellFormed D Δ →
        g.asShrBorrowB?.isSome = true → g.asShrBorrow? = none →
        h.asForgetGateFirst?.isSome = true → pairContractBlk2? g h = none) := by
  intro hall
  have hn := hall (blockW (D := D) (Δ := Δ) (Γ := Γ) hD) gateW aw_wellFormed
    (blockW_asShrBorrowB hD) (blockW_asShrBorrow hD) gateW_forgetGateFirst
  have hs := pairContractBlk2?_isSome_W (D := D) (Δ := Δ) (Γ := Γ) hD
  rw [hn] at hs; exact absurd hs (by simp)

/-- ⛔ **OBITUARY 2 — `GatedBorrowRow.pairContractBlk_eq_pairContract_of_gate_right`.**
    ⭐ This is the load-bearing one: *"a gate on the right adds nothing over
    `pairContract?`"* is precisely the belief that hid the missing row, and it is
    exactly what the row refutes. -/
theorem pairContractBlk_eq_pairContract_of_gate_right_dies (hD : D.WellFormed) :
    ¬ (∀ {a m x : Value} (g : Gen D Δ Γ .contravariant a m)
        (h : Gen D Δ Γ .contravariant m x), a.WellFormed D Δ →
        h.asForgetGateFirst?.isSome = true →
        g.pairContract? h = none → pairContractBlk2? g h = none) := by
  intro hall
  have hn := hall (blockW (D := D) (Δ := Δ) (Γ := Γ) hD) gateW aw_wellFormed
    gateW_forgetGateFirst
    (pairContract_none_of_block hD aw_wellFormed _ _
      (blockW_asShrBorrowB hD) (blockW_asShrBorrow hD))
  have hs := pairContractBlk2?_isSome_W (D := D) (Δ := Δ) (Γ := Γ) hD
  rw [hn] at hs; exact absurd hs (by simp)

/-- ⛔ **OBITUARY 3 — `GatedShrBlockDecline.gateResidual_false` /
    `ceChain_viewFires_false`**, laneH1's inhabited refutation of `Hgated`.
    After the landing the chain's `ViewFires` **holds** (disjunct 14), so the
    refutation is no longer provable.  Stated as the positive fact, since that
    is what survives. -/
theorem ceChain_viewFires_true_after_landing (hD : D.WellFormed) (ctor : Nat)
    (hland : ((blockW (D := D) (Δ := Δ) (Γ := Γ) hD).pairContractBlk? gateW).isSome
      = (pairContractBlk2? (Δ := Δ) (Γ := Γ) (blockW hD) gateW).isSome) :
    (GenChain.cons (blockW (D := D) (Δ := Δ) (Γ := Γ) hD)
      (GenChain.single gateW)).ViewFires (noRefl_W hD) hD ctor :=
  viewFires_W_after_landing hD ctor hland

/-! ### §5.1 ⚠ **GROUP 2 IS NOT TOUCHED — by construction, and here is why.**

⭐ The canaries (`ChainCombination.gateThenCompare_pairContract_none`,
`Coverage.pairStep_none_of_block{L,R}`, `Hole6And10.ceCmp_pairStep_none`) are
statements about **`pairStep?`** and about **covariant** `pairContract?`.

⛔ This row touches **neither**:
* it is an alternative *inside* `Gen.pairContractBlk?`, tried strictly **after**
  `Gen.pairContract?` — `pairContractBlk2?_isSome_of_pairContractBlk?` is the
  additivity proof, and `Gen.pairStep?` is never mentioned;
* its gate is matched at `.contravariant` **only** (`| covariant _ => exact none`,
  `| invariant _ _ => exact none` in `contractShrBlkContra?`), so a *covariant*
  gate-then-compare pair cannot reach it.

⇒ ⭐ *"`PairMoves` must become inhabited through the CONTRACTION disjunct, not
the STEP one"* — satisfied structurally, not by test. -/

/-- ⭐⭐ **THE REPAIR THE 8 CALL SITES ACTUALLY WANT — and it costs them nothing.**

    `Gen.asShrBorrowF?_eq_none_of_src_ne` is **already in the main tree**
    (`Step/BlockCancel.lean`) and holds of an *abstract* `g` from nothing but
    *"the source is not a shared borrow"* — which is exactly the premise the
    decline sites (`BlockAdjacency` ×4, `EleventhViewsDecline`, `ArmMatrix`,
    `Hole11`, `ScanDecline`) already carry about their own left endpoints.

    ⇒ ⭐ the unbudgeted casualty of §4 is repaired by **one existing lemma
    application per site**: no restructuring, no new obligations, and no change
    to any caller signature. -/
theorem pairContractBlk2?_eq_none_of_src_ne {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hpc : g.pairContract? h = none) (hsR : h.asShrBorrowF? = none)
    (hne : ∀ (α : Option Lifetime) (τ : Value), a ≠ .shrBorrow α τ) :
    pairContractBlk2? g h = none :=
  pairContractBlk2?_eq_none_of_noShrBorrow g h hpc hsR
    (Gen.asShrBorrowF?_eq_none_of_src_ne g hne)

/-! ## §6 — ⛔⛔ **`hse`: WHAT THIS ROW DOES AND DOES NOT BUY.**  (laneShr) -/

/-- ⛔⛔ **DISJOINTNESS: this row can NEVER fire where `hse` needs it.**

    `QElim g t` (`ReachStrandedTransport`) is triggered by **`t.headIsElim`**, and
    `Gen.IsElim` is `asMutLoanDeadLeftFirst?` ∨ `asShrLoanDeadLeftFirst?` — the
    **LOAN-dead-LEFT** family.  This row's right element must be a
    **BORROW-dead-RIGHT** gate.  ⭐ Those are disjoint rule families, so the
    hypothesis of `QElim` and the firing condition of this row are mutually
    exclusive. -/
theorem contractShrBlkContra?_none_of_isElim {p : Variance} {a m b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) (he : Gen.IsElim h) :
    contractShrBlkContra? hD hwa g h = none := by
  simp only [contractShrBlkContra?]
  split
  · rename_i hpos
    cases hb : g.asShrBorrowF? with
    | none => simp [hb]
    | some w =>
        simp only [hb, Option.bind_some]
        cases h with
        | base hh =>
            cases hh with
            | contravariant hht =>
                cases hht with
                | shrBorrowDeadRight hvm hd hf hc =>
                    exact absurd he (by
                      rintro (h' | h') <;>
                        exact Bool.noConfusion h')
                | _ => rfl
            | covariant _ => rfl
            | invariant _ _ => rfl
        | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
        | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
        | flip _ => rfl
        | both _ _ => rfl
  · rfl

/-- ⛔ **THE VIEW GAP, demonstrated.**  `Gen.PairMoves` — which `headMoves` and
    hence `QElim`/`HseCell` consume — is

    ```lean
    (g.pairStep? h).isSome ∨ (g.pairContract? h).isSome
    ```

    ⭐⭐ **It reads `Gen.pairContract?`, NOT `Gen.pairContractBlk?`.**  The whole
    contraction-against-a-block family — the built covariant row, this
    contravariant row, and laneH4's invariant one — lives in `pairContractBlk?`.

    ⇒ **No amount of contraction-family work reaches `PairMoves` until the
    routing lands.**  Here that is exhibited on the residue pair: both of
    `PairMoves`' disjuncts are false, while `pairContractBlk2?` fires
    (`pairContractBlk2?_isSome_W`). -/
theorem pairMoves_false_W (hD : D.WellFormed) :
    ¬ Gen.PairMoves (blockW (D := D) (Δ := Δ) (Γ := Γ) hD) gateW := by
  rintro (hs | hc)
  · rw [pairStep_none_of_block _ _
      (blockW_asShrBorrowB hD) (blockW_asShrBorrow hD)] at hs
    exact absurd hs (by simp)
  · rw [pairContract_none_of_block hD aw_wellFormed _ _
      (blockW_asShrBorrowB hD) (blockW_asShrBorrow hD)] at hc
    exact absurd hc (by simp)

/-- ✅ …and the routing artefact **already exists** in the tree:
    `HoleSegment.PairMovesBlk` is exactly this predicate, and
    `HoleSegment.pairMovesBlk_of_pairMoves` proves the widening sound.
    ⚠ Restated locally rather than imported, to keep this module's import
    closure unchanged.  ⭐ It is simply **not what `QElim` consumes**. -/
def PairMovesBlk {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) : Prop :=
  (g.pairStep? h).isSome = true ∨ (g.pairContractBlk? h).isSome = true

theorem pairMovesBlk_holds_W_after_landing (hD : D.WellFormed)
    (hland : ((blockW (D := D) (Δ := Δ) (Γ := Γ) hD).pairContractBlk? gateW).isSome
      = (pairContractBlk2? (Δ := Δ) (Γ := Γ) (blockW hD) gateW).isSome) :
    PairMovesBlk (blockW (D := D) (Δ := Δ) (Γ := Γ) hD) gateW :=
  Or.inr (hland.trans (pairContractBlk2?_isSome_W hD))

end GatedContraContract
end BorrowCheck.BC

section Audit
-- audit run 8 (laneShr): content changed again to force a real rebuild.
-- audit run 4: control import removed; content changed to force a real rebuild.
-- ⭐ CROSS-MODULE EXHAUSTIVE AUDIT (§22): `#print axioms` reaches across an
-- import, so all six laneH1 modules are audited FROM this unregistered one —
-- which is editable, so the build is a REAL rebuild and not a cached replay.
-- GatedEndpoints: 19 declared
#print axioms BorrowCheck.BC.GatedEndpoints.RightShape.ne_bot
#print axioms BorrowCheck.BC.GatedEndpoints.box_right
#print axioms BorrowCheck.BC.GatedEndpoints.tuple_right
#print axioms BorrowCheck.BC.GatedEndpoints.adt_right
#print axioms BorrowCheck.BC.GatedEndpoints.mutLoan_right
#print axioms BorrowCheck.BC.GatedEndpoints.shrLoan_right
#print axioms BorrowCheck.BC.GatedEndpoints.mutBorrow_right
#print axioms BorrowCheck.BC.GatedEndpoints.shrBorrow_right
#print axioms BorrowCheck.BC.GatedEndpoints.cmp_rightShape
#print axioms BorrowCheck.BC.GatedEndpoints.cmp_right_ne_bot
#print axioms BorrowCheck.BC.GatedEndpoints.gateFirst_leftShape_vt
#print axioms BorrowCheck.BC.GatedEndpoints.gateFirst_leftShape
#print axioms BorrowCheck.BC.GatedEndpoints.cmp_asMutBorrowB?_of_right
#print axioms BorrowCheck.BC.GatedEndpoints.cmp_asShrBorrowB?_of_right
#print axioms BorrowCheck.BC.GatedEndpoints.cmp_asMutLoanB?_of_right
#print axioms BorrowCheck.BC.GatedEndpoints.cmp_gateFirst_intersection
#print axioms BorrowCheck.BC.GatedEndpoints.cmp_mutLoanRightFirst_intersection
#print axioms BorrowCheck.BC.GatedEndpoints.refl_begins_at_bot
#print axioms BorrowCheck.BC.GatedEndpoints.mutLoanSame_begins_at_bot
-- GatedReduce: 7 declared
#print axioms BorrowCheck.BC.GatedReduce.mutLoanRightLast_none_of_ne_covariant
#print axioms BorrowCheck.BC.GatedReduce.scan_isSome_of_headFirst
#print axioms BorrowCheck.BC.GatedReduce.headIsGated_contra
#print axioms BorrowCheck.BC.GatedReduce.scan_isSome_of_headIsMutLoanRightFirst
#print axioms BorrowCheck.BC.GatedReduce.headIsGated_of_headIsForgetGateFirst
#print axioms BorrowCheck.BC.GatedReduce.gatedAtClaimedEnd_of_headIsForgetGateFirst
#print axioms BorrowCheck.BC.GatedReduce.gateResidual_contra_of_borrowRow
-- GatedBorrowRow: 18 declared
#print axioms BorrowCheck.BC.GatedBorrowRow.asForgetGateFirst?_none_of_ne_contravariant
#print axioms BorrowCheck.BC.GatedBorrowRow.base_of_mutBorrowCmp
#print axioms BorrowCheck.BC.GatedBorrowRow.base_of_forgetGateFirst
#print axioms BorrowCheck.BC.GatedBorrowRow.pairContract_isSome_mutRow
#print axioms BorrowCheck.BC.GatedBorrowRow.loanCancelBlk_cons
#print axioms BorrowCheck.BC.GatedBorrowRow.viewFires_of_loanCancelBlk
#print axioms BorrowCheck.BC.GatedBorrowRow.viewFires_mutRow
#print axioms BorrowCheck.BC.GatedBorrowRow.base_of_shrBorrowCmp
#print axioms BorrowCheck.BC.GatedBorrowRow.pairContract_isSome_shrRow
#print axioms BorrowCheck.BC.GatedBorrowRow.viewFires_shrRow_base
#print axioms BorrowCheck.BC.GatedBorrowRow.borrowRow_of_shrRow
#print axioms BorrowCheck.BC.GatedBorrowRow.shrRow_of_shrBlockRow
#print axioms BorrowCheck.BC.GatedBorrowRow.contractShrBlk_none_of_gate_right
#print axioms BorrowCheck.BC.GatedBorrowRow.pairContractBlk_eq_pairContract_of_gate_right
#print axioms BorrowCheck.BC.GatedBorrowRow.borrowRow_of_shrBlockRow
#print axioms BorrowCheck.BC.GatedBorrowRow.not_isGated_subst
#print axioms BorrowCheck.BC.GatedBorrowRow.not_isGated_flip
#print axioms BorrowCheck.BC.GatedBorrowRow.gate_asShrBorrowB?_none
-- GatedWire: 3 declared
#print axioms BorrowCheck.BC.GatedWire.gateResidual_of_borrowRow
#print axioms BorrowCheck.BC.GatedWire.shrBlockRow_of_gateResidual
#print axioms BorrowCheck.BC.GatedWire.gateResidual_iff_shrBlockRow
-- GatedShrBlockDecline: 24 declared
#print axioms BorrowCheck.BC.GatedShrBlockDecline.shrBorrow_left
#print axioms BorrowCheck.BC.GatedShrBlockDecline.gate_asMutLoanSameLast?_none
#print axioms BorrowCheck.BC.GatedShrBlockDecline.gate_asShrLoanRightLast?_none
#print axioms BorrowCheck.BC.GatedShrBlockDecline.not_base_of_block
#print axioms BorrowCheck.BC.GatedShrBlockDecline.pairContract_none_of_block
#print axioms BorrowCheck.BC.GatedShrBlockDecline.pairStep_none_of_block
#print axioms BorrowCheck.BC.GatedShrBlockDecline.pairContractBlk_none_of_block
#print axioms BorrowCheck.BC.GatedShrBlockDecline.gate_asMutLoanRightFirst?_none
#print axioms BorrowCheck.BC.GatedShrBlockDecline.not_isGated_of_block
#print axioms BorrowCheck.BC.GatedShrBlockDecline.asMutLoanRightFirst?_none_of_block
#print axioms BorrowCheck.BC.GatedShrBlockDecline.viewFires_false_on_shrBlockGate
#print axioms BorrowCheck.BC.GatedShrBlockDecline.gateResidual_false_of_inhabited
#print axioms BorrowCheck.BC.GatedShrBlockDecline.lftDead_transfer_contra
#print axioms BorrowCheck.BC.GatedShrBlockDecline.substDecl_σw
#print axioms BorrowCheck.BC.GatedShrBlockDecline.blockW_isRefl
#print axioms BorrowCheck.BC.GatedShrBlockDecline.blockW_pushFlip
#print axioms BorrowCheck.BC.GatedShrBlockDecline.blockW_asShrBorrowB
#print axioms BorrowCheck.BC.GatedShrBlockDecline.blockW_asShrBorrow
#print axioms BorrowCheck.BC.GatedShrBlockDecline.gateW_isRefl
#print axioms BorrowCheck.BC.GatedShrBlockDecline.noRefl_W
#print axioms BorrowCheck.BC.GatedShrBlockDecline.gateW_forgetGateFirst
#print axioms BorrowCheck.BC.GatedShrBlockDecline.aw_wellFormed
#print axioms BorrowCheck.BC.GatedShrBlockDecline.gateResidual_false
#print axioms BorrowCheck.BC.GatedShrBlockDecline.ceChain_viewFires_false
-- GatedContraContract: 24 declared (laneShr: regenerated by gen_audit.py's own
-- `decls`, so coverage cannot drift; the cross-module lines above are preserved)
#print axioms BorrowCheck.BC.GatedContraContract.contractShrBlkContra?
#print axioms BorrowCheck.BC.GatedContraContract.contractShrBlkContra?_isSome_gate
#print axioms BorrowCheck.BC.GatedContraContract.blockW_declSize_pos
#print axioms BorrowCheck.BC.GatedContraContract.blockW_asShrBorrowF
#print axioms BorrowCheck.BC.GatedContraContract.contractShrBlkContra?_isSome_W
#print axioms BorrowCheck.BC.GatedContraContract.viewFires_W_of_pairContractBlk?
#print axioms BorrowCheck.BC.GatedContraContract.pairContractBlk?_none_W
#print axioms BorrowCheck.BC.GatedContraContract.pairContractBlk2?
#print axioms BorrowCheck.BC.GatedContraContract.pairContractBlk2?_isSome_of_pairContractBlk?
#print axioms BorrowCheck.BC.GatedContraContract.pairContractBlk2?_isSome_W
#print axioms BorrowCheck.BC.GatedContraContract.widening_strict_W
#print axioms BorrowCheck.BC.GatedContraContract.viewFires_W_after_landing
#print axioms BorrowCheck.BC.GatedContraContract.gateW_asShrBorrowF_none
#print axioms BorrowCheck.BC.GatedContraContract.eq_none_of_noShrBorrow_dies
#print axioms BorrowCheck.BC.GatedContraContract.contractShrBlkContra?_eq_none_of_noShrBorrow
#print axioms BorrowCheck.BC.GatedContraContract.pairContractBlk2?_eq_none_of_noShrBorrow
#print axioms BorrowCheck.BC.GatedContraContract.pairContractBlk_none_of_block_dies
#print axioms BorrowCheck.BC.GatedContraContract.pairContractBlk_eq_pairContract_of_gate_right_dies
#print axioms BorrowCheck.BC.GatedContraContract.ceChain_viewFires_true_after_landing
#print axioms BorrowCheck.BC.GatedContraContract.pairContractBlk2?_eq_none_of_src_ne
#print axioms BorrowCheck.BC.GatedContraContract.contractShrBlkContra?_none_of_isElim
#print axioms BorrowCheck.BC.GatedContraContract.pairMoves_false_W
#print axioms BorrowCheck.BC.GatedContraContract.PairMovesBlk
#print axioms BorrowCheck.BC.GatedContraContract.pairMovesBlk_holds_W_after_landing
end Audit
