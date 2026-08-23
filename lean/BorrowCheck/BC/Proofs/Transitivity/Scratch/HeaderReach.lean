import BorrowCheck.BC.Proofs.Transitivity.PushFlip
import BorrowCheck.BC.Proofs.Transitivity.Step.Adt
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTReachable

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.HeaderReach —
  **is a length-≥3 refl-carrying ADT-header chain `Reachable`?**

  This is the sole remaining crux of `Hadt` (H2).  Both halves reduce to it:

  * `HoleGuards.Hole15b` — the length-≥3 refl-`hadt` header wall.  Machine-refuted that
    `NoRefl`/`Normalised` excludes it (`noRefl_not_transported_to_header`): `asAdtHeader?`
    **extracts** the nested `hadt` and lifts it to the top level of `hd.hdr`, where
    `asAdtArg?` rejects it — so the extraction *manufactures* the refl and the transport
    `w.1.NoRefl → hd.hdr.NoRefl` is FALSE.
  * `HoleGuards.Hole15a` — the unfolded case, blocked on the §78 `hsp` measure `dite`.

  ⇒ `Hadt` is neither refuted (no reachable witness exhibited) nor provable (no invariant
  excludes the wall).  **Inhabit or refute the reachability and the hypothesis resolves.**

  ⚠ `GenChain.Reachable` is now **stable** — Lane D's repoint landed and was reviewed, and no
  running lane touches the relation.  So a *negative* reachability fact proved here is safe,
  which was not true earlier in the session.

  Created by the supervisor and pre-registered in the `Scratch` aggregator
  so that the owning agent never has to edit `Scratch.lean` (a shared file).

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace HeaderReach

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## The length-3 refl-carrying header wall, as a CONCRETE chain

Following the predecessor's `HadtAttack.noRefl_not_transported_to_header` (a
length-1 `consAdt`-refl chain) up to the genuine wall length.  The chain is

```
c = cons T n αs τs υs  →  adt T αs τs  →  adt T αs τs  →  adt T αs τs
```

with elements
1. `Subtype-Cons-Adt` whose carried `adt ≤ adt` premise is `Subtype.refl`
   (cons → adt, UNFOLDED left endpoint);
2,3. two `Subtype-Adt` elements (adt → adt, folded, non-refl).

`asAdtHeader?` extracts `hd.hdr = [refl, adt, adt]` (length 3): the refl element
makes `asAdtArg? hd.hdr = none`, and the two `Subtype.adt` elements are the ≥ 2
non-refl survivors that keep `normaliseFull` off the `.inl` collapse.  This is
exactly the shape `composeHeader` declines on (`SubtypeTCompose.lean:303`, and
its own `composeAdt` docstring names it).  The leaf premises are abstract — the
wall's *shape* is what matters, and it is machine-checked below by `rfl`. -/

/-- The length-3 refl-carrying ADT-header wall chain, parametric in the ADT data
    and the (abstract) leaf premises. -/
noncomputable def wallChain
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs υs τf : List Value}
    (s : Nat)
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs τs = τf)
    (hlen : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k])
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs[i])
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] τs[j]) :
    GenChain D Δ Γ .covariant (.cons T n αs τs υs) (.adt T αs τs) :=
  .cons (Gen.base (SubtypeVT.covariant
      (SubtypeT.consAdt s rfl rfl (SubtypeT.refl rfl) hn hft hlen hf)))
    (.cons (Gen.base (SubtypeVT.covariant
        (SubtypeT.adt (T := T) (αs := αs) (αs' := αs) (τs := τs) (τs' := τs)
          rfl rfl rfl hα rfl hτ)))
      (.single (Gen.base (SubtypeVT.covariant
        (SubtypeT.adt (T := T) (αs := αs) (αs' := αs) (τs := τs) (τs' := τs)
          rfl rfl rfl hα rfl hτ)))))

/-- ⭐ **The wall presents at length 3 (machine-checked).**  `asAdtHeader?` fires
    on the concrete wall chain, and the extracted header chain fails
    `asAdtArg?` — the exact combination `composeHeader` declines on, now
    exhibited on a genuine length-≥3 chain rather than argued. -/
theorem wallChain_presents_wall
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs υs τf : List Value}
    (s : Nat)
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs τs = τf)
    (hlen : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k])
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs[i])
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] τs[j]) :
    (GenChain.asAdtHeader? (wallChain (D := D) (Δ := Δ) (Γ := Γ)
      s hn hft hlen hf hα hτ)).map
      (fun hd => (GenChain.asAdtArg? hd.hdr).isSome) = some false := rfl

/-! ## OPTION 2 — the enabling facts for the root-cause `composeHeader` fix

`composeHeader` (`SubtypeTCompose.lean:309-325`) runs `normaliseFull` on the
header, uses the result ONLY to decide collapse-vs-not (`.inl`/`.inr`), then
**discards** it and tests `asAdtArg?` against the ORIGINAL `hd.hdr` — refl still
present.  Option 2: in the `.inr` branch, read `asAdtArg?` off the NORMALISED
chain (refl dropped) instead.  ⭐ Evidence the normalised chain is the
semantically right object: the `.inl` branch ALREADY denotes the normalised
single element (`hdr := g.1.denote`), not the original.

The two make-or-break enabling facts, proved here (I do not own
`SubtypeTCompose.lean`):
1. the `Reachable.adtArg` derivation SURVIVES redirection to the normalised
   chain (`normalisedArg_reachable`);
2. `asAdtArg?` SUCCEEDS on the normalised chain (`asAdtArg?_isSome_of_normalised_header`).
-/

variable {p : Variance} {a b : Value}

/-- ⭐⭐ **MAKE-OR-BREAK (a): the reachability derivation survives.**  The
    normalised chain `wn.1` is reachable by threading ONE extra
    `Reachable.normalise` step through the existing `.adtHeader ∘ .normalise`
    derivation, so `Reachable.adtArg` re-derives on `wn.1` exactly as it
    currently does on `hd.hdr`.  The witness `wn : Normalised hd.hdr` is exactly
    what `GenChain.normaliseFullFlip`'s `.inr` branch hands back (its 7-field
    payload IS `Normalised hd.hdr` definitionally; `normaliseFullFlip.inl` is
    byte-identical to `normaliseFull.inl`, so the collapse test is unchanged). -/
theorem normalisedArg_reachable
    {c : GenChain D Δ Γ p a b} (hr : c.Reachable) (w : Normalised c)
    {hd} (hh : hd ∈ (w.1).asAdtHeader?)
    (wn : Normalised hd.hdr)
    {ar} (har : ar ∈ wn.1.asAdtArg?)
    (j) (hj : j < ar.2.2.1.length) (hj' : j < ar.2.2.2.2.1.length) :
    (ar.2.2.2.2.2.2.2.args j hj hj').Reachable :=
  GenChain.Reachable.adtArg wn.1
    (GenChain.Reachable.normalise hd.hdr
      (GenChain.Reachable.adtHeader w.1
        (GenChain.Reachable.normalise c hr w) hd hh)
      wn)
    ar har j hj hj'

/-- The header of `wallChain` AFTER the refl is dropped — the exact chain
    `normaliseFull` lands on (`[adt, adt]`, both `Subtype.adt`, folded→folded).
    `composeHeader` reads `asAdtArg?` off `hd.hdr` (which still carries the refl)
    today; option 2 reads it off THIS chain. -/
noncomputable def wallHeaderNormalised
    {T : String} {αs : List (Option Lifetime)} {τs : List Value}
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs[i])
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] τs[j]) :
    GenChain D Δ Γ .covariant (.adt T αs τs) (.adt T αs τs) :=
  .cons (Gen.base (SubtypeVT.covariant
      (SubtypeT.adt (T := T) (αs := αs) (αs' := αs) (τs := τs) (τs' := τs)
        rfl rfl rfl hα rfl hτ)))
    (.single (Gen.base (SubtypeVT.covariant
      (SubtypeT.adt (T := T) (αs := αs) (αs' := αs) (τs := τs) (τs' := τs)
        rfl rfl rfl hα rfl hτ))))

/-- ⭐ **MAKE-OR-BREAK (b), for the wall: `asAdtArg?` SUCCEEDS once the refl is
    dropped (machine-checked).**  The exact CONVERSE of `wallChain_presents_wall`:
    on the refl-free header (what `normaliseFull` produces) the two `Subtype.adt`
    survivors fire `asAdtArg?`.  So the refl was the SOLE obstruction — removing
    it (as normalisation does) makes `composeHeader`'s redirected read succeed.
    Together with `wallChain_presents_wall` the case is airtight for this wall. -/
theorem wallHeaderNormalised_asAdtArg?_isSome
    {T : String} {αs : List (Option Lifetime)} {τs : List Value}
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs[i])
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] τs[j]) :
    (GenChain.asAdtArg? (wallHeaderNormalised (D := D) (Δ := Δ) (Γ := Γ)
      (T := T) (αs := αs) (τs := τs) hα hτ)).isSome = true := rfl

/-! ## Toward the GENERAL `asAdtArg?`-success lemma (`Hole15b` full closure)

The wall-specific `wallHeaderNormalised_asAdtArg?_isSome` is `rfl`; the general
statement — every normalised reachable header fires `asAdtArg?` — decomposes into
an element-level core (proved) and a chain-level lift (proved), leaving one
shape/preservation residual (stated precisely below). -/

/-- ⭐ **Element core (PROVED): a folded-ADT `base` element that is not `refl`
    fires `asAdtArg?`.**  `base h` with `h : SubtypeVT (.adt ..) (.adt ..)`:
    the only `SubtypeT` derivations with two folded-ADT endpoints are
    `Subtype-Refl` and `Subtype-Adt` (every other constructor pins an endpoint to
    a non-ADT value — machine-enforced by the `contradiction` arms below), and
    `isRefl? = none` rules out the former, so `SubtypeVT.asAdt?` fires. -/
theorem base_adt_asAdtArg?_isSome {q : Variance}
    {T : String} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (h : SubtypeVT D Δ Γ q (.adt T αs τs) (.adt T αs' τs'))
    (hnr : (Gen.base h).isRefl? = none) :
    (Gen.base h).asAdtArg?.isSome = true := by
  cases h with
  | covariant h₀ => cases h₀ <;> first | rfl | contradiction
  | contravariant h₀ => cases h₀ <;> first | rfl | contradiction
  | invariant h₀ h₁ => cases h₀ <;> first | rfl | contradiction

/-- **Every element of a chain fires `asAdtArg?`** — the structural hypothesis the
    chain-level lift consumes. -/
def AllArgable {q : Variance} :
    {x y : Value} → GenChain D Δ Γ q x y → Prop
  | _, _, .single g => g.asAdtArg?.isSome = true
  | _, _, .cons g c => g.asAdtArg?.isSome = true ∧ AllArgable c

/-- ⭐ **Chain-level lift (PROVED): elementwise `asAdtArg?`-success ⇒ the whole
    chain fires `asAdtArg?`.**  `GenChain.asAdtArg?` is a clean `.single`/`.cons`
    structural recursion whose `.cons` arm succeeds exactly when both parts do
    (`Step/Adt.lean:1523`), so this is a short induction: `show` the reduced
    `match` and `rw` the two element successes (RULE 45 — never `unfold`-then-
    destructure). -/
theorem asAdtArg?_isSome_of_allArgable {q : Variance} {x y : Value}
    (c : GenChain D Δ Γ q x y) (h : AllArgable c) : c.asAdtArg?.isSome = true := by
  induction c with
  | single g =>
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
      show (GenChain.asAdtArg? (GenChain.single g)).isSome = true
      conv_lhs => rw [GenChain.asAdtArg?]
      rw [hw]; rfl
  | cons g c ih =>
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h.1
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ih h.2)
      show (GenChain.asAdtArg? (GenChain.cons g c)).isSome = true
      conv_lhs => rw [GenChain.asAdtArg?]
      rw [hw, hv]; rfl

/-! ## (C) — normalisation collapses to `dropRefls` on a `Normal ∧ FlipFree` chain

`normaliseFullFlip = normaliseFull` (handOut-loop then `dropRefls`) then
`pushFlips`.  On a `Normal` chain `handOut` yields `.inr` immediately so the
loop is trivial; on a `FlipFree` chain `pushFlips` returns the chain unchanged.
So the whole four-pass normalisation of a `Normal ∧ FlipFree` chain is exactly
`dropRefls`.  These four helpers establish that; `hd.hdr` inherits `Normal` and
`FlipFree` from `w.1` through the `asAdtHeader?` extraction (step (B)). -/

/-- `Normal ⇒ handOut = .inr` (nothing to hand out). -/
theorem handOut_inr_of_normal {q : Variance} :
    {x y : Value} → (c : GenChain D Δ Γ q x y) → c.Normal →
    ∃ hn, GenChain.handOut c = .inr hn
  | _, _, .single g, hnorm => by
      have hg : g.handOut? = none := hnorm
      show ∃ hn, GenChain.handOut (GenChain.single g) = .inr hn
      unfold GenChain.handOut
      split <;> first | exact ⟨_, rfl⟩ | simp_all
  | _, _, .cons g c, hnorm => by
      have hg : g.handOut? = none := hnorm.1
      obtain ⟨hn, hc⟩ := handOut_inr_of_normal c hnorm.2
      show ∃ hn, GenChain.handOut (GenChain.cons g c) = .inr hn
      unfold GenChain.handOut
      split <;> first | exact ⟨_, rfl⟩ | simp_all

/-- `normaliseFull` on a `Normal` chain is exactly `dropRefls`. -/
theorem normaliseFull_eq_dropRefls_of_normal {q : Variance} (m : Nat)
    {x y : Value} (c : GenChain D Δ Γ q x y) (h : c.decl < m + 1) (hnorm : c.Normal) :
    GenChain.normaliseFull (m + 1) c h
      = GenChain.dropRefls (c.decl + c.mass + 1) c hnorm (Nat.lt_succ_self _) := by
  obtain ⟨hn, hho⟩ := handOut_inr_of_normal c hnorm
  show GenChain.normaliseFull (m + 1) c h = _
  unfold GenChain.normaliseFull
  rw [hho]

/-- `FlipFree ⇒ pushFlipStep = .inr` (nothing to push). -/
theorem pushFlipStep_inr_of_flipFree {q : Variance} :
    {x y : Value} → (c : GenChain D Δ Γ q x y) → (hn : c.Normal) → (hr : c.NoRefl) →
    c.FlipFree → ∃ hf, GenChain.pushFlipStep c hn hr = .inr hf
  | _, _, .single g, hn, hr, hff => by
      have hg : g.pushFlip? = none := hff
      show ∃ hf, GenChain.pushFlipStep (GenChain.single g) hn hr = .inr hf
      unfold GenChain.pushFlipStep
      split <;> first | exact ⟨_, rfl⟩ | simp_all
  | _, _, .cons g t, hn, hr, hff => by
      have hg : g.pushFlip? = none := hff.1
      obtain ⟨hf, ht⟩ := pushFlipStep_inr_of_flipFree t hn.2 hr.2 hff.2
      show ∃ hf, GenChain.pushFlipStep (GenChain.cons g t) hn hr = .inr hf
      unfold GenChain.pushFlipStep
      split <;> first | exact ⟨_, rfl⟩ | simp_all

/-- `pushFlips` returns a `FlipFree` chain unchanged. -/
theorem pushFlips_eq_self_of_flipFree {q : Variance} (n : Nat) {x y : Value}
    (c : GenChain D Δ Γ q x y) (hn : c.Normal) (hr : c.NoRefl) (h : c.flipCount < n + 1)
    (hff : c.FlipFree) :
    (GenChain.pushFlips (n + 1) c hn hr h).1 = c := by
  obtain ⟨hf, hps⟩ := pushFlipStep_inr_of_flipFree c hn hr hff
  show (GenChain.pushFlips (n + 1) c hn hr h).1 = c
  unfold GenChain.pushFlips
  rw [hps]

/-! ## HOLE 19 — normalisation is the IDENTITY on an already-`Normal ∧ NoRefl ∧
    FlipFree` chain.  The three sub-facts above (`handOut = .inr`,
    `pushFlipStep = .inr`) plus `dropReflCons = .inr` on `NoRefl` give it. -/

/-- `dropReflCons = .inr` (nothing to drop) on a `NoRefl` chain. -/
theorem dropReflCons_inr_of_noRefl {q : Variance} :
    {x m y : Value} → (g : Gen D Δ Γ q x m) → (c : GenChain D Δ Γ q m y) →
    (hnorm : (GenChain.cons g c).Normal) → (GenChain.cons g c).NoRefl →
    ∃ w, GenChain.dropReflCons g c hnorm = .inr w
  | _, _, _, g, .single g', hnorm, hnr => by
      have h1 : g.isRefl? = none := hnr.1
      have h2 : g'.isRefl? = none := hnr.2
      simp only [GenChain.dropReflCons]
      split
      · next hbad => exact absurd (h1.symm.trans hbad) (by simp)
      · split
        · next hbad => exact absurd (h2.symm.trans hbad) (by simp)
        · exact ⟨_, rfl⟩
  | _, _, _, g, .cons g' c', hnorm, hnr => by
      have h1 : g.isRefl? = none := hnr.1
      obtain ⟨w, hw⟩ := dropReflCons_inr_of_noRefl g' c' hnorm.2 hnr.2
      simp only [GenChain.dropReflCons, hw]
      split
      · next hbad => exact absurd (h1.symm.trans hbad) (by simp)
      · exact ⟨_, rfl⟩

/-- `dropRefls` returns a `Normal ∧ NoRefl` `.cons` chain unchanged. -/
theorem dropRefls_cons_self {q : Variance} (n : Nat) {x m y : Value}
    (g : Gen D Δ Γ q x m) (c : GenChain D Δ Γ q m y)
    (hnorm : (GenChain.cons g c).Normal) (hnr : (GenChain.cons g c).NoRefl)
    (h : (GenChain.cons g c).decl + (GenChain.cons g c).mass < n + 1) :
    ∃ w, GenChain.dropRefls (n + 1) (GenChain.cons g c) hnorm h = .inr w
        ∧ w.1 = GenChain.cons g c := by
  obtain ⟨wc, hwc⟩ := dropReflCons_inr_of_noRefl g c hnorm hnr
  simp only [GenChain.dropRefls, hwc]
  exact ⟨_, rfl, rfl⟩

/-- ⭐ **HOLE 19 (`.cons` case): `normaliseFullFlip` is the identity on a
    `Normal ∧ NoRefl ∧ FlipFree` chain of length ≥ 2** — its `.inr` payload's
    chain is the input itself.  This is what connects a theorem about `wn.1` to
    a theorem about the (already-normalised) input `hd.hdr`. -/
theorem normaliseFullFlip_cons_self {q : Variance} (m₀ : Nat) {x m y : Value}
    (g : Gen D Δ Γ q x m) (c : GenChain D Δ Γ q m y)
    (hnorm : (GenChain.cons g c).Normal) (hnr : (GenChain.cons g c).NoRefl)
    (hff : (GenChain.cons g c).FlipFree)
    (h : (GenChain.cons g c).decl < m₀ + 1) :
    ∃ wn, GenChain.normaliseFullFlip (m₀ + 1) (GenChain.cons g c) h = .inr wn
        ∧ wn.1 = GenChain.cons g c := by
  have hne := normaliseFull_eq_dropRefls_of_normal m₀ (GenChain.cons g c) h hnorm
  obtain ⟨wd, hwd, hwd1⟩ := dropRefls_cons_self
    ((GenChain.cons g c).decl + (GenChain.cons g c).mass) g c hnorm hnr
    (Nat.lt_succ_self _)
  have hnfd : GenChain.normaliseFull (m₀ + 1) (GenChain.cons g c) h = .inr wd := by
    rw [hne, hwd]
  simp only [GenChain.normaliseFullFlip, hnfd]
  have hpf := pushFlips_eq_self_of_flipFree wd.1.flipCount wd.1 wd.2.2.1 wd.2.2.2.1
    (Nat.lt_succ_self _) (by rw [hwd1]; exact hff)
  exact ⟨_, rfl, by rw [hpf]; exact hwd1⟩

/-! ## Toward (D) — `AllArgableOrRefl` and its collapse to `AllArgable` on `NoRefl`

Building blocks for `AllArgable wn.1`: `wn.1 = dropRefls hd.hdr` (via HOLE 19),
`hd.hdr` is `AllArgableOrRefl` (step (A), the piercing lemma), and `dropRefls`
keeps exactly the argable survivors (step (D)).  The `NoRefl` collapse below is
the base of (D); the `dropRefls` element-tracking induction is owed (see report). -/

/-- **Every element is `asAdtArg?`-able OR a top-level refl.** -/
def AllArgableOrRefl {q : Variance} :
    {x y : Value} → GenChain D Δ Γ q x y → Prop
  | _, _, .single g => g.asAdtArg?.isSome = true ∨ g.isRefl?.isSome = true
  | _, _, .cons g c =>
      (g.asAdtArg?.isSome = true ∨ g.isRefl?.isSome = true) ∧ AllArgableOrRefl c

/-- ⭐ On a `NoRefl` chain, `AllArgableOrRefl` collapses to `AllArgable` — every
    surviving element is argable because none is a top-level refl. -/
theorem allArgable_of_allArgableOrRefl_noRefl {q : Variance} :
    {x y : Value} → (c : GenChain D Δ Γ q x y) → AllArgableOrRefl c → c.NoRefl →
    AllArgable c
  | _, _, .single g, hor, hnr => by
      show g.asAdtArg?.isSome = true
      rcases hor with h | h
      · exact h
      · rw [show g.isRefl? = none from hnr] at h; simp at h
  | _, _, .cons g c, hor, hnr => by
      refine ⟨?_, allArgable_of_allArgableOrRefl_noRefl c hor.2 hnr.2⟩
      rcases hor.1 with h | h
      · exact h
      · rw [show g.isRefl? = none from hnr.1] at h; simp at h

/-! ## (D) — `dropRefls` keeps `AllArgableOrRefl`

⚠ `GenChain.dropReflCons` is a tactic-mode definition whose `.inl` arms perform a
`subst`, so it exposes no usable equation lemma in *hypothesis* position (RULE 58).
The way round is to state the preservation as a **motive on the sum itself** and
prove it in *goal* position, where `simp only [GenChain.dropReflCons]` + `split`
do reduce.  `OnInl` is that motive. -/

/-- A property of a `PSum`'s `.inl` payload only. -/
def OnInl {α : Sort u} {β : Sort v} (P : α → Prop) : α ⊕' β → Prop
  | .inl a => P a
  | .inr _ => True

theorem dropReflCons_allArgableOrRefl {q : Variance} :
    {x m y : Value} → (g : Gen D Δ Γ q x m) → (c : GenChain D Δ Γ q m y) →
    (hnorm : (GenChain.cons g c).Normal) →
    AllArgableOrRefl (GenChain.cons g c) →
    OnInl (fun w => AllArgableOrRefl w.1) (GenChain.dropReflCons g c hnorm)
  | _, _, _, g, .single g', hnorm, hor => by
      rw [GenChain.dropReflCons]
      split
      · next h _ =>
          have he := h.down
          subst he
          exact hor.2
      · dsimp only
        split
        · next h _ =>
            have he := h.down
            subst he
            exact hor.1
        · trivial
  | _, _, _, g, .cons g' c', hnorm, hor => by
      rw [GenChain.dropReflCons]
      split
      · next h _ =>
          have he := h.down
          subst he
          exact hor.2
      · have ih := dropReflCons_allArgableOrRefl g' c' hnorm.2 hor.2
        dsimp only
        split
        · trivial
        · next w heq =>
            rw [heq] at ih
            exact ⟨hor.1, ih⟩

/-- A property of a `PSum`'s `.inr` payload only. -/
def OnInr {α : Sort u} {β : Sort v} (P : β → Prop) : α ⊕' β → Prop
  | .inl _ => True
  | .inr b => P b

theorem dropRefls_allArgableOrRefl {q : Variance} :
    (n : Nat) → {x y : Value} → (c : GenChain D Δ Γ q x y) → (hnorm : c.Normal) →
    (h : c.decl + c.mass < n) → AllArgableOrRefl c →
    OnInr (fun w => AllArgableOrRefl w.1) (GenChain.dropRefls n c hnorm h)
  | 0, _, _, _, _, h, _ => absurd h (by omega)
  | n + 1, _, _, .single g, hnorm, h, hor => by
      rw [GenChain.dropRefls]
      trivial
  | n + 1, _, _, .cons g c', hnorm, h, hor => by
      have hd := dropReflCons_allArgableOrRefl g c' hnorm hor
      rw [GenChain.dropRefls]
      dsimp only
      split
      · exact hor
      · next w heq =>
          rw [heq] at hd
          have hor' : AllArgableOrRefl w.1 := hd
          have hb : w.1.decl + w.1.mass < n := by
            have hlt := w.2.2.2.2.1
            omega
          have ih := dropRefls_allArgableOrRefl n w.1 w.2.2.2.2.2.1 hb hor'
          split
          · trivial
          · next r heq2 =>
              rw [show GenChain.dropRefls n w.1 w.2.2.2.2.2.1 hb = PSum.inr r from heq2] at ih
              exact ih

/-! `dropRefls` also keeps `FlipFree` — the second half of what (C) needs, and the
    same `OnInl`/`OnInr` motive proof, because dropping elements can only shrink an
    elementwise predicate. -/

theorem dropReflCons_flipFree {q : Variance} :
    {x m y : Value} → (g : Gen D Δ Γ q x m) → (c : GenChain D Δ Γ q m y) →
    (hnorm : (GenChain.cons g c).Normal) → (GenChain.cons g c).FlipFree →
    OnInl (fun w => GenChain.FlipFree w.1) (GenChain.dropReflCons g c hnorm)
  | _, _, _, g, .single g', hnorm, hff => by
      rw [GenChain.dropReflCons]
      split
      · next h _ =>
          have he := h.down
          subst he
          exact hff.2
      · dsimp only
        split
        · next h _ =>
            have he := h.down
            subst he
            exact hff.1
        · trivial
  | _, _, _, g, .cons g' c', hnorm, hff => by
      rw [GenChain.dropReflCons]
      split
      · next h _ =>
          have he := h.down
          subst he
          exact hff.2
      · have ih := dropReflCons_flipFree g' c' hnorm.2 hff.2
        dsimp only
        split
        · trivial
        · next w heq =>
            rw [heq] at ih
            exact ⟨hff.1, ih⟩

theorem dropRefls_flipFree {q : Variance} :
    (n : Nat) → {x y : Value} → (c : GenChain D Δ Γ q x y) → (hnorm : c.Normal) →
    (h : c.decl + c.mass < n) → c.FlipFree →
    OnInr (fun w => GenChain.FlipFree w.1) (GenChain.dropRefls n c hnorm h)
  | 0, _, _, _, _, h, _ => absurd h (by omega)
  | n + 1, _, _, .single g, hnorm, h, hff => by
      rw [GenChain.dropRefls]
      trivial
  | n + 1, _, _, .cons g c', hnorm, h, hff => by
      have hd := dropReflCons_flipFree g c' hnorm hff
      rw [GenChain.dropRefls]
      dsimp only
      split
      · exact hff
      · next w heq =>
          rw [heq] at hd
          have hff' : GenChain.FlipFree w.1 := hd
          have hb : w.1.decl + w.1.mass < n := by
            have hlt := w.2.2.2.2.1
            omega
          have ih := dropRefls_flipFree n w.1 w.2.2.2.2.2.1 hb hff'
          split
          · trivial
          · next r heq2 =>
              rw [show GenChain.dropRefls n w.1 w.2.2.2.2.2.1 hb = PSum.inr r from heq2] at ih
              exact ih

/-! ## ⭐ (C) + (D) — the general `asAdtArg?`-success lemma on a normalised header

Putting (C) and (D) together: on a `Normal ∧ FlipFree` chain every element of
which is `asAdtArg?`-able **or** a top-level refl, the `.inr` payload of
`normaliseFullFlip` is `AllArgable`, hence fires `asAdtArg?`.  This is exactly
what the patched `composeHeader` reads. -/

theorem normaliseFullFlip_allArgable {q : Variance} (m₀ : Nat) {x y : Value}
    (c : GenChain D Δ Γ q x y) (hnorm : c.Normal) (hff : c.FlipFree)
    (hor : AllArgableOrRefl c) (h : c.decl < m₀ + 1) :
    OnInr (fun wn => AllArgable wn.1) (GenChain.normaliseFullFlip (m₀ + 1) c h) := by
  have hA := dropRefls_allArgableOrRefl (c.decl + c.mass + 1) c hnorm
    (Nat.lt_succ_self _) hor
  have hF := dropRefls_flipFree (c.decl + c.mass + 1) c hnorm
    (Nat.lt_succ_self _) hff
  show OnInr (fun wn => AllArgable wn.1) (GenChain.normaliseFullFlip (m₀ + 1) c h)
  unfold GenChain.normaliseFullFlip
  dsimp only
  rw [normaliseFull_eq_dropRefls_of_normal m₀ c h hnorm]
  split
  · trivial
  · next w heq =>
      rw [heq] at hA hF
      have hA' : AllArgableOrRefl w.1 := hA
      have hF' : GenChain.FlipFree w.1 := hF
      show AllArgable
        (GenChain.pushFlips (w.1.flipCount + 1) w.1 w.2.2.1 w.2.2.2.1
          (Nat.lt_succ_self _)).1
      rw [pushFlips_eq_self_of_flipFree w.1.flipCount w.1 w.2.2.1 w.2.2.2.1
        (Nat.lt_succ_self _) hF']
      exact allArgable_of_allArgableOrRefl_noRefl w.1 hA' w.2.2.2.1

/-- The consumer form: `asAdtArg?` fires on the normalised chain. -/
theorem asAdtArg?_isSome_of_normaliseFullFlip {q : Variance} (m₀ : Nat)
    {x y : Value} (c : GenChain D Δ Γ q x y) (hnorm : c.Normal) (hff : c.FlipFree)
    (hor : AllArgableOrRefl c) (h : c.decl < m₀ + 1) {wn}
    (hnf : GenChain.normaliseFullFlip (m₀ + 1) c h = .inr wn) :
    wn.1.asAdtArg?.isSome = true := by
  have hg := normaliseFullFlip_allArgable m₀ c hnorm hff hor h
  rw [hnf] at hg
  exact asAdtArg?_isSome_of_allArgable wn.1 hg

/-! ## (A) — the piercing lemma: an extracted ADT header is `AllArgableOrRefl`

`asAdtHeader?` hands each element's `adt ≤ adt` derivation over unchanged, up to a
`Gen.castParts` / `GenChain.castEnds` identity.  So the extracted element is
*argable* whenever the extraction fired at all:

* `base` — the extracted element is a `base` between two folded ADTs, so
  `base_adt_asAdtArg?_isSome` applies unless it is a top-level refl;
* `subst` — the extraction's own arm rebuilds the element over `.adt wσ.1 …`, and
  `Gen.asAdtArg?` on a `subst` fires **exactly** when the block type is `.adt`.
  ⭐ No `Value.substDecl`-preserves-the-top-constructor lemma is needed: the
  extraction *structure* supplies `σ = .adt` directly, because `asAdtHeader?`'s
  `subst` arm only fires under `σ.adtArgs? = some wσ` and then rebuilds over
  `.adt wσ.1 …`;
* `declSub` — likewise, and the extraction only fires under `wc.1 = wp.1`, which
  is precisely `asAdtArg?`'s own `dif` guard;
* `flip` / `both` — `asAdtArg?` and `isRefl?` both commute with the wrapper, and
  `isRefl?` on `both` fires when *either* side does, which is what keeps the
  disjunction closed (an argable-or-refl pair is again argable-or-refl).

⚠ Every statement is in **goal position** on a motive over the `Option`
(`OnSome`), because `Gen.asAdtHeader?` and `Gen.asAdtArg?` are tactic-mode
definitions with no usable equation lemma in hypothesis position (RULE 58). -/

/-- A property of an `Option`'s payload only — the goal-position motive for the
    tactic-mode `asAdtHeader?` / `asAdtArg?` definitions. -/
def OnSome {α : Type u} (P : α → Prop) : Option α → Prop
  | none => True
  | some a => P a

/-- `Gen.castParts` is an identity carrying non-`rfl` endpoint equations, so the
    kernel cannot reduce it; this lifts `asAdtArg?`'s `.isSome` across it. -/
theorem castParts_asAdtArg?_isSome {q : Variance} {x x' y y' : Value}
    (hx : x = x') (hy : y = y') (g : Gen D Δ Γ q x y) :
    (Gen.castParts hx hy g).1.asAdtArg?.isSome = g.asAdtArg?.isSome := by
  subst hx; subst hy; rfl

/-- The same for `Gen.isRefl?`. -/
theorem castParts_isRefl?_isSome {q : Variance} {x x' y y' : Value}
    (hx : x = x') (hy : y = y') (g : Gen D Δ Γ q x y) :
    (Gen.castParts hx hy g).1.isRefl?.isSome = g.isRefl?.isSome := by
  subst hx; subst hy; rfl

/-- The chain-level cast is an identity too. -/
theorem castEnds_allArgableOrRefl {q : Variance} {x x' y y' : Value}
    (hx : x = x') (hy : y = y') (c : GenChain D Δ Γ q x y)
    (h : AllArgableOrRefl c) :
    AllArgableOrRefl (GenChain.castEnds hx hy c).1 := by
  subst hx; subst hy; exact h

/-- A folded-ADT `base` element is argable or a top-level refl. -/
theorem base_argableOrRefl {q : Variance}
    {T : String} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (h : SubtypeVT D Δ Γ q (.adt T αs τs) (.adt T αs' τs')) :
    (Gen.base h).asAdtArg?.isSome = true ∨ (Gen.base h).isRefl?.isSome = true := by
  cases hr : (Gen.base h).isRefl? with
  | none => exact Or.inl (base_adt_asAdtArg?_isSome h hr)
  | some _ => exact Or.inr rfl

/-- `asAdtArg?` commutes with `Gen.flip`. -/
theorem flip_asAdtArg?_isSome {q : Variance} {x y : Value} (g : Gen D Δ Γ q x y) :
    (Gen.flip g).asAdtArg?.isSome = g.asAdtArg?.isSome := by
  show (Gen.asAdtArg? (Gen.flip g)).isSome = _
  rw [Gen.asAdtArg?]
  split
  · next h => rw [h]; rfl
  · next h => rw [h]; rfl

/-- `isRefl?` commutes with `Gen.flip`. -/
theorem flip_isRefl?_isSome {q : Variance} {x y : Value} (g : Gen D Δ Γ q x y) :
    (Gen.flip g).isRefl?.isSome = g.isRefl?.isSome := by
  show (Gen.isRefl? (Gen.flip g)).isSome = _
  rw [Gen.isRefl?]
  split
  · next h => rw [h]; rfl
  · next h => rw [h]; rfl

/-- `asAdtArg?` on `Gen.both` fires when both halves do. -/
theorem both_asAdtArg?_isSome {x y : Value} (g : Gen D Δ Γ .covariant x y)
    (g' : Gen D Δ Γ .covariant y x) (h : g.asAdtArg?.isSome = true)
    (h' : g'.asAdtArg?.isSome = true) :
    (Gen.both g g').asAdtArg?.isSome = true := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h'
  show (Gen.asAdtArg? (Gen.both g g')).isSome = true
  rw [Gen.asAdtArg?, hw, hv]
  rfl

/-- `isRefl?` on `Gen.both` fires when the LEFT half does. -/
theorem both_isRefl?_isSome_left {x y : Value} (g : Gen D Δ Γ .covariant x y)
    (g' : Gen D Δ Γ .covariant y x) (h : g.isRefl?.isSome = true) :
    (Gen.both g g').isRefl?.isSome = true := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  show (Gen.isRefl? (Gen.both g g')).isSome = true
  rw [Gen.isRefl?, hw]
  rfl

/-- `isRefl?` on `Gen.both` fires when the RIGHT half does. -/
theorem both_isRefl?_isSome_right {x y : Value} (g : Gen D Δ Γ .covariant x y)
    (g' : Gen D Δ Γ .covariant y x) (h : g'.isRefl?.isSome = true) :
    (Gen.both g g').isRefl?.isSome = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  show (Gen.isRefl? (Gen.both g g')).isSome = true
  rw [Gen.isRefl?, hv]
  cases hg : g.isRefl? with
  | none => rfl
  | some w => rfl

/-- ⭐ **(A), element level: whatever `Gen.asAdtHeader?` extracts is argable or a
    top-level refl.** -/
theorem asAdtHeader?_argableOrRefl {q : Variance} :
    {x y : Value} → (g : Gen D Δ Γ q x y) →
    OnSome (fun w => w.hdr.asAdtArg?.isSome = true ∨ w.hdr.isRefl?.isSome = true)
      g.asAdtHeader?
  | _, _, .base h => by
      simp only [Gen.asAdtHeader?]
      split
      · trivial
      · next w _ => exact base_argableOrRefl w.hdr
  | _, _, .subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps => by
      simp only [Gen.asAdtHeader?]
      split
      · trivial
      · next wσ _ =>
          refine Or.inl ?_
          rw [castParts_asAdtArg?_isSome]
          rfl
  | _, _, .declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p hwc hwp => by
      simp only [Gen.asAdtHeader?]
      split
      · next wc wp _ =>
          split
          · refine Or.inl ?_
            rw [castParts_asAdtArg?_isSome]
            rw [Gen.asAdtArg?]
            rw [dif_pos rfl]
            rfl
          · trivial
      · trivial
  | _, _, .flip g => by
      have ih := asAdtHeader?_argableOrRefl g
      simp only [Gen.asAdtHeader?]
      split
      · trivial
      · next w heq =>
          rw [heq] at ih
          rcases ih with ih | ih
          · exact Or.inl (by rw [flip_asAdtArg?_isSome]; exact ih)
          · exact Or.inr (by rw [flip_isRefl?_isSome]; exact ih)
  | _, _, .both g g' => by
      have ih := asAdtHeader?_argableOrRefl g
      have ih' := asAdtHeader?_argableOrRefl g'
      simp only [Gen.asAdtHeader?]
      split
      · next w v hw hv =>
          rw [hw] at ih
          rw [hv] at ih'
          rcases ih with ih | ih
          · rcases ih' with ih' | ih'
            · refine Or.inl (both_asAdtArg?_isSome _ _ ih ?_)
              rw [castParts_asAdtArg?_isSome]
              exact ih'
            · refine Or.inr (both_isRefl?_isSome_right _ _ ?_)
              rw [castParts_isRefl?_isSome]
              exact ih'
          · exact Or.inr (both_isRefl?_isSome_left _ _ ih)
      · trivial

/-- ⭐ **(A), chain level: `GenChain.asAdtHeader?` extracts an `AllArgableOrRefl`
    header chain.**  Elementwise `asAdtHeader?_argableOrRefl`, lifted through the
    `.single` / `.cons` recursion and the `castEnds` identity. -/
theorem chain_asAdtHeader?_allArgableOrRefl {q : Variance} :
    {x y : Value} → (c : GenChain D Δ Γ q x y) →
    OnSome (fun hd => AllArgableOrRefl hd.hdr) c.asAdtHeader?
  | _, _, .single g => by
      have he := asAdtHeader?_argableOrRefl g
      simp only [GenChain.asAdtHeader?]
      split
      · trivial
      · next w heq =>
          rw [heq] at he
          exact he
  | _, _, .cons g c => by
      have he := asAdtHeader?_argableOrRefl g
      have ih := chain_asAdtHeader?_allArgableOrRefl c
      simp only [GenChain.asAdtHeader?]
      split
      · next w v hw hv =>
          rw [hw] at he
          rw [hv] at ih
          exact ⟨he, castEnds_allArgableOrRefl _ _ _ ih⟩
      · trivial

/-! ## (B) — ⭐ the extracted header is `Normal`, with NO hypothesis

RULE 49 applied to `Gen.handOut?`: it fires **only** on a `subst` whose block type
is `.var` / `.lit` / `.bot`, and recursively through `flip` / `both`.  The
extraction's `subst` and `declSub` arms rebuild the element over `.adt wσ.1 …`
(that is the very condition under which they fire at all), so the extracted
element is never handoutable — and `base` never is.  ⇒ `hd.hdr.Normal` is
**unconditional**; it does not have to be transported from `w.1.Normal`. -/

/-- `handOut?` across the element cast. -/
theorem castParts_handOut?_none {q : Variance} {x x' y y' : Value}
    (hx : x = x') (hy : y = y') (g : Gen D Δ Γ q x y) (h : g.handOut? = none) :
    (Gen.castParts hx hy g).1.handOut? = none := by
  subst hx; subst hy; exact h

/-- `Normal` across the chain cast. -/
theorem castEnds_normal {q : Variance} {x x' y y' : Value}
    (hx : x = x') (hy : y = y') (c : GenChain D Δ Γ q x y) (h : c.Normal) :
    (GenChain.castEnds hx hy c).1.Normal := by
  subst hx; subst hy; exact h

/-- ⭐ **(B), element level: whatever `Gen.asAdtHeader?` extracts is never
    handoutable.** -/
theorem asAdtHeader?_handOut?_none {q : Variance} :
    {x y : Value} → (g : Gen D Δ Γ q x y) →
    OnSome (fun w => w.hdr.handOut? = none) g.asAdtHeader?
  | _, _, .base h => by
      simp only [Gen.asAdtHeader?]
      split
      · trivial
      · next w _ => rfl
  | _, _, .subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps => by
      simp only [Gen.asAdtHeader?]
      split
      · trivial
      · next wσ _ => exact castParts_handOut?_none _ _ _ rfl
  | _, _, .declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p hwc hwp => by
      simp only [Gen.asAdtHeader?]
      split
      · next wc wp _ =>
          split
          · exact castParts_handOut?_none _ _ _ rfl
          · trivial
      · trivial
  | _, _, .flip g => by
      have ih := asAdtHeader?_handOut?_none g
      simp only [Gen.asAdtHeader?]
      split
      · trivial
      · next w heq =>
          rw [heq] at ih
          exact Gen.handOut?_flip_eq_none ih
  | _, _, .both g g' => by
      have ih := asAdtHeader?_handOut?_none g
      have ih' := asAdtHeader?_handOut?_none g'
      simp only [Gen.asAdtHeader?]
      split
      · next w v hw hv =>
          rw [hw] at ih
          rw [hv] at ih'
          exact Gen.handOut?_both_eq_none ih (castParts_handOut?_none _ _ _ ih')
      · trivial

/-- ⭐ **(B), chain level: the extracted header chain is `Normal`, with no
    hypothesis at all.** -/
theorem chain_asAdtHeader?_normal {q : Variance} :
    {x y : Value} → (c : GenChain D Δ Γ q x y) →
    OnSome (fun hd => hd.hdr.Normal) c.asAdtHeader?
  | _, _, .single g => by
      have he := asAdtHeader?_handOut?_none g
      simp only [GenChain.asAdtHeader?]
      split
      · trivial
      · next w heq =>
          rw [heq] at he
          exact he
  | _, _, .cons g c => by
      have he := asAdtHeader?_handOut?_none g
      have ih := chain_asAdtHeader?_normal c
      simp only [GenChain.asAdtHeader?]
      split
      · next w v hw hv =>
          rw [hw] at he
          rw [hv] at ih
          exact ⟨he, castEnds_normal _ _ _ ih⟩
      · trivial

end HeaderReach
end BorrowCheck.BC

namespace BorrowCheck.BC
namespace HeaderReach
#print axioms wallChain_presents_wall
#print axioms normalisedArg_reachable
#print axioms wallHeaderNormalised_asAdtArg?_isSome
#print axioms base_adt_asAdtArg?_isSome
#print axioms asAdtArg?_isSome_of_allArgable
#print axioms normaliseFull_eq_dropRefls_of_normal
#print axioms pushFlips_eq_self_of_flipFree
#print axioms normaliseFullFlip_cons_self
end HeaderReach
end BorrowCheck.BC
