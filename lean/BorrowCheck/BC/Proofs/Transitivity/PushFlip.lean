/-
  BorrowCheck.BC.Proofs.Transitivity.PushFlip — the **fourth** normalisation pass.

  §68.4 of `reports/report-nodes-gate-agent.md` identified a *representation*
  gap in the element views: `Gen.flip (.base h)` and `Gen.base h.reverseVariance`
  denote the same derivation, and `Gen.both (.base h) (.base h')` and
  `Gen.base (.invariant …)` denote the same derivation, but eleven of the
  fourteen element views match on the **constructor**, so they catch the second
  of each pair and miss the first.  That is residue rows R3 and R4.

  The fix is a normalisation step that pushes a `flip`/`both` whose arguments are
  `base` elements into a single `base` element.  §68.4 also recorded why it
  cannot live in `Gen.handOut?`: that view's contract is
  `g'.declSize < g.declSize`, and `Gen.declSize (.flip g) = g.declSize`, which
  for a `base` is `0` — the step would have to prove `0 < 0`.  So it gets its own
  measure, `Gen.flipCount`, and its own loop.

  Two facts make the pass cheap:

  * it is **measure-neutral** on `comp₁` and `comp₂` and *non-increasing* on
    `comp₃` (merging two `base`s into one invariant `base` saves a rule
    application), so the loop composes with the existing `MLe` without a new
    ordering argument; and
  * it **preserves `Normal` and `NoRefl`**, so it can be appended after
    `GenChain.normaliseFull` rather than interleaved with it.

  ⚠ One thing it does *not* preserve is `List.Sublist` on the node list:
  `SubtypeVT.reverseVariance` **swaps** the two halves of an invariant
  comparison, so `(Gen.flip (.base (.invariant h₀ h₁)))` and its pushed form hold
  the same node occurrences in the opposite order.  `GenNodesBase`'s header
  anticipated exactly this ("the invariant must then be phrased over
  `List.Subperm` rather than `List.Sublist`"), and `GenChain.Fresh` is
  `Subperm`-stable (`GenChain.Fresh.of_subperm`), so `Normalised`'s node field —
  the **fifth** of its seven, not the last — is weakened from `Sublist` to
  `Subperm`; the only two consumers, `Normalised.fresh` and
  `GenChain.comp₁_le_of_nodes_subperm`, need nothing more than `⊆`.
-/
import BorrowCheck.BC.Proofs.Transitivity.BlockAdtShaped

namespace BorrowCheck.BC

/-! ## The measure of the pass -/

/-- **The number of `flip`/`both` constructors an element carries.**  The pass's
    own measure: every step removes one and adds none. -/
def Gen.flipCount {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : Gen D Δ Γ p a b → Nat
  | .base _ => 0
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ _ => 0
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => 0
  | .flip g => 1 + g.flipCount
  | .both g g' => 1 + g.flipCount + g'.flipCount

/-- The same, over a chain. -/
def GenChain.flipCount {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : GenChain D Δ Γ p a b → Nat
  | .single g => g.flipCount
  | .cons g c => g.flipCount + c.flipCount

/-! ## Reflexivity survives the push

The two rewrites are `.flip (.base h) ↦ .base h.reverseVariance` and
`.both (.base (.covariant h₀)) (.base (.covariant h₁)) ↦ .base (.invariant h₀ h₁)`.
Neither creates a `Subtype-Refl` head where there was none: the first keeps the
premise it was given and the second keeps the *first* of the two, which is
exactly the one `Gen.isRefl?` reads. -/

/-- **Merging two covariant `base` elements into one invariant `base` element
    does not make it reflexivity.**  `Gen.isRefl?` on a `both` reads the *first*
    component, and the merge keeps it in first position. -/
theorem Gen.isRefl?_base_invariant {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} {h₀ : SubtypeT D Δ Γ a b} {h₁ : SubtypeT D Δ Γ b a}
    (hn : (Gen.both (Γ := Γ) (.base (.covariant h₀)) (.base (.covariant h₁))).isRefl?
      = none) :
    (Gen.base (Γ := Γ) (p := .invariant) (.invariant h₀ h₁)).isRefl? = none := by
  have h0 := Gen.isRefl?_of_both_eq_none hn
  have h1 := Gen.isRefl?_of_both_eq_none_right hn
  cases h₀ with
  | refl he => exact absurd h0 (Option.some_ne_none _)
  | _ =>
      cases h₁ with
      | refl he => exact absurd h1 (Option.some_ne_none _)
      | _ => rfl

/-! ## The step

Exactly the shape of `Gen.handOut?`: `some` on a redex, `none` otherwise,
together with everything the loop and its callers need.  `npromoAt` and
`declSize` are **equal**, not merely bounded, which is what makes the pass
compose with the existing `MLe` for free. -/

/-- **Pushing one `flip`/`both` into a `base` element.**  `none` when the element
    holds no redex — which, for a `Normal` chain, is the `FlipFree` certificate
    the coverage argument wants. -/
noncomputable def Gen.pushFlip? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : (g : Gen D Δ Γ p a b) →
    Option { g' : Gen D Δ Γ p a b //
      g'.npromoAt = g.npromoAt ∧ g'.declSize = g.declSize ∧ g'.mass ≤ g.mass ∧
      g'.flipCount < g.flipCount ∧
      (∀ s ∈ g'.roots, Roots.Covers g.roots s) ∧ g'.nodes.Subperm g.nodes ∧
      (g.handOut? = none → g'.handOut? = none) ∧
      (g.isRefl? = none → g'.isRefl? = none) ∧
      (∀ S : GenKinds, g.Uses S → g'.Uses S) ∧
      (TwentiethView.Gen.BlockAdtShaped g →
        TwentiethView.Gen.BlockAdtShaped g') }
  | .base _ => none
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ _ => none
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => none
  | .flip (.base h) =>
      match hres : (Gen.base h.reverseVariance).isRefl? with
      | some _ => none
      | none => by
          refine some ⟨.base h.reverseVariance, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            (fun _ _ => trivial), ?_⟩
          · simp only [Gen.npromoAt, SubtypeVT.npromo_reverseVariance]
          · rfl
          · simp only [Gen.mass, SubtypeVT.size_reverseVariance]
            exact Nat.le_refl _
          · simp only [Gen.flipCount]; omega
          · intro s hs
            simp only [Gen.roots] at hs ⊢
            exact Roots.Covers.refl (SubtypeVT.ofV_reverseVariance_subset h hs)
          · simpa only [Gen.nodes] using SubtypeVT.reverseVariance_nodes_subperm h
          · intro _; rfl
          · intro _; exact hres
          · intro _; trivial
  | .flip g₀ => (Gen.pushFlip? g₀).map fun w => by
      refine ⟨.flip w.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [Gen.npromoAt] using w.2.1
      · simpa only [Gen.declSize] using w.2.2.1
      · simpa only [Gen.mass] using w.2.2.2.1
      · have := w.2.2.2.2.1
        simp only [Gen.flipCount]; omega
      · simpa only [Gen.roots] using w.2.2.2.2.2.1
      · simpa only [Gen.nodes] using w.2.2.2.2.2.2.1
      · intro hh
        exact Gen.handOut?_flip_eq_none
          (w.2.2.2.2.2.2.2.1 (Gen.handOut?_of_flip_eq_none hh))
      · intro hr
        exact Gen.isRefl?_flip_eq_none
          (w.2.2.2.2.2.2.2.2.1 (Gen.isRefl?_of_flip_eq_none hr))
      · exact fun S hS =>
          Gen.Uses.flip hS (w.2.2.2.2.2.2.2.2.2.1 S (Gen.Uses.of_flip hS))
      · exact w.2.2.2.2.2.2.2.2.2.2
  | .both (.base (.covariant h₀)) (.base (.covariant h₁)) => by
      refine some ⟨.base (.invariant h₀ h₁), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        (fun _ _ => trivial), ?_⟩
      · rfl
      · rfl
      · simp only [Gen.mass, SubtypeVT.size]; omega
      · simp only [Gen.flipCount]; omega
      · intro s hs
        refine Roots.Covers.refl ?_
        simp only [Gen.roots, Root.ofV, List.mem_cons, List.not_mem_nil,
          or_false] at hs ⊢
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        exact hs
      · have hnd : (Gen.base (Γ := Γ) (p := .invariant)
            (.invariant h₀ h₁)).nodes
            = (Gen.both (Γ := Γ) (.base (.covariant h₀))
                (.base (.covariant h₁))).nodes := by
          simp only [Gen.nodes, SubtypeVT.nodes_invariant,
            SubtypeVT.nodes_covariant]
        rw [hnd]
      · intro _; rfl
      · exact Gen.isRefl?_base_invariant
      · intro _; trivial
  | .both g₀ g₁ =>
      match Gen.pushFlip? g₀, Gen.pushFlip? g₁ with
      | some w, _ => by
          refine some ⟨.both w.1 g₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_⟩
          · simp only [Gen.npromoAt, w.2.1]
          · simp only [Gen.declSize, w.2.2.1]
          · have := w.2.2.2.1
            simp only [Gen.mass]; omega
          · have := w.2.2.2.2.1
            simp only [Gen.flipCount]; omega
          · intro s hs
            simp only [Gen.roots, List.mem_append] at hs
            rcases hs with hs | hs
            · exact (w.2.2.2.2.2.1 s hs).mono (by
                simp only [Gen.roots]; exact List.subset_append_left _ _)
            · exact Roots.Covers.refl (by
                simp only [Gen.roots, List.mem_append]; exact Or.inr hs)
          · simp only [Gen.nodes]
            exact (w.2.2.2.2.2.2.1).append (List.Subperm.refl _)
          · intro hh
            exact Gen.handOut?_both_eq_none
              (w.2.2.2.2.2.2.2.1 (Gen.handOut?_of_both_eq_none hh).1)
              (Gen.handOut?_of_both_eq_none hh).2
          · intro hr
            exact Gen.isRefl?_both_eq_none
              (w.2.2.2.2.2.2.2.2.1 (Gen.isRefl?_of_both_eq_none hr))
              (Gen.isRefl?_of_both_eq_none_right hr)
          · exact fun S hS => Gen.Uses.both hS
              (w.2.2.2.2.2.2.2.2.2.1 S (Gen.Uses.of_both hS).1)
              (Gen.Uses.of_both hS).2
          · intro hb
            exact ⟨w.2.2.2.2.2.2.2.2.2.2 hb.1, hb.2⟩
      | none, some v => by
          refine some ⟨.both g₀ v.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_⟩
          · simp only [Gen.npromoAt, v.2.1]
          · simp only [Gen.declSize, v.2.2.1]
          · have := v.2.2.2.1
            simp only [Gen.mass]; omega
          · have := v.2.2.2.2.1
            simp only [Gen.flipCount]; omega
          · intro s hs
            simp only [Gen.roots, List.mem_append] at hs
            rcases hs with hs | hs
            · exact Roots.Covers.refl (by
                simp only [Gen.roots, List.mem_append]; exact Or.inl hs)
            · exact (v.2.2.2.2.2.1 s hs).mono (by
                simp only [Gen.roots]; exact List.subset_append_right _ _)
          · simp only [Gen.nodes]
            exact (List.Subperm.refl _).append (v.2.2.2.2.2.2.1)
          · intro hh
            exact Gen.handOut?_both_eq_none
              (Gen.handOut?_of_both_eq_none hh).1
              (v.2.2.2.2.2.2.2.1 (Gen.handOut?_of_both_eq_none hh).2)
          · intro hr
            exact Gen.isRefl?_both_eq_none (Gen.isRefl?_of_both_eq_none hr)
              (v.2.2.2.2.2.2.2.2.1 (Gen.isRefl?_of_both_eq_none_right hr))
          · exact fun S hS => Gen.Uses.both hS (Gen.Uses.of_both hS).1
              (v.2.2.2.2.2.2.2.2.2.1 S (Gen.Uses.of_both hS).2)
          · intro hb
            exact ⟨hb.1, v.2.2.2.2.2.2.2.2.2.2 hb.2⟩
      | none, none => none

/-- The tenth result component: every successful push preserves ADT-shaped
    declared block types. -/
theorem Gen.blockAdtShaped_of_pushFlip?_eq_some
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}
    {g : Gen D Δ Γ p a b} {w}
    (hb : TwentiethView.Gen.BlockAdtShaped g)
    (hw : Gen.pushFlip? g = some w) :
    TwentiethView.Gen.BlockAdtShaped w.1 := by
  exact Eq.rec
    (motive := fun _ _ => TwentiethView.Gen.BlockAdtShaped w.1)
    (w.2.2.2.2.2.2.2.2.2.2 hb) hw

/-! ## The pass, along a chain

Exactly the shape of `GenChain.handOut`: the *failure* carries information — that
no element holds a `flip`/`both` redex — and returning it as a certificate rather
than as `none` is what lets the dispatch read it. -/

/-- **No element of the chain holds a `flip`/`both` redex.**  The fourth
    normalisation certificate, alongside `Normal` and `NoRefl`.

    ⚠ **It does not mean "the chain holds no `flip`".**  `Gen.pushFlip?` only
    rewrites `.flip (.base …)` and `.both (.base (.covariant …))
    (.base (.covariant …))`; a `flip` over a **block** is not a redex, because
    pushing it would need `WfVariance D false p.reverse T_d σ` and the block
    carries it only at `p` (§70, `Step/Shapes.lean`).  So
    `(GenChain.single (Gen.flip (Gen.declSub …))).FlipFree` holds by `rfl`, and
    `Gen.fieldBlockContra` builds exactly that shape inside every contravariant
    field chain.  A consumer that needs "no `declSub`" must get it from
    `GenChain.AllUses`/`Reachable`, not from this. -/
def GenChain.FlipFree {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.pushFlip? = none
  | _, _, .cons g c => g.pushFlip? = none ∧ c.FlipFree

/-- **Pushing every redex the chain is ready to push**, or certifying that there
    is none.  `comp₁` and `comp₂` are *unchanged* and `comp₃` does not rise, so
    the step is an `MLe`; `Normal` and `NoRefl` are carried across, which is what
    lets the pass run **after** `GenChain.normaliseFull` rather than inside
    it. -/
noncomputable def GenChain.pushFlipStep {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    c.Normal → c.NoRefl →
    { c' : GenChain D Δ Γ p a b //
      c'.npromoAt = c.npromoAt ∧ c'.decl = c.decl ∧ c'.mass ≤ c.mass ∧
      c'.flipCount < c.flipCount ∧
      (∀ s ∈ c'.roots, Roots.Covers c.roots s) ∧ c'.nodes.Subperm c.nodes ∧
      c'.Normal ∧ c'.NoRefl ∧
      ∀ S : GenKinds, c.AllUses S → c'.AllUses S } ⊕' PLift c.FlipFree
  | _, _, .single g, hn, hr =>
      match hg : g.pushFlip? with
      | none => .inr ⟨hg⟩
      | some w =>
          .inl ⟨.single w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1,
            w.2.2.2.2.2.1, w.2.2.2.2.2.2.1,
            w.2.2.2.2.2.2.2.1 hn, w.2.2.2.2.2.2.2.2.1 hr,
            fun S hS => w.2.2.2.2.2.2.2.2.2.1 S hS⟩
  | _, _, .cons g t, hn, hr =>
      match hg : g.pushFlip?, GenChain.pushFlipStep t hn.2 hr.2 with
      | none, .inr hf => .inr ⟨hg, hf.down⟩
      | none, .inl v => by
          refine .inl ⟨.cons g v.1, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hn.1, ?_⟩,
            ⟨hr.1, ?_⟩, ?_⟩
          · simp only [GenChain.npromoAt, v.2.1]
          · simp only [GenChain.decl, v.2.2.1]
          · have := v.2.2.2.1
            simp only [GenChain.mass]; omega
          · have := v.2.2.2.2.1
            simp only [GenChain.flipCount]; omega
          · exact GenChain.covers_cons g.covers_self v.2.2.2.2.2.1
          · simp only [GenChain.nodes]
            exact (List.Subperm.refl _).append v.2.2.2.2.2.2.1
          · exact v.2.2.2.2.2.2.2.1
          · exact v.2.2.2.2.2.2.2.2.1
          · exact fun S hS => ⟨hS.1, v.2.2.2.2.2.2.2.2.2 S hS.2⟩
      | some w, .inr _ => by
          refine .inl ⟨.cons w.1 t, ?_, ?_, ?_, ?_, ?_, ?_,
            ⟨w.2.2.2.2.2.2.2.1 hn.1, hn.2⟩, ⟨w.2.2.2.2.2.2.2.2.1 hr.1, hr.2⟩, ?_⟩
          · simp only [GenChain.npromoAt, w.2.1]
          · simp only [GenChain.decl, w.2.2.1]
          · have := w.2.2.2.1
            simp only [GenChain.mass]; omega
          · have := w.2.2.2.2.1
            simp only [GenChain.flipCount]; omega
          · exact GenChain.covers_cons w.2.2.2.2.2.1 t.covers_self
          · simp only [GenChain.nodes]
            exact (w.2.2.2.2.2.2.1).append (List.Subperm.refl _)
          · exact fun S hS => ⟨w.2.2.2.2.2.2.2.2.2.1 S hS.1, hS.2⟩
      | some w, .inl v => by
          refine .inl ⟨.cons w.1 v.1, ?_, ?_, ?_, ?_, ?_, ?_,
            ⟨w.2.2.2.2.2.2.2.1 hn.1, v.2.2.2.2.2.2.2.1⟩,
            ⟨w.2.2.2.2.2.2.2.2.1 hr.1, v.2.2.2.2.2.2.2.2.1⟩, ?_⟩
          · simp only [GenChain.npromoAt, w.2.1, v.2.1]
          · simp only [GenChain.decl, w.2.2.1, v.2.2.1]
          · have := w.2.2.2.1
            have := v.2.2.2.1
            simp only [GenChain.mass]; omega
          · have := w.2.2.2.2.1
            have := v.2.2.2.2.1
            simp only [GenChain.flipCount]; omega
          · exact GenChain.covers_cons w.2.2.2.2.2.1 v.2.2.2.2.2.1
          · simp only [GenChain.nodes]
            exact (w.2.2.2.2.2.2.1).append v.2.2.2.2.2.2.1
          · exact fun S hS => ⟨w.2.2.2.2.2.2.2.2.2.1 S hS.1,
              v.2.2.2.2.2.2.2.2.2 S hS.2⟩

/-- **Pushing to a fixpoint.**  Ordered by `GenChain.flipCount`, which the step
    strictly decreases and nothing else in the pass touches.  Nothing rises, so
    the result is an `MLe` — the shape the dispatch composes with. -/
noncomputable def GenChain.pushFlips {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : (n : Nat) → {a b : Value} → (c : GenChain D Δ Γ p a b) →
    c.Normal → c.NoRefl → c.flipCount < n →
    { c' : GenChain D Δ Γ p a b //
      MLe c'.measure c.measure ∧ c'.Normal ∧ c'.NoRefl ∧ c'.FlipFree ∧
      (∀ s ∈ c'.roots, Roots.Covers c.roots s) ∧ c'.nodes.Subperm c.nodes ∧
      ∀ S : GenKinds, c.AllUses S → c'.AllUses S }
  | 0, _, _, _, _, _, h => absurd h (by omega)
  | n + 1, _, _, c, hn, hr, h =>
      match GenChain.pushFlipStep c hn hr with
      | .inr hf => ⟨c, MLe.rfl _, hn, hr, hf.down, c.covers_self,
          List.Subperm.refl _, fun _ hS => hS⟩
      | .inl w =>
          let r := GenChain.pushFlips n w.1 w.2.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.2.1
            (by have := w.2.2.2.2.1; omega)
          ⟨r.1, MLe.trans r.2.1
              (MLe.of_le (Nat.le_of_eq w.2.1) (Nat.le_of_eq w.2.2.1) w.2.2.2.1),
            r.2.2.1, r.2.2.2.1, r.2.2.2.2.1,
            GenChain.covers_trans r.2.2.2.2.2.1 w.2.2.2.2.2.1,
            List.Subperm.trans r.2.2.2.2.2.2.1 w.2.2.2.2.2.2.1,
            fun S hS => r.2.2.2.2.2.2.2 S (w.2.2.2.2.2.2.2.2.2 S hS)⟩

/-- **Full normalisation, with the fourth pass.**  `GenChain.normaliseFull`
    followed by `GenChain.pushFlips`.  This is what `composeFuel` runs, and its
    `.inr` payload is `Normalised`.

    ⚠ The node clause is `Subperm`, not `Sublist` — see the module header. -/
noncomputable def GenChain.normaliseFullFlip {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    (n : Nat) → {a b : Value} → (c : GenChain D Δ Γ p a b) → c.decl < n →
    { g : Gen D Δ Γ p a b // MLe (GenChain.single g).measure c.measure ∧
      (GenChain.single g).nodes.Sublist c.nodes } ⊕'
    { c' : GenChain D Δ Γ p a b //
      MLe c'.measure c.measure ∧ c'.Normal ∧ c'.NoRefl ∧
      (∀ s ∈ c'.roots, Roots.Covers c.roots s) ∧ c'.nodes.Subperm c.nodes ∧
      c'.FlipFree ∧ ∀ S : GenKinds, c.AllUses S → c'.AllUses S }
  | n, _, _, c, h =>
      match GenChain.normaliseFull n c h with
      | .inl g => .inl g
      | .inr w =>
          let r := GenChain.pushFlips (w.1.flipCount + 1) w.1 w.2.2.1 w.2.2.2.1
            (Nat.lt_succ_self _)
          .inr ⟨r.1, MLe.trans r.2.1 w.2.1, r.2.2.1, r.2.2.2.1,
            GenChain.covers_trans r.2.2.2.2.2.1 w.2.2.2.2.1,
            List.Subperm.trans r.2.2.2.2.2.2.1 w.2.2.2.2.2.1.subperm,
            r.2.2.2.2.1,
            fun S hS => r.2.2.2.2.2.2.2 S (w.2.2.2.2.2.2 S hS)⟩

section Audit

#print axioms BorrowCheck.BC.Gen.blockAdtShaped_of_pushFlip?_eq_some

end Audit

end BorrowCheck.BC
