/-
  BorrowCheck.BC.Proofs.Transitivity.Step.Shapes — the two clean shapes.

  A box and a tuple are the only shapes related by exactly one structural rule
  (plus `Subtype-Refl`), so their descents are the simplest in the development
  and are the template every other descent follows: `Prop` inversion, shape
  discovery, total descent, then the `Gen`-level combination.
-/
import BorrowCheck.BC.Proofs.Transitivity.Step.Normalise

namespace BorrowCheck.BC

/-! ## Descending a box

The first uniform shape.  It is written in four layers, and every other shape
follows the same four:

* `Subtype.box_inv` / `SubtypeV.box_inv` — `Prop` inversion, needed by the
  `declSub` elements, whose justification lives in `Prop`.
* `SubtypeT.asBox?` — *shape discovery*: the chain's intermediate values are not
  known, so each element has to say what shape the next value has.
* `SubtypeT.descBox` / `SubtypeVT.descBox` — *descent* at shapes that are already
  known, which is total.
* `Gen.asBox?` — the two combined, at the level the chain works with.

Splitting discovery from descent is what keeps the per-rule case analysis to one
line per shape: `cases … with | … | _ => simp_all` refutes the other seventeen
rules from their equality premises, exactly as `Subtype.adt_inv` does. -/

/-- **Inverting `Subtype-Box`.**  Only `Subtype-Refl` and `Subtype-Box` relate two
    boxes. -/
theorem Subtype.box_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (h : Subtype D Δ Γ (.box a) (.box b)) : Subtype D Δ Γ a b := by
  cases h with
  | refl heq =>
      injection heq with hab
      subst hab
      exact .refl rfl
  | box hv hv' h' =>
      injection hv with ha
      injection hv' with hb
      subst ha; subst hb
      exact h'
  | _ => simp_all

/-- The variance-indexed companion of `Subtype.box_inv`. -/
theorem SubtypeV.box_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeV D Δ Γ p (.box a) (.box b)) :
    SubtypeV D Δ Γ p a b := by
  cases h with
  | covariant h => exact .covariant h.box_inv
  | contravariant h => exact .contravariant h.box_inv
  | invariant h h' => exact .invariant h.box_inv h'.box_inv

/-- Whether a derivation is an application of `Subtype-Refl`.  Descending one is
    the only descent that does not shrink it, so the steps that need a strict
    decrease ask for this to be `false` — which `GenChain.dropRefl?` guarantees. -/
def SubtypeT.isReflB {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} :
    SubtypeT D Δ Γ a b → Bool
  | .refl _ => true
  | _ => false

/-- The `SubtypeVT` companion, agreeing with `Gen.isRefl?` on `base` elements. -/
def SubtypeVT.isReflB {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : SubtypeVT D Δ Γ p a b → Bool
  | .covariant h => h.isReflB
  | .contravariant h => h.isReflB
  | .invariant h _ => h.isReflB

/-- **Shape discovery for a box.**  What an element says about the value at its
    other end, when it is a `Subtype-Box` node. -/
def SubtypeT.asBox? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} :
    SubtypeT D Δ Γ a b →
    Option ((τ : Value) ×' (τ' : Value) ×' PLift (a = .box τ) ×' PLift (b = .box τ'))
  | .box hv hv' _ => some ⟨_, _, ⟨hv⟩, ⟨hv'⟩⟩
  | _ => none

/-- **Descending a box, at known shapes.**  Total: `Subtype-Refl` and
    `Subtype-Box` are the only rules that relate two boxes. -/
def SubtypeT.descBox {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SubtypeT D Δ Γ (.box τ) (.box τ')) :
    { h' : SubtypeT D Δ Γ τ τ' // h'.npromo ≤ h.npromo ∧ h'.size ≤ h.size ∧
      (h.isReflB = false → h'.size < h.size) } := by
  cases h with
  | refl heq =>
      injection heq with hττ'
      subst hττ'
      exact ⟨.refl rfl, Nat.le_refl _, Nat.le_refl _, by simp [SubtypeT.isReflB]⟩
  | box hv hv' h' =>
      injection hv with hτ
      injection hv' with hτ'
      subst hτ; subst hτ'
      exact ⟨h', Nat.le_refl _, by simp only [SubtypeT.size]; omega,
        fun _ => by simp only [SubtypeT.size]; omega⟩
  | _ => exfalso; simp_all

/-- **The roots obligation of the `SubtypeT` box descent.**  `Subtype-Box`
    returns its own premise, which is a child; `Subtype-Refl` builds a *fresh*
    `Subtype-Refl` at the smaller type, which holds no ADT-unfolding node
    (§55.6).  Both disjuncts of `Roots.Covers` are used, and neither is slack. -/
theorem SubtypeT.descBox_covered {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SubtypeT D Δ Γ (.box τ) (.box τ')) :
    Roots.Covers [Root.sub h] (Root.sub h.descBox.1) := by
  cases h with
  | refl heq =>
      have hτ : τ = τ' := by injection heq
      subst hτ
      refine Roots.Covers.of_npromo_zero ?_
      simp [SubtypeT.descBox, Root.npromo, SubtypeT.npromo]
  | box hv hv' h' =>
      injection hv with hτ
      injection hv' with hτ'
      subst hτ; subst hτ'
      have hs : Roots.Covers [Root.sub (SubtypeT.box hv hv' h')]
          (Root.sub (SubtypeT.box hv hv' h')) := Roots.Covers.refl (by simp)
      refine hs.child ?_
      simp [SubtypeT.descBox, Root.children]
  | _ => exfalso; simp_all

/-- **Descending a box at a variance.** -/
def SubtypeVT.descBox {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ τ' : Value} (h : SubtypeVT D Δ Γ p (.box τ) (.box τ')) :
    { h' : SubtypeVT D Δ Γ p τ τ' // h'.npromo ≤ h.npromo ∧ h'.size ≤ h.size ∧
      (h.isReflB = false → h'.size < h.size) } := by
  cases h with
  | covariant h₀ =>
      have w := h₀.descBox
      exact ⟨.covariant w.1, w.2.1, by simp only [SubtypeVT.size]; omega,
        fun hnr => by
          have := w.2.2.2 hnr
          simp only [SubtypeVT.size]
          omega⟩
  | contravariant h₀ =>
      have w := h₀.descBox
      exact ⟨.contravariant w.1, w.2.1, by simp only [SubtypeVT.size]; omega,
        fun hnr => by
          have := w.2.2.2 hnr
          simp only [SubtypeVT.size]
          omega⟩
  | invariant h₀ h₁ =>
      have w := h₀.descBox
      have v := h₁.descBox
      exact ⟨.invariant w.1 v.1,
        by simp only [SubtypeVT.npromo]; have := w.2.1; have := v.2.1; omega,
        by simp only [SubtypeVT.size]; have := w.2.2.1; have := v.2.2.1; omega,
        fun hnr => by
          have := w.2.2.2 hnr
          have := v.2.2.1
          simp only [SubtypeVT.size]
          omega⟩

/-- The variance-indexed companion: every root the descended premise holds is
    covered by the roots the element held. -/
theorem SubtypeVT.descBox_covered {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value} (h : SubtypeVT D Δ Γ p (.box τ) (.box τ')) :
    ∀ s ∈ Root.ofV h.descBox.1, Roots.Covers (Root.ofV h) s := by
  cases h with
  | covariant h₀ =>
      intro s hs
      simp only [SubtypeVT.descBox, Root.ofV, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      subst hs
      simpa only [Root.ofV] using h₀.descBox_covered
  | contravariant h₀ =>
      intro s hs
      simp only [SubtypeVT.descBox, Root.ofV, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      subst hs
      simpa only [Root.ofV] using h₀.descBox_covered
  | invariant h₀ h₁ =>
      intro s hs
      simp only [SubtypeVT.descBox, Root.ofV, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with hs | hs <;> subst hs
      · refine (h₀.descBox_covered).mono ?_
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        simp only [Root.ofV, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inl hx
      · refine (h₁.descBox_covered).mono ?_
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        simp only [Root.ofV, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inr hx

/-- `Gen.isRefl?` on a real element is exactly `SubtypeVT.isReflB`. -/
theorem Gen.isReflB_of_isRefl?_none {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {h : SubtypeVT D Δ Γ p a b}
    (hnr : (Gen.base h).isRefl? = none) : h.isReflB = false := by
  cases h with
  | covariant h₀ =>
      cases h₀ with
      | refl _ => simp [Gen.isRefl?] at hnr
      | _ => rfl
  | contravariant h₀ =>
      cases h₀ with
      | refl _ => simp [Gen.isRefl?] at hnr
      | _ => rfl
  | invariant h₀ _ =>
      cases h₀ with
      | refl _ => simp [Gen.isRefl?] at hnr
      | _ => rfl

/-- **Shape discovery for a box, at a variance.**  At `contravariant` the
    underlying derivation runs the other way, so the two shapes come back
    swapped. -/
def SubtypeVT.asBox? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : SubtypeVT D Δ Γ p a b →
    Option ((τ : Value) ×' (τ' : Value) ×' PLift (a = .box τ) ×' PLift (b = .box τ'))
  | .covariant h => h.asBox?
  | .contravariant h =>
      match h.asBox? with
      | none => none
      | some w => some ⟨w.2.1, w.1, w.2.2.2, w.2.2.1⟩
  | .invariant h _ => h.asBox?

/-- **Descending a real element into a box**, with the two shapes supplied as
    hypotheses so that they can be substituted away — the equations coming out of
    `SubtypeVT.asBox?` mention the derivation, so `subst` cannot be used on them
    in place (§42.4.2 of the report). -/
noncomputable def Gen.baseBox {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b τ τ' : Value} (h : SubtypeVT D Δ Γ p a b)
    (ha : a = .box τ) (hb : b = .box τ') (hnr : h.isReflB = false) :
    { g' : Gen D Δ Γ p τ τ' // Descends g'.measure (Gen.base h).measure ∧
      ∀ s ∈ g'.roots, Roots.Covers (Gen.base h).roots s } := by
  subst ha; subst hb
  refine ⟨.base h.descBox.1, ⟨?_, ?_, ?_, Or.inr ?_⟩, ?_⟩
  · have := h.descBox.2.1
    simp only [Gen.measure, Gen.npromoAt]
    omega
  · exact Nat.le_refl _
  · have := h.descBox.2.2.1
    simp only [Gen.measure, Gen.mass]
    omega
  · have := h.descBox.2.2.2 hnr
    simp only [Gen.measure, Gen.mass]
    omega
  · simpa only [Gen.roots] using h.descBox_covered

/-- **A chain element that descends into a box.**  `none` when the element is not
    a box at either end; otherwise the two shapes and the descended element, with
    the measure fact that orders the step.

    The hypothesis is what `GenChain.dropRefl?` provides: a `Subtype-Refl` node
    descends to another `Subtype-Refl` node of the same size, so it is the one
    element that would not pay for its own descent. -/
noncomputable def Gen.asBox? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) → g.isRefl? = none →
    Option ((τ : Value) ×' (τ' : Value) ×' PLift (a = .box τ) ×' PLift (b = .box τ') ×'
      { g' : Gen D Δ Γ p τ τ' // Descends g'.measure g.measure ∧
        ∀ s ∈ g'.roots, Roots.Covers g.roots s })
  | .base h, hnr =>
      match SubtypeVT.asBox? h with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2,
            Gen.baseBox h w.2.2.1.down w.2.2.2.down
              (Gen.isReflB_of_isRefl?_none hnr)⟩
  | .subst T_d (.box σ₀) αs αs' τs τs' hv hwf har hα hτsh hok ps, _ => by
      refine some ⟨σ₀.substDecl T_d αs τs, σ₀.substDecl T_d αs' τs',
        ⟨by rw [Value.substDecl]⟩, ⟨by rw [Value.substDecl]⟩,
        .subst T_d σ₀ αs αs' τs τs' hv.box_inv (Value.WellFormed.box_iff.mp hwf)
          har hα hτsh hok ps, ⟨?_, ?_, ?_, Or.inl ?_⟩, ?_⟩
      · exact Nat.le_refl _
      · simp only [Gen.measure, Gen.declSize, Value.box.sizeOf_spec]
        omega
      · exact Nat.le_refl _
      · simp only [Gen.measure, Gen.declSize, Value.box.sizeOf_spec]
        omega
      · intro s hs
        simp only [Gen.roots] at hs ⊢
        exact Roots.Covers.refl hs
  | .declSub T_d (.box c₀) (.box p₀) Γ_d αs τs hD hsub hok har_c har_p hwc hwp, _ => by
      refine some ⟨c₀.substDecl T_d αs τs, p₀.substDecl T_d αs τs,
        ⟨by rw [Value.substDecl]⟩, ⟨by rw [Value.substDecl]⟩,
        .declSub T_d c₀ p₀ Γ_d αs τs hD hsub.box_inv hok har_c har_p
          (Value.WellFormed.box_iff.mp hwc) (Value.WellFormed.box_iff.mp hwp),
        ⟨?_, ?_, ?_, Or.inl ?_⟩, ?_⟩
      · exact Nat.le_refl _
      · simp only [Gen.measure, Gen.declSize, Value.box.sizeOf_spec]
        omega
      · exact Nat.le_refl _
      · simp only [Gen.measure, Gen.declSize, Value.box.sizeOf_spec]
        omega
      · intro s hs
        simp only [Gen.roots, List.not_mem_nil] at hs
  | _, _ => none

/-! ### Descending a chain of boxes

The elements' shapes have to be stitched: the value between two elements is
discovered twice, once by each, and the two answers have to be identified before
the descended elements can be chained.  `GenChain.castStart` does that
identification — its two values are bound variables, so `subst` goes through,
which it does not for the projections coming out of `Gen.asBox?`. -/

/-- Moving a chain's left endpoint along an equation, keeping its measure and
    its roots. -/
def GenChain.castStart {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x y b : Value} (h : x = y) (c : GenChain D Δ Γ p y b) :
    { c' : GenChain D Δ Γ p x b // c'.measure = c.measure ∧ c'.roots = c.roots } := by
  subst h; exact ⟨c, rfl, rfl⟩

/-- **Descending a chain of boxes.**  `none` when some element is not a box at
    both ends — which is a case the construction still has to handle, not an
    error: a loan can appear strictly inside a chain whose endpoints are boxes. -/
noncomputable def GenChain.asBox? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) → c.NoRefl →
    Option ((τ : Value) ×' (τ' : Value) ×' PLift (a = .box τ) ×' PLift (b = .box τ') ×'
      { c' : GenChain D Δ Γ p τ τ' // Descends c'.measure c.measure ∧
        ∀ s ∈ c'.roots, Roots.Covers c.roots s })
  | _, _, .single g, hnr =>
      match g.asBox? hnr with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1,
            .single w.2.2.2.2.1, w.2.2.2.2.2⟩
  | _, _, .cons g c, hnr => by
      exact match g.asBox? hnr.1, c.asBox? hnr.2 with
        | some w, some v => by
            have hmm : w.2.1 = v.1 := by
              have h := (w.2.2.2.1.down).symm.trans v.2.2.1.down
              injection h
            refine some ⟨w.1, v.2.1, w.2.2.1, v.2.2.2.1,
              .cons w.2.2.2.2.1 (GenChain.castStart hmm v.2.2.2.2.1).1, ?_, ?_⟩
            · have hd := Descends.add w.2.2.2.2.2.1 v.2.2.2.2.2.1
              simp only [GenChain.measure_cons,
                (GenChain.castStart hmm v.2.2.2.2.1).2.1]
              exact hd
            · intro s hs
              simp only [GenChain.roots,
                (GenChain.castStart hmm v.2.2.2.2.1).2.2, List.mem_append] at hs
              rcases hs with hs | hs
              · refine (w.2.2.2.2.2.2 s hs).mono ?_
                intro x hx
                simp only [GenChain.roots, List.mem_append]
                exact Or.inl hx
              · refine (v.2.2.2.2.2.2 s hs).mono ?_
                intro x hx
                simp only [GenChain.roots, List.mem_append]
                exact Or.inr hx
        | _, _ => none

/-! ## Descending a tuple

The second — and last — *clean* shape: only `Subtype-Refl` and `Subtype-Tuple`
relate two tuples.  It differs from `box` in that the descent produces one chain
**per component**, so each recursive call is ordered against the parent
separately rather than by a sum: what has to hold is
`Descends (chain i).measure c.measure` for every `i`, not
`Descends (Σ chain i) c`.  The sum would be false — `n` components of a
derivation of size `1 + Σ sᵢ` have total size `n + Σ sᵢ`. -/

/-- A component of a tuple is strictly smaller than the tuple. -/
theorem Value.sizeOf_getElem_tuple_lt {σs : List Value} {i : Nat}
    (hi : i < σs.length) : sizeOf σs[i] < sizeOf (Value.tuple σs) := by
  have h := List.sizeOf_lt_of_mem (List.getElem_mem hi)
  simp only [Value.tuple.sizeOf_spec]
  omega

/-- The premise mass a component can consume is bounded by the tuple's. -/
theorem Values.declOccW_getElem_le (T_d : TypeDecl) (w : Nat → Nat) :
    ∀ (σs : List Value) (i : Nat) (hi : i < σs.length),
      Value.declOccW T_d w σs[i] ≤ Values.declOccW T_d w σs
  | σ :: σs, 0, _ => by
      simp only [Values.declOccW, List.getElem_cons_zero]
      omega
  | σ :: σs, i + 1, hi => by
      simp only [Values.declOccW, List.getElem_cons_succ]
      have := Values.declOccW_getElem_le T_d w σs i (by simpa using hi)
      omega

/-- **Inverting `Subtype-Tuple`.**  Only `Subtype-Refl` and `Subtype-Tuple` relate
    two tuples. -/
theorem Subtype.tuple_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τs τs' : List Value} (h : Subtype D Δ Γ (.tuple τs) (.tuple τs')) :
    ∃ _ : τs.length = τs'.length,
      ∀ i (hi : i < τs.length) (hi' : i < τs'.length),
        Subtype D Δ Γ τs[i] τs'[i] := by
  cases h with
  | refl heq =>
      injection heq with hττ'
      subst hττ'
      exact ⟨rfl, fun _ _ _ => Subtype.refl rfl⟩
  | tuple hv hv' hlen hs =>
      injection hv with hτ
      injection hv' with hτ'
      subst hτ; subst hτ'
      exact ⟨hlen, fun i hi _ => hs i hi⟩
  | _ => simp_all

/-- The variance-indexed companion of `Subtype.tuple_inv`. -/
theorem SubtypeV.tuple_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τs τs' : List Value}
    (h : SubtypeV D Δ Γ p (.tuple τs) (.tuple τs')) :
    τs.length = τs'.length ∧
      ∀ i (hi : i < τs.length) (hi' : i < τs'.length),
        SubtypeV D Δ Γ p τs[i] τs'[i] := by
  cases h with
  | covariant h =>
      obtain ⟨hlen, hs⟩ := h.tuple_inv
      exact ⟨hlen, fun i hi hi' => .covariant (hs i hi hi')⟩
  | contravariant h =>
      obtain ⟨hlen, hs⟩ := h.tuple_inv
      exact ⟨hlen.symm, fun i hi hi' => .contravariant (hs i hi' hi)⟩
  | invariant h h' =>
      obtain ⟨hlen, hs⟩ := h.tuple_inv
      obtain ⟨_, hs'⟩ := h'.tuple_inv
      exact ⟨hlen, fun i hi hi' => .invariant (hs i hi hi') (hs' i hi' hi)⟩

/-- **Shape discovery for a tuple.** -/
def SubtypeT.asTuple? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} :
    SubtypeT D Δ Γ a b →
    Option ((σs : List Value) ×' (σs' : List Value) ×'
      PLift (a = .tuple σs) ×' PLift (b = .tuple σs'))
  | .tuple hv hv' _ _ => some ⟨_, _, ⟨hv⟩, ⟨hv'⟩⟩
  | _ => none

/-- **Shape discovery for a tuple, at a variance.**  As for boxes,
    `contravariant` swaps the two shapes. -/
def SubtypeVT.asTuple? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : SubtypeVT D Δ Γ p a b →
    Option ((σs : List Value) ×' (σs' : List Value) ×'
      PLift (a = .tuple σs) ×' PLift (b = .tuple σs'))
  | .covariant h => h.asTuple?
  | .contravariant h =>
      match h.asTuple? with
      | none => none
      | some w => some ⟨w.2.1, w.1, w.2.2.2, w.2.2.1⟩
  | .invariant h _ => h.asTuple?

/-- **Descending a tuple, at known shapes.** -/
def SubtypeT.descTuple {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σs σs' : List Value} (h : SubtypeT D Δ Γ (.tuple σs) (.tuple σs')) :
    (_ : σs.length = σs'.length) ×'
    { hs : ∀ i (hi : i < σs.length) (hi' : i < σs'.length),
        SubtypeT D Δ Γ σs[i] σs'[i] //
      ∀ i (hi : i < σs.length) (hi' : i < σs'.length),
        (hs i hi hi').npromo ≤ h.npromo ∧ (hs i hi hi').size ≤ h.size ∧
          (h.isReflB = false → (hs i hi hi').size < h.size) } := by
  cases h with
  | refl heq =>
      injection heq with hσ
      subst hσ
      exact ⟨rfl, fun _ _ _ => .refl rfl, fun _ _ _ =>
        ⟨Nat.le_refl _, Nat.le_refl _, by simp [SubtypeT.isReflB]⟩⟩
  | tuple hv hv' hlen hs =>
      injection hv with h₀
      injection hv' with h₁
      subst h₀; subst h₁
      refine ⟨hlen, fun i hi _ => hs i hi, fun i hi _ => ⟨?_, ?_, fun _ => ?_⟩⟩
      · simp only [SubtypeT.npromo]
        exact le_sumUpTo (fun j hj => (hs j hj).npromo) i hi
      · have := le_sumUpTo (fun j hj => (hs j hj).size) i hi
        simp only [SubtypeT.size]
        omega
      · have := le_sumUpTo (fun j hj => (hs j hj).size) i hi
        simp only [SubtypeT.size]
        omega
  | _ => exfalso; simp_all

/-- **Descending a tuple at a variance.** -/
def SubtypeVT.descTuple {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {σs σs' : List Value} (h : SubtypeVT D Δ Γ p (.tuple σs) (.tuple σs')) :
    (_ : σs.length = σs'.length) ×'
    { hs : ∀ i (hi : i < σs.length) (hi' : i < σs'.length),
        SubtypeVT D Δ Γ p σs[i] σs'[i] //
      ∀ i (hi : i < σs.length) (hi' : i < σs'.length),
        (hs i hi hi').npromo ≤ h.npromo ∧ (hs i hi hi').size ≤ h.size ∧
          (h.isReflB = false → (hs i hi hi').size < h.size) } := by
  cases h with
  | covariant h₀ =>
      refine ⟨h₀.descTuple.1, fun i hi hi' => .covariant (h₀.descTuple.2.1 i hi hi'),
        fun i hi hi' => ⟨?_, ?_, fun hnr => ?_⟩⟩
      · exact (h₀.descTuple.2.2 i hi hi').1
      · have := (h₀.descTuple.2.2 i hi hi').2.1
        simp only [SubtypeVT.size]
        omega
      · have := (h₀.descTuple.2.2 i hi hi').2.2 hnr
        simp only [SubtypeVT.size]
        omega
  | contravariant h₀ =>
      refine ⟨h₀.descTuple.1.symm,
        fun i hi hi' => .contravariant (h₀.descTuple.2.1 i hi' hi),
        fun i hi hi' => ⟨?_, ?_, fun hnr => ?_⟩⟩
      · exact (h₀.descTuple.2.2 i hi' hi).1
      · have := (h₀.descTuple.2.2 i hi' hi).2.1
        simp only [SubtypeVT.size]
        omega
      · have := (h₀.descTuple.2.2 i hi' hi).2.2 hnr
        simp only [SubtypeVT.size]
        omega
  | invariant h₀ h₁ =>
      refine ⟨h₀.descTuple.1,
        fun i hi hi' => .invariant (h₀.descTuple.2.1 i hi hi') (h₁.descTuple.2.1 i hi' hi),
        fun i hi hi' => ⟨?_, ?_, fun hnr => ?_⟩⟩
      · have := (h₀.descTuple.2.2 i hi hi').1
        have := (h₁.descTuple.2.2 i hi' hi).1
        simp only [SubtypeVT.npromo]
        omega
      · have := (h₀.descTuple.2.2 i hi hi').2.1
        have := (h₁.descTuple.2.2 i hi' hi).2.1
        simp only [SubtypeVT.size]
        omega
      · have := (h₀.descTuple.2.2 i hi hi').2.2 hnr
        have := (h₁.descTuple.2.2 i hi' hi).2.1
        simp only [SubtypeVT.size]
        omega

/-- **The roots obligation of the `SubtypeT` tuple descent.**  `Subtype-Tuple`
    returns its `i`-th premise, a child by `Roots.mem_ofFam`; `Subtype-Refl`
    builds a fresh node-free one. -/
theorem SubtypeT.descTuple_covered {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σs σs' : List Value} (h : SubtypeT D Δ Γ (.tuple σs) (.tuple σs')) :
    ∀ i (hi : i < σs.length) (hi' : i < σs'.length),
      Roots.Covers [Root.sub h] (Root.sub (h.descTuple.2.1 i hi hi')) := by
  cases h with
  | refl heq =>
      intro i hi hi'
      have hσ : σs = σs' := by injection heq
      subst hσ
      refine Roots.Covers.of_npromo_zero ?_
      simp [SubtypeT.descTuple, Root.npromo, SubtypeT.npromo]
  | tuple hv hv' hlen hs =>
      intro i hi hi'
      injection hv with h₀
      injection hv' with h₁
      subst h₀; subst h₁
      have hc : Roots.Covers [Root.sub (SubtypeT.tuple hv hv' hlen hs)]
          (Root.sub (SubtypeT.tuple hv hv' hlen hs)) := Roots.Covers.refl (by simp)
      refine hc.child ?_
      simp only [SubtypeT.descTuple, Root.children]
      exact Roots.mem_ofFam _ (fun j hj => Root.sub (hs j hj)) i hi
  | _ => exfalso; simp_all

/-- The variance-indexed companion. -/
theorem SubtypeVT.descTuple_covered {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {σs σs' : List Value}
    (h : SubtypeVT D Δ Γ p (.tuple σs) (.tuple σs')) :
    ∀ i (hi : i < σs.length) (hi' : i < σs'.length),
      ∀ s ∈ Root.ofV (h.descTuple.2.1 i hi hi'), Roots.Covers (Root.ofV h) s := by
  cases h with
  | covariant h₀ =>
      intro i hi hi' s hs
      simp only [SubtypeVT.descTuple, Root.ofV, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      subst hs
      simpa only [Root.ofV] using h₀.descTuple_covered i hi hi'
  | contravariant h₀ =>
      intro i hi hi' s hs
      simp only [SubtypeVT.descTuple, Root.ofV, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      subst hs
      simpa only [Root.ofV] using h₀.descTuple_covered i hi' hi
  | invariant h₀ h₁ =>
      intro i hi hi' s hs
      simp only [SubtypeVT.descTuple, Root.ofV, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with hs | hs <;> subst hs
      · refine (h₀.descTuple_covered i hi hi').mono ?_
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        simp only [Root.ofV, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inl hx
      · refine (h₁.descTuple_covered i hi' hi).mono ?_
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        simp only [Root.ofV, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inr hx

/-- Moving an element's endpoints along equations, keeping its measure and its
    roots.  The element-level companion of `GenChain.castStart`; it is needed
    because `Value.substDecl` of a tuple is a `List.map`, and `List.getElem_map`
    has to be applied to the endpoints. -/
def Gen.cast {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y') (g : Gen D Δ Γ p x y) :
    { g' : Gen D Δ Γ p x' y' // g'.measure = g.measure ∧ g'.roots = g.roots } := by
  subst hx; subst hy; exact ⟨g, rfl, rfl⟩

/-- The same, with the three components stated separately — which is what the
    views bounded by `npromoAt` / `declSize` / `mass` need. -/
def Gen.castParts {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y') (g : Gen D Δ Γ p x y) :
    { g' : Gen D Δ Γ p x' y' //
      g'.npromoAt = g.npromoAt ∧ g'.declSize = g.declSize ∧ g'.mass = g.mass ∧
        g'.roots = g.roots } := by
  subst hx; subst hy; exact ⟨g, rfl, rfl, rfl, rfl⟩

/-- **Descending a real element into a tuple**, with the shapes as hypotheses. -/
noncomputable def Gen.baseTuple {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {σs σs' : List Value}
    (h : SubtypeVT D Δ Γ p a b) (ha : a = .tuple σs) (hb : b = .tuple σs')
    (hnr : h.isReflB = false) :
    (_ : σs.length = σs'.length) ×'
    { gs : ∀ i (hi : i < σs.length) (hi' : i < σs'.length),
        Gen D Δ Γ p σs[i] σs'[i] //
      ∀ i (hi : i < σs.length) (hi' : i < σs'.length),
        Descends (gs i hi hi').measure (Gen.base h).measure ∧
          ∀ s ∈ (gs i hi hi').roots, Roots.Covers (Gen.base h).roots s } := by
  subst ha; subst hb
  refine ⟨h.descTuple.1, fun i hi hi' => .base (h.descTuple.2.1 i hi hi'),
    fun i hi hi' => ⟨⟨?_, Nat.le_refl _, ?_, Or.inr ?_⟩, ?_⟩⟩
  · have := (h.descTuple.2.2 i hi hi').1
    simp only [Gen.measure, Gen.npromoAt]
    omega
  · have := (h.descTuple.2.2 i hi hi').2.1
    simp only [Gen.measure, Gen.mass]
    omega
  · have := (h.descTuple.2.2 i hi hi').2.2 hnr
    simp only [Gen.measure, Gen.mass]
    omega
  · simpa only [Gen.roots] using h.descTuple_covered i hi hi'

/-- **A chain element that descends into a tuple.** -/
noncomputable def Gen.asTuple? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) → g.isRefl? = none →
    Option ((σs : List Value) ×' (σs' : List Value) ×'
      PLift (a = .tuple σs) ×' PLift (b = .tuple σs') ×'
      (_ : σs.length = σs'.length) ×'
      { gs : ∀ i (hi : i < σs.length) (hi' : i < σs'.length),
          Gen D Δ Γ p σs[i] σs'[i] //
        ∀ i (hi : i < σs.length) (hi' : i < σs'.length),
          Descends (gs i hi hi').measure g.measure ∧
            ∀ s ∈ (gs i hi hi').roots, Roots.Covers g.roots s })
  | .base h, hnr =>
      match SubtypeVT.asTuple? h with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2,
            Gen.baseTuple h w.2.2.1.down w.2.2.2.down
              (Gen.isReflB_of_isRefl?_none hnr)⟩
  | .subst T_d (.tuple σs₀) αs αs' τs τs' hv hwf har hα hτsh hok ps, _ => by
      rw [Value.WellFormed.tuple_iff] at hwf
      simp only [Value.ArityOk] at har
      refine some ⟨σs₀.map (Value.substDecl T_d αs τs),
        σs₀.map (Value.substDecl T_d αs' τs'),
        ⟨by rw [Value.substDecl]⟩, ⟨by rw [Value.substDecl]⟩, by simp,
        fun i hi hi' =>
          (Gen.cast (List.getElem_map _).symm (List.getElem_map _).symm
            (.subst T_d (σs₀[i]'(by simpa using hi)) αs αs' τs τs'
              (hv.tuple_inv i (by simpa using hi))
              (hwf _ (List.getElem_mem (by simpa using hi)))
              (har.get i (by simpa using hi)) hα hτsh hok ps)).1,
        fun i hi hi' => ?_⟩
      simp only [(Gen.cast (List.getElem_map _).symm (List.getElem_map _).symm
        (Gen.subst T_d (σs₀[i]'(by simpa using hi)) αs αs' τs τs'
          (hv.tuple_inv i (by simpa using hi))
          (hwf _ (List.getElem_mem (by simpa using hi)))
          (har.get i (by simpa using hi)) hα hτsh hok ps)).2.1,
        (Gen.cast (List.getElem_map _).symm (List.getElem_map _).symm
        (Gen.subst T_d (σs₀[i]'(by simpa using hi)) αs αs' τs τs'
          (hv.tuple_inv i (by simpa using hi))
          (hwf _ (List.getElem_mem (by simpa using hi)))
          (har.get i (by simpa using hi)) hα hτsh hok ps)).2.2]
      refine ⟨⟨Nat.le_refl _, ?_, ?_, Or.inl ?_⟩, ?_⟩
      · have := Value.sizeOf_getElem_tuple_lt (σs := σs₀) (i := i) (by simpa using hi)
        simp only [Gen.measure, Gen.declSize]
        omega
      · have := Values.declOccW_getElem_le T_d
          (fun j => if hj : j < T_d.typeVars.length then (ps j hj).size else 0)
          σs₀ i (by simpa using hi)
        simp only [Gen.measure, Gen.mass, Value.declOccW]
        omega
      · have := Value.sizeOf_getElem_tuple_lt (σs := σs₀) (i := i) (by simpa using hi)
        simp only [Gen.measure, Gen.declSize]
        omega
      · intro s hs
        simp only [Gen.roots] at hs ⊢
        exact Roots.Covers.refl hs
  | .declSub T_d (.tuple cs) (.tuple qs) Γ_d αs τs hD hsub hok har_c har_q hwc hwp, _ => by
      simp only [Value.ArityOk] at har_c har_q
      refine some ⟨cs.map (Value.substDecl T_d αs τs), qs.map (Value.substDecl T_d αs τs),
        ⟨by rw [Value.substDecl]⟩, ⟨by rw [Value.substDecl]⟩, by simp [hsub.tuple_inv.1],
        fun i hi hi' =>
          (Gen.cast (List.getElem_map _).symm (List.getElem_map _).symm
            (.declSub T_d (cs[i]'(by simpa using hi)) (qs[i]'(by simpa using hi'))
              Γ_d αs τs hD
              (hsub.tuple_inv.2 i (by simpa using hi) (by simpa using hi'))
              hok (har_c.get i (by simpa using hi)) (har_q.get i (by simpa using hi'))
              ((Value.WellFormed.tuple_iff.mp hwc) _
                (List.getElem_mem (by simpa using hi)))
              ((Value.WellFormed.tuple_iff.mp hwp) _
                (List.getElem_mem (by simpa using hi'))))).1,
        fun i hi hi' => ?_⟩
      simp only [(Gen.cast (List.getElem_map _).symm (List.getElem_map _).symm
        (Gen.declSub T_d (cs[i]'(by simpa using hi)) (qs[i]'(by simpa using hi'))
          Γ_d αs τs hD
          (hsub.tuple_inv.2 i (by simpa using hi) (by simpa using hi'))
          hok (har_c.get i (by simpa using hi)) (har_q.get i (by simpa using hi'))
          ((Value.WellFormed.tuple_iff.mp hwc) _
            (List.getElem_mem (by simpa using hi)))
          ((Value.WellFormed.tuple_iff.mp hwp) _
            (List.getElem_mem (by simpa using hi'))))).2.1,
        (Gen.cast (List.getElem_map _).symm (List.getElem_map _).symm
        (Gen.declSub T_d (cs[i]'(by simpa using hi)) (qs[i]'(by simpa using hi'))
          Γ_d αs τs hD
          (hsub.tuple_inv.2 i (by simpa using hi) (by simpa using hi'))
          hok (har_c.get i (by simpa using hi)) (har_q.get i (by simpa using hi'))
          ((Value.WellFormed.tuple_iff.mp hwc) _
            (List.getElem_mem (by simpa using hi)))
          ((Value.WellFormed.tuple_iff.mp hwp) _
            (List.getElem_mem (by simpa using hi'))))).2.2]
      refine ⟨⟨Nat.le_refl _, ?_, Nat.le_refl _, Or.inl ?_⟩, ?_⟩
      · have h₁ := Value.sizeOf_getElem_tuple_lt (σs := cs) (i := i) (by simpa using hi)
        have h₂ := Value.sizeOf_getElem_tuple_lt (σs := qs) (i := i) (by simpa using hi')
        simp only [Gen.measure, Gen.declSize]
        omega
      · have h₁ := Value.sizeOf_getElem_tuple_lt (σs := cs) (i := i) (by simpa using hi)
        have h₂ := Value.sizeOf_getElem_tuple_lt (σs := qs) (i := i) (by simpa using hi')
        simp only [Gen.measure, Gen.declSize]
        omega
      · intro s hs
        simp only [Gen.roots, List.not_mem_nil] at hs
  | _, _ => none

/-- Chaining the component descents of two adjacent elements.  The middle tuple
    is discovered twice, once from each side; `σm` and `σm'` are bound variables
    here, so `subst` identifies them — which it cannot do for the projections
    coming out of `Gen.asTuple?`. -/
noncomputable def GenChain.consTupleAux {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m) (c : GenChain D Δ Γ p m b)
    {σs σm σm' σs' : List Value} (hmm : σm = σm')
    (hlen₁ : σs.length = σm.length) (hlen₂ : σm'.length = σs'.length)
    (gs : ∀ i (hi : i < σs.length) (hi' : i < σm.length), Gen D Δ Γ p σs[i] σm[i])
    (hgs : ∀ i (hi : i < σs.length) (hi' : i < σm.length),
      Descends (gs i hi hi').measure g.measure ∧
        ∀ s ∈ (gs i hi hi').roots, Roots.Covers g.roots s)
    (cs : ∀ i (hi : i < σm'.length) (hi' : i < σs'.length),
      GenChain D Δ Γ p σm'[i] σs'[i])
    (hcs : ∀ i (hi : i < σm'.length) (hi' : i < σs'.length),
      Descends (cs i hi hi').measure c.measure ∧
        ∀ s ∈ (cs i hi hi').roots, Roots.Covers c.roots s) :
    { f : ∀ i (hi : i < σs.length) (hi' : i < σs'.length),
        GenChain D Δ Γ p σs[i] σs'[i] //
      ∀ i (hi : i < σs.length) (hi' : i < σs'.length),
        Descends (f i hi hi').measure (GenChain.cons g c).measure ∧
          ∀ s ∈ (f i hi hi').roots,
            Roots.Covers (GenChain.cons g c).roots s } := by
  subst hmm
  refine ⟨fun i hi hi' => .cons (gs i hi (by omega)) (cs i (by omega) hi'),
    fun i hi hi' => ⟨?_, ?_⟩⟩
  · simp only [GenChain.measure_cons]
    exact Descends.add (hgs i hi (by omega)).1 (hcs i (by omega) hi').1
  · intro s hs
    simp only [GenChain.roots, List.mem_append] at hs
    rcases hs with hs | hs
    · refine ((hgs i hi (by omega)).2 s hs).mono ?_
      intro x hx
      simp only [GenChain.roots, List.mem_append]
      exact Or.inl hx
    · refine ((hcs i (by omega) hi').2 s hs).mono ?_
      intro x hx
      simp only [GenChain.roots, List.mem_append]
      exact Or.inr hx

/-- **Descending a chain of tuples.**  One chain per component; each is ordered
    against the whole chain separately, not by a sum. -/
noncomputable def GenChain.asTuple? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) → c.NoRefl →
    Option ((σs : List Value) ×' (σs' : List Value) ×'
      PLift (a = .tuple σs) ×' PLift (b = .tuple σs') ×'
      (_ : σs.length = σs'.length) ×'
      { cs : ∀ i (hi : i < σs.length) (hi' : i < σs'.length),
          GenChain D Δ Γ p σs[i] σs'[i] //
        ∀ i (hi : i < σs.length) (hi' : i < σs'.length),
          Descends (cs i hi hi').measure c.measure ∧
            ∀ s ∈ (cs i hi hi').roots, Roots.Covers c.roots s })
  | _, _, .single g, hnr =>
      match g.asTuple? hnr with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1,
            fun i hi hi' => .single (w.2.2.2.2.2.1 i hi hi'),
            fun i hi hi' => w.2.2.2.2.2.2 i hi hi'⟩
  | _, _, .cons g c, hnr => by
      exact match g.asTuple? hnr.1, c.asTuple? hnr.2 with
        | some w, some v => by
            have hmm : w.2.1 = v.1 := by
              have h := (w.2.2.2.1.down).symm.trans v.2.2.1.down
              injection h
            have r := GenChain.consTupleAux g c hmm w.2.2.2.2.1 v.2.2.2.2.1
              w.2.2.2.2.2.1 w.2.2.2.2.2.2 v.2.2.2.2.2.1 v.2.2.2.2.2.2
            exact some ⟨w.1, v.2.1, w.2.2.1, v.2.2.2.1, by
              have h₁ := w.2.2.2.2.1
              have h₂ := v.2.2.2.2.1
              rw [hmm] at h₁
              omega, r.1, r.2⟩
        | _, _ => none

end BorrowCheck.BC
