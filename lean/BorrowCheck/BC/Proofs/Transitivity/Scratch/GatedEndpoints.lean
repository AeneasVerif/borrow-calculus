import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetTotalProve

/-!
  Scratch.GatedEndpoints — **laneH1 (`Hgated`), the endpoint-intersection
  primitives.**

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ No shipped file edited.

  ## What this file is for

  `Assembly.GateResidual` at `p = .contravariant` asks: given a head `g` that is
  a **comparison** (`Gen.IsCmp`) and a tail `t` gated at its claimed end, does
  some chain view fire on `GenChain.cons g t`?  The route is the **endpoint
  intersection**: `g`'s right endpoint and `t`'s left endpoint are the *same*
  value `m`, `Gen.IsCmp` pins `m` to one of seven congruence shapes, and each
  gate view pins `m` to a shape of its own.  Where the two sets do not meet the
  case is vacuous; where they do, the pair is identified.

  ## ⭐ Why this is cheaper than the route the predecessor described

  The predecessor's route reasons about `SubtypeT`'s twenty rules and their
  endpoints, then transports through `SubtypeVT`'s polarity reversal.  That is
  unnecessary for the **comparison** side: all seven congruence views already
  carry `PLift (a = …) ×' PLift (b = …)` **in their return type**
  (`Gen.asBoxB?`, `Gen.asTupleB?`, `Gen.asMutLoanB?`, `Gen.asShrLoanB?`,
  `Gen.asMutBorrowB?`, `Gen.asShrBorrowB?`) or the equivalent `ha`/`hb` fields
  (`AdtHeaderG`, `Step/Adt.lean`).  So `cmp_rightShape` needs **no** case
  analysis on `Gen`, on `SubtypeVT` or on `Variance` — it is seven projections.

  ⭐ That also makes it immune to the decay law in the direction that matters:
  it is a **positive** fact read off a return type, not a negative claim about
  which rules exist.

  ## ⛔ CORRECTION TO AN INHERITED CLAIM — see `RightShape.ne_bot`

  The inherited summary said *"no `SubtypeT` rule at all begins at `.bot`"*.
  Read as a statement about **Lean derivations** that is **FALSE**:
  `SubtypeT.refl (rfl : (Value.bot τ) = .bot τ)` is a `SubtypeT` whose left
  endpoint is `.bot τ`, and `mutLoanSame`/`shrLoanRight`/`mutLoanRight`/`bot`/
  `mutBorrowDeadRight`/`shrBorrowDeadRight` all leave `v₀` unconstrained too
  (`SubtypeT.lean`, constructors `refl`, `bot`, `mutLoanSame`, …).
  `botLeft.refl_begins_at_bot` below exhibits the witness.

  ✅ What is true, and is all the route needs, is the **view**-level statement
  `cmp_right_ne_bot`: no *congruence view* is `some` on an element whose right
  endpoint is `.bot`.  The generated Rust table's assertion is about rules whose
  left endpoint is *pinned*, which is a different — weaker — claim than the
  English sentence it was reported as.
-/

namespace BorrowCheck.BC
namespace GatedEndpoints

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-! ## §1 — the seven congruence shapes -/

/-- The seven shapes a **comparison** element pins its endpoints to.

    ⚠ The ADT disjunct is `Value.HasAdtArgs`, i.e. `.adt T αs τs` **or**
    `.cons T n αs τs υs` — `Gen.asAdtHeader?` reads folded and unfolded values
    alike (`Step/Adt.lean`, `Value.HasAdtArgs`). -/
def RightShape (v : Value) : Prop :=
  (∃ τ, v = .box τ) ∨ (∃ σs, v = .tuple σs) ∨
  (∃ T αs τs, v.HasAdtArgs T αs τs) ∨
  (∃ α τ, v = .mutLoan α τ) ∨ (∃ α τ, v = .shrLoan α τ) ∨
  (∃ α τ_p τ_c, v = .mutBorrow α τ_p τ_c) ∨ (∃ α τ, v = .shrBorrow α τ)

/-- ⭐ **`.bot` is in none of the seven shapes.** -/
theorem RightShape.ne_bot {v : Value} (h : RightShape v) (τ : Value) :
    v ≠ .bot τ := by
  rintro rfl
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨T, αs, τs, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, _, h⟩ | ⟨_, _, h⟩
  · exact Value.noConfusion h
  · exact Value.noConfusion h
  · rcases h with h | ⟨n, υs, h⟩
    · exact Value.noConfusion h
    · exact Value.noConfusion h
  · exact Value.noConfusion h
  · exact Value.noConfusion h
  · exact Value.noConfusion h
  · exact Value.noConfusion h

/-! ## §2 — each congruence view pins the right endpoint -/

theorem box_right {a b : Value} (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none)
    (h : (g.asBoxB? hnr).isSome = true) : ∃ τ', b = .box τ' := by
  rcases Option.isSome_iff_exists.mp h with ⟨w, hw⟩
  exact ⟨w.2.1, w.2.2.2.1.down⟩

theorem tuple_right {a b : Value} (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none)
    (h : (g.asTupleB? hnr).isSome = true) : ∃ σs', b = .tuple σs' := by
  rcases Option.isSome_iff_exists.mp h with ⟨w, hw⟩
  exact ⟨w.2.1, w.2.2.2.1.down⟩

theorem adt_right {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asAdtHeader?.isSome = true) : ∃ T αs τs, b.HasAdtArgs T αs τs := by
  rcases Option.isSome_iff_exists.mp h with ⟨w, hw⟩
  exact ⟨w.T, w.αs', w.τs', w.hb⟩

theorem mutLoan_right {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asMutLoanB?.isSome = true) : ∃ β τ', b = .mutLoan β τ' := by
  rcases Option.isSome_iff_exists.mp h with ⟨w, hw⟩
  exact ⟨w.2.2.1, w.2.2.2.1, w.2.2.2.2.2.1.down⟩

theorem shrLoan_right {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asShrLoanB?.isSome = true) : ∃ β τ', b = .shrLoan β τ' := by
  rcases Option.isSome_iff_exists.mp h with ⟨w, hw⟩
  exact ⟨w.2.2.1, w.2.2.2.1, w.2.2.2.2.2.1.down⟩

theorem mutBorrow_right {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asMutBorrowB?.isSome = true) :
    ∃ β τ'_p τ'_c, b = .mutBorrow β τ'_p τ'_c := by
  rcases Option.isSome_iff_exists.mp h with ⟨w, hw⟩
  exact ⟨w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1.down⟩

theorem shrBorrow_right {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asShrBorrowB?.isSome = true) : ∃ β τ', b = .shrBorrow β τ' := by
  rcases Option.isSome_iff_exists.mp h with ⟨w, hw⟩
  exact ⟨w.2.2.1, w.2.2.2.1, w.2.2.2.2.2.1.down⟩

/-- ⭐ **THE COMPARISON SIDE OF THE ENDPOINT INTERSECTION.** -/
theorem cmp_rightShape {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hc : Gen.IsCmp g hnr) : RightShape b := by
  rcases hc with h | h | h | h | h | h | h
  · exact Or.inl (box_right g hnr h)
  · exact Or.inr (Or.inl (tuple_right g hnr h))
  · exact Or.inr (Or.inr (Or.inl (adt_right g h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (mutLoan_right g h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (shrLoan_right g h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mutBorrow_right g h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (shrBorrow_right g h))))))

/-- ⭐⭐ **`Bot` VACUITY, at the view level and in Lean.**  A comparison element's
    right endpoint is never `.bot`. -/
theorem cmp_right_ne_bot {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hc : Gen.IsCmp g hnr) (τ : Value) :
    b ≠ .bot τ :=
  (cmp_rightShape g hnr hc).ne_bot τ

/-! ## §3 — the gate side: `asForgetGateFirst?` pins the LEFT endpoint

⚠ Unlike the seven congruence views, `Gen.asForgetGateFirst?`'s **return type
carries no endpoint pin at all** (`ForgetBack.lean`: it returns a re-pointing
builder and a `ForgettableT`).  The pin has to be recovered by case analysis on
the underlying `SubtypeT` rule, which is what this section does — and it is the
only place in the route where rule-level reasoning is unavoidable. -/

/-- The three shapes a **contravariant forget gate** pins its left endpoint to.
    Read off `SubtypeVT.asForgetGateFirst?`'s three firing arms
    (`ForgetBack.lean`): `bot` gives `v₁ = .bot τ_b`, `mutBorrowDeadRight` gives
    `v₁ = .mutBorrow α τ_p τ_c`, `shrBorrowDeadRight` gives `v₁ = .shrBorrow α τ`
    — and at `contravariant` the rule's `v₁` **is** the element's left endpoint. -/
def GateLeftShape (v : Value) : Prop :=
  (∃ τ, v = .bot τ) ∨ (∃ α τ_p τ_c, v = .mutBorrow α τ_p τ_c) ∨
  (∃ α τ, v = .shrBorrow α τ)

theorem gateFirst_leftShape_vt {a b : Value} (h : SubtypeVT D Δ Γ p a b)
    (hs : h.asForgetGateFirst?.isSome = true) : GateLeftShape a := by
  cases h with
  | covariant h₀ => simp [SubtypeVT.asForgetGateFirst?] at hs
  | invariant h₀ h₁ => simp [SubtypeVT.asForgetGateFirst?] at hs
  | contravariant h₀ =>
      cases h₀ with
      | bot hv hv' hfb hc => exact Or.inl ⟨_, hv'⟩
      | mutBorrowDeadRight hv' hdead hfb hpc hc =>
          exact Or.inr (Or.inl ⟨_, _, _, hv'⟩)
      | shrBorrowDeadRight hv' hdead hfb hc =>
          exact Or.inr (Or.inr ⟨_, _, hv'⟩)
      | _ => simp [SubtypeVT.asForgetGateFirst?] at hs

/-- ⭐ **THE GATE SIDE OF THE ENDPOINT INTERSECTION.** -/
theorem gateFirst_leftShape {a b : Value} (g : Gen D Δ Γ p a b)
    (hs : g.asForgetGateFirst?.isSome = true) : GateLeftShape a := by
  cases g with
  | base h => exact gateFirst_leftShape_vt h hs
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => simp [Gen.asForgetGateFirst?] at hs
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => simp [Gen.asForgetGateFirst?] at hs
  | flip _ => simp [Gen.asForgetGateFirst?] at hs
  | both _ _ => simp [Gen.asForgetGateFirst?] at hs

/-! ## §3b — the intersection, as one theorem -/

theorem cmp_asMutBorrowB?_of_right {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hc : Gen.IsCmp g hnr)
    {α : Option Lifetime} {τ_p τ_c : Value} (hb : b = .mutBorrow α τ_p τ_c) :
    g.asMutBorrowB?.isSome = true := by
  rcases hc with h | h | h | h | h | h | h
  · rcases box_right g hnr h with ⟨_, hs⟩; rw [hb] at hs; exact Value.noConfusion hs
  · rcases tuple_right g hnr h with ⟨_, hs⟩; rw [hb] at hs; exact Value.noConfusion hs
  · rcases adt_right g h with ⟨_, _, _, hs⟩
    rcases hs with hs | ⟨_, _, hs⟩ <;> (rw [hb] at hs; exact Value.noConfusion hs)
  · rcases mutLoan_right g h with ⟨_, _, hs⟩; rw [hb] at hs; exact Value.noConfusion hs
  · rcases shrLoan_right g h with ⟨_, _, hs⟩; rw [hb] at hs; exact Value.noConfusion hs
  · exact h
  · rcases shrBorrow_right g h with ⟨_, _, hs⟩; rw [hb] at hs; exact Value.noConfusion hs

theorem cmp_asShrBorrowB?_of_right {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hc : Gen.IsCmp g hnr)
    {α : Option Lifetime} {τ : Value} (hb : b = .shrBorrow α τ) :
    g.asShrBorrowB?.isSome = true := by
  rcases hc with h | h | h | h | h | h | h
  · rcases box_right g hnr h with ⟨_, hs⟩; rw [hb] at hs; exact Value.noConfusion hs
  · rcases tuple_right g hnr h with ⟨_, hs⟩; rw [hb] at hs; exact Value.noConfusion hs
  · rcases adt_right g h with ⟨_, _, _, hs⟩
    rcases hs with hs | ⟨_, _, hs⟩ <;> (rw [hb] at hs; exact Value.noConfusion hs)
  · rcases mutLoan_right g h with ⟨_, _, hs⟩; rw [hb] at hs; exact Value.noConfusion hs
  · rcases shrLoan_right g h with ⟨_, _, hs⟩; rw [hb] at hs; exact Value.noConfusion hs
  · rcases mutBorrow_right g h with ⟨_, _, _, hs⟩; rw [hb] at hs
    exact Value.noConfusion hs
  · exact h

theorem cmp_asMutLoanB?_of_right {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hc : Gen.IsCmp g hnr)
    {α : Option Lifetime} {τ : Value} (hb : b = .mutLoan α τ) :
    g.asMutLoanB?.isSome = true := by
  rcases hc with h | h | h | h | h | h | h
  · rcases box_right g hnr h with ⟨_, hs⟩; rw [hb] at hs; exact Value.noConfusion hs
  · rcases tuple_right g hnr h with ⟨_, hs⟩; rw [hb] at hs; exact Value.noConfusion hs
  · rcases adt_right g h with ⟨_, _, _, hs⟩
    rcases hs with hs | ⟨_, _, hs⟩ <;> (rw [hb] at hs; exact Value.noConfusion hs)
  · exact h
  · rcases shrLoan_right g h with ⟨_, _, hs⟩; rw [hb] at hs; exact Value.noConfusion hs
  · rcases mutBorrow_right g h with ⟨_, _, _, hs⟩; rw [hb] at hs
    exact Value.noConfusion hs
  · rcases shrBorrow_right g h with ⟨_, _, hs⟩; rw [hb] at hs; exact Value.noConfusion hs

/-- ⭐⭐⭐ **THE THREE-ROW TABLE, AS ONE MACHINE-CHECKED THEOREM.**

    `g` a comparison, `h` a contravariant forget gate, sharing the endpoint `m`:

    | gate rule | forces `m` | outcome |
    |---|---|---|
    | `bot` | `.bot _` | ⭐ **VACUOUS** — no congruence view ends at `.bot` |
    | `mutBorrowDeadRight` | `.mutBorrow _ _ _` | `g.asMutBorrowB?` |
    | `shrBorrowDeadRight` | `.shrBorrow _ _` | `g.asShrBorrowB?` |

    ⚠ Note what is **not** used: no polarity hypothesis, no `Reachable`, no
    `Normal`, no well-formedness.  The intersection is pure endpoint algebra —
    which is exactly why it survives where the `rec`-driven H3 route did not.
    (Contravariance enters earlier: `asForgetGateFirst?` is the gate view that
    can fire at all off covariant — `SubtypeVT.asForgetGateFirst?` answers
    `none` on `covariant` and `invariant`.) -/
theorem cmp_gateFirst_intersection {a m x : Value}
    (g : Gen D Δ Γ p a m) (hnr : g.isRefl? = none) (hc : Gen.IsCmp g hnr)
    (h : Gen D Δ Γ p m x) (hg : h.asForgetGateFirst?.isSome = true) :
    g.asMutBorrowB?.isSome = true ∨ g.asShrBorrowB?.isSome = true := by
  rcases gateFirst_leftShape h hg with ⟨τ, hm⟩ | ⟨_, _, _, hm⟩ | ⟨_, _, hm⟩
  · exact absurd hm (cmp_right_ne_bot g hnr hc τ)
  · exact Or.inl (cmp_asMutBorrowB?_of_right g hnr hc hm)
  · exact Or.inr (cmp_asShrBorrowB?_of_right g hnr hc hm)

/-- ⭐ **The `mutLoanRight` gate row** — the fourth row, which the predecessor's
    three-row table does not contain because `asMutLoanRightFirst?` is not a
    *forget* gate.  It pins its own left endpoint **in its return type**
    (`MutLoanRight.lean`, `PLift (a = .mutLoan α τ')`), so the intersection is
    immediate: the head must be `asMutLoanB?`-readable. -/
theorem cmp_mutLoanRightFirst_intersection {a m x : Value}
    (g : Gen D Δ Γ p a m) (hnr : g.isRefl? = none) (hc : Gen.IsCmp g hnr)
    (h : Gen D Δ Γ p m x) (hg : h.asMutLoanRightFirst?.isSome = true) :
    g.asMutLoanB?.isSome = true := by
  rcases Option.isSome_iff_exists.mp hg with ⟨w, hw⟩
  exact cmp_asMutLoanB?_of_right g hnr hc w.2.2.2.1.down

end GatedEndpoints

/-! ## §4 — ⛔ THE INHERITED STRONGER CLAIM IS FALSE, with a witness

The inherited summary reads *"no `SubtypeT` rule at all begins at `.bot`"*.
As a claim about Lean derivations that is **false** and the witness is one line.
⚠ RULE 59 does not apply in the usual direction here: this refutes an English
*summary of a table*, not a `Prop` with hypotheses to satisfy — the witness has
no hypotheses at all. -/

namespace GatedEndpoints

/-- ⛔ **A `SubtypeT` derivation whose LEFT endpoint is `.bot τ`.**  `refl`'s
    `v₀` is unconstrained, so it begins wherever you like — `.bot` included. -/
theorem refl_begins_at_bot (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ : Value) :
    Nonempty (SubtypeT D Δ Γ (.bot τ) (.bot τ)) :=
  ⟨.refl rfl⟩

/-- ⛔ …and `refl` is not the only one: `mutLoanSame` also begins at `.bot`. -/
theorem mutLoanSame_begins_at_bot (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (τ : Value) (α : Option Lifetime) :
    Nonempty (SubtypeT D Δ Γ (.bot τ) (.mutLoan α (.bot τ))) :=
  ⟨.mutLoanSame rfl rfl (.refl rfl)⟩

end GatedEndpoints
end BorrowCheck.BC

section Audit
-- ⭐ EXHAUSTIVE: one `#print axioms` per theorem in this module.
-- ⚠ A partial audit is a standing test that cannot fail.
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
end Audit
