/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.UnfGate3 —
  **laneH2's gate-3 experiment.**  A scratch module; nothing in `BorrowCheck.BC`
  proper imports it.

  `Scratch/WallDispatch.lean`'s `hadt_of_hunf` reduces `Hadt` to a single
  obligation `Hunf`.  `Hunf`'s only unresolved gate is `composeField`'s third —
  the three-way disjunction whose two structural escapes `WallDispatch.
  wallChain_escapes_fail` refutes, leaving the **node split**.

  ⚠ The witness the handover named for this experiment, `FieldCE.c`, is **out of
  domain**: `Hunf` binds `hf : c.Fresh`, and `FieldCE.c` is not fresh — all three
  of its node occurrences carry the stamp `0` (`FieldCE.nodes_c`, and
  `DerivSkel.stamp (.sub _ s _ _ _) = s`).  The in-domain witness is
  `FieldCE.c'`, the **stamped** entry chain of the same derivations, which
  `FieldCE.c'_reachable` gets from `GenChain.Reachable.entry` and which
  `FieldCE.cEntry_nodes_eq_c'` shows is node-for-node the chain
  `Subtype.trans_of_compose` really builds.

  Both facts are machine-checked below.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.FieldCounterexample

namespace BorrowCheck.BC
namespace UnfGate3

open FieldCE

/-! ## §1 — RULE 59: which of the two chains is actually in `Hunf`'s domain -/

/-- ⛔ **The briefed witness is out of domain.**  `Hunf` binds `hf : c.Fresh`;
    `FieldCE.c`'s three node occurrences all carry the birth stamp `0`. -/
theorem c_not_fresh : ¬ FieldCE.c.Fresh := by
  intro h
  rw [GenChain.Fresh, GenChain.stamps, nodes_c] at h
  simp only [DerivSkel.stamps, List.map_cons, List.map_nil] at h
  exact absurd h (by decide)

/-- ⭐ **The stamped entry chain IS fresh** — stamps `[0, 1, 2]`. -/
theorem c'_fresh : FieldCE.c'.Fresh := by
  rw [GenChain.Fresh, GenChain.stamps, nodes_c']
  simp only [DerivSkel.stamps, List.map_cons, List.map_nil]
  decide

/-! ## §2 — the in-domain witness as a `Normalised` package -/

theorem c'_normal : FieldCE.c'.Normal := ⟨rfl, rfl⟩

theorem c'_noRefl : FieldCE.c'.NoRefl := ⟨rfl, rfl⟩

theorem c'_flipFree : FieldCE.c'.FlipFree := ⟨rfl, rfl⟩

/-! ## §3 — the gates, evaluated -/

theorem fieldCtor_a_b : Value.fieldCtor FieldCE.a FieldCE.b = 0 := rfl

theorem c'_asAdtHeader?_isSome : (GenChain.asAdtHeader? FieldCE.c').isSome = true := rfl

/-! ### Gate 3 — the node split, on the in-domain witness

`GenChain.asAdtField?_split` (`Step/Fields.lean`) already turns
`GenChain.ConsumesUnfold` into **exactly** the guard `composeField` tests, so
gate 3 on a concrete chain is the question "does some element apply
`Subtype-Cons-Adt` or `Subtype-Adt-Struct`?".  On `FieldCE.c'` the **second**
element does: `FieldCE.h₂' 2` is a `SubtypeT.adtStruct`. -/

/-- The second element of the stamped entry chain consumes its own occurrence. -/
theorem c'_tail_consumesUnfold (ctor : Nat) :
    (GenChain.single (Gen.base (SubtypeVT.covariant (FieldCE.h₂' 2)))).ConsumesUnfold
      FieldCE.wf_D ctor :=
  Gen.consumesUnfold_base FieldCE.wf_D ctor _ rfl
    (SubtypeVT.consumesUnfold_covariant _
      (SubtypeT.consumesUnfold_adtStruct (D := FieldCE.D) (Δ := FieldCE.Δ)
        (Γ := FieldCE.Γ) (T := "T") (αs := []) (τs := [FieldCE.L]) (αs' := [])
        (τs' := [FieldCE.L]) (υs := [Value.box FieldCE.L])
        (τf := [Value.box FieldCE.L]) 2 rfl rfl rfl (.refl rfl)
        FieldCE.fieldTypes_T_L rfl _))

/-- ⭐ **GATE 3 IS DECIDED: IT PASSES.**  Every field view the in-domain witness
    presents admits the node split, with the consumed occurrence being the
    `Subtype-Adt-Struct` node of the second element. -/
theorem c'_gate3 :
    ∀ w ∈ FieldCE.c'.asAdtField? FieldCE.wf_D (Value.fieldCtor FieldCE.a FieldCE.b),
      ∃ l₁ x l₂, FieldCE.c'.nodes = l₁ ++ x :: l₂ ∧
        ∀ k (hk : k < w.left.length) (hk' : k < w.right.length),
          (w.fs k hk hk').nodes.Subperm (l₁ ++ l₂) :=
  GenChain.asAdtField?_split FieldCE.wf_D _ FieldCE.c'
    (Or.inr (c'_tail_consumesUnfold _))

/-! ### Gate 2 — the field view fires -/

theorem c'_head_fieldable :
    (Gen.asAdtField? FieldCE.wf_D 0
      (Gen.base (SubtypeVT.covariant (FieldCE.h₁' 0 1)))).isSome = true := by
  exact Gen.asAdtField?_isSome_of_adt_wf (ctor := 0) (T := "T") (αs := [])
    (τs := [FieldCE.A]) (αs' := []) (τs' := [FieldCE.L]) FieldCE.wf_D rfl rfl rfl
    _ rfl _ FieldCE.wf_a (by decide)

theorem c'_tail_fieldable :
    (Gen.asAdtField? FieldCE.wf_D 0
      (Gen.base (SubtypeVT.covariant (FieldCE.h₂' 2)))).isSome = true := rfl

theorem c'_asAdtField?_isSome :
    (GenChain.asAdtField? FieldCE.wf_D 0 FieldCE.c').isSome = true :=
  GenChain.asAdtField?_isSome_of_allFieldable FieldCE.wf_D 0 FieldCE.c'
    ⟨c'_head_fieldable, c'_tail_fieldable⟩

/-! ## §4 — ⭐ THE GENERAL SHAPE OF GATE 3

`GenChain.asAdtField?_split` reduces gate 3's first disjunct to
`GenChain.ConsumesUnfold` — "some element really applies `Subtype-Cons-Adt` or
`Subtype-Adt-Struct`".  The lemmas below decide, for an all-`base` chain whose
field view fires, that **either** some element consumes **or** the whole chain is
`AllBaseUnfold` (gate 3's second disjunct).  Both arms discharge gate 3, so the
conclusion is exactly the guard.

The two ingredients are: a `base` whose derivation has *no* field view can only
be a `Subtype-Adt` block, and `Gen.adtBlockFields?` **carries** the proof that
both its endpoints are folded; and a derivation that *has* a field view and an
`adt` endpoint can only be one of the two unfolding rules. -/

/-- **A `base` element with a field view but no *derivation* field view is a
    `Subtype-Adt` block** — and then both its endpoints are folded.  The witness
    is carried by `Gen.adtBlockFields?`'s own subtype payload; nothing is
    re-derived. -/
theorem base_endpoints_adt_of_adtFields?_none {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (hD : D.WellFormed) (ctor : Nat)
    (h : SubtypeVT D Δ Γ p a b) (hn : h.adtFields? = none)
    (hs : (Gen.asAdtField? hD ctor (Gen.base h)).isSome = true) :
    (∃ T βs σs, a = Value.adt T βs σs) ∧ (∃ T βs σs, b = Value.adt T βs σs) := by
  have hbase : Gen.asAdtField? hD ctor (Gen.base h) = Gen.baseAdtFields? ctor h :=
    rfl
  rw [hbase] at hs
  simp only [Gen.baseAdtFields?] at hs
  split at hs
  · cases hab : Gen.adtBlockFields? (D := D) (Δ := Δ) (Γ := Γ) ctor h with
    | none => rw [hab] at hs; simp at hs
    | some v => exact v.2
  · rename_i v hh
    rw [hn] at hh
    exact absurd hh (by simp)

/-- **A derivation with a field view and a folded endpoint is one of the two
    unfolding rules.**  `SubtypeT.adtFields?` answers `some` only on
    `Subtype-Cons`, `Subtype-Cons-Adt` and `Subtype-Adt-Struct`; the first pins
    *both* endpoints to constructor values, so a folded endpoint leaves only the
    two that consume. -/
theorem consumesUnfold_of_adt_endpoint {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (h : SubtypeT D Δ Γ a b) (hs : (h.adtFields?).isSome = true)
    (hadt : (∃ T βs σs, a = Value.adt T βs σs) ∨
            (∃ T βs σs, b = Value.adt T βs σs)) :
    h.ConsumesUnfold := by
  cases h <;>
    first
      | exact SubtypeT.consumesUnfold_consAdt _ _ _ _ _ _ _ _
      | exact SubtypeT.consumesUnfold_adtStruct _ _ _ _ _ _ _ _
      | (exfalso; revert hs; simp [SubtypeT.adtFields?]; done)
      | (exfalso; rename_i hv hv'; subst hv; subst hv';
         rcases hadt with ⟨_, _, _, h'⟩ | ⟨_, _, _, h'⟩ <;> exact absurd h' (by simp))

/-- The same at a variance.  ⚠ **Restricted to `p ≠ invariant`**: the invariant
    reading is the one case `Step/Fields.lean` has no
    `SubtypeVT.consumesUnfold_*` lemma for.  See the note at the foot of this
    file for the exact residual. -/
theorem consumesUnfold_of_adt_endpointV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b)
    (hp : p ≠ Variance.invariant) (hs : (h.adtFields?).isSome = true)
    (hadt : (∃ T βs σs, a = Value.adt T βs σs) ∨
            (∃ T βs σs, b = Value.adt T βs σs)) :
    h.ConsumesUnfold := by
  cases h with
  | covariant h₀ =>
      refine SubtypeVT.consumesUnfold_covariant h₀
        (consumesUnfold_of_adt_endpoint h₀ ?_ hadt)
      cases hh : h₀.adtFields? with
      | none => rw [SubtypeVT.adtFields?, hh] at hs; exact absurd hs (by simp)
      | some w => simp
  | contravariant h₀ =>
      refine SubtypeVT.consumesUnfold_contravariant h₀
        (consumesUnfold_of_adt_endpoint h₀ ?_ hadt.symm)
      cases hh : h₀.adtFields? with
      | none => rw [SubtypeVT.adtFields?, hh] at hs; exact absurd hs (by simp)
      | some w => simp
  | invariant h₀ h₁ => exact absurd rfl hp

/-- **The element-level form**: a `base` whose derivation has a field view and a
    folded endpoint consumes an occurrence. -/
theorem base_consumesUnfold_of_adt_endpoint {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (hD : D.WellFormed) (ctor : Nat)
    (h : SubtypeVT D Δ Γ p a b) (hp : p ≠ Variance.invariant)
    (hs : (h.adtFields?).isSome = true)
    (hadt : (∃ T βs σs, a = Value.adt T βs σs) ∨
            (∃ T βs σs, b = Value.adt T βs σs)) :
    (Gen.base h).ConsumesUnfold hD ctor :=
  Gen.consumesUnfold_base hD ctor h hs
    (consumesUnfold_of_adt_endpointV h hp hs hadt)

/-- **An all-`base`-unfold chain with a folded left endpoint already consumes.**
    Its head element has a field view and an `adt` endpoint, so it is one of the
    two unfolding rules. -/
theorem consumesUnfold_of_allBaseUnfold_adt {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} (hD : D.WellFormed) (ctor : Nat)
    (hp : p ≠ Variance.invariant) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.AllBaseUnfold →
    (∃ T βs σs, a = Value.adt T βs σs) → GenChain.ConsumesUnfold hD ctor c
  | _, _, .single g, hab, ha => by
      cases g
      case base h =>
        exact base_consumesUnfold_of_adt_endpoint hD ctor h hp hab (Or.inl ha)
      all_goals
        exact absurd hab (by simp [GenChain.AllBaseUnfold, Gen.IsBaseUnfold])
  | _, _, .cons g c, hab, ha => by
      cases g
      case base h =>
        exact Or.inl
          (base_consumesUnfold_of_adt_endpoint hD ctor h hp hab.1 (Or.inl ha))
      all_goals exact absurd hab.1 (by simp [Gen.IsBaseUnfold])

/-! ### Reading the element views off the chain view -/

theorem single_fieldable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hD : D.WellFormed) (ctor : Nat)
    (g : Gen D Δ Γ p a b)
    (hs : ((GenChain.single g).asAdtField? hD ctor).isSome = true) :
    (Gen.asAdtField? hD ctor g).isSome = true := by
  cases hg : Gen.asAdtField? hD ctor g with
  | none => simp only [GenChain.asAdtField?, hg] at hs; simp at hs
  | some _ => simp

theorem cons_head_fieldable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (hD : D.WellFormed) (ctor : Nat)
    (g : Gen D Δ Γ p a m) (c : GenChain D Δ Γ p m b)
    (hs : ((GenChain.cons g c).asAdtField? hD ctor).isSome = true) :
    (Gen.asAdtField? hD ctor g).isSome = true := by
  cases hg : Gen.asAdtField? hD ctor g with
  | none => simp only [GenChain.asAdtField?, hg] at hs; simp at hs
  | some _ => simp

theorem cons_tail_fieldable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (hD : D.WellFormed) (ctor : Nat)
    (g : Gen D Δ Γ p a m) (c : GenChain D Δ Γ p m b)
    (hs : ((GenChain.cons g c).asAdtField? hD ctor).isSome = true) :
    (GenChain.asAdtField? hD ctor c).isSome = true := by
  cases hc : GenChain.asAdtField? hD ctor c with
  | none =>
      cases hg : Gen.asAdtField? hD ctor g with
      | none => simp only [GenChain.asAdtField?, hg] at hs; simp at hs
      | some _ => simp only [GenChain.asAdtField?, hg, hc] at hs; simp at hs
  | some _ => simp

/-- **A `base` element either has a derivation field view, or both its endpoints
    are folded.**  The disjunction gate 3's induction runs on. -/
theorem base_unfold_or_endpoints_adt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hD : D.WellFormed) (ctor : Nat)
    (h : SubtypeVT D Δ Γ p a b)
    (hs : (Gen.asAdtField? hD ctor (Gen.base h)).isSome = true) :
    (Gen.base h).IsBaseUnfold ∨
      ((∃ T βs σs, a = Value.adt T βs σs) ∧ (∃ T βs σs, b = Value.adt T βs σs)) := by
  cases hh : h.adtFields? with
  | none => exact Or.inr (base_endpoints_adt_of_adtFields?_none hD ctor h hh hs)
  | some w => exact Or.inl (by simp [Gen.IsBaseUnfold, hh])

/-- ⭐⭐ **GATE 3, IN GENERAL, ON AN ALL-`base` CHAIN.**  If the chain's field
    view fires then **either** some element consumes an occurrence — which
    `GenChain.asAdtField?_split` turns into gate 3's node split — **or** every
    element is a `base` the field view accepts, which is gate 3's second
    disjunct `AllBaseUnfold`, **or** both endpoints are folded, which is exactly
    the case `Hunf` excludes.

    ⇒ on the chains `Hunf` is about, gate 3 is **not** an open wall. -/
theorem gate3_of_allBase {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (hD : D.WellFormed) (ctor : Nat)
    (hp : p ≠ Variance.invariant) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.AllBase →
    (c.asAdtField? hD ctor).isSome = true →
    GenChain.ConsumesUnfold hD ctor c ∨ c.AllBaseUnfold ∨
      ((∃ T βs σs, a = Value.adt T βs σs) ∧ (∃ T βs σs, b = Value.adt T βs σs))
  | _, _, .single g, hab, hs => by
      cases g
      case base h =>
        rcases base_unfold_or_endpoints_adt hD ctor h
          (single_fieldable hD ctor _ hs) with hu | hend
        · exact Or.inr (Or.inl hu)
        · exact Or.inr (Or.inr hend)
      all_goals exact absurd hab (by simp [GenChain.AllBase, Gen.IsBase])
  | _, _, .cons g c, hab, hs => by
      cases g
      case base h =>
        have hgs : (Gen.asAdtField? hD ctor (Gen.base h)).isSome = true :=
          cons_head_fieldable hD ctor _ _ hs
        rcases base_unfold_or_endpoints_adt hD ctor h hgs with hu | hend
        · rcases gate3_of_allBase hD ctor hp c hab.2
            (cons_tail_fieldable hD ctor _ _ hs) with hc | hc | hc
          · exact Or.inl (Or.inr hc)
          · exact Or.inr (Or.inl ⟨hu, hc⟩)
          · exact Or.inl (Or.inl
              (base_consumesUnfold_of_adt_endpoint hD ctor h hp hu (Or.inr hc.1)))
        · rcases gate3_of_allBase hD ctor hp c hab.2
            (cons_tail_fieldable hD ctor _ _ hs) with hc | hc | hc
          · exact Or.inl (Or.inr hc)
          · exact Or.inl (Or.inr
              (consumesUnfold_of_allBaseUnfold_adt hD ctor hp c hc hend.2))
          · exact Or.inr (Or.inr ⟨hend.1, hc.2⟩)
      all_goals exact absurd hab.1 (by simp [Gen.IsBase])

/-- ⭐⭐⭐ **GATE 3'S GUARD, DISCHARGED** — literally the proposition
    `composeField`'s `dite` tests, on any all-`base` chain whose field view fires
    and which is not both-folded.  Nothing here is about a measure: the two arms
    that can fire are `GenChain.asAdtField?_split`'s (the node split) and
    `AllBaseUnfold`; the third is never needed. -/
theorem gate3_guard_of_allBase {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hD : D.WellFormed) (ctor : Nat)
    (hp : p ≠ Variance.invariant) (c : GenChain D Δ Γ p a b) (hab : c.AllBase)
    (hs : (c.asAdtField? hD ctor).isSome = true)
    (hnf : ¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
              (∃ T αs τs, b = Value.adt T αs τs)))
    (v) (hv : v ∈ c.asAdtField? hD ctor) :
    (∃ l₁ x l₂, c.nodes = l₁ ++ x :: l₂ ∧
        ∀ k (hk : k < v.left.length) (hk' : k < v.right.length),
          (v.fs k hk hk').nodes.Subperm (l₁ ++ l₂)) ∨ c.AllBaseUnfold ∨
      (c.AllDeclNonRaising ∧ c.HasConsBlock) := by
  rcases gate3_of_allBase hD ctor hp c hab hs with hcu | hbu | hend
  · exact Or.inl (GenChain.asAdtField?_split hD ctor c hcu v hv)
  · exact Or.inr (Or.inl hbu)
  · exact absurd hend hnf

/-! ### ⏸ The two residuals of `gate3_of_allBase`, named precisely

1. **`p ≠ Variance.invariant`.**  `Step/Fields.lean` has
   `SubtypeVT.consumesUnfold_covariant` and `…_contravariant` but **no**
   invariant companion, and `SubtypeVT.adtFields?`'s invariant arm glues *two*
   derivations.  The missing lemma is
   `(h₀ h₁ : SubtypeT …) → h₀.ConsumesUnfold → (SubtypeVT.invariant h₀ h₁).ConsumesUnfold`,
   and the split that should prove it is `h₀`'s split with `l₂` widened to
   `l₂ ++ h₁.nodes`, glued by `append_subperm_append` against
   `SubtypeT.adtFields?_nodes_subset` on the `h₁` half.
2. **`c.AllBase`.**  Blocks (`Gen.subst` / `Gen.declSub`) are excluded.  They are
   what gate 3's *third* disjunct (`AllDeclNonRaising ∧ HasConsBlock`) exists
   for, so the general statement should be a four-way case, not a widening of
   this one.  ⚠ The compose entry is all-`base`
   (`GenChain.entry_allBase`), and `Normalised` carries `∀ S, c.AllUses S →
   w.1.AllUses S`, so the transfer to `w.1` is a `GenChain.AllUses
   GenKinds.allBase` ↔ `GenChain.AllBase` bridge — **not written here**. -/


/-! ## §5 — ⭐ GATE 2: `GenChain.AllFieldable`

Gate 2 is `(GenChain.asAdtField? hD (Value.fieldCtor a b) w.1).isSome = true`.
`GenChain.asAdtField?_isSome_of_allFieldable` already reduces it to
`GenChain.AllFieldable` — every *element* has a field view — so the work is
per element, and there are exactly two ways an element can supply one:

* it is a `base` at `Subtype-Cons` / `Subtype-Cons-Adt` / `Subtype-Adt-Struct`,
  whose own `SubtypeT.adtFields?` fires — **provided its constructor index is
  the dispatched one**; or
* it is a `base` at `Subtype-Adt`, which has no field premises and is served by
  `Gen.adtBlockFields?` — provided `AdtBlockOk`, which
  `Gen.asAdtField?_isSome_of_adt_wf` derives from endpoint well-formedness and
  `ctor < (D.lookup T).constructors.length`.

⚠ `SubtypeT.adtHeader?` (`Step/Adt.lean`) answers `some` on **exactly** those
four rules and `none` on every other, so `Hunf`'s header antecedent is precisely
the hypothesis that puts every element in one of the two cases.

⭐ The index-agreement obligation is **not** an extra assumption: it propagates,
and the propagation closes on the *same* range hypothesis the block case needs.
`CtorOk` below is the carried invariant. -/

/-- **The carried invariant**: `v` is folded at `T`, or unfolded at `T` at
    exactly the dispatched constructor index. -/
def CtorOk (T : String) (ctor : Nat) (v : Value) : Prop :=
  (∃ αs τs, v = Value.adt T αs τs) ∨ (∃ αs τs υs, v = Value.cons T ctor αs τs υs)

/-- **A constructor-valued left endpoint pins the field view's index** — forced
    by `AdtFieldsV.ha` alone, with no side hypothesis. -/
theorem adtFieldsV_ctor_left {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {n s : Nat} {rs : List (Root D Δ)}
    {T : String} {k : Nat} {αs : List (Option Lifetime)} {τs υs : List Value}
    (hv : a = Value.cons T k αs τs υs) (w : AdtFieldsV D Δ Γ p a b n s rs) :
    w.ctor = k := by
  subst hv
  rcases w.ha with ⟨he, -⟩ | ⟨υs', he, -⟩
  · exact absurd he (by simp)
  · injection he with _ hk; exact hk.symm

/-- The right-endpoint mirror, off `AdtFieldsV.hb`. -/
theorem adtFieldsV_ctor_right {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {n s : Nat} {rs : List (Root D Δ)}
    {T : String} {k : Nat} {αs : List (Option Lifetime)} {τs υs : List Value}
    (hv : b = Value.cons T k αs τs υs) (w : AdtFieldsV D Δ Γ p a b n s rs) :
    w.ctor = k := by
  subst hv
  rcases w.hb with ⟨he, -⟩ | ⟨υs', he, -⟩
  · exact absurd he (by simp)
  · injection he with _ hk; exact hk.symm

/-- **A `base` whose derivation has a field view at the dispatched index is
    fieldable.**  This is the `dif_pos` half of `Gen.baseAdtFields?`. -/
theorem base_fieldable_of_adtFields {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hD : D.WellFormed) (ctor : Nat)
    (h : SubtypeVT D Δ Γ p a b) (hs : (h.adtFields?).isSome = true)
    (hctor : ∀ w ∈ h.adtFields?, w.ctor = ctor) :
    (Gen.asAdtField? hD ctor (Gen.base h)).isSome = true := by
  show (Gen.baseAdtFields? ctor h).isSome = true
  unfold Gen.baseAdtFields?
  split
  · rename_i hh
    rw [hh] at hs; exact absurd hs (by simp)
  · rename_i w hh
    have hc : w.ctor = ctor := hctor w (Option.mem_def.mpr hh)
    subst hc
    simp

/-! ### `CtorOk` inversion -/

theorem ctorOk_cons {T T₀ : String} {ctor k : Nat} {a : Value}
    {αs : List (Option Lifetime)} {τs υs : List Value} (hok : CtorOk T ctor a)
    (hv : a = Value.cons T₀ k αs τs υs) : T₀ = T ∧ k = ctor := by
  subst hv
  rcases hok with ⟨αs₁, τs₁, he⟩ | ⟨αs₁, τs₁, υs₁, he⟩
  · exact absurd he (by simp)
  · injection he with h1 h2
    exact ⟨h1, h2⟩

theorem ctorOk_adt {T T₀ : String} {ctor : Nat} {a : Value}
    {αs : List (Option Lifetime)} {τs : List Value} (hok : CtorOk T ctor a)
    (hv : a = Value.adt T₀ αs τs) : T₀ = T := by
  subst hv
  rcases hok with ⟨αs₁, τs₁, he⟩ | ⟨αs₁, τs₁, υs₁, he⟩
  · injection he
  · exact absurd he (by simp)

/-! ### ⭐ The step: one covariant `base` element -/

/-- **Gate 2's per-element step, with the invariant propagated.**  A covariant
    `base` whose header view fires, whose left endpoint is well formed and
    satisfies `CtorOk`, **is fieldable at `ctor`** — and its right endpoint
    satisfies `CtorOk` too.

    ⭐ The `Subtype-Adt-Struct` arm is the interesting one: it emits index `0`
    while the dispatch asks for `ctor`, and the two agree **because the rule
    carries `(D.lookup T).constructors.length = 1`** and the hypothesis
    `hlt : ctor < (D.lookup T).constructors.length` then forces `ctor = 0`.  The
    range hypothesis the `Subtype-Adt` block arm needs is therefore *also* what
    pins the index — one hypothesis, both jobs. -/
theorem base_step_covariant {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {T : String} {ctor : Nat}
    (hlt : ctor < (D.lookup T).constructors.length) {a b : Value}
    (h : SubtypeT D Δ Γ a b)
    (hhdr : ((Gen.base (SubtypeVT.covariant h)).asAdtHeader?).isSome = true)
    (hwa : a.WellFormed D Δ) (hok : CtorOk T ctor a) :
    (Gen.asAdtField? hD ctor (Gen.base (SubtypeVT.covariant h))).isSome = true
      ∧ CtorOk T ctor b := by
  cases h
  case adt T₀ αs αs' τs τs' hlenα hlenτ hα hτ hv hv' =>
      have hT : T₀ = T := ctorOk_adt hok hv
      subst hT
      exact ⟨Gen.asAdtField?_isSome_of_adt_wf hD hv hv' hlenα hα hlenτ hτ hwa hlt,
        Or.inl ⟨αs', τs', hv'⟩⟩
  case cons T₀ n αs αs' τs τs' υs υs' hlenυ hadt hf hv hv' =>
      obtain ⟨hT, hn⟩ := ctorOk_cons hok hv
      subst hT; subst hn
      exact ⟨base_fieldable_of_adtFields hD _ _ rfl
        (fun w _ => adtFieldsV_ctor_left hv w), Or.inr ⟨αs', τs', υs', hv'⟩⟩
  case consAdt T₀ n αs αs' τs τs' υs τf st hn' hft hlenυ hadt hf hv hv' =>
      obtain ⟨hT, hn⟩ := ctorOk_cons hok hv
      subst hT; subst hn
      exact ⟨base_fieldable_of_adtFields hD _ _ rfl
        (fun w _ => adtFieldsV_ctor_left hv w), Or.inl ⟨αs', τs', hv'⟩⟩
  case adtStruct T₀ αs αs' τs τs' υs τf st hone hft hlenυ hadt hf hv hv' =>
      have hT : T₀ = T := ctorOk_adt hok hv
      subst hT
      have hc0 : ctor = 0 := by rw [hone] at hlt; omega
      subst hc0
      exact ⟨base_fieldable_of_adtFields hD _ _ rfl
        (fun w _ => adtFieldsV_ctor_right hv' w), Or.inr ⟨αs', τs', υs, hv'⟩⟩
  all_goals
    (exfalso; revert hhdr
     simp [Gen.asAdtHeader?, SubtypeVT.adtHeader?, SubtypeT.adtHeader?])

/-! ### Reading the element header views off the chain header view -/

theorem single_headered {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hs : ((GenChain.single g).asAdtHeader?).isSome = true) :
    (g.asAdtHeader?).isSome = true := by
  cases hg : g.asAdtHeader? with
  | none => simp only [GenChain.asAdtHeader?, hg] at hs; simp at hs
  | some _ => simp

theorem cons_head_headered {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (c : GenChain D Δ Γ p m b)
    (hs : ((GenChain.cons g c).asAdtHeader?).isSome = true) :
    (g.asAdtHeader?).isSome = true := by
  cases hg : g.asAdtHeader? with
  | none => simp only [GenChain.asAdtHeader?, hg] at hs; simp at hs
  | some _ => simp

theorem cons_tail_headered {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (c : GenChain D Δ Γ p m b)
    (hs : ((GenChain.cons g c).asAdtHeader?).isSome = true) :
    (c.asAdtHeader?).isSome = true := by
  cases hc : c.asAdtHeader? with
  | none =>
      cases hg : g.asAdtHeader? with
      | none => simp only [GenChain.asAdtHeader?, hg] at hs; simp at hs
      | some _ => simp only [GenChain.asAdtHeader?, hg, hc] at hs; simp at hs
  | some _ => simp

/-- `Gen.IsBase` really does pin the constructor. -/
theorem exists_base_of_isBase {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) (hb : g.IsBase) :
    ∃ h : SubtypeVT D Δ Γ p a b, g = Gen.base h := by
  cases g
  case base h => exact ⟨h, rfl⟩
  all_goals exact absurd hb (by simp [Gen.IsBase])

/-- The `base`-element form of `base_step_covariant`, taking the element's
    header view rather than the derivation's. -/
theorem gen_step_covariant {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {T : String} {ctor : Nat}
    (hlt : ctor < (D.lookup T).constructors.length) {a b : Value}
    (g : Gen D Δ Γ Variance.covariant a b) (hb : g.IsBase)
    (hhdr : (g.asAdtHeader?).isSome = true) (hwa : a.WellFormed D Δ)
    (hok : CtorOk T ctor a) :
    (Gen.asAdtField? hD ctor g).isSome = true ∧ CtorOk T ctor b := by
  obtain ⟨h, rfl⟩ := exists_base_of_isBase g hb
  cases h
  case covariant h₀ => exact base_step_covariant hD hlt h₀ hhdr hwa hok

/-- ⭐⭐ **GATE 2, IN GENERAL, ON AN ALL-`base` COVARIANT CHAIN.**  If the chain's
    **header** view fires — which is exactly `Hunf`'s antecedent — then every
    element has a field view at the dispatched index, and the right endpoint
    still satisfies the invariant.

    The two hypotheses beyond `Hunf`'s own are `hwa` (which `Hunf` supplies) and
    `hlt : ctor < (D.lookup T).constructors.length`, which
    `Value.WellFormed.cons_ctorLt` reads off whichever endpoint is a constructor
    value — i.e. off `¬ both-folded`. -/
theorem allFieldable_of_allBase_covariant {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} (hD : D.WellFormed) {T : String} {ctor : Nat}
    (hlt : ctor < (D.lookup T).constructors.length) :
    {a b : Value} → (c : GenChain D Δ Γ Variance.covariant a b) → c.AllBase →
    (c.asAdtHeader?).isSome = true → a.WellFormed D Δ → CtorOk T ctor a →
    GenChain.AllFieldable hD ctor c ∧ CtorOk T ctor b
  | _, _, .single g, hab, hs, hwa, hok => by
      have h := gen_step_covariant hD hlt g hab (single_headered g hs) hwa hok
      exact ⟨h.1, h.2⟩
  | _, _, .cons g c, hab, hs, hwa, hok => by
      have h := gen_step_covariant hD hlt g hab.1 (cons_head_headered g c hs) hwa hok
      have hwm : _ := (Gen.wellFormed_iff hD g).mp hwa
      have hrec := allFieldable_of_allBase_covariant hD hlt c hab.2
        (cons_tail_headered g c hs) hwm h.2
      exact ⟨⟨h.1, hrec.1⟩, hrec.2⟩

/-- ⭐⭐⭐ **GATE 2, DISCHARGED** — the chain-level field view fires. -/
theorem gate2_of_allBase_covariant {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (hD : D.WellFormed) {T : String} {ctor : Nat}
    (hlt : ctor < (D.lookup T).constructors.length)
    (c : GenChain D Δ Γ Variance.covariant a b) (hab : c.AllBase)
    (hs : (c.asAdtHeader?).isSome = true) (hwa : a.WellFormed D Δ)
    (hok : CtorOk T ctor a) :
    (c.asAdtField? hD ctor).isSome = true :=
  GenChain.asAdtField?_isSome_of_allFieldable hD ctor c
    (allFieldable_of_allBase_covariant hD hlt c hab hs hwa hok).1

/-! ### ⭐ The invariant and the range bound come from `Hunf`'s own hypotheses

Nothing extra has to be assumed.  The header view hands both endpoints as
`Value.HasAdtArgs` — *"folded or not, at this `T`"* — and `¬ both-folded` says at
least one of them is the "not" case, i.e. a constructor value.  That endpoint
supplies **both** the dispatched index (`Value.fieldCtor` reads it off exactly
there) and, through `Value.WellFormed.cons_ctorLt`, the range bound. -/

theorem ctorOk_of_hasAdtArgs {D : DeclCtx} {Δ : TyVarCtx} {a b : Value}
    {T : String} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (ha : a.HasAdtArgs T αs τs) (hb : b.HasAdtArgs T αs' τs')
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (hnf : ¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
              (∃ T αs τs, b = Value.adt T αs τs))) :
    CtorOk T (Value.fieldCtor a b) a ∧
      Value.fieldCtor a b < (D.lookup T).constructors.length := by
  rcases ha with ha | ⟨k, υs, ha⟩
  · rcases hb with hb | ⟨m, υs', hb⟩
    · exact absurd ⟨⟨_, _, _, ha⟩, ⟨_, _, _, hb⟩⟩ hnf
    · subst ha; subst hb
      exact ⟨Or.inl ⟨_, _, rfl⟩, Value.WellFormed.cons_ctorLt hwb⟩
  · subst ha
    exact ⟨Or.inr ⟨_, _, _, rfl⟩, Value.WellFormed.cons_ctorLt hwa⟩

/-- ⭐⭐⭐ **GATE 2, DISCHARGED FROM `Hunf`'s OWN HYPOTHESES.**  On an all-`base`
    covariant chain, `Hunf`'s header antecedent, its two well-formedness
    parameters and its `¬ both-folded` hypothesis are **jointly sufficient** for
    `composeField`'s second gate at the dispatched constructor index
    `Value.fieldCtor a b`.  No extra assumption. -/
theorem gate2_of_hunf_hypotheses {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (hD : D.WellFormed)
    (c : GenChain D Δ Γ Variance.covariant a b) (hab : c.AllBase)
    (hs : (c.asAdtHeader?).isSome = true)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (hnf : ¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
              (∃ T αs τs, b = Value.adt T αs τs))) :
    (c.asAdtField? hD (Value.fieldCtor a b)).isSome = true := by
  cases hv : c.asAdtHeader? with
  | none => rw [hv] at hs; exact absurd hs (by simp)
  | some v =>
      obtain ⟨hok, hlt⟩ := ctorOk_of_hasAdtArgs v.ha v.hb hwa hwb hnf
      exact gate2_of_allBase_covariant hD hlt c hab hs hwa hok

/-! ## §6 — ⭐⭐⭐ GATES 2 **AND** 3 TOGETHER, FROM `Hunf`'s HYPOTHESES ALONE

The two statements below are the deliverable.  Their hypotheses are, item for
item, `Hunf`'s own — `hD`, `hwa`, `hwb`, the header antecedent, and
`¬ both-folded` — plus the single structural restriction `c.AllBase`, which the
compose entry satisfies (`GenChain.entry_allBase`).

⚠ What remains of `Hunf` after this is **gate 4** (`SubtypeVT.mkAdtFields`), and
the `AllBase` transfer from `c` to `w.1`.

⏸ **Residuals of the gate-2 half**, named precisely:
1. **`p = Variance.covariant`.**  `base_step_covariant` reads the rule off
   `SubtypeVT.covariant`; the contravariant mirror is a transcription (swap the
   two endpoint equations and use `adtFieldsV_ctor_right` where the covariant
   proof uses `adtFieldsV_ctor_left`).  The invariant case additionally needs the
   invariant companion of `SubtypeVT.consumesUnfold_covariant`, which ⚠ **does
   not exist in the tree** — it has to be written; see the gate-3 residual note
   above for the split that proves it.
2. **`c.AllBase`** — the same residual gate 3 has, for the same reason: blocks
   are what the third disjunct exists for. -/

theorem gates23_of_hunf_hypotheses {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (hD : D.WellFormed)
    (c : GenChain D Δ Γ Variance.covariant a b) (hab : c.AllBase)
    (hs : (c.asAdtHeader?).isSome = true)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (hnf : ¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
              (∃ T αs τs, b = Value.adt T αs τs))) :
    (c.asAdtField? hD (Value.fieldCtor a b)).isSome = true ∧
      ∀ v ∈ c.asAdtField? hD (Value.fieldCtor a b),
        (∃ l₁ x l₂, c.nodes = l₁ ++ x :: l₂ ∧
            ∀ k (hk : k < v.left.length) (hk' : k < v.right.length),
              (v.fs k hk hk').nodes.Subperm (l₁ ++ l₂)) ∨ c.AllBaseUnfold ∨
          (c.AllDeclNonRaising ∧ c.HasConsBlock) := by
  have h2 := gate2_of_hunf_hypotheses hD c hab hs hwa hwb hnf
  refine ⟨h2, fun v hv => ?_⟩
  exact gate3_guard_of_allBase hD _ (by simp) c hab h2 hnf v hv

/-! ## Axiom audit

⚠ This module is **not** registered in `Scratch.lean`, so `lake build Scratch`
does not compile it.  Its acceptance check is
`lake build BorrowCheck.BC.Proofs.Transitivity.Scratch.UnfGate3`, judged by
grepping the output for `error` and `sorry`.  Every declaration in the file is
covered by the audit below, either directly or as a dependency of one of the
entries. -/

#print axioms c_not_fresh
#print axioms c'_fresh
#print axioms c'_normal
#print axioms c'_noRefl
#print axioms c'_flipFree
#print axioms fieldCtor_a_b
#print axioms c'_asAdtHeader?_isSome
#print axioms c'_tail_consumesUnfold
#print axioms c'_asAdtField?_isSome
#print axioms c'_gate3
#print axioms gate3_of_allBase
#print axioms gate3_guard_of_allBase
#print axioms base_step_covariant
#print axioms allFieldable_of_allBase_covariant
#print axioms gate2_of_allBase_covariant
#print axioms ctorOk_of_hasAdtArgs
#print axioms gate2_of_hunf_hypotheses
#print axioms gates23_of_hunf_hypotheses

end UnfGate3
end BorrowCheck.BC
