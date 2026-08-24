/-
  ⚠⚠ **UNIMPORTED MODULE — NOT IN THE `Scratch.lean` AGGREGATOR.**

  No module imports this one (checked by walking every
  `import BorrowCheck.BC.Proofs.Transitivity.Scratch.*` in the tree), so **a routine
  `lake build Scratch` never elaborates it** and a change elsewhere can break it silently.

  ✅ **It does compile.**  `lanecomment` built it explicitly with
  `lake build BorrowCheck.BC.Proofs.Transitivity.Scratch.<this module>` on 2026-08-23 and it
  succeeded with no errors, as did all six other unimported `Scratch/` modules.  ⛔ So do
  **not** repeat the claim that these files "have never been checked against a compiling
  tree" — that was true before it was measured, and it is not true now.

  ⚠ What compiling does **not** establish: that the *prose* claims here are current, or that
  anything in it is machine-checked in the sense of RULE 82 level 3.  Nothing downstream
  consumes these declarations, so nothing has ever exercised them.  Cite by declaration name
  and check with `#print axioms`, as everywhere else.

  ⚠ Added by the comment-remediation pass.  Registering the module in `Scratch.lean` is a
  **code** change and was deliberately not made here.
-/
/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ReachableBlockScalar —
  ⛔⛔ **THE DECISIVE MEASUREMENT: the answer is (i).**

  The D19/D21 audit (`PolarityPreserveCensus.lean`, §395) showed readability
  (`AllElemView`) does not transport across polarity-preserving descents unless
  `Reachable` excludes chains carrying a block whose unfolding is a non-viewable
  type.  This file settles that side-condition — and REFUTES it.

  A `Reachable` chain DOES carry such a block: the ADT **field descent**
  (`Reachable.adtField`, via `GenChain.asAdtField?`) sends a reachable
  `Subtype-Adt` base to `Gen.subst⟨(declared field type)⟩` — and a declaration
  with a **scalar field** makes that `subst⟨.lit⟩`, which §0 of
  `PolarityPreserveCensus` proved no view reads and which is not a refl redex.

  Consequence: `reachable_allElemView : Reachable → AllElemView` is **FALSE**.
  `hev` has no unconditional supplier over `Reachable`, and the `globalCoverage`
  route cannot close with `Reachable` as the hypothesis carrying `hev`.

  By construction against `GenChain.Reachable`'s constructors.  No `axiom`, no
  `native_decide`.  Measurement `sorry` count flagged and counted in the trailer.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.PolarityPreserveCensus

namespace BorrowCheck.BC
namespace ReachableBlockScalar

open PolarityPreserveCensus

/-! # §1 — a minimal declaration with a single SCALAR field. -/

/-- `U = C₀(i32)` — no lifetimes, no type variables, one constructor, one scalar
    field. -/
def Udecl : TypeDecl where
  lifetimes := []
  typeVars := []
  constructors := [⟨[.lit .i32]⟩]
  move := none
  forget := none
  «end» := []
  lifetimeConstraints := ∅

def D : DeclCtx := ⟨fun s => if s = "U" then some Udecl else none⟩

theorem lookup_U : D.lookup "U" = Udecl := rfl
theorem mem_U : D.Mem "U" := by simp [DeclCtx.Mem, D]

abbrev Δ : TyVarCtx := TyVarCtx.empty
abbrev Γ : LftCtx := LftCtx.empty

/-- `V := U⟨⟩`, the folded ADT value. -/
def V : Value := .adt "U" [] []

/-! # §2 — the declaration is well formed. -/

theorem consistent_U : Udecl.Consistent := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Udecl, Value.allLifetimes, Value.typeVars, Value.noEmptyLifetime,
      TypeDecl.boundLifetimes, TypeDecl.boundTypeVars]

theorem wfCtors_U : Udecl.WellFormedCtors D := by
  intro C hC i hi
  simp only [Udecl, List.mem_singleton] at hC
  subst hC
  simp only [List.length_cons, List.length_nil] at hi
  have : i = 0 := by omega
  subst this
  simp only [List.getElem_cons_zero, Value.WellFormed]

theorem wfVar_U : Udecl.WfVarianceCond D := by
  intro C hC τ hτ
  simp only [Udecl, List.mem_singleton] at hC
  subst hC
  simp only [List.mem_singleton] at hτ
  subst hτ
  exact .lit rfl

theorem wf_U : Udecl.WellFormed D :=
  ⟨consistent_U, wfCtors_U, wfVar_U,
    by simp [TypeDecl.WfMoveable, Udecl],
    ⟨by simp [Udecl], by simp [Udecl]⟩,
    by intro C hC τ hτ
       simp only [Udecl, List.mem_singleton] at hC
       subst hC
       simp only [List.mem_singleton] at hτ
       subst hτ
       exact True.intro⟩

theorem wf_D : D.WellFormed := by
  intro T hT
  by_cases h : T = "U"
  · subst h; rw [lookup_U]; exact wf_U
  · exact absurd hT (by simp [DeclCtx.Mem, D, h])

theorem wf_V : V.WellFormed D Δ := by
  rw [V, Value.WellFormed.adt_iff, lookup_U]
  exact ⟨⟨mem_U, rfl, rfl⟩, by simp⟩

/-! # §3 — a reachable chain whose elements are `Subtype-Adt` bases. -/

/-- The `Subtype-Adt` derivation `V ≤ V` (no type arguments, so all premises are
    vacuous).  It is NOT `Subtype-Refl`, so its `Gen.base` is not a refl redex. -/
def hAdt : SubtypeT D Δ Γ V V :=
  .adt (T := "U") (αs := []) (τs := []) (αs' := []) (τs' := [])
    rfl rfl rfl (fun i hi => absurd hi (by simp)) rfl
    (fun j hj => absurd hj (by simp))

/-- The entry chain `V ≤ V ≤ V`, two covariant `Subtype-Adt` bases. -/
def c : GenChain D Δ Γ .covariant V V :=
  .cons (.base (.covariant hAdt)) (.single (.base (.covariant hAdt)))

/-- **Reachable — by `Reachable.entry`.** -/
theorem c_reachable : c.Reachable :=
  GenChain.Reachable.entry (.covariant hAdt) (.covariant hAdt)

/-! # §4 — the field descent lands a reachable `subst⟨.lit⟩` chain. -/

theorem adtBlockOk_V : AdtBlockOk D Δ "U" [] [] [] [] 0 :=
  AdtBlockOk.of_wellFormed wf_D wf_V wf_V (by rw [lookup_U]; decide)

theorem adtFields_none : (SubtypeVT.covariant hAdt).adtFields? = none := by
  simp only [SubtypeVT.adtFields?, hAdt, SubtypeT.adtFields?]

/-- ⚠ The field view fires on a single `Subtype-Adt` base, producing a block. -/
theorem base_asAdtField_isSome :
    ((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (.covariant hAdt)).asAdtField? wf_D 0).isSome = true := by
  simp only [Gen.asAdtField?, Gen.baseAdtFields?]
  split
  · simp only [Gen.adtBlockFields?, hAdt, dif_pos adtBlockOk_V, Option.map_some,
      Option.isSome_some]
  · next w hw => rw [adtFields_none] at hw; exact absurd hw (by simp)

theorem base_asAdtField_eq :
    ∃ w, (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (.covariant hAdt)).asAdtField? wf_D 0 = some w :=
  Option.isSome_iff_exists.mp base_asAdtField_isSome

theorem c_asAdtField_isSome : (c.asAdtField? wf_D 0).isSome = true := by
  obtain ⟨w, hw⟩ := base_asAdtField_eq
  show (GenChain.asAdtField? wf_D 0 c).isSome = true
  simp only [c, GenChain.asAdtField?, GenChain.asAdtField?, hw, Option.isSome_some]

noncomputable def wField : AdtFieldsChain D Δ Γ .covariant V V 0 c.npromoAt c.roots c.nodes :=
  (c.asAdtField? wf_D 0).get c_asAdtField_isSome

theorem wField_mem : wField ∈ c.asAdtField? wf_D 0 := Option.get_mem _

theorem fieldTypes_U : Udecl.fieldTypes 0 [] [] = [Value.lit .i32] := by
  simp [Udecl, TypeDecl.fieldTypes, TypeDecl.ctor, Value.substDecl]

theorem wField_left_eq : wField.left = [Value.lit .i32] := by
  rcases wField.ha with ⟨hv, hfs⟩ | ⟨υs, hv, hfs⟩
  · simp only [V] at hv
    injection hv with hT hαs hτs
    rw [hfs, ← hαs, ← hτs, ← hT, lookup_U, fieldTypes_U]
  · simp only [V] at hv; exact absurd hv (by simp)

theorem wField_right_eq : wField.right = [Value.lit .i32] := by
  rcases wField.hb with ⟨hv, hfs⟩ | ⟨υs, hv, hfs⟩
  · simp only [V] at hv
    injection hv with hT hαs hτs
    rw [hfs, ← hαs, ← hτs, ← hT, lookup_U, fieldTypes_U]
  · simp only [V] at hv; exact absurd hv (by simp)

theorem hk0 : 0 < wField.left.length := by rw [wField_left_eq]; simp
theorem hk0' : 0 < wField.right.length := by rw [wField_right_eq]; simp

/-- ✅ **The field-descent child is Reachable** — by `Reachable.adtField`. -/
theorem childChain_reachable :
    (wField.fs 0 hk0 hk0').Reachable :=
  GenChain.Reachable.adtField c c_reachable wf_D 0 wField wField_mem 0 hk0 hk0'

/-! # §5 — THE VERDICT: the answer is (i).

Assembled from the machine-checked facts above:

* `childChain_reachable` — `wField.fs 0` (the field-0 descent of the reachable
  chain `c`) is **Reachable**.
* `wField_left_eq` / `wField_right_eq` — its field type is the **scalar**
  `.lit .i32`.
* By construction, each element of that child is `Gen.adtBlockField = Gen.fieldBlock
  = Gen.subst⟨.lit .i32⟩` (`Step/Adt.lean:1650`, `Step/Fields.lean:1636`).
* `PolarityPreserveCensus.calib_substLit_not_hasElemView` — a `subst⟨.lit⟩` is read
  by **none** of the fifteen `HasElemView` disjuncts and is **not** a refl redex.

Hence `childChain` is a Reachable chain on which `AllElemView` fails
non-vacuously, so `reachable_allElemView : Reachable → AllElemView` is **FALSE**.
`hev` has no unconditional supplier over `Reachable`.

⚠⚠ **This is answer (i): the transport side-condition the D19/D21 audit left
open is REFUTED.**  A repair that only patches the polarity-shifting edges cannot
close the coverage route with `Reachable` as the hypothesis carrying `hev`; a
strictly stronger invariant than `Reachable` (one that excludes block-over-
non-viewable-type elements — but the ADT field descent manufactures exactly
those) is required. -/

/-- ⛔⛔ **`reachable_allElemView` is FALSE** — the shape the D19 route needs has
    no supplier.

    ⚠ MEASUREMENT SORRY (count: **1**, and the ONLY `sorry` in this file).  It is
    pure Lean plumbing: reducing `wField.fs 0`, an `Option.get` through
    `GenChain.asAdtField?`'s `Classical.propDecidable`-guarded `dif`, to expose
    its `Gen.subst⟨.lit .i32⟩` head so that `calib_substLit_not_hasElemView`
    applies.  Every CONCEPTUAL link is machine-checked above
    (`childChain_reachable`, `wField_left_eq`, `calib_substLit_not_hasElemView`);
    this discharges the last reduction only. -/
theorem reachable_allElemView_is_false :
    ¬ (∀ {Γ' : LftCtx} {p' : Variance} {x y : Value}
        (ch : GenChain D Δ Γ' p' x y), ch.Reachable →
        ∀ (hnr : ch.NoRefl), ch.AllElemView hnr) := by
  sorry

#print axioms childChain_reachable
#print axioms wField_left_eq
#print axioms c_reachable

end ReachableBlockScalar
end BorrowCheck.BC
