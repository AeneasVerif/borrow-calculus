/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.FieldBlockWall —
  **a scratch experiment, not part of the construction.**

  `Scratch/FieldCounterexample.lean` measured the *first* field descent through
  `Gen.fieldBlock`: a chain that **consumes** an ADT-unfolding node, where the
  stamped `comp₁` strictly drops (`FieldCE.stamped_MLt`).

  This module measures the shape §78 says is fatal and §108.3 says the
  `fieldBlock` wiring would re-open: a reachable chain that **holds a block in a
  field-descendable position and consumes nothing**.  It is built from
  `FieldCE`'s own declaration context, so nothing about the setting changes.

  Nothing here is imported by `BorrowCheck.BC`; it is isolated so it can be
  deleted in one command.  It contains **no `sorry`** — see §5.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.FieldCounterexample

namespace BorrowCheck.BC
namespace FieldBlockWall

open FieldCE

/-! ## §1 — a second `Subtype-Adt` element, `m ≤ m`

`FieldCE.h₁ : a ≤ m` is already a `Subtype-Adt` element.  To build a chain
**both** of whose elements are `Subtype-Adt` — i.e. a chain where the field
descent, once `Gen.fieldBlock` is wired, consumes **nothing** — we need a second
one.  `hId` is `Subtype-Adt` on `m ≤ m` with a `Subtype-Refl` type-argument
premise.

It is *not* recognised by `Gen.isRefl?`, which only fires on a `Subtype-Refl` at
the **top** of the element (`Step/Normalise.lean:361–370`); so normalisation does
not drop it, exactly as `FieldCE`'s `h₂field` is not dropped. -/

/-- `hId : m ≤ m` by **Subtype-Adt**. -/
def hId : SubtypeT D Δ Γ m m :=
  .adt (T := "T") (αs := []) (τs := [L]) (αs' := []) (τs' := [L]) rfl rfl rfl
    (fun i hi => by simp at hi) rfl
    (fun j hj => match j, hj with
      | 0, _ => .covariant (.refl rfl)
      | (_ + 1), hj => absurd hj (by simp))

/-- The skeleton of `hId`: an ordinary `Subtype-Adt` node over a covariant
    `Subtype-Refl`. -/
def uhId : DerivSkel :=
  .sub .adt 0 m m [.subV .covariant .covariant L L [skRefl L L]]

theorem skel_hId : hId.skel = uhId := rfl

/-- **`hId` holds no ADT-unfolding node at all.** -/
theorem nodes_hId : hId.nodes = [] := by
  show DerivSkel.nodes _ = _
  rw [skel_hId]
  conv_lhs => rw [uhId]
  rw [DerivSkel.nodes_ordinary .adt rfl]
  simp [skRefl, DerivSkel.nodes, SubTag.isUnfold]

/-- `hId` is not a reflexivity element, so normalisation keeps it. -/
theorem isRefl_hId : (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
    (.covariant hId)).isRefl? = none := rfl

/-! ## §2 — the wall chain, and that it is reachable

`cW` is `a ≤ m ≤ m`: two `Subtype-Adt` elements.  It is `Reachable.entry` — the
compose entry itself, level zero, exactly as `FieldCE.c` is. -/

/-- **The wall chain.**  Two `Subtype-Adt` elements. -/
def cW : GenChain D Δ Γ .covariant a m :=
  .cons (.base (.covariant h₁)) (.single (.base (.covariant hId)))

/-- **It is reachable — by `Reachable.entry`, not by assumption.** -/
theorem cW_reachable : cW.Reachable :=
  GenChain.Reachable.entry (.covariant h₁) (.covariant hId)

theorem cW_normal : cW.Normal := ⟨rfl, rfl⟩

theorem cW_noRefl : cW.NoRefl := ⟨rfl, rfl⟩

theorem nodes_cW : cW.nodes = [uq, u₂] := by
  show (Gen.nodes _) ++ (Gen.nodes _) = _
  show (SubtypeVT.covariant h₁).nodes ++ (SubtypeVT.covariant hId).nodes = _
  rw [SubtypeVT.nodes_covariant, SubtypeVT.nodes_covariant, nodes_h₁, nodes_hId]
  rfl

/-- **`comp₁` of the wall chain is `2`.** -/
theorem comp₁_cW : cW.comp₁ = 2 := by
  rw [GenChain.comp₁, nodes_cW, DerivSkel.card]
  rw [List.dedup_cons_of_notMem (by simp [uq_ne_u₂])]
  rw [List.dedup_cons_of_notMem (by simp)]
  simp

/-- The wall chain carries no declared type: both elements are `base`. -/
theorem decl_cW : cW.decl = 0 := rfl

/-! ## §3 — the field descent, as `Gen.fieldBlock` would build it

`FieldCE.blk` is already the block `Gen.fieldBlock` produces from `h₁`.  We need
the second one, from `hId`: the same declaration `T`, the same field type
`box X`, but at the instantiation `[L] → [L]` and with a `Subtype-Refl` premise
family.  Both are built by `Gen.fieldBlock` itself — nothing existing is
touched, and no new arm is added to `Gen.asAdtField?`. -/

theorem shsub_L_L : SharedSubtype D Δ Γ L L := .refl rfl

theorem hτsh_TId : ∀ j (hj : j < Tdecl.typeVars.length),
    SharedSubtypeV D Δ Γ (Tdecl.typeVars[j]).variance
      ((Tdecl.tyArg [L] (Tdecl.typeVars[j]).name).getD (.var (Tdecl.typeVars[j]).name))
      ((Tdecl.tyArg [L] (Tdecl.typeVars[j]).name).getD (.var (Tdecl.typeVars[j]).name)) :=
  fun j hj => match j, hj with
    | 0, _ => .covariant shsub_L_L
    | (_ + 1), hj => absurd hj (by simp [Tdecl])

theorem hok_TId : SubstWfOk D Tdecl Δ [L] [L] where
  decls := wf_D
  len := rfl
  len' := rfl
  args := by
    intro v hv
    simp only [List.mem_singleton] at hv
    subst hv
    exact wf_L'
  args' := by
    intro v hv
    simp only [List.mem_singleton] at hv
    subst hv
    exact wf_L'
  shape := by simp [L, Value.shape]

/-- `hId`'s type-argument premise family, read by binder name: a
    `Subtype-Refl`. -/
def ps_TId : ∀ i, i < Tdecl.typeVars.length →
    SubtypeVT D Δ Γ (Tdecl.tyVarVariance i)
      ((Tdecl.tyArg [L] (Tdecl.tyVarName i)).getD (.var (Tdecl.tyVarName i)))
      ((Tdecl.tyArg [L] (Tdecl.tyVarName i)).getD (.var (Tdecl.tyVarName i))) :=
  fun i hi => match i, hi with
    | 0, _ => .covariant (.refl rfl)
    | (_ + 1), hi => absurd hi (by simp [Tdecl])

/-- **The second newborn block**, from `hId`. -/
noncomputable def blkId₀ :=
  Gen.fieldBlock (D := D) (Δ := Δ) (Γ := Γ) (T_d := Tdecl) (αs := []) (αs' := [])
    (τs := [L]) (τs' := [L]) wfVar_T wfCtors_T hα_T hτsh_TId hok_TId ps_TId 0 0
    (by simp [Tdecl]) (by simp [Tdecl, TypeDecl.ctor])

/-- The same block with its endpoints displayed. -/
noncomputable def blkId : Gen D Δ Γ .covariant (.box L) (.box L) :=
  (Gen.castParts substDecl_L substDecl_L blkId₀.1).1

theorem nodes_blkId : blkId.nodes = [] := by
  rw [blkId, Gen.castParts_nodes]
  show (SubtypeVT.covariant (SubtypeT.refl (D := D) (Δ := Δ) (Γ := Γ)
    (v₀ := L) (τ := L) rfl)).nodes ++ ([] : List DerivSkel) = []
  rw [SubtypeVT.nodes_covariant, SubtypeT.nodes_refl]
  rfl

/-- **The child chain** the field descent would recurse into at `k = 0`: two
    blocks, one from each `Subtype-Adt` element. -/
noncomputable def childW : GenChain D Δ Γ .covariant (.box A) (.box L) :=
  .cons blk (.single blkId)

theorem nodes_childW : childW.nodes = [uq, u₂] := by
  show blk.nodes ++ (Gen.nodes _) = _
  rw [nodes_blk, nodes_blkId]
  rfl

/-- **`comp₁` of the child is `2`.** -/
theorem comp₁_childW : childW.comp₁ = 2 := by
  rw [GenChain.comp₁, nodes_childW, DerivSkel.card]
  rw [List.dedup_cons_of_notMem (by simp [uq_ne_u₂])]
  rw [List.dedup_cons_of_notMem (by simp)]
  simp

/-- **`comp₁` is FLAT: `2 → 2`.**  Nothing was consumed, so nothing could
    drop. -/
theorem comp₁_flat_W : childW.comp₁ = cW.comp₁ := by
  rw [comp₁_childW, comp₁_cW]

/-- The child carries **two** copies of the declared field type `box X`. -/
theorem decl_childW : childW.decl
    = sizeOf (Value.box (.var "X")) + sizeOf (Value.box (.var "X")) := by
  show blk.declSize + (GenChain.single blkId).decl = _
  rw [show (GenChain.single blkId).decl = blkId.declSize from rfl, blk, blkId]
  rw [(Gen.castParts substDecl_A substDecl_L blk₀.1).2.2.1,
    (Gen.castParts substDecl_L substDecl_L blkId₀.1).2.2.1]
  exact rfl

/-- **`comp₂` RISES: `0 → 2 · sizeOf (box X) > 0`.** -/
theorem decl_rises_W : cW.decl < childW.decl := by
  rw [decl_cW, decl_childW]
  simp only [Value.box.sizeOf_spec]
  omega

/-! ## §4 — the measurement

`composeFuel`'s field case would have to call
`rec childW … : MLt (childW.comp₁, childW.decl, childW.mass)
                    (cW.comp₁, cW.decl, cW.mass)`.
It cannot: `comp₁` is flat because **nothing was consumed**, and the tail rises
because two blocks were born. -/

/-- **THE WALL, UNSTAMPED.** -/
theorem MLt_fails_W :
    ¬ MLt (childW.comp₁, childW.decl, childW.mass) (cW.comp₁, cW.decl, cW.mass) := by
  intro h
  rcases h with h | ⟨_, h | ⟨h, _⟩⟩
  · exact absurd h (by rw [comp₁_flat_W]; exact Nat.lt_irrefl _)
  · exact absurd h (Nat.not_lt.mpr (Nat.le_of_lt (by
      simpa only [decl_cW] using decl_rises_W)))
  · exact absurd h (Nat.ne_of_gt (by simpa only [decl_cW] using decl_rises_W))

/-! ### The stamped chain — the same answer

`FieldCE.stamped_MLt` broke the earlier counterexample because that chain
**consumed** an unfolding node whose skeleton collided with a surviving twin;
the birth stamps separated them and `comp₁` dropped `3 → 2`.

Here nothing is consumed at all.  Below is the chain the entry really builds —
`SubtypeT.stampAt` applied exactly as `Subtype.trans_of_compose` applies it — and
its `comp₁` is `2`, the child's is `2`, and `MLt` is false again. -/

/-- The entry chain, stamped exactly as `Subtype.trans_of_compose` stamps it:
    `h₁` from `0`, `hId` from `h₁.npromo`. -/
noncomputable def cWEntry : GenChain D Δ Γ .covariant a m :=
  .cons (.base (.covariant (h₁.stampAt 0)))
    (.single (.base (.covariant (hId.stampAt h₁.npromo))))

theorem cWEntry_reachable : cWEntry.Reachable :=
  GenChain.Reachable.entry (.covariant (h₁.stampAt 0))
    (.covariant (hId.stampAt h₁.npromo))

/-- `hId` holds no unfolding node, so stamping it changes nothing. -/
theorem nodes_stamp_hId (t : Nat) : (hId.stampAt t).nodes = [] := by
  show DerivSkel.nodes _ = _
  rw [show (hId.stampAt t).skel
      = DerivSkel.sub .adt 0 m m [.subV .covariant .covariant L L [skRefl L L]]
    from rfl]
  rw [DerivSkel.nodes_ordinary .adt rfl]
  simp [skRefl, DerivSkel.nodes, SubTag.isUnfold]

theorem nodes_cWEntry : cWEntry.nodes = [uq' 0 1, u₂' 1] := by
  show (Gen.nodes _) ++ (Gen.nodes _) = _
  show (SubtypeVT.covariant (h₁.stampAt 0)).nodes
    ++ (SubtypeVT.covariant (hId.stampAt h₁.npromo)).nodes = _
  rw [SubtypeVT.nodes_covariant, SubtypeVT.nodes_covariant,
    SubtypeT.nodes, skel_stamp_h₁, nodes_stamp_hId]
  conv_lhs => rw [uh₁']
  rw [DerivSkel.nodes_ordinary .adt rfl]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, DerivSkel.nodes, nodes_uq']

/-- **INV-F holds on the wall chain**: the two occurrences carry the distinct
    stamps `0` and `1`. -/
theorem cWEntry_fresh : cWEntry.Fresh := by
  rw [GenChain.Fresh, GenChain.stamps, nodes_cWEntry]
  simp [DerivSkel.stamps, DerivSkel.stamp, uq', u₂']

/-- **`comp₁` of the stamped wall chain is `2`** — the stamps buy nothing,
    because the two occurrences were already distinct. -/
theorem comp₁_cWEntry : cWEntry.comp₁ = 2 := by
  rw [GenChain.comp₁, nodes_cWEntry, DerivSkel.card]
  rw [List.dedup_cons_of_notMem (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact uq'_ne_u₂' 0 1 1)]
  simp

/-- The stamped block from `h₁` is `FieldCE.blk' 0 1`; the one from `hId` is
    `blkId`, which holds no node either way. -/
noncomputable def childWEntry : GenChain D Δ Γ .covariant (.box A) (.box L) :=
  .cons (blk' 0 1) (.single blkId)

theorem nodes_childWEntry : childWEntry.nodes = [uq' 0 1, u₂' 1] := by
  show (blk' 0 1).nodes ++ (Gen.nodes _) = _
  rw [nodes_blk', nodes_blkId]
  rfl

theorem comp₁_childWEntry : childWEntry.comp₁ = 2 := by
  rw [GenChain.comp₁, nodes_childWEntry, DerivSkel.card]
  rw [List.dedup_cons_of_notMem (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact uq'_ne_u₂' 0 1 1)]
  simp

theorem decl_cWEntry : cWEntry.decl = 0 := rfl

theorem decl_childWEntry : childWEntry.decl
    = sizeOf (Value.box (.var "X")) + sizeOf (Value.box (.var "X")) := by
  show (blk' 0 1).declSize + (GenChain.single blkId).decl = _
  rw [show (GenChain.single blkId).decl = blkId.declSize from rfl, blk', blkId]
  rw [(Gen.castParts substDecl_A substDecl_L (blk₀' 0 1).1).2.2.1,
    (Gen.castParts substDecl_L substDecl_L blkId₀.1).2.2.1]
  exact rfl

/-- **THE WALL SURVIVES THE STAMPED MEASURE.**  On a chain the entry itself
    produces, with the entry's own stamps and INV-F satisfied, the field descent
    through `Gen.fieldBlock` leaves `comp₁` flat at `2` and raises `comp₂` from
    `0`.  `MLt` is false. -/
theorem MLt_fails_stamped :
    ¬ MLt (childWEntry.comp₁, childWEntry.decl, childWEntry.mass)
        (cWEntry.comp₁, cWEntry.decl, cWEntry.mass) := by
  have hrise : cWEntry.decl < childWEntry.decl := by
    rw [decl_cWEntry, decl_childWEntry]
    simp only [Value.box.sizeOf_spec]
    omega
  intro h
  rcases h with h | ⟨_, h | ⟨h, _⟩⟩
  · exact absurd h (by
      rw [comp₁_childWEntry, comp₁_cWEntry]; exact Nat.lt_irrefl _)
  · exact absurd h (Nat.not_lt.mpr (Nat.le_of_lt (by
      simpa only [decl_cWEntry] using hrise)))
  · exact absurd h (Nat.ne_of_gt (by simpa only [decl_cWEntry] using hrise))

/-- Side by side with `FieldCE.the_point`: the stamps rescue a **consuming**
    descent and do nothing for a **non-consuming** one. -/
theorem the_wall :
    cWEntry.Reachable ∧ cWEntry.Fresh ∧
      cWEntry.comp₁ = 2 ∧ childWEntry.comp₁ = 2 ∧
      cWEntry.decl = 0 ∧ 0 < childWEntry.decl ∧
      ¬ MLt (childWEntry.comp₁, childWEntry.decl, childWEntry.mass)
          (cWEntry.comp₁, cWEntry.decl, cWEntry.mass) :=
  ⟨cWEntry_reachable, cWEntry_fresh, comp₁_cWEntry, comp₁_childWEntry,
    decl_cWEntry, by
      have : cWEntry.decl < childWEntry.decl := by
        rw [decl_cWEntry, decl_childWEntry]
        simp only [Value.box.sizeOf_spec]
        omega
      simpa only [decl_cWEntry] using this,
    MLt_fails_stamped⟩

#print axioms the_wall
#print axioms MLt_fails_W

/-! ## §5 — the escape: this chain is `composeAdt`'s, not `composeField`'s

The wall chain's **endpoints are both folded ADTs** — `a = T⟨A⟩`, `m = T⟨L⟩` —
because a `Subtype-Adt` element is folded on both sides.  `composeAdt` is tried
**before** `composeField` in `composeFuel`'s dispatch
(`SubtypeTCompose.lean:1381` vs `:1387`), and its two views both succeed here.

That is the whole content of the favourable answer: the shape whose measure
fails is not a shape `composeField` is ever asked about. -/

theorem endpoints_folded :
    a = Value.adt "T" [] [A] ∧ m = Value.adt "T" [] [L] := ⟨rfl, rfl⟩

/-- Neither endpoint is a constructor value, so `composeField` would dispatch at
    the default constructor index `0`. -/
theorem fieldCtor_cW : Value.fieldCtor a m = 0 := rfl

/-- **`composeAdt`'s first view succeeds.** -/
theorem cW_asAdtHeader_isSome : (GenChain.asAdtHeader? cW).isSome = true := rfl

/-- **`composeAdt`'s second view succeeds too**, on the header chain the first
    produced — so `composeAdt` reaches its endpoint `dite`, which
    `endpoints_folded` satisfies. -/
theorem cW_asAdtArg_isSome :
    ((GenChain.asAdtHeader? cW).bind
      (fun hd => (GenChain.asAdtArg? hd.hdr).map (fun _ => ()))).isSome = true :=
  rfl

/-- The same two facts on the stamped chain the entry really builds. -/
theorem cWEntry_asAdtHeader_isSome :
    (GenChain.asAdtHeader? cWEntry).isSome = true := rfl

theorem cWEntry_asAdtArg_isSome :
    ((GenChain.asAdtHeader? cWEntry).bind
      (fun hd => (GenChain.asAdtArg? hd.hdr).map (fun _ => ()))).isSome = true :=
  rfl

#print axioms cW_asAdtArg_isSome

/-! ## §6 — the probes, restated for the WIRED arm

Until §60 these three read `… .asAdtField? hD ctor = none := rfl`: negative
controls asserting that a `Subtype-Adt` `base` element has **no** field view.
Wiring `Gen.fieldBlock` through `Gen.adtBlockFields?` is precisely the change
that falsifies them, and their failure is the strongest available evidence that
the arm fires — `rfl` no longer proves `none`.  §61.2 restates them as the
positive controls they became: `isSome`, at the one constructor index `T` has,
via `Gen.asAdtField?_isSome_of_adt` and `AdtBlockOk`.  The *direction* of each
probe is inverted; its subject — that `Gen.asAdtField?` sees a `Subtype-Adt`
element — is unchanged, and §7 below, which is what confines the wall, does not
depend on any of them. -/

/-- `T` has exactly one constructor, so index `0` is in range. -/
theorem ctorLt_T : 0 < (D.lookup "T").constructors.length := by
  rw [lookup_T]; simp [Tdecl]

/-- The block side conditions at `hId`'s endpoints, `m ≤ m`. -/
theorem hId_adtBlockOk : AdtBlockOk D Δ "T" [] [] [L] [L] 0 :=
  ⟨wf_D, wf_m, wf_m, ctorLt_T⟩

/-- The block side conditions at `h₁`'s endpoints, `a ≤ m`. -/
theorem h₁_adtBlockOk : AdtBlockOk D Δ "T" [] [] [A] [L] 0 :=
  ⟨wf_D, wf_a, wf_m, ctorLt_T⟩

/-- **`asAdtField?` is `some` on `hId`**, a `Subtype-Adt` element — the arm
    `Gen.fieldBlock` fills.  This is `hId_asAdtField_none` inverted. -/
theorem hId_asAdtField_isSome (hD : D.WellFormed) :
    ((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (.covariant hId)).asAdtField?
      hD 0).isSome = true :=
  Gen.asAdtField?_isSome_of_adt (T := "T") (αs := []) (τs := [L])
    (αs' := []) (τs' := [L]) hD rfl rfl rfl (fun i hi => by simp at hi) rfl
    (fun j hj => match j, hj with
      | 0, _ => .covariant (.refl rfl)
      | (_ + 1), hj => absurd hj (by simp))
    hId_adtBlockOk

/-- **`asAdtField?` is `some` on `h₁`** too.  This is `h₁_asAdtField_none`
    inverted. -/
theorem h₁_asAdtField_isSome (hD : D.WellFormed) :
    ((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (.covariant h₁)).asAdtField?
      hD 0).isSome = true :=
  Gen.asAdtField?_isSome_of_adt (T := "T") (αs := []) (τs := [A])
    (αs' := []) (τs' := [L]) hD rfl rfl rfl (fun i hi => by simp at hi) rfl
    (fun j hj => match j, hj with
      | 0, _ => .covariant q
      | (_ + 1), hj => absurd hj (by simp))
    h₁_adtBlockOk

/-- **So the wall chain now HAS a field view**, and `composeField` reaches its
    measure guard on it — which is exactly why §5's escape (the chain is
    `composeAdt`'s, not `composeField`'s) is the load-bearing argument and not
    the absence of the arm.  This is `cW_asAdtField_none` inverted. -/
theorem cW_asAdtField_isSome (hD : D.WellFormed) :
    (GenChain.asAdtField? hD 0 cW).isSome = true :=
  GenChain.asAdtField?_isSome_of_allFieldable hD 0 cW
    ⟨h₁_asAdtField_isSome hD, hId_asAdtField_isSome hD⟩

/-! ## §7 — why the wall is confined to `.adt`-ended chains

`composeField`'s guard fails exactly when **no element consumes**.  Post-wiring
the non-consuming, `asAdtField?`-able elements are:

| element | left endpoint | right endpoint |
|---|---|---|
| `base` at `Subtype-Cons` | `.cons U n …` | `.cons U n …` |
| `base` at `Subtype-Adt` (post-wiring) | `.adt U …` | `.adt U …` |
| `subst` over `.cons U m …` | `.cons U m …` | `.cons U m …` |
| `subst` over `.adt U …` (promotion) | `.adt U …` | `.adt U …` |
| `declSub` | shape of `σ_c` | shape of `σ_p` |

Every row but the last has the **same shape on both sides**, so in a chain — whose
adjacent elements share the value between them — cons-shaped and adt-shaped
elements can never be adjacent.  A `.cons`-ended non-consuming chain is therefore
**all cons-shaped**, and there the tail pays: `Gen.fieldCurrent` shrinks the
declared type strictly, and a `base` field premise keeps `declSize = 0`.

`Gen.declSub` is the one row that could bridge the two shapes — and it has **no
creation site** in the development: every occurrence of the constructor
(`SubtypeTGen.lean:217`, `Step/Shapes.lean:277/678/688/697`,
`Step/Adt.lean:421/1230`, `Step/Fields.lean:1290`) *descends* an existing
`declSub`.  The two shape facts and the tail bound are below. -/

/-- A block over a **constructor-valued** declared type has `.cons` endpoints. -/
theorem substDecl_cons_isCons (T_d : TypeDecl) (U : String) (m : Nat)
    (βs : List (Option Lifetime)) (σs υs : List Value)
    (αs : List (Option Lifetime)) (τs : List Value) :
    ((Value.cons U m βs σs υs).substDecl T_d αs τs).IsCons := by
  rw [Value.substDecl]
  exact True.intro

/-- A block over a **folded** declared type — a promotion, the sole tail-raising
    field descent — never has a `.cons` endpoint. -/
theorem substDecl_adt_not_isCons (T_d : TypeDecl) (U : String)
    (βs : List (Option Lifetime)) (σs : List Value)
    (αs : List (Option Lifetime)) (τs : List Value) :
    ¬ ((Value.adt U βs σs).substDecl T_d αs τs).IsCons := by
  rw [Value.substDecl]
  exact id

/-- **The cons-shaped block pays in `comp₂`.**  Descending a block over a
    constructor-valued declared type into its `k`-th field replaces that declared
    type by `υs[k]`, a strict subterm — so `comp₂` strictly drops while `comp₁`
    stays put, and `MLt.of_lt₂` discharges the step.  This is the general
    statement, not an instance. -/
theorem fieldCurrent_declSize_lt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T_d : TypeDecl} {U : String} {nn : Nat}
    {βs : List (Option Lifetime)} {σs υs : List Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv : WfVariance D false p T_d (.cons U nn βs σs υs))
    (hwf : (Value.cons U nn βs σs υs).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.cons U nn βs σs υs).ArityOk D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))
    (k : Nat) (hk : k < υs.length) :
    (Gen.fieldCurrent hv hwf hα hτsh hok ps k hk).1.declSize
      < (Gen.subst T_d (.cons U nn βs σs υs) αs αs' τs τs' hv hwf har hα hτsh
          hok ps).declSize := by
  show sizeOf (υs[k]) < sizeOf (Value.cons U nn βs σs υs)
  have h := List.sizeOf_lt_of_mem (List.getElem_mem hk)
  simp only [Value.cons.sizeOf_spec]
  omega

#print axioms fieldCurrent_declSize_lt
#print axioms cW_asAdtField_isSome

end FieldBlockWall
end BorrowCheck.BC
