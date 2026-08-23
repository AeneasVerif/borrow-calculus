import BorrowCheck.BC.Proofs.Transitivity.Scratch.BlockAdjacency
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ReachStrandedElimWork

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.HseWitness —
  **the `hse` refutation candidate, built as an actual witness.**

  Owns the third hypothesis of the coverage proof, `hse`:

      reachable_noStrandedElim : c.Reachable → c.NoStrandedElim

  The candidate: an ADT with a single `&mut` field whose borrow promise is a
  **dead loan**.  The trace (each link verified at source) is:

  - `fieldChain_cons_shape`: the field chain of `[base(consAdt), base(adt)]` at a
    `&mut` field is `cons gh tl`, `gh` the mutBorrow comparison, `tl` a `subst`
    block over the `mutBorrow` declared type.
  - `SubtypeT.mutBorrow`'s contravariant promise premise is, with a `mutLoan γ σ`
    field promise, exactly `mutLoanDeadLeft`.
  - `asMutBorrowBlkF?` splits `[gh, tl]`; `mutBorrowSplice` reverses the promise
    half; `GenChain.reverse` wraps every element in `Gen.flip`.
  - `normalise`/`pushFlip` keeps `flip(subst)` and rewrites
    `flip(base contravariant mutLoanDeadLeft)` into `base(covariant
    mutLoanDeadLeft)`, a genuine dead-left elimination.
  - Result: `[…, flip(subst), elim]` — a non-mover immediately left of an
    elimination, contradicting `NoStrandedElim`.
-/

namespace BorrowCheck.BC
namespace HseWitness

open GlobalCoverage ReachStrandedTransport ReachStrandedElimWork

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the declaration: a single `&mut(mutLoan γ σ | content)` field -/

/-- A well-formed declaration whose one constructor field is a mutable borrow
    `&mut^b (mutLoan^a () | ())` — the borrow promise is a loan. -/
def borrowDecl : TypeDecl where
  lifetimes := [⟨⟨"b"⟩, .invariant⟩, ⟨⟨"a"⟩, .invariant⟩]
  typeVars := []
  constructors :=
    [⟨[.mutBorrow (some ⟨"b"⟩) (.mutLoan (some ⟨"a"⟩) (.tuple [])) (.tuple [])]⟩]
  move := none
  forget := none
  «end» := []
  lifetimeConstraints := ∅

def borrowCtx : DeclCtx := ⟨fun T => if T = "T" then some borrowDecl else none⟩

theorem borrowDecl_consistent : borrowDecl.Consistent := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_1 =>
      intro C hC τ hτ
      simp only [borrowDecl, List.mem_singleton] at hC
      subst hC
      simp only [List.mem_singleton] at hτ
      subst hτ
      simp [borrowDecl, Value.allLifetimes, Value.typeVars,
        TypeDecl.boundLifetimes, TypeDecl.boundTypeVars]
  case refine_2 =>
      intro C hC τ hτ
      simp only [borrowDecl, List.mem_singleton] at hC
      subst hC
      simp only [List.mem_singleton] at hτ
      subst hτ
      simp [Value.noEmptyLifetime]
  case refine_3 => intro c hc; exact absurd hc (by simp [borrowDecl])
  case refine_4 => simp [borrowDecl]
  case refine_5 => simp [borrowDecl]
  case refine_6 =>
      intro C hC
      simp [borrowDecl] at hC
  case refine_7 =>
      intro C hC
      simp [borrowDecl] at hC
  case refine_8 => simp [borrowDecl]

theorem borrowDecl_ctors : borrowDecl.WellFormedCtors borrowCtx := by
  intro C hC i hi
  simp only [borrowDecl, List.mem_singleton] at hC
  subst hC
  have h0 : i = 0 := by simp only [List.length_singleton] at hi; omega
  subst h0
  have hc : Compat borrowCtx
      (Value.mutLoan (some ⟨"a"⟩) (.tuple [])) (.tuple []) :=
    Compat.mutLoan rfl (Compat.refl rfl)
  simp [borrowDecl, hc]

theorem borrowDecl_variance : borrowDecl.WfVarianceCond borrowCtx := by
  intro C hC τ hτ
  simp only [borrowDecl, List.mem_singleton] at hC
  subst hC
  simp only [List.mem_singleton] at hτ
  subst hτ
  refine WfVariance.mutBorrow (i := 0) (by simp [borrowDecl]) rfl rfl
    (by simp [borrowDecl, LE.le, Variance.Le]) ?_ ?_
  · intro _
    exact WfVariance.mutLoan (i := 1) (by simp [borrowDecl]) rfl rfl
      (by simp [borrowDecl, LE.le, Variance.Le])
      (WfVariance.tuple rfl (fun i hi => absurd hi (by simp)))
  · exact WfVariance.tuple rfl (fun i hi => absurd hi (by simp))

theorem borrowDecl_lft : borrowDecl.WfLftConstraints borrowCtx := by
  intro C hC τ hτ
  simp only [borrowDecl, List.mem_singleton] at hC
  subst hC
  simp only [List.mem_singleton] at hτ
  subst hτ
  simp only [WfEndable, WfEndables]
  exact ⟨Subtype.mutLoanSame rfl rfl (Subtype.refl rfl), trivial⟩

theorem borrowDecl_wf : borrowDecl.WellFormed borrowCtx :=
  ⟨borrowDecl_consistent, borrowDecl_ctors, borrowDecl_variance,
    (by intro C hC; simp [borrowDecl] at hC),
    ⟨by intro C hC; simp [borrowDecl] at hC,
      by intro C hC; simp [borrowDecl] at hC⟩,
    borrowDecl_lft⟩

theorem borrowCtx_wf : borrowCtx.WellFormed := by
  intro T hT
  simp only [DeclCtx.lookup, borrowCtx]
  split
  case isTrue => exact borrowDecl_wf
  case isFalse h =>
      exact absurd hT (by simp [DeclCtx.Mem, borrowCtx, h])

/-! ## §2 — the concrete reachable entry with a `&mut(mutLoan | ·)` field -/

/-- Borrow lifetime (live in `Gw`). -/
def ℓb : Lifetime := ⟨"lb"⟩
/-- Loan lifetime (dead in `Gw`). -/
def ℓa : Lifetime := ⟨"la"⟩
/-- Working context: only the borrow lifetime is live, so the loan is dead. -/
def Gw : LftCtx := ⟨{ℓb}, ∅, ∅⟩

theorem la_dead : LftDead Gw (some ℓa) :=
  LftDead.mem (by simp [LftLive, Gw, ℓa, ℓb])

theorem lftComp_refl (v : Variance) (α : Option Lifetime) : LftComp Gw v α α := by
  cases v
  · exact LftLe.refl rfl
  · exact LftLe.refl rfl
  · exact ⟨LftLe.refl rfl, LftLe.refl rfl⟩

/-- The two lifetime arguments: borrow then loan. -/
abbrev αs2 : List (Option Lifetime) := [some ℓb, some ℓa]

/-- The left value's actual field: `&mut^b (() | ())`. -/
abbrev fieldVal : Value := .mutBorrow (some ℓb) (.tuple []) (.tuple [])
/-- The instantiated declared field type: `&mut^b (mutLoan^a () | ())`. -/
abbrev fieldTy : Value :=
  .mutBorrow (some ℓb) (.mutLoan (some ℓa) (.tuple [])) (.tuple [])

/-- The field comparison `fieldVal ⊑ fieldTy`: a `Subtype-MutableBorrow` whose
    contravariant promise premise is a `Subtype-MutableLoan-Dead-Left`. -/
def hfield : SubtypeT borrowCtx Δ Gw fieldVal fieldTy :=
  SubtypeT.mutBorrow rfl rfl (LftLe.refl rfl)
    (SubtypeT.mutLoanDeadLeft rfl rfl la_dead (SubtypeT.refl rfl))
    (SubtypeT.refl rfl)

/-- The `cons` value: constructor `0` of `T`, field `fieldVal`. -/
abbrev consVal : Value := .cons "T" 0 αs2 [] [fieldVal]
/-- The `adt` value. -/
abbrev adtVal : Value := .adt "T" αs2 []

/-- The header comparison `adt ⊑ adt`. -/
def hadt : SubtypeT borrowCtx Δ Gw adtVal adtVal :=
  SubtypeT.adt rfl rfl rfl (fun i _ => lftComp_refl _ _) rfl
    (fun j hj => absurd hj (by simp))

/-- The instantiated field types reduce to `[fieldTy]`. -/
theorem hft_eq : (borrowCtx.lookup "T").fieldTypes 0 αs2 [] = [fieldTy] := by
  simp only [DeclCtx.lookup, borrowCtx, borrowDecl, TypeDecl.fieldTypes,
    TypeDecl.ctor, fieldTy, αs2, ℓa, ℓb, Value.substDecl, TypeDecl.lftArg,
    reduceIte, List.map_cons, List.map_nil, List.getElem?_cons_zero,
    Option.getD_some, List.cons.injEq, Value.mutBorrow.injEq,
    Value.mutLoan.injEq, and_true]
  decide

/-- The `Subtype-Cons-Adt` derivation `consVal ⊑ adtVal`. -/
def hconsAdt : SubtypeT borrowCtx Δ Gw consVal adtVal :=
  SubtypeT.consAdt 0 rfl rfl hadt (by decide) hft_eq rfl
    (fun k hk => by
      have hk0 : k = 0 := by simp only [List.length_singleton] at hk; omega
      subst hk0
      exact hfield)

/-- The second `Subtype-Adt` derivation `adtVal ⊑ adtVal`. -/
def hadt2 : SubtypeT borrowCtx Δ Gw adtVal adtVal :=
  SubtypeT.adt rfl rfl rfl (fun i _ => lftComp_refl _ _) rfl
    (fun j hj => absurd hj (by simp))

/-- The reachable entry chain `[base(consAdt), base(adt)]`. -/
def entryCh : GenChain borrowCtx Δ Gw .covariant consVal adtVal :=
  GenChain.cons (Gen.base (SubtypeVT.covariant hconsAdt))
    (GenChain.single (Gen.base (SubtypeVT.covariant hadt2)))

theorem entryCh_reachable : (entryCh (Δ := Δ)).Reachable :=
  GenChain.Reachable.entry _ _

/-! ## §3 — the reachable field chain (the `adtField` descent)

Every field chain of the `adtField` descent from the entry is reachable.  This
is the first genuinely-novel milestone: it delivers a reachable chain that (by
`fieldChain_cons_shape`) has the shape `cons gh tl` where `gh` is the
`&mut(mutLoan|·)` field comparison — whose contravariant promise premise is the
`mutLoanDeadLeft` of `hfield` — and `tl` is a single `subst` block over the
`mutBorrow` declared field type. -/

/-- Every field chain of the `adtField` descent from `entryCh` is reachable. -/
theorem fieldChain_reachable :
    ∀ w ∈ (entryCh (Δ := Δ)).asAdtField? borrowCtx_wf 0, ∀ k hk hk',
      (w.fs k hk hk').Reachable :=
  fun w hw k hk hk' =>
    GenChain.Reachable.adtField _ entryCh_reachable borrowCtx_wf 0 w hw k hk hk'

/-- Every such field chain is a `cons`: a field-comparison head and a block
    tail — the shape `asMutBorrowBlkF?` splices. -/
theorem fieldChain_shape :
    ∀ w ∈ (entryCh (Δ := Δ)).asAdtField? borrowCtx_wf 0, ∀ k hk hk',
      ∃ (mid : Value) (gh : Gen borrowCtx Δ Gw .covariant (w.left[k]'hk) mid)
        (tl : GenChain borrowCtx Δ Gw .covariant mid (w.right[k]'hk')),
        w.fs k hk hk' = GenChain.cons gh tl :=
  fun w hw k hk hk' =>
    Coverage.fieldChain_cons_shape borrowCtx_wf 0 _ _ w hw k hk hk'

/-- The block side condition the `adtField` descent's tail element needs holds,
    so the descent is **not vacuous**: `asAdtField?` fires. -/
theorem adtBlockOk_holds : AdtBlockOk borrowCtx Δ "T" αs2 αs2 [] [] 0 where
  decls := borrowCtx_wf
  wfa := by
    simp [Value.WellFormed, DeclCtx.Mem, DeclCtx.lookup, borrowCtx, borrowDecl,
      αs2]
  wfb := by
    simp [Value.WellFormed, DeclCtx.Mem, DeclCtx.lookup, borrowCtx, borrowDecl,
      αs2]
  ctorLt := by decide

/-! ## §4 — remaining construction (documented; no breaking step found)

What is proved above, `sorry`-free:

  * `borrowDecl` + `borrowDecl_wf` / `borrowCtx_wf` — a well-formed ADT with one
    `&mut(mutLoan^a () | ())` field.  Note the two non-obvious obligations a
    `&mut` field carries and that this candidate satisfies: `Value.WellFormed`
    demands `Compat (mutLoan^a ()) ()` (discharged by `Compat.mutLoan`), and
    `WfEndable` demands `Subtype (Γ.kill^b) () (mutLoan^a ())` (discharged by
    `Subtype.mutLoanSame`).
  * `hfield` — THE CRUX: the field comparison `fieldVal ⊑ fieldTy` is a
    `Subtype-MutableBorrow` whose contravariant promise premise is a genuine
    `Subtype-MutableLoan-Dead-Left` (`la_dead`).  This is the element that, once
    reversed and normalised, becomes the covariant dead-left elimination
    `ReachStrandedElimWork.cov_mutLoanDeadLeft_isElim`.
  * `entryCh` / `entryCh_reachable` — the two-element `[consAdt, adt]` entry is
    `Reachable` by `GenChain.Reachable.entry`.
  * `fieldChain_reachable` / `fieldChain_shape` — the `adtField` descent
    (`GenChain.Reachable.adtField`) makes every field chain reachable, and it is
    a `cons gh tl` with `gh` the field comparison and `tl` a block.

  * `adtBlockOk_holds` — the block side condition (`AdtBlockOk`) the `adtField`
    descent's tail element needs HOLDS, so the descent is **not vacuous**:
    `asAdtField?` genuinely fires (no break at the descent).

The route to `¬ NoStrandedElim`, with each link's supporting lemma (all present
and verified elsewhere in this clone — no link is missing or false):

  1. **Splice.**  `gh = base (covariant hfield)` is `asMutBorrowBlkF?`-able (its
     promise half is `base (contravariant (mutLoanDeadLeft …))`, cf.
     `SpliceGuard.cE_promise`); `tl`, a `subst` over the `mutBorrow` field type,
     is `asMutBorrowBlkF?`-able (`ForgetCoverage.subst_mutBorrow_asMutBorrowBlkF?_isSome`).
     So `(w.fs 0).asMutBorrowBlkF? = some v` and `GenChain.Reachable.mutBorrowSplice`
     yields `Reachable (v.current ++ base h ++ v.promise.reverse)`; the reversed
     promise half is `[flip (subst …), flip (base (contravariant mutLoanDeadLeft))]`.
  2. **Normalise.**  `GenChain.pushFlips` (guarded by `.Normal`/`.NoRefl`)
     rewrites the trailing `flip (base (contravariant mutLoanDeadLeft))` to
     `base (covariant mutLoanDeadLeft)` (a dead-left elim, `cov_mutLoanDeadLeft_isElim`)
     and keeps `flip (subst …)` (it is `FlipFree`: `pushFlip?` is `none` on a
     `flip` over a block).  `GenChain.Reachable.normalise` transports reachability.
  3. **Discharge (admit-and-serve, §398.1).**  The normalised chain ends
     `[…, flip (subst …), elim]`; a `flip` neither is an elim
     (`ReachStrandedTransport.not_isElim_flip`) nor moves
     (`ReachStrandedElimWork.not_pairMoves_flip`).  Formerly this *refuted*
     `NoStrandedElim`; the repair **admits** the shape via the third disjunct
     `GenChain.endElimFires` and **serves** it with the coverage residual
     `EndElimResidual`/`Hendelim` — see
     `ReachStrandedElimWork.flip_left_of_elim_endElimFires`.

⛔ THE SINGLE MISSING COMPUTATION LEMMA (precise statement).  Everything above
routes through one abstract handle: the view `w ∈ entryCh.asAdtField? borrowCtx_wf 0`
is `noncomputable` (verified: `rfl` on `(entryCh.asAdtField? …).isSome = true`
FAILS), so `w.fs 0`, `w.left`, `w.right` do not reduce.  What is needed is a
concrete-characterisation lemma of the form

    ∀ w ∈ entryCh.asAdtField? borrowCtx_wf 0, ∀ hk hk',
      w.left[0] = fieldVal ∧ w.right[0] = fieldTy ∧          -- endpoint reduction
      w.fs 0 hk hk' = GenChain.cons (Gen.base (SubtypeVT.covariant hfield))
                        <the concrete `subst`-over-`mutBorrow` block>

Note even STATING it needs the endpoint facts `w.left[0] = fieldVal` /
`w.right[0] = fieldTy` first, because otherwise `cons (base hfield) tl` is
ill-typed against `GenChain … w.left[0] w.right[0]` (Lean rejects the bare
statement — the abstraction barrier is in the indices, not just the term).

Its proof is mechanical but multi-layer: unfold `GenChain.asAdtField?` on the
`cons` entry into its head view (`Gen.asAdtField? (base (covariant hconsAdt))`
= `baseAdtFields? 0 (covariant hconsAdt)`, which computes via `SubtypeT.adtFields?`'s
`consAdt` arm to `base (covariant hfield)` WITHOUT `Classical`) and its tail view
(`baseAdtFields? 0 (covariant hadt2)`, an `adt`, which routes through
`Gen.adtBlockFields?` whose `AdtBlockOk` guard is a `Classical.propDecidable`
`dite` — so `split` it and close the true branch with `adtBlockOk_holds`), then
reassemble across the `GenChain.castEnds`.  Once `w.fs 0` is concrete, steps 1–3
are `rfl`/`decide`-level (the `SpliceGuard`/`StampCollision` pattern) except for
the `Normalised` witness of step 2, which needs `Normal`/`NoRefl` of the spliced
chain fed to `GenChain.pushFlips`.

This is well more than a handful of lemmas (concrete field chain + splice payload
identification + `Normal`/`NoRefl` of the splice + `pushFlips` output
identification + adjacency discharge), so per the standing instruction it is
handed over as the precise blocker rather than forced.

`NoRefl` and the `Normal` question both concern the final chain (step 3's output).
`Normal` is expected to HOLD: the surviving non-mover is a `subst` block whose
declared type is a viewable `mutBorrow` (not `.var`/`.lit`/`.bot`), so
`GenChain.handOut?` is `none` on it and `Normal` keeps it — meaning strengthening
`hse` to `Reachable ∧ Normal` would NOT rescue it.

⭐ VERDICT: every individual link is present and verified; no step of the trace
fails.  The witness is constructible; only the concrete-threading assembly of
step 1 remains. -/

end HseWitness
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.HseWitness.borrowDecl_wf
#print axioms BorrowCheck.BC.HseWitness.borrowCtx_wf
#print axioms BorrowCheck.BC.HseWitness.hfield
#print axioms BorrowCheck.BC.HseWitness.hconsAdt
#print axioms BorrowCheck.BC.HseWitness.entryCh_reachable
#print axioms BorrowCheck.BC.HseWitness.fieldChain_reachable
#print axioms BorrowCheck.BC.HseWitness.fieldChain_shape
#print axioms BorrowCheck.BC.HseWitness.adtBlockOk_holds
end Audit
