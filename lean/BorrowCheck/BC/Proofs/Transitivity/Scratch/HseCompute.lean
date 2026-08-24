/-
  ⚠⚠ **DE-REGISTERED AND UNIMPORTED — NOT IN THE `Scratch.lean` AGGREGATOR.**

  This module was **removed** from the aggregator and no other module imports it, so a
  routine `lake build Scratch` never elaborates it and a change elsewhere can break it
  silently.

  ✅ **It does compile.**  `lanecomment` built it explicitly with
  `lake build BorrowCheck.BC.Proofs.Transitivity.Scratch.HseCompute` on 2026-08-23; it
  succeeded with no errors and did **not** hang.  ⛔ **The `maxHeartbeats 4000000` "bomb"
  is not in this file any more** — the divergent theorem
  `entryCh_fs0_asMutBorrowBlkF_isSome` was removed permanently (see the ⛔ PARKED note at
  Part 2), and what remains elaborates in normal time.  ⚠ So "this module cannot be built"
  is **stale**; if it is still out of the aggregator, that is now a *registration* decision,
  not a cost one.

  ⚠ **The programme framed below is superseded** — it died at §T8.  Read the status list as
  a record of what was attempted, not as live work.  And note that compiling proves only
  elaboration: nothing downstream consumes these declarations, so nothing exercises them.

  ⚠ Added by the comment-remediation pass.  Re-registering the module is a **code** change
  and was deliberately not made here.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HseWitness

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.HseCompute —
  **Lane B**: the computation lemmas that let the `hse` witness be *consumed*
  rather than merely exhibited.

  Created empty by the supervisor and pre-registered in the `Scratch` aggregator
  so that the owning agent never has to edit `Scratch.lean` (a shared file).

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.

  ## Status (lane B)
  * **Part 1 — endpoint reduction: LANDED** (`asAdtField_endpoints_list`,
    `asAdtField_endpoints`).  RULE 42's prerequisite: the dependent indices
    `w.left[0]`/`w.right[0]` of any member of `entryCh.asAdtField? borrowCtx_wf 0`
    reduce to `fieldVal`/`fieldTy`.  Proved directly from the carried
    `HasAdtFields` witnesses `w.ha`/`w.hb` — no reduction of the `noncomputable`
    view is needed, so it sidesteps the `Classical`-dite / `whnf` wall.
  * **Part 2 — field-chain concreteness: DEFERRED** (see
    `reports/report-laneb-hse.md` §(b),(e)).  The view reduces to `some <struct>`
    (`simp only [entryCh, GenChain.asAdtField?, …, dif_pos adtBlockOk_holds,
    dite_true, Option.map_some]`, `rw [Option.mem_some_iff]`), but the concrete
    `w.fs 0 = cons (base (covariant hfield)) <subst-block>` term is `whnf`-heavy;
    it is the reusable artefact any future *consumed* (not merely exhibited)
    witness needs.

  Verdict: `hse` is **REFUTED** (see the report §(a)).  The refutation is
  established modulo Part 2's reachability transport.
-/

namespace BorrowCheck.BC
namespace HseCompute

open GlobalCoverage ReachStrandedTransport ReachStrandedElimWork HseWitness

variable {Δ : TyVarCtx}

/-! ## Part 1 — endpoint reduction (RULE 42: indices first) -/

/-- **Part 1 (list form).**  Any `AdtFieldsChain` at ctor 0 with endpoints
    `consVal`/`adtVal` has left field list `[fieldVal]` and right `[fieldTy]`.
    Pinned purely by the carried `HasAdtFields` witnesses `w.ha`/`w.hb` — no
    view reduction. -/
theorem asAdtField_endpoints_list {n : Nat} {rs : List (Root borrowCtx Δ)}
    {ns : List DerivSkel}
    (w : AdtFieldsChain borrowCtx Δ Gw .covariant consVal adtVal 0 n rs ns) :
    w.left = [fieldVal] ∧ w.right = [fieldTy] := by
  refine ⟨?_, ?_⟩
  · rcases w.ha with ⟨hv, _⟩ | ⟨υs, hv, hfs⟩
    · exact absurd hv (by simp [consVal])
    · simp only [consVal] at hv
      injection hv with _ _ _ _ hυ
      rw [hfs, ← hυ]
  · rcases w.hb with ⟨hv, hfs⟩ | ⟨υs, hv, _⟩
    · simp only [adtVal] at hv
      injection hv with hT hα hτ
      rw [hfs, ← hT, ← hα, ← hτ]; exact hft_eq
    · exact absurd hv (by simp [adtVal])

/-- **Part 1.**  Any `AdtFieldsChain` at ctor 0 with endpoints `consVal`/`adtVal`
    — in particular every member of `entryCh.asAdtField? borrowCtx_wf 0` — has
    endpoint 0 exactly `fieldVal ⊑ fieldTy`, the concrete field comparison.

    RULE 42: this reduces the dependent *indices* (`w.left[0]`, `w.right[0]`)
    that any statement of the concrete field-chain term (Part 2) is indexed by. -/
theorem asAdtField_endpoints {n : Nat} {rs : List (Root borrowCtx Δ)}
    {ns : List DerivSkel}
    (w : AdtFieldsChain borrowCtx Δ Gw .covariant consVal adtVal 0 n rs ns)
    (hk : 0 < w.left.length) (hk' : 0 < w.right.length) :
    (w.left[0]'hk) = fieldVal ∧ (w.right[0]'hk') = fieldTy := by
  obtain ⟨hleft, hright⟩ := asAdtField_endpoints_list w
  refine ⟨?_, ?_⟩
  · simp only [hleft, List.getElem_cons_zero]
  · simp only [hright, List.getElem_cons_zero]

/-- **The `adtField` descent fires concretely** — `entryCh.asAdtField? borrowCtx_wf 0`
    is `some`.  Unlike `.isSome` by `rfl` (which FAILS, §437.2: the tail routes
    through `Gen.adtBlockFields?`'s `Classical.propDecidable` dite), this reduces
    the view with `dif_pos adtBlockOk_holds` and reads `Option.isSome_some`.
    The `some`-wrapped struct is never forced, so no `whnf` blow-up. -/
theorem entryCh_asAdtField_isSome :
    ((entryCh (Δ := Δ)).asAdtField? borrowCtx_wf 0).isSome = true := by
  simp only [entryCh, GenChain.asAdtField?, Gen.asAdtField?, Gen.baseAdtFields?,
    SubtypeVT.adtFields?, SubtypeT.adtFields?, Gen.adtBlockFields?, hconsAdt,
    hadt2, dif_pos adtBlockOk_holds, dite_true, Option.map_some,
    Option.isSome_some]

/-! ### Cast transports for `asMutBorrowBlkF?` (both `subst;subst;rfl`)
    `Gen.castParts`/`GenChain.castEnds` are identities carrying non-`rfl` proofs, so the
    kernel cannot reduce them; these lift the `.isSome` across the cast. -/

theorem castParts_asMutBorrowBlkF?_isSome {p : Variance} {x x' y y' : Value}
    (hx : x = x') (hy : y = y') (g : Gen borrowCtx Δ Gw p x y) :
    ((Gen.castParts hx hy g).1.asMutBorrowBlkF?).isSome
      = (g.asMutBorrowBlkF?).isSome := by
  subst hx; subst hy; rfl

theorem castEnds_asMutBorrowBlkF?_isSome {p : Variance} {x x' y y' : Value}
    (hx : x = x') (hy : y = y') (c : GenChain borrowCtx Δ Gw p x y) :
    ((GenChain.castEnds hx hy c).1.asMutBorrowBlkF?).isSome
      = (c.asMutBorrowBlkF?).isSome := by
  subst hx; subst hy; rfl

/-- The head field comparison is a `mutBorrow`, so its `asMutBorrowB?` fires. -/
theorem hfield_asMutBorrowB?_isSome :
    ((Gen.base (SubtypeVT.covariant (D := borrowCtx) (Δ := Δ) (Γ := Gw)
      hfield)).asMutBorrowB?).isSome = true := by
  rfl

/-! ### ⛔ PARKED (leaf, never consumed) — `entryCh_fs0_asMutBorrowBlkF_isSome`

    **Removed permanently.**  This theorem (Part-2 `isSome` form) never compiled: under
    `set_option maxHeartbeats 4000000` its closing tactic hung 15–28 min with no `.olean`
    ever produced (supervisor broadcast 2026-08-23 18:43).

    **Divergent step (diagnosed, T6 + structure):** the closing
    `simp only [… Gen.adtBlockField, Gen.fieldBlock, Gen.asMutBorrowBlkF? …] at h2`.
    It forces reduction of `Gen.adtBlockField → Gen.fieldBlock → Gen.subst` through
    `borrowDecl`/`TypeDecl.ctor`/`(ctor 0).fields[0]` — a kernel-level definitional
    unfolding that is **not heartbeat-bounded**, so raising the budget does not help and
    it does not terminate in practical time.  The earlier steps (the view `simp only … at hw`,
    the `obtain rfl` struct substitution, the `split`, the `· rfl` head branch) are expensive
    but terminate; the bomb is the final `at h2` simp alone.

    ⛔ **Do NOT reintroduce with a larger budget.**  The intended fix is a targeted
    `adtBlockField_asMutBorrowBlkF?_isSome` proved by `show`/`rfl` on the concrete
    `Gen.subst` (not a broad `simp`).  But this file is a **leaf** — the aggregator was its
    only importer (now de-registered) and nothing in the proof consumes it — so parking it
    permanently costs the proof NOTHING.  The other six theorems here are green and reusable. -/

end HseCompute
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.HseCompute.asAdtField_endpoints_list
#print axioms BorrowCheck.BC.HseCompute.asAdtField_endpoints
#print axioms BorrowCheck.BC.HseCompute.entryCh_asAdtField_isSome
#print axioms BorrowCheck.BC.HseCompute.castParts_asMutBorrowBlkF?_isSome
#print axioms BorrowCheck.BC.HseCompute.castEnds_asMutBorrowBlkF?_isSome
#print axioms BorrowCheck.BC.HseCompute.hfield_asMutBorrowB?_isSome
end Audit
