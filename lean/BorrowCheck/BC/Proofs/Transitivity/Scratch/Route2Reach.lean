import BorrowCheck.BC.Proofs.Transitivity.Scratch.BlockAdjacency
import BorrowCheck.BC.Proofs.Transitivity.Scratch.EndReadServe

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Route2Reach —
  **is a NON-`mutLoan`-TARGET stranded-intro chain reachable?  H7's deciding question.**

  ## Why this decides `Hendread` (H8's sibling, H7)

  `NoStrandedIntro`'s third disjunct is `endReadFires`, whose tail condition is `Gen.IsBlock`
  (ANY `subst`).  But the end-read view can only fire when the block's **TARGET** is also a
  `mutLoan` — its payload demands `b = .mutLoan β τ''`.

  ⚠ And the subtyping rules do **not** enforce that.  For a **covariant** type variable `X`, the
  block's type-arg premise is `SubtypeT (mutLoan …) target`, which `box`/`bot`/… inhabit with a
  **non-`mutLoan`** target.  (Only an *invariant* `X` forces `target = mutLoan`, via the two-sided
  premise.)  The intro is `mutLoanSame`, which imposes no constraint on `α`, so it coexists with
  the block premise's `LftDead Γ α`.

  ⇒ **If such a chain is reachable, it is ADMITTED by `NoStrandedIntro` but SERVABLE BY NO
  end-read view**, and `Hendread` is undischargeable as designed.

  ⛔ **A "target-is-`mutLoan`" refinement of `endReadFires` is NOT the escape** — it is the same
  trap as the already-refuted `IsMutLoanBlock` tightening: any reachable chain it excludes
  satisfies `NoStrandedIntro` *only* via `endReadFires`, so excluding it re-refutes `hsi` and
  undoes Lane A's landing.  **The question is purely one of reachability.**

  ## ⭐ Attack the cheap question first

  Two unchecked rescues could make the whole thing moot:
  1. whether `Fresh` + ADT/`AdtBlockOk` well-formedness admit the dead-`α` instantiation together;
  2. ⭐ **whether NORMALISATION eliminates the dead loan.**  It is buried inside a `subst` premise,
     so it is *likely* not decomposed by `dropRefls`/`handOut` — **but that is unverified.**
     If normalisation collapses it, the non-`mutLoan`-target shape never reaches the fall-through,
     the gap closes, and `Hendread` needs only the semantic **source**-`mutLoan` block reader.

  ⇒ **Settle (2) before attempting the full witness.**  Checking whether the hard case is even
  reachable, before proving anything about it, has retired several walls in this development.

  ⚠ Note `introBlockShape_reaches_fallthrough` currently states these shapes *do* reach the 18-way
  fall-through for any `IsBlock` — so that route is not available as a rescue without changing it.

  Created by the supervisor and pre-registered in the `Scratch` aggregator.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace Route2Reach

open BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## ⭐ RESCUE (2) SUCCEEDS — normalisation eliminates every `σ = .var` block

`Gen.handOut?` (`Step/Normalise.lean`) fires on exactly a `subst` block whose declared type is a
type **variable**, a **literal** or **⊥**, materialising it into a `base`.  `GenChain.Normal`
requires every element's `handOut? = none`, and `Normalised c` carries `c'.Normal`.  So the
fall-through witness `w.1` is **Normal ⟹ contains NO `σ = .var`/`.lit`/`.bot` block**.

⭐ Consequence: on a **Normal** chain, a stranded-intro-block's block is forced to be
`Gen.IsMutLoanBlock` (σ literally `.mutLoan`), because its source is a `mutLoan` (the intro's
target) and `Value.substDecl` is head-preserving on every concrete constructor (`Declarations.lean:206`).
So route-2 (`σ = .var`) AND the non-`mutLoan`-target case are BOTH moot on the witness, and
`EndReadServe.asMutLoanSameEnd?` (IsMutLoanBlock) serves everything — PROVIDED `EndReadResidual`
carries a `Normal` hypothesis (spine ask, §63 of the report). -/

/-- **A Normal block whose source is a `mutLoan` is an `IsMutLoanBlock`.**  The core of rescue (2):
    `handOut? = none` rules out `σ ∈ {.var, .lit, .bot}`; a `mutLoan` source rules out every other
    concrete `σ` by head-preservation of `Value.substDecl`; only `σ = .mutLoan` survives. -/
theorem isMutLoanBlock_of_isBlock_normal {p : Variance} {a b : Value}
    (blk : Gen D Δ Γ p a b) (hblk : Gen.IsBlock blk)
    (hn : blk.handOut? = none)
    (hsrc : ∃ (α : Option Lifetime) (τ : Value), a = .mutLoan α τ) :
    Gen.IsMutLoanBlock blk := by
  cases blk with
  | base _ => exact absurd hblk id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hblk id
  | flip _ => exact absurd hblk id
  | both _ _ => exact absurd hblk id
  | subst T_d σ αs αs' τs τs' _ _ _ _ _ _ _ =>
      cases σ with
      | mutLoan _ _ => exact trivial
      | var _ => exact absurd hn (Option.some_ne_none _)
      | lit _ => exact absurd hn (Option.some_ne_none _)
      | bot _ => exact absurd hn (Option.some_ne_none _)
      | box _ => obtain ⟨α, τ, h⟩ := hsrc; simp [Value.substDecl] at h
      | tuple _ => obtain ⟨α, τ, h⟩ := hsrc; simp [Value.substDecl] at h
      | shrLoan _ _ => obtain ⟨α, τ, h⟩ := hsrc; simp [Value.substDecl] at h
      | mutBorrow _ _ _ => obtain ⟨α, τ, h⟩ := hsrc; simp [Value.substDecl] at h
      | shrBorrow _ _ => obtain ⟨α, τ, h⟩ := hsrc; simp [Value.substDecl] at h
      | adt _ _ _ => obtain ⟨α, τ, h⟩ := hsrc; simp [Value.substDecl] at h
      | cons _ _ _ _ _ => obtain ⟨α, τ, h⟩ := hsrc; simp [Value.substDecl] at h

/-- ⭐⭐ **On a Normal chain, `endReadFires` implies `endReadFiresMLB`.**  The block of a Normal
    stranded-intro chain is forced to be `IsMutLoanBlock`, so the admit condition (`IsBlock`) and the
    serveable class (`IsMutLoanBlock`) COINCIDE on the fall-through witness `w.1` (which is Normal).
    Route-2 (`σ = .var`) and the non-`mutLoan`-target case are both eliminated by normalisation. -/
theorem endReadFires_normal_imp_MLB :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b),
      c.endReadFires → c.Normal → c.endReadFiresMLB
  | _, _, .single _, h, _ => absurd h id
  | _, _, .cons g (.single blk), h, hnorm => by
      obtain ⟨_τ, τ', α, _hv, hv', _hin, _hHEq⟩ := Coverage.isMutLoanSameBase_inv h.1
      exact ⟨h.1, isMutLoanBlock_of_isBlock_normal blk h.2 hnorm.2 ⟨α, τ', hv'⟩⟩
  | _, _, .cons _ (.cons h2 t2), h, hnorm =>
      endReadFires_normal_imp_MLB (.cons h2 t2) h hnorm.2

/-- ⭐⭐⭐ **`EndReadView` on Normal chains** — the serve is COMPLETE on the fall-through witness.
    Combines the containment above with `EndReadServe.asMutLoanSameEnd?_isSome_of_endReadFiresMLB`.
    ⇒ once `EndReadResidual` carries a `Normal` hypothesis, `Hendread` (H7) discharges via
    `EndReadReduce` + the `ViewFires`-disjunct-9 repoint to `asMutLoanSameEnd?`. -/
theorem asMutLoanSameEnd?_isSome_of_endReadFires_normal {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (h : c.endReadFires) (hnorm : c.Normal) :
    (GenChain.asMutLoanSameEnd? c).isSome = true :=
  EndReadServe.asMutLoanSameEnd?_isSome_of_endReadFiresMLB c
    (endReadFires_normal_imp_MLB c h hnorm)

section Audit
#print axioms Route2Reach.isMutLoanBlock_of_isBlock_normal
#print axioms Route2Reach.endReadFires_normal_imp_MLB
#print axioms Route2Reach.asMutLoanSameEnd?_isSome_of_endReadFires_normal
end Audit

/-! ## ⭐ P2 SAFETY ARGUMENT (mechanisation blocked on the tactic-block cert defs)

Every negative reachability fact routes through `AllUses NDS`.  A new `Reachable.mutLoanSameEnd`
constructor (P2) is safe iff its child `v.2.2.2.2.1` preserves `AllUses NDS`.  The child in the
NEW (trailing-block) firing is `endReadOfViews`'s `c' = cons g_prem (single content)` where
`g_prem` is the intro's premise (`asMutLoanSameLast?`'s `.base` field ⇒ `Gen.Uses (.base _) NDS =
True` unconditionally) and `content` is the block's content (`asMutLoanBlk?`'s `.subst` field ⇒
`Gen.Uses (.subst …) NDS = NDS.subst = True`).  ⇒ `c'.AllUses NDS` holds **unconditionally**, via
`NoDeclSub.asMutLoanSameLast?_uses` (premise NDS) and `NoDeclSub.asMutLoanBlk?_uses` (content NDS).
The last-element firing coincides with the shipped view, so `NoDeclSub.chain_asMutLoanSame?_uses`
covers it verbatim.  ⇒ **P2 preserves `AllUses NDS`; every negative fact survives.**

⚠ Full mechanisation as `chain_asMutLoanSameEnd?_uses` is BLOCKED-AT the `by`-tactic-block
definitions of `GenChain.endReadOfViews` / `endReadCert_introBlock` (`SubtypeTCompose.lean`), which
have no equational lemma so `simp`/`unfold` cannot expose `c' = cons g_prem (single content)`.  It
becomes a direct proof once P1 relocates them to `Step/Loans.lean` as `match`-based defs (then the
child equation is `rfl` and the two `_uses` lemmas apply).  The `match`-based rewrites are written in
report §78 (validation pending file handoff + spine stability). -/

end Route2Reach
end BorrowCheck.BC
