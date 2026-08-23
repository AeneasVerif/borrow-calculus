import BorrowCheck.BC.Proofs.Transitivity.Scratch.Hole8

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.EndReadServe —
  **the extended end-read view that SERVES `Hendread` (H7), additively.**

  `EndReadReduce` reduced `EndReadResidual` at arbitrary polarity to a single
  covariant obligation `EndReadView := endReadFires c → (asMutLoanSame? c).isSome`.
  That is FALSE against the shipped `GenChain.asMutLoanSame?`, which reads only the
  chain's LAST element (`Step/Loans.lean:2280`).

  Following the codebase convention (`Step/Loans.lean:575` — "the extended views are
  given NEW names … rather than being folded into the existing ones … those facts
  stay literally true this way"), a **new-named** covariant view
  `GenChain.asMutLoanSameEnd?` is added that additionally reads past a **trailing
  mutable-loan block**.  The view + its end-read certificate live in
  `SubtypeTCompose.lean` (upstream of `ViewFires` in `GlobalCoverage`, which reaches
  it via `BlockAdjacency`), so that `ViewFires`' 9th disjunct can be repointed to it.
  This module (downstream, where `Gen.IsMutLoanSameBase`/`Gen.IsMutLoanBlock` are in
  scope) proves it FIRES on every `[…, mutLoanSame-intro, mutLoan-block]` chain.

  ZERO blast radius: the shipped `asMutLoanSame?` is untouched, so every negative
  `= none` / `reaches-fallthrough` fact stays literally true.  The final discharge is
  a mechanical spine repoint of `ViewFires`' 9th disjunct (`GlobalCoverage`) from
  `asMutLoanSame?` to `asMutLoanSameEnd?`, plus tightening `endReadFires`'s tail to
  `IsMutLoanBlock` (route-2) — see report §39–§44.

  ⚠ ROUTE-2 (RULE 50): `endReadFires`'s tail condition is `Gen.IsBlock` (ANY subst),
  but the block reader `asMutLoanBlk?` fires only on `Gen.IsMutLoanBlock` (σ literally
  `.mutLoan`).  So this view — and hence `EndReadView` — fires exactly on the
  `IsMutLoanBlock` sub-class; the `σ = .var` case (`StrandedWitness.lean:112`) needs
  either a spine tightening of `endReadFires`'s tail to `IsMutLoanBlock` or a semantic
  block reader.  This module proves the `IsMutLoanBlock` case in full.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace EndReadServe

open BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- **`endReadFiresMLB`** — the `IsMutLoanBlock`-tightened mirror of
    `GenChain.endReadFires` (`GlobalCoverage.lean:714`).  Identical except the tail
    block condition is `Gen.IsMutLoanBlock` (σ literally `.mutLoan`) rather than the
    strictly weaker `Gen.IsBlock` (any `subst`).  This is exactly the serveable
    sub-class of the end read (route-2 / RULE 50 gap: the block reader `asMutLoanBlk?`
    only reads `IsMutLoanBlock`). -/
def _root_.BorrowCheck.BC.GenChain.endReadFiresMLB :
    {a b : Value} → GenChain D Δ Γ .covariant a b → Prop
  | _, _, .single _ => False
  | _, _, .cons g (.single blk) => Gen.IsMutLoanSameBase g ∧ Gen.IsMutLoanBlock blk
  | _, _, .cons _ (.cons h t) => BorrowCheck.BC.GenChain.endReadFiresMLB (.cons h t)

/-- `asMutLoanSameLast?` is `none` on a mutable-loan block (a `subst`). -/
theorem asMutLoanSameLast?_none_of_isMutLoanBlock {p : Variance} {a b : Value}
    (blk : Gen D Δ Γ p a b) (hblk : Gen.IsMutLoanBlock blk) :
    blk.asMutLoanSameLast? = none := by
  cases blk with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | base _ => exact absurd hblk id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hblk id
  | flip _ => exact absurd hblk id
  | both _ _ => exact absurd hblk id

/-- ⭐ **The extended view FIRES on a `[intro, mutLoan-block]` pair.**  The base of
    the end-read serve: an `IsMutLoanSameBase` intro sitting left of an
    `IsMutLoanBlock` block is read past the block. -/
theorem asMutLoanSameEnd?_isSome_intro_block {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) (blk : Gen D Δ Γ .covariant m b)
    (hg : Gen.IsMutLoanSameBase g) (hblk : Gen.IsMutLoanBlock blk) :
    (GenChain.asMutLoanSameEnd? (GenChain.cons g (GenChain.single blk))).isSome = true := by
  have hgs : g.asMutLoanSameLast?.isSome = true :=
    Hole8.asMutLoanSameLast?_isSome_of_isMutLoanSameBase g hg
  have hbs : blk.asMutLoanBlk?.isSome = true :=
    Hole8.asMutLoanBlk?_isSome_of_isMutLoanBlock blk hblk
  have hbnone : blk.asMutLoanSameLast? = none :=
    asMutLoanSameLast?_none_of_isMutLoanBlock blk hblk
  obtain ⟨wg, hwg⟩ := Option.isSome_iff_exists.mp hgs
  obtain ⟨wb, hwb⟩ := Option.isSome_iff_exists.mp hbs
  simp only [GenChain.asMutLoanSameEnd?, hbnone]
  split <;> simp_all

/-- **The extended view fires through a prefix `cons`.**  If a tail fires the
    extended end read, so does the whole chain. -/
theorem asMutLoanSameEnd?_isSome_cons {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) (t : GenChain D Δ Γ .covariant m b)
    (ht : (GenChain.asMutLoanSameEnd? t).isSome = true) :
    (GenChain.asMutLoanSameEnd? (GenChain.cons g t)).isSome = true := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ht
  simp only [GenChain.asMutLoanSameEnd?, hw, Option.isSome_some]

/-- ⭐⭐ **The extended view fires on every chain that fires the end-read
    certificate at an `IsMutLoanBlock` tail.**  This is `EndReadView` for the
    serveable (`IsMutLoanBlock`) sub-class: the mirror of `endReadFires` with its
    tail condition tightened from `Gen.IsBlock` to `Gen.IsMutLoanBlock`. -/
theorem asMutLoanSameEnd?_isSome_of_endReadFiresMLB :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b), c.endReadFiresMLB →
      (GenChain.asMutLoanSameEnd? c).isSome = true
  | _, _, .single _, h => absurd h id
  | _, _, .cons g (.single blk), h =>
      asMutLoanSameEnd?_isSome_intro_block g blk h.1 h.2
  | _, _, .cons g (.cons h2 t2), h =>
      asMutLoanSameEnd?_isSome_cons g (.cons h2 t2)
        (asMutLoanSameEnd?_isSome_of_endReadFiresMLB (.cons h2 t2) h)

/-- **PRODUCER WIDENING — the extended view extends the shipped one.**  Wherever the
    shipped `GenChain.asMutLoanSame?` answers `some`, so does `asMutLoanSameEnd?` (they
    agree on the `single`/last-element read; the `cons` recursion only ADDS the
    trailing-block arm).  This wraps the producers (`viewFires_single`, `uniform_cons`)
    that currently supply `asMutLoanSame?.isSome` so they feed a repointed
    `ViewFires` disjunct 9. -/
theorem asMutLoanSameEnd?_isSome_of_asMutLoanSame? :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b),
      (GenChain.asMutLoanSame? c).isSome = true →
      (GenChain.asMutLoanSameEnd? c).isSome = true
  | _, _, .single g, h => by
      have hl : (g.asMutLoanSameLast?).isSome = true := by
        cases hc : g.asMutLoanSameLast? with
        | none => simp only [GenChain.asMutLoanSame?, hc] at h; exact absurd h (by simp)
        | some _ => rfl
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hl
      simp only [GenChain.asMutLoanSameEnd?, hw, Option.isSome_some]
  | _, _, .cons g t, h => by
      have ht : (GenChain.asMutLoanSame? t).isSome = true := by
        cases hc : GenChain.asMutLoanSame? t with
        | none => simp only [GenChain.asMutLoanSame?, hc] at h; exact absurd h (by simp)
        | some _ => rfl
      exact asMutLoanSameEnd?_isSome_cons g t
        (asMutLoanSameEnd?_isSome_of_asMutLoanSame? t ht)

section Audit
#print axioms BorrowCheck.BC.GenChain.asMutLoanSameEnd?
#print axioms EndReadServe.asMutLoanSameEnd?_isSome_intro_block
#print axioms EndReadServe.asMutLoanSameEnd?_isSome_cons
#print axioms EndReadServe.asMutLoanSameEnd?_isSome_of_endReadFiresMLB
#print axioms EndReadServe.asMutLoanSameEnd?_isSome_of_asMutLoanSame?
end Audit

end EndReadServe
end BorrowCheck.BC
