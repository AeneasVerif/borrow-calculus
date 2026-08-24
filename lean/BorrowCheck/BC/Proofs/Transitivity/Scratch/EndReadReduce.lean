import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Route2Reach

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.EndReadReduce —
  **the `Hendread` (`EndReadResidual`) reduction: H7 collapses to ONE view-totality.**

  ⛔ RETIRED — Lane A's admit-and-serve added a seventh hypothesis to `globalCoverageA`:

      Hendread : EndReadResidual D Δ Γ p hD ctor

  ⭐ **`Hendread` NO LONGER EXISTS as a hypothesis of `Assembly.globalCoverageA`.**  This
  module discharged it (below), and the assembly now supplies
  `EndReadReduce.endReadResidual hD ctor` inline — so a reader looking for a `Hendread`
  binder in `Scratch/Assembly.lean` will not find one.  (The original note cited
  `Scratch/Assembly.lean:426` for that binder; ⚠ per RULE 83 do not chase cross-file line
  numbers here — `Assembly.globalCoverageA`'s current hypotheses are `Hgated`, `Hadt`,
  `Hgate`, `Hinvgate`, `Hendelim`.)

  `EndReadResidual … := ∀ {a b} (c) (hnr : c.NoRefl), c.Normal →
        c.endReadFires → c.ViewFires hnr hD ctor` (defined in
  `Scratch/GlobalCoverage.lean`; ⚠ note the `c.Normal` conjunct, added by R9 — earlier
  copies of this line omit it).

  This module **discharges `Hendread` (H7) outright**: the two free polarities are
  vacuous, and the covariant one is now a theorem.

  * `.contravariant` / `.invariant` — **VACUOUS**: `endReadFires` forces covariant
    (`endReadFires_forces_cov`), because the intro it requires is
    `Gen.IsMutLoanSameBase`, whose only inhabitant is `.base (.covariant …)` and
    `SubtypeVT.covariant` pins the variance index to `.covariant`
    (`SubtypeT.lean:201`).
  * `.covariant` — routed to `ViewFires`' 9th disjunct `asMutLoanSame?.isSome`,
    supplied by `endReadView_of_normal` below.

  ⭐ **History, because the statement changed under this module.**  `EndReadView`
  was introduced here as an open obligation and documented as **FALSE against the
  then-shipped `GenChain.asMutLoanSame?`**, which read only the chain's LAST element
  and returned `none` on the `endReadFires` shape `cons intro (single block)`.  The
  R1 fold (`GenChain.endReadArm?`, `Step/Loans.lean`) made that view read a trailing
  mutable-loan block, so the shape is now served and `endReadView_of_normal` proves
  the obligation — on **Normal** chains, which is what `handOut?` needs in order to
  force the block's declared type to be a `.mutLoan`
  (`Route2Reach.endReadFires_normal_imp_MLB`).  See `reports/report-lanefg-hgate.md`
  §92–§97 and §102.

  ⚠ `EndReadView` itself — the **unrestricted** obligation, without `Normal` — is
  still **not known to hold**, and nothing in the tree needs it.  Do not reintroduce
  a consumer of it; use `endReadView_of_normal` / `endReadResidualNormal`.

  Additive.  ⛔ **STALE AS OF THE PROMOTION — this module IS now in the shipped `BC`
  closure** (`lake build BC`, via `BC/Proofs/Transitivity.lean` →
  `Scratch/Assembly.lean`).  It stays under `Scratch/` and stays registered in
  `Scratch.lean`, so it is now checked by **both** targets; but it is no longer
  "outside the construction", and a change here can redden `lake build BC`.

   No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace EndReadReduce

open BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- `Gen.IsMutLoanSameBase` forces the element's variance to `.covariant`: its only
    inhabitant is `.base (.covariant (.mutLoanSame …))`, and `SubtypeVT.covariant`
    pins the index.  Mirror of `Hole8.asMutLoanSameLast?_isSome_of_isMutLoanSameBase`'s
    case analysis. -/
theorem isMutLoanSameBase_forces_cov {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hg : Gen.IsMutLoanSameBase g) : p = .covariant := by
  cases g with
  | base h => cases h with
    | covariant _ => rfl
    | contravariant _ => exact absurd hg id
    | invariant _ _ => exact absurd hg id
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | flip _ => exact absurd hg id
  | both _ _ => exact absurd hg id

/-- **`endReadFires` forces covariant.**  Whenever the extended end-read certificate
    holds on a chain, the chain is covariant — the `cons intro (single block)`
    tail carries a `Gen.IsMutLoanSameBase` intro, and the recursive `cons` arm
    inherits it. -/
theorem endReadFires_forces_cov {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (h : c.endReadFires) : p = .covariant := by
  induction c with
  | single g => exact absurd h id
  | cons g t ih =>
      cases t with
      | single blk => exact isMutLoanSameBase_forces_cov g h.1
      | cons h2 t2 => exact ih h

/-- `endReadFires` is uninhabited at `.contravariant` — the residual is vacuous there. -/
theorem endReadFires_contra_false {a b : Value}
    (c : GenChain D Δ Γ .contravariant a b) (h : c.endReadFires) : False := by
  simpa using endReadFires_forces_cov c h

/-- `endReadFires` is uninhabited at `.invariant` — the residual is vacuous there. -/
theorem endReadFires_inv_false {a b : Value}
    (c : GenChain D Δ Γ .invariant a b) (h : c.endReadFires) : False := by
  simpa using endReadFires_forces_cov c h

/-- **The single named covariant view-totality obligation** that `EndReadResidual`
    reduces to.  The extended end-read view answers `some` on every chain that
    fires the end-read certificate.

    ⭐ Since R1 folded the trailing-block scan into `GenChain.asMutLoanSame?`
    (`Step/Loans.lean`), this is no longer an open hypothesis on **Normal** chains:
    `endReadView_of_normal` below proves it outright. -/
abbrev EndReadView (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Prop :=
  ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b),
    c.endReadFires → (c.asMutLoanSame?).isSome = true

/-- ⭐⭐⭐ **`EndReadView` IS A THEOREM ON NORMAL CHAINS.**  The R1 fold made
    `GenChain.asMutLoanSame?`'s `cons`-`none` alternative read a trailing mutable-loan
    block through `GenChain.endReadArm?`, so the stranded-intro shape
    `cons intro (single block)` — the shape `endReadFires` admits — is now served by the
    shipped view itself.

    `Normal` is what closes the last gap: `endReadFires`' tail condition is the weak
    `Gen.IsBlock`, whereas the arm needs `Gen.asMutLoanBlk?` to fire.  On a Normal chain the
    two coincide (`Route2Reach.endReadFires_normal_imp_MLB`), because `handOut?` has already
    materialised every `σ ∈ {.var, .lit, .bot}` block and a `mutLoan` source forces
    `σ = .mutLoan`.

    ⚠ Per **RULE 57** this ADDS a hypothesis the fall-through witness already satisfies (the
    witness is `Normalised`, hence `Normal`); it does **not** narrow the admitted set — that is
    exactly the move §54's `IsMutLoanBlock` tightening got wrong. -/
theorem endReadView_of_normal :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b),
      c.endReadFires → c.Normal → (c.asMutLoanSame?).isSome = true
  | _, _, .single _, h, _ => absurd h id
  | _, _, .cons g (.single blk), h, hn =>
      have hmlb := Route2Reach.endReadFires_normal_imp_MLB
        (GenChain.cons g (GenChain.single blk)) h hn
      GenChain.asMutLoanSame?_cons_single_isSome_of_arm g blk
        (GenChain.endReadArm?_isSome g blk
          (Hole8.asMutLoanSameLast?_isSome_of_isMutLoanSameBase g hmlb.1)
          (Hole8.asMutLoanBlk?_isSome_of_isMutLoanBlock blk hmlb.2))
  | _, _, .cons g (.cons h2 t2), h, hn =>
      GenChain.asMutLoanSame?_cons_isSome_of_tail g (GenChain.cons h2 t2)
        (endReadView_of_normal (GenChain.cons h2 t2) h hn.2)

/-- ⭐⭐ **`Hendread` (H7) DISCHARGED**, at arbitrary polarity, against the shipped
    (R1-extended) `GenChain.asMutLoanSame?` — no hypothesis left over.

    This is `EndReadResidual` **with `(hn : c.Normal)` added** (spine change R9,
    `GlobalCoverage.lean`).  Stated here so the spine edit is a signature change with a proof
    already waiting: once `EndReadResidual` carries `hn`, `Hendread` is
    `EndReadReduce.endReadResidualNormal hD ctor`.

    ⚠ The `Normal` hypothesis is an ADDITION (RULE 57): the fall-through witness `w.1` is
    `Normalised`, hence `Normal`, and `Normal` is preserved on tails, so it threads. -/
theorem endReadResidualNormal {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    ∀ {a b : Value} (c : GenChain D Δ Γ p a b) (hnr : c.NoRefl), c.Normal →
      c.endReadFires → c.ViewFires hnr hD ctor := by
  intro a b c hnr hn hef
  have hp := endReadFires_forces_cov c hef
  subst hp
  have h9 : (c.asMutLoanSame?).isSome = true := endReadView_of_normal c hef hn
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))))))

/-- ⭐⭐⭐ **`Hendread` (H7), supplied.**  This IS `EndReadResidual` as `lanec3` landed it in
    `Scratch/GlobalCoverage.lean` under R9 — stated against the named abbreviation so that the
    binder telescope is **checked by Lean** rather than asserted to match.

    ⚠⚠ **NOT YET PLUGGED IN, and that is an import fact, not a proof gap.**
    `Assembly.globalCoverageA` takes `Hendread : EndReadResidual …` as a *hypothesis*
    (`Scratch/Assembly.lean:144, :232, :555`), and `Assembly` does **not** import this module —
    in fact nothing imports it but the `Scratch` aggregator.  So the supplier below and the
    consumer that needs it currently live in modules with **no import path between them**, and
    `globalCoverageA` still cannot be instantiated at H7.
    ⭐ The fix is acyclic: nothing in this module's cone
    (`Route2Reach → BlockAdjacency/EndReadServe → Hole8 → GlobalCoverage`) imports `Assembly`, so
    `Assembly` may import `Scratch.EndReadReduce` and pass `EndReadReduce.endReadResidual hD ctor`
    directly.  That is `lanec3`'s call, not mine. -/
theorem endReadResidual {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    EndReadResidual D Δ Γ p hD ctor :=
  endReadResidualNormal hD ctor

/-! ### ⛔ RETIRED — `endReadResidual_of_view`

It reduced `EndReadResidual` to the **unrestricted** `EndReadView` (no `Normal`), at arbitrary
polarity.  ⭐ **Retired now that R9 has landed** (`lanec3`, `GlobalCoverage.lean:923`:
`EndReadResidual` carries `(hn : c.Normal)`), because `endReadResidualNormal` above proves the same
conclusion **with no hypothesis at all**.

⚠ Retired rather than kept with `intro a b c hnr _ hef`, and the distinction matters: discarding
`hn` leaves a lemma whose *hypothesis* `EndReadView` is **strictly harder** than the goal — it demands
the view fire on non-`Normal` chains too, which is exactly what nothing has proved and what
`Route2Reach.endReadFires_normal_imp_MLB` needs `Normal` for.  Keeping it would preserve a trap: a
reader could conclude H7 still needs an open obligation, when it does not.  Grep confirms **zero**
consumers.  `EndReadView` itself is kept — three other modules refer to it by name in prose, and
`endReadView_of_normal` is precisely its `Normal`-restricted instance.

⚠ `lanec3` applied the `_`-discarding one-token fix here to keep the tree green while R9 landed, and
flagged it in-line; that was the right call and it is not reverted, only completed. -/

section Audit
#print axioms EndReadReduce.endReadFires_forces_cov
#print axioms EndReadReduce.endReadFires_contra_false
#print axioms EndReadReduce.endReadFires_inv_false
#print axioms EndReadReduce.endReadView_of_normal
#print axioms EndReadReduce.endReadResidualNormal
#print axioms EndReadReduce.endReadResidual
end Audit

end EndReadReduce
end BorrowCheck.BC
