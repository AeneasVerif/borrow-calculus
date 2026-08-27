/-
  BorrowCheck.BC.Proofs.Transitivity.SubtypeTReachable — reachable chains.

  Per the user directive (§81 of `report-main-subtype-trans-height-bound.md`,
  §30/§32 of `report-nodes-gate-agent.md`): `composeFuel`'s termination holds only
  on the chains its construction reaches, not on arbitrary well-formed
  `GenChain`s (§78).  Rather than an `axiom`, reachability is an **inductive
  predicate** with one constructor for the compose entry and one per descent
  `composeFuel` performs, so preservation is true **by construction** (§81.1).

  This module also hosts `Normalised` (what `normaliseFull` hands a dispatch
  case), because the `normalise` constructor needs it and the contract in
  `SubtypeTTrans` needs `Reachable` — so both must precede `SubtypeTTrans`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Step.Fields
import BorrowCheck.BC.Proofs.Transitivity.Step.BlockCancel
import BorrowCheck.BC.Proofs.Transitivity.Step.LoansFlipChain
import BorrowCheck.BC.Proofs.Transitivity.InteriorSplit
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTRoots
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTNodes
import BorrowCheck.BC.Proofs.Transitivity.MutLoanRight
import BorrowCheck.BC.Proofs.Transitivity.PushFlip
import BorrowCheck.BC.Proofs.Transitivity.InvSplit

namespace BorrowCheck.BC

/-- What `GenChain.normaliseFullFlip` hands a dispatch case: the same endpoints,
    a lexicographic `≤` on the last two components, `Normal`, `NoRefl`, a
    covering clause back to the state's own chain, the node clause, and — since
    §69 — `FlipFree`, the fourth normalisation certificate.

    ⚠ The node clause is a `Subperm`, not a `Sublist`: the fourth pass pushes a
    `flip` into a `base` element, and at `invariant` that *reorders* the two
    halves' node occurrences (`SubtypeVT.reverseVariance_nodes_perm`).  Its two
    consumers — `Normalised.fresh` and `GenChain.comp₁_le_of_nodes_subperm` —
    read the node list only through `⊆`, so nothing is lost.

    ⚠ **§72 — the seventh clause, and the reason it exists.**  Until §71 this
    predicate said *nothing about element constructors*, which is precisely why
    `Reachable → DeclSubFree` (§71.4) and `Reachable → AllBase` (main report
    §108.3) were both unprovable: `GenChain.Reachable.normalise` quantifies over
    an **arbitrary** `Normalised` witness, so the induction's normalisation case
    had no handle.  Every pass in fact only ever *drops* an element, *replaces*
    one by a `base`, or *rebuilds* a `flip`/`both` around a normalised child — so
    it preserves **every** constructor-set invariant at once
    (`Gen.Uses`, `GenChain.AllUses`, `SubtypeTGen.lean`). -/
abbrev Normalised {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (c : GenChain D Δ Γ p a b) : Type :=
  { c' : GenChain D Δ Γ p a b //
    MLe c'.measure c.measure ∧ c'.Normal ∧ c'.NoRefl ∧
    (∀ s ∈ c'.roots, Roots.Covers c.roots s) ∧ c'.nodes.Subperm c.nodes ∧
    c'.FlipFree ∧ ∀ S : GenKinds, c.AllUses S → c'.AllUses S }

/-- **Normalisation preserves INV-F.**  It only ever *drops* elements (a `refl`
    element holds no node) and *merges* two into one (which moves no occurrence),
    so the normalised chain's occurrences are a `Sublist` of the state's — the
    carried last field.  Every case runs on `w.1`, so this is the first step of
    every descent's freshness discharge. -/
theorem Normalised.fresh {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {c : GenChain D Δ Γ p a b} (w : Normalised c)
    (hf : c.Fresh) : w.1.Fresh :=
  GenChain.Fresh.of_subperm w.2.2.2.2.2.1 hf

/-- **Reachable chains.**  `c.Reachable` holds exactly for the chains
    `composeFuel` recurses into, starting from the compose entry.  `D`, `Δ` are
    fixed throughout the construction, so they are parameters; the polarity,
    context and endpoints vary per descent, so they are indices (this is a
    heterogeneous family — each constructor concludes reachability at the child's
    own telescope). -/
inductive GenChain.Reachable {D : DeclCtx} {Δ : TyVarCtx} :
    {Γ : LftCtx} → {p : Variance} → {a b : Value} →
    GenChain D Δ Γ p a b → Prop where
  /-- **The compose entry.**  `Subtype.trans_of_compose` (`SubtypeTTrans.lean:82`)
      builds `.cons (.base h₀) (.single (.base h₁))` — two covariant `base`
      elements. -/
  | entry {Γ : LftCtx} {a b c : Value}
      (h₀ : SubtypeVT D Δ Γ .covariant a b)
      (h₁ : SubtypeVT D Δ Γ .covariant b c) :
      GenChain.Reachable (.cons (.base h₀) (.single (.base h₁)))
  /-- **The normalisation descent.**  Every case runs on `w.1`, the normalised
      chain `GenChain.normaliseFull` hands it. -/
  | normalise {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable) (w : Normalised ch) :
      GenChain.Reachable w.1
  /-- **The box descent** (`composeBox`, via `GenChain.asBox?`). -/
  | box {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable) (hnr : ch.NoRefl)
      (r) (hr' : r ∈ ch.asBox? hnr) :
      GenChain.Reachable r.2.2.2.2.1
  /-- **The mutable-loan descent** (`composeMutLoan`, via `GenChain.asMutLoan?`). -/
  | mutLoan {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable)
      (r) (hr' : r ∈ ch.asMutLoan?) :
      GenChain.Reachable r.2.2.2.2.2.2.2.1
  /-- **The ADT field descent** (`composeField`, via `GenChain.asAdtField?`).
      This is the crux: the recursive call goes to `w.fs k`, one per field.  The
      `MLt` this call must discharge is the reachability wall (§78, §30.3). -/
  | adtField {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable)
      (hD : D.WellFormed) (ctor : Nat)
      (w : AdtFieldsChain D Δ Γ p a b ctor ch.npromoAt ch.roots ch.nodes)
      (hw : w ∈ ch.asAdtField? hD ctor)
      (k) (hk : k < w.left.length) (hk' : k < w.right.length) :
      GenChain.Reachable (w.fs k hk hk')
  /-- **The tuple descent** (`composeTuple`, via `GenChain.asTuple?`). -/
  | tuple {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable) (hnr : ch.NoRefl)
      (v) (hv : v ∈ ch.asTuple? hnr)
      (i) (hi : i < v.1.length) (hi' : i < v.2.1.length) :
      GenChain.Reachable (v.2.2.2.2.2.1 i hi hi')
  /-- **The ADT header descent** (`composeAdt`, via `GenChain.asAdtHeader?`). -/
  | adtHeader {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable)
      (hd) (hh : hd ∈ ch.asAdtHeader?) :
      GenChain.Reachable hd.hdr
  /-- **The ADT type-argument descent** (`composeAdt`, via `GenChain.asAdtArg?`
      on the header chain). -/
  | adtArg {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable)
      (ar) (ha : ar ∈ ch.asAdtArg?)
      (j) (hj : j < ar.2.2.1.length) (hj' : j < ar.2.2.2.2.1.length) :
      GenChain.Reachable (ar.2.2.2.2.2.2.2.args j hj hj')
  /-- **The shared-loan descent** (`composeShrLoan`, via `GenChain.asShrLoan?`). -/
  | shrLoan {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable)
      (v) (hv : v ∈ ch.asShrLoan?) :
      GenChain.Reachable v.2.2.2.2.2.2.2.1
  /-- **The mutable-borrow promise-chain descent** (`composeMutBorrow`). -/
  | mutBorrowPromise {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable)
      (v) (hv : v ∈ ch.asMutBorrow?) :
      GenChain.Reachable v.2.2.2.2.2.2.2.2.2.1.1
  /-- **The mutable-borrow current-chain descent** (`composeMutBorrow`). -/
  | mutBorrowCurrent {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable)
      (v) (hv : v ∈ ch.asMutBorrow?) :
      GenChain.Reachable v.2.2.2.2.2.2.2.2.2.2.1
  /-- **The mutable-borrow-BLOCK promise-chain descent** (`composeMutBorrowBlk`,
      via the core F-side block view `GenChain.asMutBorrowBlkF?`).  Mirrors
      `mutBorrowPromise` but keyed to the block-accepting view, so it reaches the
      promise child of a `subst`-block `mutBorrow` element that `asMutBorrow?`
      declines.  laneBlock1's `Block1ViewBridge.chain_agree` transfers this to the
      compose-side `asMutBorrowBlk?` children the arm actually recurses on. -/
  | mutBorrowPromiseBlkF {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable)
      (v) (hv : v ∈ ch.asMutBorrowBlkF?) :
      GenChain.Reachable v.2.2.2.2.2.2.2.2.2.1
  /-- **The mutable-borrow-BLOCK current-chain descent** (`composeMutBorrowBlk`). -/
  | mutBorrowCurrentBlkF {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable)
      (v) (hv : v ∈ ch.asMutBorrowBlkF?) :
      GenChain.Reachable v.2.2.2.2.2.2.2.2.2.2.1
  /-- **The FLIP-aware mutable-borrow-block promise-chain descent**
      (`Block1FlipArm.composeMutBorrowBlkFlip`, laneH1).  Mirrors
      `mutBorrowPromiseBlkF` but keyed to the flip-reading core chain view
      `GenChain.asMutBorrowBlkFF?` (`Step/LoansFlipChain.lean`), so it reaches the
      promise child of a `flip(subst@mutBorrow)` element — the §A residue that the
      flip-blind `asMutBorrowBlkF?` strands and that **no** shipped route reaches
      (three-route refutation: `covHalfMutBorrow` variance-mismatched, `materialise`
      needs the transitivity under proof, `halvesS` is `.both`-keyed — report round 24).
      ⭐ **Additive**: `asMutBorrowBlkFF?` is never weaker than `asMutBorrowBlkF?`
      (`Gen.asMutBorrowBlkFF?_isSome_of_asMutBorrowBlkF?`), so this adds firings only. -/
  | mutBorrowPromiseBlkFF {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable)
      (v) (hv : v ∈ ch.asMutBorrowBlkFF?) :
      GenChain.Reachable v.2.2.2.2.2.2.2.2.2.1
  /-- **The FLIP-aware mutable-borrow-block current-chain descent**
      (`Block1FlipArm.composeMutBorrowBlkFlip`, laneH1). -/
  | mutBorrowCurrentBlkFF {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable)
      (v) (hv : v ∈ ch.asMutBorrowBlkFF?) :
      GenChain.Reachable v.2.2.2.2.2.2.2.2.2.2.1
  /-- **The interior mutable-loan-block descent.**  The prefix is read by the
      extended mutable-loan end reader, the suffix by the structural mutable
      loan reader, and the compose arm recurses once on their appended content
      children. -/
  | mutLoanSameInterior {Γ : LftCtx} {a b : Value}
      (ch : GenChain D Δ Γ .covariant a b) (hr : ch.Reachable)
      (d : ch.MutLoanSameInteriorData) :
      GenChain.Reachable d.child
  /-- Shared-loan mirror of `mutLoanSameInterior`. -/
  | shrLoanRightInterior {Γ : LftCtx} {a b : Value}
      (ch : GenChain D Δ Γ .covariant a b) (hr : ch.Reachable)
      (d : ch.ShrLoanRightInteriorData) :
      GenChain.Reachable d.child
  /-- **The interior loan-CANCELLATION descent.**  The prefix is read by the
      extended mutable-loan (resp. shared-loan) end reader and the suffix by the
      loan-run dead-left reader, so the introduction's content child and the
      elimination's content child meet at the loan's content and append to a
      chain with the parent's **own** endpoints — the same shape of rewrite
      descent as `loanCancel`, but across a `subst` block, which
      `Gen.pairStep?`/`Gen.pairContract?` cannot cross (both are `base`/`base`
      keyed).  `Block1HloanClose.ReachCancelChain` is the reachable family that
      forced this constructor: it satisfies every premise of
      `Block1HloanRepaired.LoanPrefixScanW4` and neither `asMutLoan?` nor
      `asShrLoan?` reads any of its suffixes. -/
  | loanCancelInterior {Γ : LftCtx} {a b : Value}
      (ch : GenChain D Δ Γ .covariant a b) (hr : ch.Reachable)
      (d : ch.LoanCancelInteriorData) :
      GenChain.Reachable d.child
  /-- **The mutable-loan-introduction descent** (`composeMutLoanSame`). -/
  | mutLoanSame {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable)
      (v) (hv : v ∈ ch.asMutLoanSame?) :
      GenChain.Reachable v.2.2.2.2.1
  /-- **The shared-loan-introduction descent** (`composeShrLoanRight`). -/
  | shrLoanRight {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable)
      (v) (hv : v ∈ ch.asShrLoanRight?) :
      GenChain.Reachable v.2.2.2.2.1
  /-- **The mutable dead-loan-elimination descent** (`composeMutLoanDeadLeft`). -/
  | mutLoanDeadLeft {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable)
      (v) (hv : v ∈ ch.asMutLoanDeadLeft?) :
      GenChain.Reachable v.2.2.2.2.1
  /-- **The shared dead-loan-elimination descent** (`composeShrLoanDeadLeft`). -/
  | shrLoanDeadLeft {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable)
      (v) (hv : v ∈ ch.asShrLoanDeadLeft?) :
      GenChain.Reachable v.2.2.2.2.1
  /-- **The mutable dead-loan-elimination descent at the end of a loan RUN**
      (`Block1RunDeadLeftArm.composeMutLoanRunDeadLeft`).

      ⭐ `GenChain.asMutLoanRunDeadLeft?` walks a run of *structural* mutable
      loans — `subst` blocks included — and fires when that run ends in the
      elimination, so it is strictly wider than `asMutLoanDeadLeft?`
      (`GenChain.asMutLoanRunDeadLeft?_isSome_of_head`).  The shipped
      head-keyed reader declines on `[subst@mutLoan, mutLoanDeadLeft]`, a chain
      that no `GenChain.ViewFires` disjunct reads at all
      (`Block1RowBCore.not_RowBViewCore`); this descent is what serves it.

      ⚠ **It does NOT subsume `mutLoanDeadLeft`.**  That payload carries a
      `build` closure at `.2.2.1` and its content chain at `.2.2.2.2.1`; the run
      payload has no closure and its content chain is at `.2.2.2.1`.  The two
      constructors produce different terms and both are needed.

      ⚠ `ch.Reachable` appears in **parameter** position, the silent widening
      shape — `scripts/refuter_arity_audit.py` ratchets this inductive's arity
      for exactly that reason. -/
  | mutLoanRunDeadLeft {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable)
      (v) (hv : v ∈ ch.asMutLoanRunDeadLeft?) :
      GenChain.Reachable v.2.2.2.1
  /-- **The killed-context mutable-loan-introduction descent**
      (`composeMutLoanRight`, via `GenChain.asMutLoanRight?`).  The only descent
      that changes the lifetime context: `Subtype-MutableLoan-Right` states its
      subtyping premise at `Γ.kill α`, so the child chain lives there. -/
  | mutLoanRight {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable)
      (v) (hv : v ∈ ch.asMutLoanRight?) :
      GenChain.Reachable v.2.2.2.2.1
  /-- **The killed-context mutable-loan-introduction descent at `contravariant`**
      (`composeMutLoanRightContra`, via `GenChain.asMutLoanRightFirstScan?`, §69.6,
      repointed to the scanning view in the D22-contra landing, §434 Option A).
      A contravariant chain's conclusion is the rule its **first** element
      applies, so the child is the tail *read backwards* in front of the rule's
      own premise, at `Γ.kill α` — `GenChain.reverseAux`, the accumulator lift of
      `Gen.flip`.  Its polarity is `p.reverse`, the only descent of which that is
      true. -/
  | mutLoanRightFront {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable)
      (v) (hv : v ∈ ch.asMutLoanRightFirstScan?) :
      GenChain.Reachable v.2.2.2.2.1
  /-- **The local-rewrite descent** (`composeLoanCancel`, via
      `GenChain.asLoanCancel?`, §61.4, generalised in §62).  The only descent that
      reads the *middle* of the chain rather than an end: the view scans for the
      first adjacent pair admitting a local rewrite — a cancellation, or one of
      the commuting conversions that walk a loan introduction rightwards and a
      loan elimination leftwards — and replaces that pair.  Same endpoints, same
      context, so this is the one descent whose child chain has the parent's own
      telescope. -/
  | loanCancel {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable)
      (v) (hv : v ∈ ch.asLoanCancel?) :
      GenChain.Reachable v.1
  /-- **The same local-rewrite descent, reading blocks**
      (`GenChain.asLoanCancelBlk?`, `Step/BlockCancel.lean`).

      `Gen.pairContract?` returns `none` the moment either side is a `subst` or
      `declSub` **block**, so the shipped scan cannot contract a borrow-mirror
      gate against a block even when the contraction is sound.
      `GenChain.asLoanCancelBlk?` is the same scan with `Gen.pairContractBlk?`
      in place of `Gen.pairContract?`, and it is **never weaker**
      (`GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel?`).

      ⚠ This constructor **enlarges** `Reachable`, so every *negative*
      reachability fact is at risk.  What makes each of them survive is that
      the only new behaviour, `Gen.contractShrBlk?`, replaces the contracted
      pair by a **`Gen.base`** — it carries `∀ S : GenKinds, r.elem.Uses S` as
      a field.  So a child chain's elements are each either an element of the
      parent or a `base`, and hence `GenChain.AllUses S` is preserved for
      **every** `S` (`chain_asLoanCancelBlk?_uses`).  The contraction can only
      *remove* generalised constructors, never introduce one. -/
  | loanCancelBlk {Γ : LftCtx} {p : Variance} {a b : Value}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable)
      (v) (hv : v ∈ ch.asLoanCancelBlk?) :
      GenChain.Reachable v.1
  /-- **The mutable-borrow splice** (`forgetMutBorrow`, via
      `GenChain.asMutBorrowBlkF?`).  The only constructor whose conclusion is a
      chain the caller **builds** rather than a sub-chain a view hands back:
      `Subtype-MutableBorrow`'s `F → GC` splice concatenates the current half, a
      `base` carrying the rule's own premise, and the **reversed** promise half,
      then hands the result to `FrozenGC.splice?` — which calls `gcRec`, i.e.
      `composeFuel`'s own recursion.  So this *is* a chain `composeFuel` recurses
      into, and the inductive was incomplete relative to its own stated meaning
      without it (§114).

      Premised on a reachable parent and that parent's view payload, exactly as
      the sixteen descents are, so it cannot be instantiated at an arbitrary
      chain — which the general "both halves reachable" form provably could
      (`Coverage.consBase_trivialises`, §113). -/
  | mutBorrowSplice {Γ Γ' : LftCtx} {a b : Value}
      (ch : GenChain D Δ Γ .covariant a b) (hr : ch.Reachable)
      (v) (hv : v ∈ ch.asMutBorrowBlkF?)
      (hk : Ctx.Le Γ Γ')
      (h : SubtypeT D Δ Γ' v.2.2.2.2.2.1 v.2.2.2.2.1) :
      GenChain.Reachable
        ((v.2.2.2.2.2.2.2.2.2.2.1.mono hk).append
          (GenChain.cons (Gen.base (SubtypeVT.covariant h))
            (v.2.2.2.2.2.2.2.2.2.1.reverse.mono hk)))
  /-- **The same splice, `Forgettable-MutableBorrow-Endable` branch.**
      `ForgettableT.descMutBorrow` is a `⊕'` and `forgetMutBorrow` splices in
      **both** arms; the endable one states its premise at `Γ` itself and so
      splices the **un-weakened** chains.  `GenChain.mono` at a reflexive
      `Ctx.Le` is not syntactically the identity, so the constructor above does
      not cover it. -/
  | mutBorrowSpliceEnd {Γ : LftCtx} {a b : Value}
      (ch : GenChain D Δ Γ .covariant a b) (hr : ch.Reachable)
      (v) (hv : v ∈ ch.asMutBorrowBlkF?)
      (h : SubtypeT D Δ Γ v.2.2.2.2.2.1 v.2.2.2.2.1) :
      GenChain.Reachable
        (v.2.2.2.2.2.2.2.2.2.2.1.append
          (GenChain.cons (Gen.base (SubtypeVT.covariant h))
            v.2.2.2.2.2.2.2.2.2.1.reverse))
  /-- **The invariant covariant-half mutable-loan-introduction descent**
      (`composeMutLoanRightInv`, via `InvSplit.GenChain.covHalfS` then
      `GenChain.asMutLoanRight?`).  The invariant `mutLoanRight` arm reads the
      STRUCTURAL covariant projection of the whole chain (`covHalfS`, whose
      `Gen.halvesS_{nodes,declSize,mass}` bound the measure — Lane C Q5) and
      recurses into the loan child.  Sound against every `AllUses`-routed negative
      fact: `covHalfS` is `flip`/declSub-preserving and the child is declSub-free
      (`InvGatedProbe.q2_noDeclSub_case`, machine-proved). -/
  | covHalfMutLoanRight {Γ : LftCtx} {a b : Value}
      (ch : GenChain D Δ Γ .invariant a b) (hr : ch.Reachable)
      (v) (hv : v ∈ (InvSplit.GenChain.covHalfS ch).asMutLoanRight?) :
      GenChain.Reachable v.2.2.2.2.1
  /-- **The invariant CONTRAVARIANT-half mutable-loan-elimination descent**
      (`composeBothLoanInv`, order 1, the D3 pair `both(mutLoanRight, mutLoanDeadLeft)`).
      The `b→a` half (`conHalfS ch`) reads `asMutLoanDeadLeft?` and recurses into the
      dead-left content child.  Sound identically to `conHalfMutBorrowPromise`:
      `conHalfS` is a `covHalfS`-of-reverse projection, `flip`/declSub-preserving with a
      declSub-free child, so no new `AllUses`-routed negative is admitted. -/
  | conHalfMutLoanDeadLeft {Γ : LftCtx} {a b : Value}
      (ch : GenChain D Δ Γ .invariant a b) (hr : ch.Reachable)
      (v) (hv : v ∈ (InvSplit.GenChain.conHalfS ch).asMutLoanDeadLeft?) :
      GenChain.Reachable v.2.2.2.2.1
  /-- **The invariant covariant-half mutable-loan-elimination descent**
      (`composeBothLoanInvFlip`, order 2).  The `a→b` half (`covHalfS ch`) reads
      `asMutLoanDeadLeft?` and recurses into the dead-left content child.  Sound as
      `covHalfMutLoanRight`: `covHalfS` is `flip`/declSub-preserving, child declSub-free. -/
  | covHalfMutLoanDeadLeft {Γ : LftCtx} {a b : Value}
      (ch : GenChain D Δ Γ .invariant a b) (hr : ch.Reachable)
      (v) (hv : v ∈ (InvSplit.GenChain.covHalfS ch).asMutLoanDeadLeft?) :
      GenChain.Reachable v.2.2.2.2.1
  /-- **The invariant contravariant-half mutable-loan-introduction descent**
      (`composeBothLoanInvFlip`, order 2).  The `b→a` half (`conHalfS ch`) reads
      `asMutLoanRight?` and recurses into the loan child.  Sound as
      `conHalfMutLoanDeadLeft` / `conHalfMutBorrowPromise`: `conHalfS` is a
      `covHalfS`-of-reverse projection, `flip`/declSub-preserving, child declSub-free. -/
  | conHalfMutLoanRight {Γ : LftCtx} {a b : Value}
      (ch : GenChain D Δ Γ .invariant a b) (hr : ch.Reachable)
      (v) (hv : v ∈ (InvSplit.GenChain.conHalfS ch).asMutLoanRight?) :
      GenChain.Reachable v.2.2.2.2.1
  /-- **The invariant covariant-half mutable-borrow promise descent**
      (`composeMutBorrowGateInv`, laneQuant).  Mirrors `mutBorrowPromise` but reads
      `asMutBorrow?` on the STRUCTURAL covariant projection `covHalfS ch` of the whole
      invariant chain — the congruence half of a one-sided-gate invariant element.
      Sound against `AllUses`-routed negatives for the same reason as
      `covHalfMutLoanRight`: `covHalfS` is `flip`/declSub-preserving and the child is
      declSub-free. -/
  | covHalfMutBorrowPromise {Γ : LftCtx} {a b : Value}
      (ch : GenChain D Δ Γ .invariant a b) (hr : ch.Reachable)
      (v) (hv : v ∈ (InvSplit.GenChain.covHalfS ch).asMutBorrow?) :
      GenChain.Reachable v.2.2.2.2.2.2.2.2.2.1.1
  /-- **The invariant covariant-half mutable-borrow current descent**
      (`composeMutBorrowGateInv`, laneQuant).  The content sibling of
      `covHalfMutBorrowPromise`. -/
  | covHalfMutBorrowCurrent {Γ : LftCtx} {a b : Value}
      (ch : GenChain D Δ Γ .invariant a b) (hr : ch.Reachable)
      (v) (hv : v ∈ (InvSplit.GenChain.covHalfS ch).asMutBorrow?) :
      GenChain.Reachable v.2.2.2.2.2.2.2.2.2.2.1
  /-- **The invariant CONTRAVARIANT-half mutable-borrow promise descent**
      (`composeMutBorrowGateInv`, mirror order, laneQuant).  The `conHalfS`
      (`b→a`) twin of `covHalfMutBorrowPromise`, needed because the two gate/
      congruence orders are NOT interchangeable: serving the `(gate a→b)(cong b→a)`
      residue reads `asMutBorrow?` on the b→a half `conHalfS ch`, and
      `c.Reachable → c.reverse.Reachable` does NOT exist in the tree, so this cannot
      be derived from `covHalfMutBorrowPromise` by reversal — it is irreducible.
      Sound identically: `conHalfS` is a `covHalfS`-of-reverse projection whose
      measure/declSub helpers (`conHalfS_{nodes_subperm,decl,mass,fresh,comp₁,uses}`)
      all exist, so the child is declSub-free and covariant. -/
  | conHalfMutBorrowPromise {Γ : LftCtx} {a b : Value}
      (ch : GenChain D Δ Γ .invariant a b) (hr : ch.Reachable)
      (v) (hv : v ∈ (InvSplit.GenChain.conHalfS ch).asMutBorrow?) :
      GenChain.Reachable v.2.2.2.2.2.2.2.2.2.1.1
  /-- **The invariant contravariant-half mutable-borrow current descent**
      (`composeMutBorrowGateInv`, mirror order).  The content twin of
      `conHalfMutBorrowPromise`. -/
  | conHalfMutBorrowCurrent {Γ : LftCtx} {a b : Value}
      (ch : GenChain D Δ Γ .invariant a b) (hr : ch.Reachable)
      (v) (hv : v ∈ (InvSplit.GenChain.conHalfS ch).asMutBorrow?) :
      GenChain.Reachable v.2.2.2.2.2.2.2.2.2.2.1

/-! ## INV-C′ — the model-validated field-case invariant (rust-model §24)

`composeFuel`'s field case discharges `comp₁`-strict via the max-within-consumed
witness (§72/§17), which survives **iff** no element passes the maximal base head
through.  The model established (0 counterexamples over 797 968 field-descendable
chains) that on a **reachable field-descendable** chain this never happens,
because such a chain holds **no promotion** (`INV-C`) and **no tail-raising
`declSub`** (`INV-C′`).  The structural carriers of `INV-C′` are the two element
predicates below; the field case only ever needs them on chains it is about to
`asAdtField?`, i.e. reachable and field-descendable ones. -/

/-- **A promotion element**: a `Gen.subst` block over a *folded ADT* `σ = .adt …`
    (the `adtAdtFields` field descent — the sole tail-growing field descent,
    §20.3).  `flip`/`both` are transparent to it.  This is the model's
    `holds_promotion` at the element level (`report-rust-model-agent.md` §24.1). -/
def Gen.IsPromotion {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : Gen D Δ Γ p a b → Prop
  | .subst _ (.adt _ _ _) _ _ _ _ _ _ _ _ _ _ _ => True
  | .flip g => g.IsPromotion
  | .both g g' => g.IsPromotion ∨ g'.IsPromotion
  | _ => False

/-- **A chain holds a promotion** iff some element is a promotion. -/
def GenChain.HasPromotion {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : GenChain D Δ Γ p a b → Prop
  | .single g => g.IsPromotion
  | .cons g c => g.IsPromotion ∨ c.HasPromotion

/-- **A promotion-free chain** — the `INV-C` predicate. -/
def GenChain.PromotionFree {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) : Prop :=
  ¬ c.HasPromotion

/-- A `base` element is never a promotion. -/
@[simp] theorem Gen.not_isPromotion_base {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    ¬ (Gen.base h).IsPromotion := by
  intro hp; exact hp

/-- **The compose entry is promotion-free** — `INV-C`'s base case
    (`Subtype.trans_of_compose`, two `base` elements). -/
theorem GenChain.entry_promotionFree {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b c : Value} (h₀ : SubtypeVT D Δ Γ .covariant a b)
    (h₁ : SubtypeVT D Δ Γ .covariant b c) :
    (GenChain.cons (Gen.base h₀) (.single (Gen.base h₁))).PromotionFree := by
  intro hp
  rcases hp with hp | hp
  · exact hp
  · exact hp

/-! ## `AllAdtHeaded` — the field-descendability antecedent (rust-model §25)

INV-D (`.cons`-endpoint alone) is refuted (rust-model §25): a promotion can sit in
a `.cons`-ended chain, sandwiched by a **non-ADT** element that `asAdtField?`
never descends.  The model's weakest true antecedent is
`.cons`-endpoint ∧ **`AllAdtHeaded`** (every element is ADT-headed), which equals
field-descendability exactly.  We express "ADT-headed" endpoint-wise: an
`asAdtField?`-able element has both endpoints in the ADT family (`.adt`/`.cons`),
because a `base` yields `HasAdtFields` (⇒ ADT-family, `Value.HasAdtFields`), a
`subst` is `asAdtField?`-able only over `.adt`/`.cons` (`Step/Fields.lean:1780`),
and `declSub` likewise.  So `AllAdtHeaded` = every chain value is ADT-family. -/

/-- **A value in the ADT family** — a folded ADT or a constructor value.  The two
    shapes `Value.HasAdtFields` accepts. -/
def Value.IsAdtFamily : Value → Prop
  | .adt _ _ _ => True
  | .cons _ _ _ _ _ => True
  | _ => False

/-- `HasAdtFields` forces the value into the ADT family. -/
theorem Value.HasAdtFields.isAdtFamily {D : DeclCtx} {v : Value} {T : String}
    {αs : List (Option Lifetime)} {τs : List Value} {n : Nat} {fs : List Value}
    (h : v.HasAdtFields D T αs τs n fs) : v.IsAdtFamily := by
  rcases h with ⟨hv, _⟩ | ⟨υs, hv, _⟩ <;> subst hv <;> exact True.intro

/-- **Every chain element is ADT-headed** — the head-based `AllAdtHeaded`
    (rust-model §26).  "ADT-headed" = the element is `asAdtField?`-able at `ctor`,
    i.e. its *rule* descends as a field (a `base` whose derivation is
    `Cons-Adt`/`Adt-Struct`/`Adt`/`Cons`, a `subst`/`declSub` over an ADT, a
    `flip`/`both` thereof).  This is rule-based, not endpoint-value-based: a
    `Mixed` `declSub` (`σc`/`σp` different shapes) has ADT-family endpoints but is
    **not** `asAdtField?`-able, so head-based correctly rejects it where
    value-based wrongly passed (rust-model §26.3).  `AllAdtHeaded ∧ .cons` =
    field-descendable exactly (§25).  Mirrors `GenChain.HasPromotion`'s shape. -/
def Gen.IsAdtHeaded {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (hD : D.WellFormed) (ctor : Nat) (g : Gen D Δ Γ p a b) : Prop :=
  ∃ w, g.asAdtField? hD ctor = some w

def GenChain.AllAdtHeaded {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => Gen.IsAdtHeaded hD ctor g
  | _, _, .cons g c => Gen.IsAdtHeaded hD ctor g ∧ GenChain.AllAdtHeaded hD ctor c

/-- **A constructor value.** -/
def Value.IsCons : Value → Prop
  | .cons _ _ _ _ _ => True
  | _ => False

/-- **The chain has a `.cons` endpoint** — the dispatch fact that fires the field
    case (`composeAdt = none`, §20.1).  With `AllAdtHeaded` this is
    field-descendability exactly (rust-model §25). -/
def GenChain.ConsEnded {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (_ : GenChain D Δ Γ p a b) : Prop :=
  a.IsCons ∨ b.IsCons

/-- **The piercing lemma (rust-model §25/§26):** `asAdtField? = some` forces the
    whole source chain to be head-`AllAdtHeaded`.  Because the chain-level
    `GenChain.asAdtField?` is a **clean structural recursion** (`.single`/`.cons`)
    that reduces under `simp` — unlike the element-level `Gen.asAdtField?`, which
    has no equation lemmas — this is a short external induction with **no carried
    field on `AdtFieldsChain`**: it just reads off, per element, that
    `g.asAdtField? = some` (which is exactly `Gen.IsAdtHeaded`).  A *necessary*
    condition of `= some`, the tractable direction for an opaque view. -/
theorem GenChain.asAdtField?_allAdtHeaded {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
    ∀ w ∈ c.asAdtField? hD ctor, c.AllAdtHeaded hD ctor
  | _, _, .single g, w, hw => by
      simp only [GenChain.asAdtField?] at hw
      cases hg : Gen.asAdtField? hD ctor g with
      | none => rw [hg] at hw; simp at hw
      | some w' => exact ⟨w', hg⟩
  | _, _, .cons g c, w, hw => by
      simp only [GenChain.asAdtField?] at hw
      cases hg : Gen.asAdtField? hD ctor g with
      | none => rw [hg] at hw; simp at hw
      | some w' =>
        cases hc : GenChain.asAdtField? hD ctor c with
        | none => rw [hg, hc] at hw; simp at hw
        | some v =>
          exact ⟨⟨w', hg⟩,
            GenChain.asAdtField?_allAdtHeaded hD ctor c v
              (Option.mem_def.mpr hc)⟩
end BorrowCheck.BC
