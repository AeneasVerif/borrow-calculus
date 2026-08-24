/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.WallDispatch —
  **a scratch experiment, not part of the construction.**

  §66 of `reports/report-nodes-gate-agent.md`.  `Scratch/FieldBlockWall.lean`
  builds `the_wall`: a `Reachable.entry`, `Normal`, `NoRefl`, `Fresh` chain
  `cWEntry = [Subtype-Adt, Subtype-Adt]` whose `Gen.fieldBlock` field child has
  flat `comp₁` and rising `comp₂`, so the `MLt` `composeField` would need is
  **provably false** there.

  §64.6's residue table lists that shape as still reaching `composeFuel`'s
  fallback.  This module decides that question **by `rfl`** rather than by
  argument: it walks `composeFuel`'s dispatch in order on `cWEntry` and names
  the arm that claims it.

  Nothing here is imported by `BorrowCheck.BC`.  It contains **no `sorry`**.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.FieldBlockWall
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleGuards
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HeaderReach
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Hole15aProof

namespace BorrowCheck.BC
namespace WallDispatch

open FieldCE FieldBlockWall

/-! ## §1 — what `GenChain.normaliseFull` hands the dispatch

`composeFuel` opens with `GenChain.normaliseFull (c.decl + 1) c`, and every
dispatch arm runs on the `w` that returns, not on `c`.  So the first thing to
check is which branch that match takes on `cWEntry`, and — if it is `.inr` —
what `w.1` is.

`Normalised c` is a subtype over a `Prop`, so `w` is *determined* by `w.1`:
proof irrelevance makes two inhabitants with the same first component
definitionally equal.  That is what lets §2 name `w` concretely. -/

theorem cWEntry_normal : cWEntry.Normal := ⟨rfl, rfl⟩

theorem cWEntry_noRefl : cWEntry.NoRefl := ⟨rfl, rfl⟩

/-- ⚠ Since §69 `Normalised` carries a fourth certificate, `FlipFree`, and its
    node clause is a `Subperm`.  `cWEntry` is an all-`base` chain, so both are
    `rfl`; the witness below is the *same* chain it always was. -/
theorem cWEntry_flipFree : cWEntry.FlipFree := ⟨rfl, rfl⟩

/-- The `Normalised cWEntry` witness with `cWEntry` itself as its chain.

    ⚠ Since §72 `Normalised` carries a **seventh** certificate, the generic
    element-constructor clause `∀ S, c.AllUses S → c'.AllUses S`.  The witness
    chain here *is* `cWEntry`, so the clause is the identity. -/
noncomputable def wW : Normalised cWEntry :=
  ⟨cWEntry, MLe.rfl _, cWEntry_normal, cWEntry_noRefl,
    cWEntry.covers_self, List.Subperm.refl _, cWEntry_flipFree, fun _ hS => hS⟩

/-- **Normalisation is the identity on the wall chain.**  `cWEntry` is already
    `Normal`, `NoRefl` and `FlipFree`, so `GenChain.handOut` declines,
    `GenChain.dropRefls` drops nothing and `GenChain.pushFlips` pushes nothing:
    the dispatch runs on `cWEntry` itself.

    ⚠ Since §69 the dispatch entry is `GenChain.normaliseFullFlip`, which is
    `normaliseFull` followed by the fourth pass; the statement is otherwise
    unchanged. -/
theorem normaliseFull_cWEntry :
    GenChain.normaliseFullFlip (cWEntry.decl + 1) cWEntry (Nat.lt_succ_self _)
      = .inr wW :=
  rfl

/-! ## §2 — the dispatch, arm by arm

`composeFuel`'s arms are tried in the source order
`composeBox`, `composeTuple`, `composeAdt`, `composeField`, …
(`SubtypeTCompose.lean:1810`, `:1817`, `:1824`, `:1831`).  Each arm's own
`match` scrutinee is a *view* of `w.1`; `rec` occurs only inside the payload, so
the `some`/`none` decision is independent of it.  The statements below are
therefore quantified over an arbitrary `rec`, which in particular covers
`composeFuel`'s own `fun c' hr' hf' hwa' hwb' hlt => composeFuel …`. -/

/-- **Arm 1 — `composeBox` declines.**  The wall chain is not a chain of
    boxes. -/
theorem composeBox_cWEntry
    (rec : ComposeRec D Δ (cWEntry.comp₁, cWEntry.decl, cWEntry.mass)) :
    composeBox wf_a wf_m cWEntry cWEntry_reachable cWEntry_fresh wW rec
      = none :=
  rfl

/-- **Arm 2 — `composeTuple` declines.** -/
theorem composeTuple_cWEntry
    (rec : ComposeRec D Δ (cWEntry.comp₁, cWEntry.decl, cWEntry.mass)) :
    composeTuple wf_a wf_m cWEntry cWEntry_reachable cWEntry_fresh wW rec
      = none :=
  rfl

/-- **Arm 3, first half — `composeHeader` SUCCEEDS.**  Both `GenChain.asAdtHeader?`
    and, on the header chain it builds, `GenChain.asAdtArg?` answer `some`; this
    is `FieldBlockWall.cWEntry_asAdtHeader_isSome` and
    `cWEntry_asAdtArg_isSome` run through `composeHeader`'s own term. -/
noncomputable def hdW : AdtHeaderChain D Δ Γ .covariant a m
    cWEntry.npromoAt cWEntry.decl cWEntry.mass cWEntry.roots :=
  (GenChain.asAdtHeader? cWEntry).get cWEntry_asAdtHeader_isSome

/-- Discriminator for `⊕'`, so a branch choice can be stated as an equation. -/
def psumRight {α : Sort u} {β : Sort v} : α ⊕' β → Bool
  | .inl _ => false
  | .inr _ => true

set_option maxHeartbeats 1000000 in
theorem hdW_nf_inr :
    psumRight (GenChain.normaliseFull (hdW.hdr.decl + 1) hdW.hdr
      (Nat.lt_succ_self _)) = true :=
  rfl

set_option maxHeartbeats 1000000 in
theorem hdW_asAdtArg_isSome : (GenChain.asAdtArg? hdW.hdr).isSome = true := rfl

/-- **`composeHeader` succeeds when the header view fires and, on the
    *normalised* header chain `wn.1`, the arg view fires.** **[MC]**  Option 2:
    the arg read is on `normaliseFullFlip`'s `wn.1`, not on `hd.hdr`.  A thin
    wrapper over `composeHeader_isSome_of_collapse` / `_of_asAdtArg_some`. -/
theorem composeHeader_isSome_of_views {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hh : (GenChain.asAdtHeader? w.1).isSome = true)
    (harg : ∀ hd ∈ GenChain.asAdtHeader? w.1, ∀ wn,
      GenChain.normaliseFullFlip (hd.hdr.decl + 1) hd.hdr (Nat.lt_succ_self _)
          = .inr wn →
      (GenChain.asAdtArg? wn.1).isSome = true) :
    (composeHeader hwa hwb c hr hf w rec).isSome = true := by
  obtain ⟨hd, hhd⟩ := Option.isSome_iff_exists.mp hh
  cases hnf : GenChain.normaliseFullFlip (hd.hdr.decl + 1) hd.hdr
      (Nat.lt_succ_self _) with
  | inl g =>
      exact GlobalCoverage.composeHeader_isSome_of_collapse
        hwa hwb c hr hf w rec hhd hnf
  | inr wn =>
      obtain ⟨ar, har⟩ :=
        Option.isSome_iff_exists.mp (harg hd (Option.mem_def.mpr hhd) wn hnf)
      exact GlobalCoverage.composeHeader_isSome_of_asAdtArg_some
        hwa hwb c hr hf w rec hhd hnf har

/-! ## §3 — `composeAdt` claims the wall chain

`composeAdt` is `composeHeader` followed by an endpoint `dite`: it declines only
when `composeHeader` declines, or when an endpoint is *not* a folded ADT.  The
wall chain's endpoints are `a = T⟨A⟩` and `m = T⟨L⟩` (`FieldBlockWall.
endpoints_folded`), so the `dite` is satisfied. -/

/-- A `HasAdtArgs` presentation of a value that *is* folded reads it folded:
    the constructor disjunct is impossible. -/
theorem hasAdtArgs_eq_adt {v : Value} {T : String}
    {αs : List (Option Lifetime)} {τs : List Value}
    {T₀ : String} {αs₀ : List (Option Lifetime)} {τs₀ : List Value}
    (h : v.HasAdtArgs T αs τs) (hv : v = .adt T₀ αs₀ τs₀) :
    v = .adt T αs τs := by
  rcases h with h | ⟨n, υs, h⟩
  · exact h
  · rw [hv] at h
    exact absurd h (by simp)

/-- **`composeAdt` declines only for a declining `composeHeader` or an unfolded
    endpoint.**  Structural, like §2's lemma — the endpoint test is a
    `Classical.propDecidable` `dite`, which no amount of reduction opens. -/
theorem composeAdt_isSome_of_folded {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    {Ta Tb : String} {αa αb : List (Option Lifetime)} {τa τb : List Value}
    (hfa : a = .adt Ta αa τa) (hfb : b = .adt Tb αb τb)
    (hs : (composeHeader hwa hwb c hr hf w rec).isSome = true) :
    (composeAdt hwa hwb c hr hf w rec).isSome = true := by
  unfold composeAdt
  split
  next hn =>
    rw [hn] at hs
    simp at hs
  next hdo _ =>
    rw [dif_pos (show a = Value.adt hdo.T hdo.αs hdo.τs ∧
        b = Value.adt hdo.T hdo.αs' hdo.τs' from
      ⟨hasAdtArgs_eq_adt hdo.ha hfa, hasAdtArgs_eq_adt hdo.hb hfb⟩)]
    rfl

/-- `GenChain.asAdtHeader?` on the wall chain, with its value named. -/
theorem asAdtHeader_cWEntry : GenChain.asAdtHeader? cWEntry = some hdW := rfl

/-! ⚠ **RETIRED (option 2, `son/adt4-measure`).**  `composeHeader_cWEntry_isSome`
    and `composeAdt_cWEntry_isSome` demonstrated that the (now-vanished)
    `cons → adt` wall witness `cWEntry` is served by `composeAdt`.  Under option 2
    `composeHeader` reads `asAdtArg?` off the *normalised* header `wn.1`, so this
    class no longer walls at all — the demonstration is moot.  The general
    `composeHeader_isSome_of_views` above (re-proved for `wn.1`) subsumes it. -/

/-! ## §4 — the verdict, as one statement

`composeFuel`'s dispatch prefix transcribed to return the *index* of the arm
that claims the chain. -/

/-- **`composeFuel`'s dispatch prefix.**  Same opening `GenChain.normaliseFull`
    and the same four leading guards, in the same order and with the same
    arguments, as `SubtypeTCompose.lean:1807`, `:1810`, `:1817`, `:1824`,
    `:1831`.  `0` means normalisation collapsed the chain to a single element;
    `5` means all four leading arms declined.

    ⚠ The correspondence with `composeFuel` itself is by **inspection of the two
    terms** — it is the one step in this module that is transcription rather than
    `rfl`.  Everything the transcription is used for is stated separately on the
    arms themselves in §2 and §3. -/
noncomputable def dispatchArms {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) : Nat :=
  match composeBox hwa hwb c hr hf w rec with
  | some _ => 1
  | none =>
  match composeTuple hwa hwb c hr hf w rec with
  | some _ => 2
  | none =>
  match composeAdt hwa hwb c hr hf w rec with
  | some _ => 3
  | none =>
  match composeField hD hwa hwb c hr hf w rec with
  | some _ => 4
  | none => 5

noncomputable def dispatchPrefix {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) : Nat :=
  match GenChain.normaliseFullFlip (c.decl + 1) c (Nat.lt_succ_self _) with
  | .inl _ => 0
  | .inr w => dispatchArms hD hwa hwb c hr hf w rec

/-- Normalisation is the identity on the wall chain (§1), so the dispatch runs
    its guards on `cWEntry` itself. -/
theorem dispatchPrefix_cWEntry
    (rec : ComposeRec D Δ (cWEntry.comp₁, cWEntry.decl, cWEntry.mass)) :
    dispatchPrefix wf_D wf_a wf_m cWEntry cWEntry_reachable cWEntry_fresh rec
      = dispatchArms wf_D wf_a wf_m cWEntry cWEntry_reachable cWEntry_fresh
          wW rec :=
  rfl

/-! ⚠ **RETIRED (option 2, `son/adt4-measure`).**  `wall_claimed_by_composeAdt`
    (dispatch prefix = 3 on `cWEntry`) depended on `composeAdt_cWEntry_isSome`,
    retired above: the `cons → adt` wall witness no longer walls under option 2,
    so this headline verdict is moot. `dispatchPrefix_cWEntry` (the reduction to
    `dispatchArms`) is retained. -/

#print axioms composeHeader_isSome_of_views

/-! ## §5 — the other §64.6 row: the **invariant borrow mirror**

§63.4 records that `SubtypeVT.pairContract?` "answers `none` at `invariant`",
and gives as the reason:

> the two halves' node bounds … one of the four combinations does not [interleave]:
> `e₀ ⊑ h₀.nodes` together with `e₁ ⊑ g₁.nodes` puts the right part before the
> left, which `List.Sublist` forbids … Fixing it needs the node bound weakened
> from `Sublist` to `Subperm` throughout `PairContract` **and** `Descends`'
> consumers.

The *fact* is real and is confirmed below by `rfl`.  The *reason* is not:
`SubtypeT.PairContract.nelem` bounds the contracted element by `dg`, the **left**
element's node list, so the two halves give `e₀ ⊑ g₀.nodes` and `e₁ ⊑ h₁.nodes`
— which interleave in exactly the order `List.Sublist` allows.  §5.2 builds the
invariant lift and it typechecks, with `Sublist` and with no change to
`PairContract`, `Descends`, or anything else. -/

/-- **The fact: `SubtypeVT.pairContract?` declines at `invariant`** — for *every*
    invariant pair, not just the borrow mirror.  `rfl` after the two forced
    constructor cases.

    ⛔⛔ **OBITUARY — `pairContract_invariant_none` (laneInv, L1).**  It was true
    when written and is now **FALSE**: `SubtypeVT.pairContract?`'s `invariant`
    branch is open, and it fires whenever **both** directions contract.  What
    survives is the conditional form below — which is also the honest statement
    of what the old `| invariant _ _ => exact none` was protecting: not a
    `Sublist` obstruction (§5's refutation stands), but the absence of the
    `(comparison, gate)` row that supplied the second direction. -/
theorem pairContract_invariant_none_of_fwd_none {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a m b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    {g₀ : SubtypeT D Δ Γ a m} {g₁ : SubtypeT D Δ Γ m a}
    {h₀ : SubtypeT D Δ Γ m b} {h₁ : SubtypeT D Δ Γ b m}
    (hfwd : SubtypeT.pairContract? hD hwa g₀ h₀ = none) :
    SubtypeVT.pairContract? hD hwa (SubtypeVT.invariant g₀ g₁)
      (SubtypeVT.invariant h₀ h₁) = none := by
  simp only [SubtypeVT.pairContract?, hfwd]

/-- ⛔ **OBITUARY — `genPairContract_invariant_base_none` (laneInv, L1).**  Its
    element-level corollary dies with its parent, and is replaced by the same
    conditional form. -/
theorem genPairContract_invariant_base_none_of_fwd {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a m b : Value} {g₀ : SubtypeT D Δ Γ a m}
    {g₁ : SubtypeT D Δ Γ m a} {h₀ : SubtypeT D Δ Γ m b}
    {h₁ : SubtypeT D Δ Γ b m}
    (hfwd : ∀ (hD : D.WellFormed) (hwa : a.WellFormed D Δ),
      SubtypeT.pairContract? hD hwa g₀ h₀ = none) :
    (Gen.base (SubtypeVT.invariant g₀ g₁)).pairContract?
      (Gen.base (SubtypeVT.invariant h₀ h₁)) = none := by
  unfold Gen.pairContract?
  split
  next hw =>
    simp only [pairContract_invariant_none_of_fwd_none hw.1 hw.2 (hfwd hw.1 hw.2),
      Option.map_none]
  next => rfl

/-- **`composeLoanCancel` cannot contract an invariant two-element chain**: with
    the contraction dead, `GenChain.asLoanCancel?` has only `Gen.pairStep?`
    left, and the borrow mirror is provably not a `pairStep?` (§63.3's `size`
    argument). -/
theorem asLoanCancel_invariant_base_pair {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a m b : Value} (hg : SubtypeVT D Δ Γ .invariant a m)
    (hh : SubtypeVT D Δ Γ .invariant m b)
    (hs : (Gen.base hg).pairStep? (Gen.base hh) = none)
    (hc : (Gen.base hg).pairContract? (Gen.base hh) = none) :
    GenChain.asLoanCancel?
      (GenChain.cons (Gen.base hg) (GenChain.single (Gen.base hh))) = none := by
  unfold GenChain.asLoanCancel?
  rw [hs, hc]

/-! ### §5.2 — the invariant lift, built.  `Sublist` suffices

Nothing existing is touched: this is a *new* declaration with the same result
type `SubtypeVT.pairContract?` would have to produce at `invariant`.  If §63.4's
`Sublist`-vs-`Subperm` diagnosis were right, this could not typecheck. -/

/-- **The `invariant` slice of the borrow-mirror contraction.**  Contract the
    forward pair `g₀ ; h₀` and the backward pair `h₁ ; g₁`; the three
    `PairContract` obligations all discharge.

    * `hnpromo`: `e₀.npromo ≤ g₀.npromo + h₀.npromo` and
      `e₁.npromo ≤ h₁.npromo + g₁.npromo`, summed.
    * `hsize`: each half is *strict*, and `SubtypeVT.size` of an invariant pair
      is `1 + _ + _` on both sides, so the two strict drops pay for the extra
      `1`.
    * `nelem`: `SubtypeT.PairContract.nelem` bounds by `dg`, the **left**
      element's nodes — `e₀ ⊑ g₀.nodes` and `e₁ ⊑ h₁.nodes`.  In
      `(g₀ ++ g₁) ++ (h₀ ++ h₁)` those two sit in that order with `g₁ ++ h₀`
      skipped between them, which is a `Sublist`. -/
noncomputable def pairContractInv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a m b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (g₀ : SubtypeT D Δ Γ a m) (g₁ : SubtypeT D Δ Γ m a)
    (h₀ : SubtypeT D Δ Γ m b) (h₁ : SubtypeT D Δ Γ b m) :
    Option (SubtypeVT.PairContract D Δ Γ .invariant a b
      (SubtypeVT.invariant g₀ g₁).npromo (SubtypeVT.invariant h₀ h₁).npromo
      (SubtypeVT.invariant g₀ g₁).size (SubtypeVT.invariant h₀ h₁).size
      (SubtypeVT.invariant g₀ g₁).nodes (SubtypeVT.invariant h₀ h₁).nodes) :=
  match SubtypeT.pairContract? hD hwa g₀ h₀,
      SubtypeT.pairContract? hD
        ((Subtype.wellFormed_iff hD h₀.toProp).mp
          ((Subtype.wellFormed_iff hD g₀.toProp).mp hwa)) h₁ g₁ with
  | some r₀, some r₁ =>
      some ⟨.invariant r₀.elem r₁.elem,
        by
          have e₀ := r₀.hnpromo
          have e₁ := r₁.hnpromo
          simp only [SubtypeVT.npromo] at *
          omega,
        by
          have e₀ := r₀.hsize
          have e₁ := r₁.hsize
          simp only [SubtypeVT.size] at *
          omega,
        by
          rw [SubtypeVT.nodes_invariant, SubtypeVT.nodes_invariant,
            SubtypeVT.nodes_invariant, ← List.append_assoc]
          exact append_sublist_append
            (r₀.nelem.trans ((g₀.nodes.sublist_append_left g₁.nodes).trans
              ((g₀.nodes ++ g₁.nodes).sublist_append_left h₀.nodes)))
            r₁.nelem⟩
  | _, _ => none

#print axioms asLoanCancel_invariant_base_pair
#print axioms pairContractInv

/-! ### §5.3 — why the invariant borrow mirror still declines

`pairContractInv` fires only when **both** directions contract.  An invariant
borrow mirror's forward direction is `gate ; congruence` and does contract; its
**backward** direction is `congruence ; gate-composite` — the borrow congruence
is now the *left* element of the pair, and `SubtypeT.pairContract?` reads a
*gate* on the left (`Step/Loans.lean:1975`, `:1990`) and answers `none` on every
other left element.  So the invariant borrow mirror is **not** absorbed by
`composeLoanCancel`, but for this reason and not §63.4's. -/

/-- ⛔⛔ **OBITUARY — `pairContract_shrBorrow_left_none` (laneInv, L1).**  *"A
    borrow congruence on the left never contracts, whatever follows it"* was the
    load-bearing fact of §5.3 and it is now **FALSE**.  ⭐ Its replacement is the
    **positive**: a shared-borrow congruence followed by a dead-right
    shared-borrow **gate** now contracts, because `ForgettableT.shrBorrow` is a
    **nullary** constructor and the congruence's own left index *is* a
    `.shrBorrow` — so the gate's premise is not transported, it is built. -/
theorem pairContract_shrBorrow_gate_isSome {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a m b : Value} {α β γ : Option Lifetime} {τ τ' σ : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hv : a = .shrBorrow α τ) (hv' : m = .shrBorrow β τ')
    (hle : LftGe Γ α β) (hss : SharedSubtype D Δ Γ τ τ')
    (hw : b = .shrBorrow γ σ) (hd : LftDead Γ γ)
    (hf : ForgettableT D Δ Γ false m) (hc : Compat D m (.shrBorrow γ σ)) :
    (SubtypeT.pairContract? hD hwa (SubtypeT.shrBorrow hv hv' hle hss)
      (SubtypeT.shrBorrowDeadRight hw hd hf hc)).isSome = true :=
  rfl

/-- ⭐ …and a borrow congruence on the left still declines against anything that
    is **not** a shared-borrow gate — the surviving half of the retired fact. -/
theorem pairContract_shrBorrow_refl_none {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a m b : Value} {α β : Option Lifetime} {τ τ' : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hv : a = .shrBorrow α τ) (hv' : m = .shrBorrow β τ')
    (hle : LftGe Γ α β) (hss : SharedSubtype D Δ Γ τ τ')
    (hr : m = b) :
    SubtypeT.pairContract? hD hwa (SubtypeT.shrBorrow hv hv' hle hss)
      (SubtypeT.refl hr) = none :=
  rfl

#print axioms pairContract_invariant_none_of_fwd_none
#print axioms genPairContract_invariant_base_none_of_fwd
#print axioms pairContract_shrBorrow_gate_isSome
#print axioms pairContract_shrBorrow_refl_none

/-! ## §6 — ⭐⭐⭐ **HOLE 15b IS CLOSED** (H2's gate)

`GlobalCoverage.Hole15b` says: whenever the header view fires on the normalised
state, `composeHeader` succeeds.  It is `Hadt`'s gate — `Hole15a` is downstream
of it (`HoleGuards.lean:471`).  Both of its branches are now discharged:

* the header chain **collapses** — `composeHeader_isSome_of_collapse`, which was
  already in the tree;
* it does **not** collapse — then `asAdtArg?` fires on the normalised chain, by
  `HeaderReach.asAdtArg?_isSome_of_asAdtHeader?_nds`, and
  `composeHeader_isSome_of_asAdtArg_some` closes it.

⭐ The only side condition is `hd.hdr.AllUses NDS`, and the tree already
supplies the whole chain for it:
`NoDeclSub.reachable_allUses_noDeclSub ⟨⟩ hr : c.AllUses NDS`
(⚠ `RemainingDescents` is an **empty** structure — `NoDeclSub.lean:2029`
documents that it is "kept, empty" so the statement would not change — so `⟨⟩`
inhabits it and the hypothesis costs nothing, and there is **no circularity**:
`Hadt` is not one of its fields, it has no fields)
→ `w.2.2.2.2.2.2.2 NDS` (the constructor-set clause `Normalised` carries)
→ `NoDeclSub.chain_asAdtHeader?_uses` (the extraction preserves it).

⚠ Note the wall that started this whole line of work is **gone**, not excluded:
the refl-carrying length-≥3 header chain is still perfectly reachable, and
`composeHeader` now succeeds on it because it reads `asAdtArg?` off the
*normalised* chain (option 2, landed in `SubtypeTCompose.composeHeader`). -/
theorem hole15b_holds {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    GlobalCoverage.Hole15b hwa hwb c hr hf w rec := by
  intro hs
  obtain ⟨hd, hhdr⟩ := Option.isSome_iff_exists.mp hs
  have hcu : c.AllUses NoDeclSub.NDS :=
    NoDeclSub.reachable_allUses_noDeclSub ⟨⟩ hr
  have hwu : w.1.AllUses NoDeclSub.NDS := w.2.2.2.2.2.2.2 NoDeclSub.NDS hcu
  have hdu : hd.hdr.AllUses NoDeclSub.NDS :=
    NoDeclSub.chain_asAdtHeader?_uses w.1 hwu hd (Option.mem_def.mpr hhdr)
  cases hnf : GenChain.normaliseFullFlip (hd.hdr.decl + 1) hd.hdr
      (Nat.lt_succ_self _) with
  | inl g =>
      exact GlobalCoverage.composeHeader_isSome_of_collapse hwa hwb c hr hf w rec
        hhdr hnf
  | inr wn =>
      obtain ⟨ar, har⟩ := Option.isSome_iff_exists.mp
        (HeaderReach.asAdtArg?_isSome_of_asAdtHeader?_nds w.1 hhdr hdu hnf)
      exact GlobalCoverage.composeHeader_isSome_of_asAdtArg_some hwa hwb c hr hf
        w rec hhdr hnf har

#print axioms hole15b_holds

/-! ## §7 — ⭐⭐⭐ **`Hadt` IS NOW EXACTLY `Hunf`** — the reduction, machine-checked

With `hole15b_holds` the gate is gone, and the chain from `Hadt` down to the one
remaining obligation is complete and consists of theorems that already exist:

```
Assembly.AdtResidual  (= Hadt, the hypothesis `globalCoverageA` binds)
  ⟵ HadtAttack.adtResidual_of_header        (the `asAdtField?` disjunct is redundant:
  │                                          the field view refines the header view)
  ⟵ GlobalCoverage.Hole15a                  (header fires ∧ composeHeader fires
  │                                          ⇒ composeAdt ∨ composeField)
  │     ⟵ Hole15aProof.hole15a_reduce        (both-folded case discharged by
  │                                          hole15a_bothFolded; residue is `Hunf`)
  ⟵ WallDispatch.hole15b_holds  ✅ PROVED    (header fires ⇒ composeHeader fires)
```

⇒ **`Hunf` is the whole of what is left of H2.**  Nothing else. -/
theorem hadt_of_hunf {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    (hD : D.WellFormed)
    (Hunf : ∀ {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
      (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
      (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
      (GenChain.asAdtHeader? w.1).isSome = true →
      (composeHeader hwa hwb c hr hf w rec).isSome = true →
      (¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
          (∃ T αs τs, b = Value.adt T αs τs))) →
      (composeField hD hwa hwb c hr hf w rec).isSome = true) :
    Assembly.AdtResidual D Δ Γ p hD := by
  refine HadtAttack.adtResidual_of_header hD ?_
  intro a b hwa hwb c hr hf w rec hhdr
  exact Hole15aProof.hole15a_reduce hD hwa hwb c hr hf w rec
    (Hunf hwa hwb c hr hf w rec) hhdr
    (hole15b_holds hwa hwb c hr hf w rec hhdr)

#print axioms hadt_of_hunf

/-! ## §8 — gate 3's two structural escapes do NOT cover the unfolded-endpoint
       case — and ⚰ **THE VERDICT THIS SECTION DREW FROM THAT IS RETRACTED**

⚰⚰ **OBITUARY — "gate 3 is the §78 measure wall, and it is load-bearing for
`Hunf`."**  That verdict stood in this section, was believed, and was
*load-bearing*: it set the whole lane's attack order (gate 3 first, gate 4
second) and it is why `Hunf` was reported as blocked on a measure.  **It is
false, and the machinery refuting it had been shipped in `Step/Fields.lean` the
entire time.**

* `GenChain.asAdtField?_split` takes `GenChain.ConsumesUnfold` — *"some element
  really applies `Subtype-Cons-Adt` or `Subtype-Adt-Struct`"* — and returns
  **exactly** the node split this section calls the wall.  Its own docstring
  says so: *"`GenChain.asAdtField?_split` is exactly the hypothesis
  `composeField`'s guard tests."*
* ⇒ the node-split disjunct is a **rule-shape** condition, not a measure
  condition.  Nothing about `comp₁`, `decl` or `mass` enters it.
* `UnfGate3.gate3_of_allBase` proves, for any all-`base` chain at a
  non-invariant polarity whose field view fires, that **either** some element
  consumes **or** the chain is `AllBaseUnfold` **or** both endpoints are folded;
  and `UnfGate3.gate3_guard_of_allBase` packages that as literally the
  proposition `composeField`'s `dite` tests.  Since `Hunf` hypothesises that the
  endpoints are *not* both folded, ⭐ **gate 3 is discharged there, not climbed.**

⚠ **What is NOT retracted: `wallChain_escapes_fail` below is still true, and
still worth having.**  Only the inference drawn from it was wrong.  It tests
arms 2 and 3 of the disjunction and finds them dead on `wallChain`; it never
tested arm 1, and arm 1 is precisely what `UnfGate3.gate3_of_allBase` says an
all-`base` chain with a `cons` endpoint has left.  ⚠ The gates were **not**
re-run on `wallChain` itself — its field premises are abstract leaves, so its
own gate 2 is undecided — so this is a correction to the *conclusion*, not a
claim about that chain.

⭐ The live ordering, replacing this section's: gate 3 is **closed** on the
all-`base` non-invariant fragment; the binding constraints on `Hunf` are **gate
2** (`GenChain.AllFieldable`, via `GenChain.asAdtField?_isSome_of_allFieldable`)
and **gate 4** (`SubtypeVT.mkAdtFields`).

⚠ **§9 below is stale in the same way** — the experiment it holds has since been
run, on the *stamped* chain `FieldCE.c'` rather than the unstamped `FieldCE.c`
that section names; see `UnfGate3.c'_gate3` and `UnfGate3.c_not_fresh`.

---

`composeField` has four gates; gate 3 is the `hsp` `dite`, and it is a
**three-way** disjunction:
```lean
(∃ l₁ x l₂, w.1.nodes = l₁ ++ x :: l₂ ∧ ∀ k …, (v.fs k …).nodes.Subperm (l₁ ++ l₂))
  ∨ w.1.AllBaseUnfold
  ∨ (w.1.AllDeclNonRaising ∧ w.1.HasConsBlock)
```
The supervisor asked, rightly, whether the two **structural escapes** already
cover the case `Hunf` is about — a chain with an unfolded endpoint — since a
disjunct one can discharge outright beats a wall one has to climb.

⛔ **They do not, and here is the witness rather than the argument.**
`HeaderReach.wallChain` is a length-3 chain `cons T n ⋯ → adt T ⋯` — so its left
endpoint is **unfolded**, exactly `Hunf`'s hypothesis — and:

* `AllBaseUnfold` **fails**, because its 2nd and 3rd elements are `Subtype-Adt`,
  and `SubtypeT.adtFields?` is documented `none` for `Subtype-Adt` ("folded on
  both sides and has none — there `Gen.fieldBlock` supplies a block instead",
  `Step/Fields.lean:105`);
* `HasConsBlock` **fails**, because `Gen.IsConsBlock` is `False` on every `base`
  (`SubtypeTCompose.lean:937`) and all three elements are `base`s.

⚠ And the failure is not delicate: `Gen.DeclNonRaising` on a `base` is *the same
test* as `Gen.IsBaseUnfold` (`:945` vs `:679`), so `AllDeclNonRaising` fails for
the same reason `AllBaseUnfold` does — the third disjunct is dead twice over.

⇒ **On a `cons ⋯ → adt ⋯ → adt ⋯` chain — the most ordinary unfolded-endpoint
shape there is — gate 3 reduces to the node-split condition alone.**  ⚰ The
sentence that used to follow — *"the §78 measure wall is therefore load-bearing
for `Hunf`, and the cheap route is closed"* — is **retracted**; see the obituary
at the head of this section.  Reducing to the node split is not reducing to a
measure: the node split is `GenChain.ConsumesUnfold`, and
`UnfGate3.gate3_guard_of_allBase` discharges it. -/
theorem wallChain_escapes_fail
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs υs τf : List Value}
    (s : Nat)
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs τs = τf)
    (hlen : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k])
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs[i])
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] τs[j]) :
    ¬ GenChain.AllBaseUnfold (HeaderReach.wallChain (D := D) (Δ := Δ) (Γ := Γ)
        s hn hft hlen hf hα hτ)
    ∧ ¬ GenChain.HasConsBlock (HeaderReach.wallChain (D := D) (Δ := Δ) (Γ := Γ)
        s hn hft hlen hf hα hτ) := by
  constructor
  · rintro ⟨-, h₂, -⟩
    exact absurd h₂ (by simp [Gen.IsBaseUnfold]; rfl)
  · rintro (h | h | h) <;> exact h.elim

#print axioms wallChain_escapes_fail

/-! ## §9 — ⭐ THE NAMED EXPERIMENT: **RUN.**  Gates 2 and 3 on a concrete,
       reachable, unfolded-endpoint chain — both fire

`Scratch/FieldCounterexample.lean` (`FieldCE`, already in scope here) supplies
the witness, and it is **not** an abstract-leaf chain.

⚰⚰ **OBITUARY — "the witness is `FieldCE.c`."**  This section used to name the
**unstamped** chain `FieldCE.c`, on these grounds: its right endpoint
`b = cons "T" 0 [] [L] [box L]` is unfolded, `FieldCE.c_reachable` gets
`Reachable` from `GenChain.Reachable.entry` rather than by assumption, and
`FieldCE.nodes_c : c.nodes = [uq, u₂, u₂]` is concrete so the node split has
content.  All three are true, and the choice was still **wrong**:

⛔ `Hunf` also binds `hf : c.Fresh`, and **`FieldCE.c` is not `Fresh`** —
`UnfGate3.c_not_fresh`, machine-checked.  `GenChain.Fresh` is
`c.stamps.Nodup`, and `FieldCE.uq` and `FieldCE.u₂` both carry the birth stamp
`0`, so `c.stamps = [0, 0, 0]`.  ⇒ nothing computed on `FieldCE.c` decides
anything about `Hunf`; the chain is outside its domain.  ⚠ This is RULE 59
landing on a *three-quarters-correct* witness: the hypothesis that was omitted
is the one that mattered.

⭐ **The in-domain twin is `FieldCE.c'`** — the same derivations under the
range-disjoint stamping the entry actually performs
(`FieldCE.cEntry_nodes_eq_c'`).  It is `Reachable` by `entry`
(`FieldCE.c'_reachable`), its stamps are `[0, 1, 2]` so
`UnfGate3.c'_fresh` holds, and its endpoints are `FieldCE.c`'s.

**The experiment, run on it:**
* `UnfGate3.c'_asAdtHeader?_isSome` — the header view fires, so `Hunf`'s
  antecedent really applies;
* ⭐ `UnfGate3.c'_asAdtField?_isSome` — **gate 2 fires**;
* ⭐⭐ `UnfGate3.c'_gate3` — **gate 3's node split holds**, for *every* field view
  the chain presents, with the consumed occurrence being the
  `Subtype-Adt-Struct` node of the second element.

⭐ And the general form: `UnfGate3.gate3_guard_of_allBase` discharges gate 3's
guard on any all-`base`, non-invariant, not-both-folded chain whose field view
fires, via `GenChain.asAdtField?_split`.  ⇒ **the node split is not a measure
condition**; see §8's obituary.

⚠ **Not retracted by any of this: `wallChain_escapes_fail` (§8) is still true**,
and the gates were **not** re-run on `HeaderReach.wallChain` — its field
premises are abstract leaves, so its own gate 2 stays undecided.  Nothing here
is a claim about that chain. -/

end WallDispatch
end BorrowCheck.BC
