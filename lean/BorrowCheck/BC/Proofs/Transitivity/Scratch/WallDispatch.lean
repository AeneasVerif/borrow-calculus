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

/-- **`composeHeader` declines only when one of its two views declines.**

    Stated and proved *structurally* — by `split` on `composeHeader`'s own three
    matches — rather than by reduction.  Reduction is not available here:
    `composeHeader`'s last branch destructures the `asAdtArg?` view and `subst`s
    five equations, and whnf of that term does not terminate in any feasible
    space (§2.1 of the report entry). -/
theorem composeHeader_isSome_of_views {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hh : (GenChain.asAdtHeader? w.1).isSome = true)
    (harg : ∀ hd ∈ GenChain.asAdtHeader? w.1,
      (GenChain.asAdtArg? hd.hdr).isSome = true) :
    (composeHeader hwa hwb c hr hf w rec).isSome = true := by
  unfold composeHeader
  split
  next hh' =>
    rw [hh'] at hh
    simp at hh
  next hd hh' =>
    split
    · rfl
    · split
      next hnone =>
        have h := harg hd (Option.mem_def.mpr hh')
        rw [hnone] at h
        simp at h
      next ar _ =>
        obtain ⟨T, αs, τs, αs', τs', hLp, hRp, ac⟩ := ar
        obtain ⟨hL⟩ := hLp
        obtain ⟨hR⟩ := hRp
        injection hL with hT hαs hτs
        subst hT
        subst hαs
        subst hτs
        injection hR with _ hαs' hτs'
        subst hαs'
        subst hτs'
        have eL : hL = rfl := proof_irrel hL rfl
        have eR : hR = rfl := proof_irrel hR rfl
        subst eL
        subst eR
        rfl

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

/-- **`composeHeader` succeeds on the wall chain**, from §2's structural lemma
    and the two `rfl`-checked views. -/
theorem composeHeader_cWEntry_isSome
    (rec : ComposeRec D Δ (cWEntry.comp₁, cWEntry.decl, cWEntry.mass)) :
    (composeHeader wf_a wf_m cWEntry cWEntry_reachable cWEntry_fresh wW
      rec).isSome = true :=
  composeHeader_isSome_of_views wf_a wf_m cWEntry cWEntry_reachable
    cWEntry_fresh wW rec cWEntry_asAdtHeader_isSome
    (fun hd hmem => by
      have h : GenChain.asAdtHeader? cWEntry = some hd := hmem
      rw [asAdtHeader_cWEntry] at h
      injection h with h'
      subst h'
      exact hdW_asAdtArg_isSome)

/-- **Arm 3 — `composeAdt` CLAIMS the wall chain.**  This is the answer to §64.6:
    `the_wall` is not a fallback entry. -/
theorem composeAdt_cWEntry_isSome
    (rec : ComposeRec D Δ (cWEntry.comp₁, cWEntry.decl, cWEntry.mass)) :
    (composeAdt wf_a wf_m cWEntry cWEntry_reachable cWEntry_fresh wW
      rec).isSome = true :=
  composeAdt_isSome_of_folded wf_a wf_m cWEntry cWEntry_reachable cWEntry_fresh
    wW rec endpoints_folded.1 endpoints_folded.2
    (composeHeader_cWEntry_isSome rec)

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

/-- **THE ANSWER.**  `the_wall`'s chain is claimed by **arm 3, `composeAdt`** —
    it never reaches `composeField`, and a fortiori never reaches
    `composeFuel`'s fallback. -/
theorem wall_claimed_by_composeAdt
    (rec : ComposeRec D Δ (cWEntry.comp₁, cWEntry.decl, cWEntry.mass)) :
    dispatchPrefix wf_D wf_a wf_m cWEntry cWEntry_reachable cWEntry_fresh rec
      = 3 := by
  obtain ⟨r, hr3⟩ := Option.isSome_iff_exists.mp (composeAdt_cWEntry_isSome rec)
  rw [dispatchPrefix_cWEntry rec]
  unfold dispatchArms
  rw [composeBox_cWEntry rec, composeTuple_cWEntry rec, hr3]

#print axioms wall_claimed_by_composeAdt
#print axioms composeAdt_cWEntry_isSome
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
    constructor cases. -/
theorem pairContract_invariant_none {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a m b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hg : SubtypeVT D Δ Γ .invariant a m)
    (hh : SubtypeVT D Δ Γ .invariant m b) :
    SubtypeVT.pairContract? hD hwa hg hh = none := by
  cases hg
  cases hh
  rfl

/-- …and therefore so does the element-level contraction on a pair of
    `invariant` `base` elements — the borrow mirror's own shape. -/
theorem genPairContract_invariant_base_none {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a m b : Value} (hg : SubtypeVT D Δ Γ .invariant a m)
    (hh : SubtypeVT D Δ Γ .invariant m b) :
    (Gen.base hg).pairContract? (Gen.base hh) = none := by
  cases hg
  cases hh
  unfold Gen.pairContract?
  split
  next => rfl
  next => rfl

/-- **`composeLoanCancel` cannot contract an invariant two-element chain**: with
    the contraction dead, `GenChain.asLoanCancel?` has only `Gen.pairStep?`
    left, and the borrow mirror is provably not a `pairStep?` (§63.3's `size`
    argument). -/
theorem asLoanCancel_invariant_base_pair {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a m b : Value} (hg : SubtypeVT D Δ Γ .invariant a m)
    (hh : SubtypeVT D Δ Γ .invariant m b)
    (hs : (Gen.base hg).pairStep? (Gen.base hh) = none) :
    GenChain.asLoanCancel?
      (GenChain.cons (Gen.base hg) (GenChain.single (Gen.base hh))) = none := by
  unfold GenChain.asLoanCancel?
  rw [hs, genPairContract_invariant_base_none hg hh]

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

#print axioms pairContract_invariant_none
#print axioms genPairContract_invariant_base_none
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

/-- **A borrow congruence on the left never contracts** — whatever follows
    it. -/
theorem pairContract_shrBorrow_left_none {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a m b : Value} {α β : Option Lifetime} {τ τ' : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hv : a = .shrBorrow α τ) (hv' : m = .shrBorrow β τ')
    (hle : LftGe Γ α β) (hss : SharedSubtype D Δ Γ τ τ')
    (hh : SubtypeT D Δ Γ m b) :
    SubtypeT.pairContract? hD hwa (SubtypeT.shrBorrow hv hv' hle hss) hh
      = none :=
  rfl

#print axioms pairContract_shrBorrow_left_none

end WallDispatch
end BorrowCheck.BC
