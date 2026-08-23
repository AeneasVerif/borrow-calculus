/-
  Scratch.Hole8 — HOLE 8 (`pairStep_isSome_of_introBlock`) worked out.

  Deliverables, machine-checked:

  * §1  The measure table of the end-read construction is verified, cell by
        cell, against the two SHIPPED view certificates
        (`Gen.asMutLoanSameLast?`, `Gen.asMutLoanBlk?`) and `Descends.add`.
  * §2  `pairStep_isSome_of_introBlock` as STATED (a `Gen.PairMoves`) is not
        merely hard — it is REFUTABLE: whenever the right element is a block,
        `Gen.PairMoves g h` is false.  So the pair-rewrite route is dead and the
        end-read route is forced.
  * §3  The end-read view, extended to read past a trailing block, on the
        covariant stranded-intro witness `cons g (single blk)`.  This is the
        certificate `GenChain.asMutLoanSame?` should return; it makes the hole
        DISAPPEAR (the witness fires an end read) instead of closing it.

  Provenance: [MC] machine-checked here; [SRC] read from cited source.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

namespace BorrowCheck.BC
namespace Hole8

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-! # §1 — the measure table, machine-checked

The end-read construction replaces

    c  = cons g (single blk)                       -- g intro, blk block
    c' = cons (base g_prem) (single content_blk)   -- premise of g, content of blk

and must discharge `Descends c'.measure c.measure`.

`Gen.asMutLoanSameLast?` (`Step/Loans.lean:2229`) already returns, for `g`, a
premise element `g_prem` with `Descends g_prem.measure g.measure` (the "base
g_prem vs g" column: comp₁ `≤`, comp₂ `le_refl`, comp₃ strict — read off
`Step/Loans.lean:2238-2247`).  `Gen.asMutLoanBlk?` (`:610`) returns, for `blk`,
a content element with `Descends content.measure blk.measure` (the "content_blk
vs blk" column: comp₁ `le_refl`, comp₂ strict, comp₃ `le_refl` — read off
`:628-635`).  The SUM row is exactly `Descends.add`. -/

/-- **§1 — the sum row, abstractly.**  Given the two column certificates, the
    chain-level obligation `Descends c'.measure c.measure` for the two-element
    construction is `Descends.add`, up to the `@[simp]` measure equations.  [MC]

    This is the whole content of the table: both columns are shipped view
    certificates, and this is the only new arithmetic. -/
theorem measure_table_sum {a τ' τ'' m b : Value}
    (g : Gen D Δ Γ p a m) (blk : Gen D Δ Γ p m b)
    (g_prem : Gen D Δ Γ p a τ') (content_blk : Gen D Δ Γ p τ' τ'')
    (hbase : Descends g_prem.measure g.measure)
    (hcontent : Descends content_blk.measure blk.measure) :
    Descends (GenChain.cons g_prem (GenChain.single content_blk)).measure
             (GenChain.cons g (GenChain.single blk)).measure := by
  simp only [GenChain.measure_cons, GenChain.measure_single]
  exact Descends.add hbase hcontent

/-! # §2 — the stated `Gen.PairMoves` route is REFUTABLE

`pairStep_isSome_of_introBlock` concludes `Gen.PairMoves g h` from, among
others, `hb : Gen.IsBlock h`.  But `Coverage.pairStep_none_of_blockR` /
`Coverage.pairContract_none_of_blockR` (`Scratch/BlockComparison.lean:540,562`) show that
BOTH halves of `Gen.PairMoves` are `none` whenever the right element is a block,
for ANY `g`.  So the conclusion contradicts the hypothesis: the theorem is false
on every inhabited instance of its premises. -/

/-- **§2 — a block on the right admits no local step, at any `g`.**  [MC]
    `Gen.PairMoves g h = (g.pairStep? h).isSome ∨ (g.pairContract? h).isSome`,
    and both disjuncts are `false`. -/
theorem not_pairMoves_of_blockR {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) (hb : Gen.IsBlock h) :
    ¬ Gen.PairMoves g h := by
  rintro (hs | hc)
  · rw [Coverage.pairStep_none_of_blockR g h hb] at hs; exact absurd hs (by simp)
  · rw [Coverage.pairContract_none_of_blockR g h hb] at hc; exact absurd hc (by simp)

/-- **§2 — `pairStep_isSome_of_introBlock` is contradictory, not open.**  [MC]

    A proof of the stated theorem, applied to any `(g, h)` with `h` a block,
    would yield `Gen.PairMoves g h`, which `not_pairMoves_of_blockR` refutes.
    The premises `Gen.IsIntro g ∧ Gen.IsBlock h` are jointly INHABITED — the
    field chains of `Coverage.fallthrough_reachable_fresh_stamped`
    (`Scratch/BlockAdjacency.lean:1541`) are `cons gh tl` with
    `Gen.IsMutLoanSameBase gh` (an introduction) and `tl.IsSingleBlock`
    (a block) — so the theorem is not vacuously true either.  Hence it is
    genuinely FALSE and cannot be proved without `sorry`/`axiom`. -/
theorem pairStep_isSome_of_introBlock_refuted {a m b : Value}
    (claim : ∀ {a m b : Value} (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b),
      Gen.IsIntro g → Gen.IsBlock h → Gen.PairMoves g h)
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hg : Gen.IsIntro g) (hb : Gen.IsBlock h) : False :=
  not_pairMoves_of_blockR g h hb (claim g h hg hb)

/-! # §3 — the extended end-read view, on the covariant stranded-intro witness

The forced route: keep the block IN the chain and let the end-read view read
PAST it.  On `c = cons g (single blk)` with `g` a covariant mutable-loan
introduction (`Gen.asMutLoanSameLast? = some …`) and `blk` a covariant
mutable-loan block (`Gen.asMutLoanBlk? = some …`), the extended view returns
exactly the payload `GenChain.asMutLoanSame?` returns — an introduction lifetime
`β`, a content type `τ'`, a builder `fn`, the endpoint equation `b = mutLoan β
τ'`, and the content chain `c' = cons g_prem (single content)` with `Descends
c'.measure c.measure` and `c'.nodes.Sublist c.nodes`.

The `Descends` is `§1`'s `measure_table_sum`, and the `fn` is a fresh
`Subtype-MutableLoan-Same` introduction at `β` — sound with NO lifetime side
condition (`SubtypeT.lean:132`).  Nothing is denoted and nothing is composed. -/

/-- **§3 — the end-read certificate the extended `GenChain.asMutLoanSame?` hands
    back on a covariant `[introduction, block]` pair.**  [MC]

    The inputs are precisely the two shipped view certificates, destructured:
    `(g_prem, hgm, hg_desc, hg_nodes)` is `g.asMutLoanSameLast?`'s payload and
    `(content, hbm, hbb, hb_desc, hb_nodes)` is `blk.asMutLoanBlk?`'s.  The
    output is the payload type of `GenChain.asMutLoanSame?` evaluated at
    `cons g (single blk)`. -/
noncomputable def endRead_cert_of_introBlock
    {a m b : Value}
    {α_g : Option Lifetime} {τg : Value}
    (g : Gen D Δ Γ .covariant a m)
    (g_prem : Gen D Δ Γ .covariant a τg)
    (hgm : m = .mutLoan α_g τg)
    (hg_desc : Descends g_prem.measure g.measure)
    (hg_nodes : g_prem.nodes.Sublist g.nodes)
    {α_b β : Option Lifetime} {τ τ' : Value}
    (blk : Gen D Δ Γ .covariant m b)
    (content : Gen D Δ Γ .covariant τ τ')
    (hbm : m = .mutLoan α_b τ) (hbb : b = .mutLoan β τ')
    (hb_desc : Descends content.measure blk.measure)
    (hb_nodes : content.nodes.Sublist blk.nodes) :
    ((β' : Option Lifetime) ×' (τ'' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .covariant x τ'' →
        SubtypeVT D Δ Γ .covariant x b) ×'
      PLift (b = .mutLoan β' τ'') ×'
      { c' : GenChain D Δ Γ .covariant a τ'' //
        Descends c'.measure (GenChain.cons g (GenChain.single blk)).measure ∧
        c'.nodes.Sublist (GenChain.cons g (GenChain.single blk)).nodes }) := by
  -- align the intro's content type with the block's inner source type.
  rw [hgm] at hbm
  injection hbm with _ hτ
  subst hτ
  refine ⟨β, τ', fun {x} hh =>
      (SubtypeVT.castEnds rfl hbb.symm
        (.covariant (.mutLoanSame rfl rfl hh.out_cov))).1,
    ⟨hbb⟩,
    GenChain.cons g_prem (GenChain.single content), ?_, ?_⟩
  · exact measure_table_sum g blk g_prem content hg_desc hb_desc
  · simp only [GenChain.nodes]
    exact append_sublist_append hg_nodes hb_nodes

/-! ## §3 — restated `NoStrandedIntro`, and why the hole DISAPPEARS

`GenChain.NoStrandedIntro`'s `cons` clause currently is

    Gen.IsIntro g → t.headIsIntro ∨ GenChain.headMoves g t

and `pairStep_isSome_of_introBlock` was the only way to supply the second
disjunct when `t`'s head is a block — which §2 shows is impossible.  The repair
is to add the disjunct the end-read view actually delivers: *`cons g t` fires an
end read*.  Concretely the `cons` clause becomes

    Gen.IsIntro g →
      t.headIsIntro
      ∨ GenChain.headMoves g t
      ∨ (GenChain.cons g t).asMutLoanSame?.isSome = true
      ∨ (GenChain.cons g t).asShrLoanRight?.isSome  = true

once `GenChain.asMutLoanSame?`/`asShrLoanRight?` are extended by the trailing-
block arm whose covariant certificate is `endRead_cert_of_introBlock`.  On the
fall-through witness `cons g (single blk)` the third disjunct holds by that
lemma, so the clause is satisfied WITHOUT any `PairMoves`, and `HOLE 8`
disappears rather than closing.

In `GenChain.viewFires`'s introduction case (`GlobalCoverage.lean:1433`) this
third disjunct feeds `ViewFires` directly through the (now extended) end-read
`isSome`, exactly as `t.headIsIntro` already does via `endRead_cons`. -/

/-! ## §3 — end-to-end from the shipped views

The wrapper below takes only the two view `isSome` facts and projects the
certificates out of `Gen.asMutLoanSameLast?` and `Gen.asMutLoanBlk?` themselves,
confirming that the two columns of §1's table are exactly what the SHIPPED views
deliver. -/

/-- **§3 — the extended end-read fires on any covariant `[intro, block]`
    pair.**  [MC]  Derived purely from `g.asMutLoanSameLast?.isSome` and
    `blk.asMutLoanBlk?.isSome`. -/
noncomputable def endRead_of_views
    {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) (blk : Gen D Δ Γ .covariant m b)
    (hg : g.asMutLoanSameLast?.isSome = true)
    (hbk : blk.asMutLoanBlk?.isSome = true) :
    ((β' : Option Lifetime) ×' (τ'' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .covariant x τ'' →
        SubtypeVT D Δ Γ .covariant x b) ×'
      PLift (b = .mutLoan β' τ'') ×'
      { c' : GenChain D Δ Γ .covariant a τ'' //
        Descends c'.measure (GenChain.cons g (GenChain.single blk)).measure ∧
        c'.nodes.Sublist (GenChain.cons g (GenChain.single blk)).nodes }) := by
  cases hgv : g.asMutLoanSameLast? with
  | none => rw [hgv] at hg; exact absurd hg (by simp)
  | some wg =>
    cases hbv : blk.asMutLoanBlk? with
    | none => rw [hbv] at hbk; exact absurd hbk (by simp)
    | some wb =>
      obtain ⟨_α_g, _τg, _fn_g, hgm, g_prem, hg_desc, hg_nodes⟩ := wg
      obtain ⟨_α_b, _τ, _β, _τ', hbm, hbb, _hlc, content, hb_desc, hb_nodes⟩ := wb
      exact endRead_cert_of_introBlock g g_prem hgm.down hg_desc hg_nodes
        blk content hbm.down hbb.down hb_desc hb_nodes

/-! # §4 — the fall-through witness is defeated (mutable-loan-block case)

The field chains of `Coverage.fallthrough_reachable_fresh_stamped`
(`Scratch/BlockAdjacency.lean:1541`) are `cons gh (single blk)` with
`Gen.IsMutLoanSameBase gh` (a covariant `mutLoanSame` introduction) and the tail
a single block.  Two bridges turn those profiles into the `isSome` facts
`endRead_of_views` consumes; the extended end-read view then fires ON the
witness, so it is COVERED and no longer a counterexample.

⚠ **Scope caveat, reported honestly.**  `endRead_of_views` reads the trailing
block through `Gen.asMutLoanBlk?`, which fires only when the block's DECLARED
type is literally `.mutLoan` (`Gen.IsMutLoanBlock`, `BlockComparison.lean:600`).
The theorem's stated tail profile is the weaker `IsSingleBlock` (any `subst`).
For the concrete `loanDecl` witness (§23, field `.mutLoan (some a) (tuple [])`)
the block IS a mutable-loan block, so it is defeated.  The route-2 block noted in
`StrandedWitness.lean:112` — `σ = .var` substituted to a loan — is a genuine
`IsSingleBlock` that is NOT an `IsMutLoanBlock`; `asMutLoanBlk?` returns `none`
on it, so this end-read extension does not cover it.  See the report. -/

/-- **§4 bridge — a `mutLoanSame` base is read by the intro view.**  [MC] -/
theorem asMutLoanSameLast?_isSome_of_isMutLoanSameBase {a b : Value}
    (g : Gen D Δ Γ p a b) (hg : Gen.IsMutLoanSameBase g) :
    g.asMutLoanSameLast?.isSome = true := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | flip _ => exact absurd hg id
  | both _ _ => exact absurd hg id
  | base h =>
    cases h with
    | contravariant _ => exact absurd hg id
    | invariant _ _ => exact absurd hg id
    | covariant h₀ =>
      cases h₀ with
      | mutLoanSame hv hv' hin =>
          exact Gen.asMutLoanSameLast?_isSome_mutLoanSame hv hv' hin
      | refl _ => exact absurd hg id
      | box _ _ _ => exact absurd hg id
      | tuple _ _ _ _ => exact absurd hg id
      | mutLoan _ _ _ _ => exact absurd hg id
      | shrLoan _ _ _ _ => exact absurd hg id
      | mutBorrow _ _ _ _ _ => exact absurd hg id
      | shrBorrow _ _ _ _ => exact absurd hg id
      | adt _ _ _ _ _ _ => exact absurd hg id
      | cons _ _ _ _ _ => exact absurd hg id
      | consAdt _ _ _ _ _ _ _ _ => exact absurd hg id
      | adtStruct _ _ _ _ _ _ _ _ => exact absurd hg id
      | shrLoanRight _ _ _ => exact absurd hg id
      | mutLoanDeadLeft _ _ _ _ => exact absurd hg id
      | shrLoanDeadLeft _ _ _ _ => exact absurd hg id
      | mutLoanRight _ _ _ _ => exact absurd hg id
      | bot _ _ _ _ => exact absurd hg id
      | mutBorrowDeadRight _ _ _ _ _ => exact absurd hg id
      | shrBorrowDeadRight _ _ _ _ => exact absurd hg id

/-- **§4 bridge — a mutable-loan block is read by the block view.**  [MC] -/
theorem asMutLoanBlk?_isSome_of_isMutLoanBlock {a b : Value}
    (g : Gen D Δ Γ p a b) (hg : Gen.IsMutLoanBlock g) :
    g.asMutLoanBlk?.isSome = true := by
  cases g with
  | base _ => exact absurd hg id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | flip _ => exact absurd hg id
  | both _ _ => exact absurd hg id
  | subst _ σ _ _ _ _ _ _ _ _ _ _ _ =>
    cases σ with
    | mutLoan _ _ => rfl
    | box _ => exact absurd hg id
    | tuple _ => exact absurd hg id
    | shrLoan _ _ => exact absurd hg id
    | mutBorrow _ _ _ => exact absurd hg id
    | shrBorrow _ _ => exact absurd hg id
    | adt _ _ _ => exact absurd hg id
    | cons _ _ _ _ _ => exact absurd hg id
    | var _ => exact absurd hg id
    | lit _ => exact absurd hg id
    | bot _ => exact absurd hg id

/-- **§4 — the fall-through witness field chain fires the extended end read.**
    [MC]  Any field chain of the shape the fall-through witness produces —
    `cons gh (single blk)`, `gh` a covariant `mutLoanSame` introduction, `blk` a
    mutable-loan block — is COVERED by the extended `GenChain.asMutLoanSame?`.
    So, once that arm is wired in, the witness stops being a counterexample. -/
noncomputable def witness_field_endRead
    {a m b : Value}
    (gh : Gen D Δ Γ .covariant a m) (blk : Gen D Δ Γ .covariant m b)
    (hgh : Gen.IsMutLoanSameBase gh) (hblk : Gen.IsMutLoanBlock blk) :
    ((β' : Option Lifetime) ×' (τ'' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .covariant x τ'' →
        SubtypeVT D Δ Γ .covariant x b) ×'
      PLift (b = .mutLoan β' τ'') ×'
      { c' : GenChain D Δ Γ .covariant a τ'' //
        Descends c'.measure (GenChain.cons gh (GenChain.single blk)).measure ∧
        c'.nodes.Sublist (GenChain.cons gh (GenChain.single blk)).nodes }) :=
  endRead_of_views gh blk
    (asMutLoanSameLast?_isSome_of_isMutLoanSameBase gh hgh)
    (asMutLoanBlk?_isSome_of_isMutLoanBlock blk hblk)

/-! # §5 — ⚠⚠ `Assembly.IntroResidual` is FALSE against the SHIPPED end read

`Assembly.lean`'s residual D is

    IntroResidual : ∀ t, t.headIsIntro →
      t.asMutLoanSame?.isSome = true ∨ t.asShrLoanRight?.isSome = true

stated against the SHIPPED `GenChain.asMutLoanSame?`/`asShrLoanRight?`, which
read only the chain's LAST element.  On the stranded-intro shape
`t = cons g (single blk)` — `g` an introduction, `blk` a block — `t.headIsIntro`
holds (`headIsIntro` reads the FIRST element) but both end reads decline (`blk`
is last and is not an introduction).  So `IntroResidual` is refutable, and
`viewFiresA` cannot consume it via `hole13` as written: the residual is only true
once `asMutLoanSame?` is EXTENDED to read past a trailing block — i.e. once §3's
`endRead_cert_of_introBlock` is folded into it.  This is the assembly-level
manifestation of HOLE 8, and it is `bc-hole12`'s residual D that must move to the
extended view. -/

/-- A block is invisible to BOTH shipped element-level end reads.  [MC] -/
theorem introLast?_none_of_isBlock {a b : Value}
    (g : Gen D Δ Γ p a b) (hg : Gen.IsBlock g) :
    g.asMutLoanSameLast? = none ∧ g.asShrLoanRightLast? = none := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact ⟨rfl, rfl⟩
  | base _ => exact absurd hg id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | flip _ => exact absurd hg id
  | both _ _ => exact absurd hg id

/-- **§5 — the stranded shape refutes `IntroResidual`'s body.**  [MC]
    `t = cons g (single blk)` has `t.headIsIntro` yet neither shipped end read
    fires.

    ⚠⚠ **NARROWED BY `lanefg2`'s R1 FOLD.**  The fold added the trailing-block
    arm `GenChain.endReadArm?` to `GenChain.asMutLoanSame?`, which is *exactly*
    the extension this section asked for.  So the mutable-loan half of the
    refutation no longer holds for an arbitrary `Gen.IsBlock blk`: when `blk` is
    a **mutable-loan** block (`Gen.asMutLoanBlk?` fires on it), the end read now
    *does* fire and the shape is covered.  The refutation therefore now carries
    the extra hypothesis `hnb` — it survives only over a block that is **not** a
    mutable-loan block (a box, tuple, borrow or shared-loan `subst`).
    ⇒ The     open half of residual D is now the **shared-loan mirror** `asShrLoanRight?`,
    which R1 did not fold.

    ⭐⭐ **UPDATE — the shared mirror HAS now been folded** (`lanefg3`,
    `GenChain.shrEndReadArm?`), on the strength of
    `BlockAdjacency.shrIntroBlock_reaches_fallthrough`.  So `hnsb` joins `hnb`:
    the refutation now survives only over a block that is **neither** a
    mutable-loan **nor** a shared-loan block — a box, tuple or borrow `subst`.
    ⇒ The two folds together have shrunk residual D's counterexample space to the
    non-loan blocks; they have not emptied it. -/
theorem introResidual_body_false_on_stranded {a m b : Value}
    (g : Gen D Δ Γ p a m) (blk : Gen D Δ Γ p m b)
    (hg : Gen.IsIntro g) (hblk : Gen.IsBlock blk)
    (hnb : blk.asMutLoanBlk? = none) (hnsb : blk.asShrLoanBlk? = none) :
    (GenChain.cons g (GenChain.single blk)).headIsIntro ∧
    (GenChain.cons g (GenChain.single blk)).asMutLoanSame?.isSome = false ∧
    (GenChain.cons g (GenChain.single blk)).asShrLoanRight?.isSome = false := by
  obtain ⟨hm, hs⟩ := introLast?_none_of_isBlock blk hblk
  refine ⟨hg, ?_, ?_⟩
  · simp only [GenChain.asMutLoanSame?_cons_single_eq_none g blk hm
      (GenChain.endReadArm?_eq_none_of_blk g blk hnb), Option.isSome_none]
  · first
      | simp only [GenChain.asShrLoanRight?_cons_single_eq_none g blk hs
          (GenChain.shrEndReadArm?_eq_none_of_blk g blk hnsb), Option.isSome_none]
      | simp only [GenChain.asShrLoanRight?, hs, Option.isSome_none]

/-- **§5 — therefore `IntroResidual` (shipped views) is contradictory** on any
    inhabited stranded shape.  [MC]  The fall-through witness supplies such a
    `(g, blk)`, so residual D is genuinely FALSE until the end read is extended
    per §3.

    ⚠⚠ See the note on `introResidual_body_false_on_stranded`: after R1 this
    holds only for a **non-mutable-loan** block. -/
theorem introResidual_refuted {a m b : Value}
    (claim : ∀ {m b : Value} (t : GenChain D Δ Γ p m b),
      t.headIsIntro →
      t.asMutLoanSame?.isSome = true ∨ t.asShrLoanRight?.isSome = true)
    (g : Gen D Δ Γ p a m) (blk : Gen D Δ Γ p m b)
    (hg : Gen.IsIntro g) (hblk : Gen.IsBlock blk)
    (hnb : blk.asMutLoanBlk? = none) (hnsb : blk.asShrLoanBlk? = none) : False := by
  obtain ⟨hhead, hms, hsr⟩ :=
    introResidual_body_false_on_stranded g blk hg hblk hnb hnsb
  rcases claim (GenChain.cons g (GenChain.single blk)) hhead with h | h
  · rw [hms] at h; exact absurd h (by simp)
  · rw [hsr] at h; exact absurd h (by simp)

#print axioms measure_table_sum
#print axioms not_pairMoves_of_blockR
#print axioms pairStep_isSome_of_introBlock_refuted
#print axioms endRead_cert_of_introBlock
#print axioms endRead_of_views
#print axioms asMutLoanSameLast?_isSome_of_isMutLoanSameBase
#print axioms asMutLoanBlk?_isSome_of_isMutLoanBlock
#print axioms witness_field_endRead
#print axioms introLast?_none_of_isBlock
#print axioms introResidual_body_false_on_stranded
#print axioms introResidual_refuted

end Hole8
end BorrowCheck.BC
