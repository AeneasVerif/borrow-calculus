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

  Additive.  ⛔ **STALE AS OF THE PROMOTION — this module IS now in the shipped `BC`
  closure** (`lake build BC`, via `BC/Proofs/Transitivity.lean` →
  `Scratch/Assembly.lean`).  It stays under `Scratch/` and stays registered in
  `Scratch.lean`, so it is now checked by **both** targets; but it is no longer
  "outside the construction", and a change here can redden `lake build BC`.

   No `sorry`, no `axiom`, no `native_decide`.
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

/-! ### ⛔ RETIRED — `asMutLoanSameEnd?_isSome_of_asMutLoanSame?` (the ROUND-13 producer widening)

It said: wherever the shipped `GenChain.asMutLoanSame?` answers `some`, so does
`asMutLoanSameEnd?`.  Its **purpose** was to feed a repointed `ViewFires` disjunct 9
(`asMutLoanSame?.isSome` → `asMutLoanSameEnd?.isSome`), so that the producers
`viewFires_single` / `uniform_cons` kept working across the repoint.

⭐ **R5 removed that purpose and R1 removed its proof.**  R1 folded the trailing-block end read
into `GenChain.asMutLoanSame?` itself (`Step/Loans.lean`, `GenChain.endReadArm?`), so
disjunct 9 already fires on the stranded-intro shape and **there is no repoint** — the separate
`asMutLoanSameEnd?` is dead (report §90).  The proof below relied on the OLD `cons`-`none`
branch being unconditionally `none`:

```lean
| _, _, .cons g t, h => by
    have ht : (GenChain.asMutLoanSame? t).isSome = true := by
      cases hc : GenChain.asMutLoanSame? t with
      | none => simp only [GenChain.asMutLoanSame?, hc] at h; exact absurd h (by simp)  -- ⛔
      | some _ => rfl
    …
```
⛔ That `absurd` is exactly the R6 pattern: after the fold, `t.asMutLoanSame? = none` no longer
makes `(cons g t).asMutLoanSame?.isSome = true` contradictory — the arm may have fired instead.

⚠ **Correction (`lanefg3`, ROUND 21).**  An earlier version of this note claimed the lemma could not
be re-proved "without converses of `Hole8.asMutLoanSameLast?_isSome_of_isMutLoanSameBase` /
`asMutLoanBlk?_isSome_of_isMutLoanBlock` that do not exist".  **That was wrong**, and it was checked
rather than assumed only after `lanerepair` published a repair route.  `GenChain.asMutLoanSameEnd?`'s
own `cons`-`none` branch (`SubtypeTCompose.lean:2619-2625`) guards on **precisely the same two
element views** as `GenChain.endReadArm?` — `g.asMutLoanSameLast?` and `blk.asMutLoanBlk?` — so the
firing transfers directly, with no `Is*` bridge in either direction.  The repair is:
split the clause into `.cons g (.single blk)` / `.cons g (.cons g' t)` (RULE 66); in the `single`
arm the hypothesis yields `(GenChain.endReadArm? g blk).isSome`, hence both element views are `some`,
hence `asMutLoanSameEnd?`'s arm fires — the inner half of `asMutLoanSameEnd?_isSome_intro_block`
above is reusable verbatim from its `hgs`/`hbs` onwards.

⭐ **It is retired anyway, and the two reasons that actually carry the decision are unchanged:**
(1) it has **no consumer anywhere in the tree** (recursive grep), and (2) **R5 removed its purpose** —
there is no `ViewFires` disjunct-9 repoint, because R1 made disjunct 9 fire directly, so the whole
`asMutLoanSameEnd?` family it feeds is dead code (report §90).  Repairing it would be maintaining a
dead path.  ⚠ This is a superseded *helper*, not a gap witness, so **RULE 68 does not apply**: nothing
here was falsified by design and no coverage fact is being weakened.

⚠ **`Scratch/EndElimServe.lean:54`** `asMutLoanSame?_isSome_imp_asMutLoanSameEnd?_isSome` (`laneb3`'s)
is the SAME lemma with the SAME proof at `:60`/`:64`.  If that one has live consumers, the repair
recipe two paragraphs above applies to it verbatim. -/

section Audit
#print axioms BorrowCheck.BC.GenChain.asMutLoanSameEnd?
#print axioms EndReadServe.asMutLoanSameEnd?_isSome_intro_block
#print axioms EndReadServe.asMutLoanSameEnd?_isSome_cons
#print axioms EndReadServe.asMutLoanSameEnd?_isSome_of_endReadFiresMLB
end Audit

/-! ## ⭐⭐ THE SHARED-LOAN MIRROR OF THE GAP R1 CLOSED — a guard-level witness

R1 folded the trailing-block end read into `GenChain.asMutLoanSame?` only, i.e. into the **mutable**
half.  The question this section answers, at the guards rather than by argument, is whether
`GenChain.asShrLoanRight?` needs the same arm.

The witness is `Scratch/LoanGap.cH` with `.mutLoan` replaced by `.shrLoan` throughout — the shape
`[Subtype-SharedLoan-Right introduction, shared-loan comparison block]`.  On the *mutable* side that
shape is now **served** (`LoanGap.cH`'s `asMutLoanSame? = none` became false, report §92.3); the
`example`s below show its shared twin is still **declined**, while both element views that a shared
end-read arm would guard on already fire.

⚠ Per report §111 a one-element chain is never dispatched (`dropRefls` returns `.inl` on `.single`
unconditionally, so `composeFuel` answers it by `denote`), which is why this witness has two
elements. -/

namespace ShrGapWitness

def D₀ : DeclCtx := ⟨fun _ => none⟩
abbrev Δ₀ : TyVarCtx := TyVarCtx.empty
abbrev Γ₀ : LftCtx := LftCtx.empty

/-- `u := i32`, `uS := &^∅ i32`. -/
def u : Value := .lit .i32
def uS : Value := .shrLoan none u

/-- `Subtype-SharedLoan-Right` : `i32 ≤ &^∅ i32` — a shared-loan **introduction**.
    The exact mirror of `LoanGap.gIntro`'s `Subtype-MutableLoan-Same`. -/
def sIntro : SubtypeT D₀ Δ₀ Γ₀ u uS := .shrLoanRight rfl rfl (.refl rfl)

/-- `Subtype-SharedLoan` : `&^∅ i32 ≤ &^∅ i32` — a loan-to-loan **comparison**, i.e. a block.
    The exact mirror of `LoanGap.gCong`'s `Subtype-MutableLoan`. -/
def sCong : SubtypeT D₀ Δ₀ Γ₀ uS uS := .shrLoan rfl rfl (.deadLe .empty) (.refl rfl)

/-- **The shared mirror of `LoanGap.cH`**: `i32 ≤ &^∅ i32 ≤ &^∅ i32`. -/
def cS : GenChain D₀ Δ₀ Γ₀ .covariant u uS :=
  .cons (.base (.covariant sIntro)) (.single (.base (.covariant sCong)))

/-! ### Both guards a shared end-read arm would read ALREADY FIRE -/

/-- The head **is** a shared-loan introduction. -/
example : ((Gen.base (D := D₀) (Δ := Δ₀) (Γ := Γ₀)
    (.covariant sIntro)).asShrLoanRightLast?).isSome = true := rfl

/-- The trailing element **is** a shared-loan block — `Gen.asShrLoanBlk?` already exists
    (`Step/Loans.lean:964`), the exact mirror of `Gen.asMutLoanBlk?` (`:610`). -/
example : ((Gen.base (D := D₀) (Δ := Δ₀) (Γ := Γ₀)
    (.covariant sCong)).asShrLoanBlk?).isSome = true := rfl

/-- …and the trailing element is **not** itself an introduction, which is why the shipped
    last-element read declines. -/
example : (Gen.base (D := D₀) (Δ := Δ₀) (Γ := Γ₀)
    (.covariant sCong)).asShrLoanRightLast? = none := rfl

/-! ### ⛔ …AND THE CHAIN VIEW STILL DECLINES -/

/-! ### ⭐ …AND AS OF THE SHARED FOLD, THE CHAIN VIEW NOW FIRES

⚠ **Restated, not patched (RULE 68).**  This read `GenChain.asShrLoanRight? cS = none := rfl` and was
the control case showing the shared view declined where its mutable twin had been folded.  The shared
end-read arm now serves exactly this shape, so the decline is **falsified by design** — the mirror of
what R1 did to `LoanGap.cH`.

⚠ **But note what this witness does and does not show.**  `cS`'s trailing element is a **`.base`**
loan-to-loan comparison, and `cS_asLoanCancelBlk_isSome` below proves `cS` was **already served** by
the §62 loan-cancel scan (`ViewFires` disjunct 14).  So `cS` firing is a *redundancy* gain, **not** a
gap closure.  The genuine gap is `BlockAdjacency`'s witness, whose trailing element is a **`.subst`**
block — which `SubtypeT.pairRewrite?` cannot reach, because it commutes *rules* and a `subst` is not
a rule.  Report §126/§133. -/

/-- ⭐⭐ **The shared fold's payoff on this witness.** -/
theorem cS_asShrLoanRight_isSome : (GenChain.asShrLoanRight? cS).isSome = true :=
  GenChain.asShrLoanRight?_cons_single_isSome_of_arm _ _
    (GenChain.shrEndReadArm?_isSome _ _ rfl rfl)

/-- The neighbouring views still decline — the fold is narrow. -/
example : GenChain.asMutLoanSame? cS = none := rfl
example : GenChain.asShrLoan? cS = none := rfl
example : GenChain.asShrLoanDeadLeft? cS = none := rfl

/-! ### The witness satisfies the side conditions (RULE 59) -/

theorem cS_normal : cS.Normal := ⟨rfl, rfl⟩
theorem cS_noRefl : cS.NoRefl := ⟨rfl, rfl⟩

/-- Reachable by `Reachable.entry` — this IS the chain `Subtype.trans_of_compose` builds
    from `h₀ : i32 ≤ &^∅ i32` and `h₁ : &^∅ i32 ≤ &^∅ i32`. -/
theorem cS_reachable : cS.Reachable :=
  GenChain.Reachable.entry (.covariant sIntro) (.covariant sCong)

/-- Neither derivation holds an ADT-unfolding node, so INV-F is vacuous. -/
theorem cS_fresh : cS.Fresh := by
  simp [GenChain.Fresh, GenChain.stamps, GenChain.nodes, Gen.nodes,
    SubtypeVT.nodes, DerivSkel.stamps, SubtypeVT.skel, SubtypeT.skel,
    DerivSkel.nodes, SubTag.isUnfold, cS, sIntro, sCong]

/-- ⭐⭐ **…and it REACHES THE DISPATCH.**  Report §111: `composeFuel` answers any chain that
    normalises to a *single* element by `denote`, without consulting a single arm, so a witness is
    worthless unless normalisation leaves it with two elements.  It does — `normaliseFullFlip`
    returns `.inr` on `cS` itself, by `rfl`.  (This is the conjunct §112 flagged as the one nobody
    lists; `BlockAdjacency.introBlock_reaches_fallthrough` is the only other witness that carries
    it.) -/
theorem cS_reaches_dispatch :
    ∃ h, GenChain.normaliseFullFlip (cS.decl + 1) cS (Nat.lt_succ_self _) = .inr ⟨cS, h⟩ :=
  ⟨_, rfl⟩

/-! ### ⛔⛔ THE DECIDING PROBE — is `cS` served by the §62 loan-cancel SCAN instead?

`LoanGap.cH_asLoanCancel_isSome` proves the **mutable** twin of this shape IS served by
`GenChain.asLoanCancel?`, via the *commuting conversion* `SubtypeT.pairRewrite?_isSome_introLoan`
(`Step/Loans.lean:3494`) — an introduction commuted one place right past a comparison.  So the
mutable `[intro, block]` shape had **two** readers even before R1.

⚠ If the scan fires on `cS` too, then `cS` is **served**, the end-read asymmetry is harmless, and
there is no gap here — the supervisor's category (c), "folded into another arm under a different
name".  These probes decide it, at the guards. -/

example : (SubtypeT.pairRewrite? sIntro sCong).isSome = true := rfl

example : (Gen.pairStep? (Gen.base (D := D₀) (Δ := Δ₀) (Γ := Γ₀) (.covariant sIntro))
    (Gen.base (.covariant sCong))).isSome = true := rfl

theorem cS_asLoanCancel_isSome : (GenChain.asLoanCancel? cS).isSome = true :=
  GenChain.asLoanCancel?_isSome_of_pairStep_single _ _
    (Gen.pairStep?_isSome_of_rewrite _ _
      (Gen.pairRewriteStep?_isSome_base _ _
        (SubtypeVT.pairRewrite?_isSome_covariant _ _ rfl)))

/-- ⭐⭐ **…so `cS` IS SERVED, and the shared-side "gap" is not a coverage hole.**
    `GenChain.asLoanCancelBlk?` is `ViewFires`' **14th** disjunct, so this also discharges
    `cS.ViewFires` — the shared trailing-block shape needs no new arm and no new residual. -/
theorem cS_asLoanCancelBlk_isSome :
    (GenChain.asLoanCancelBlk? cS).isSome = true :=
  GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel? _ cS_asLoanCancel_isSome


/-! ### ⭐⭐ THE REACHABILITY PRECONDITION — a well-formed declaration with a SHARED-loan field

`BlockAdjacency.block_intro_adjacency_reachable` is the only route to `Reachable` for a
`[intro, block]` chain (such a chain has `decl > 0`, so it is **not** an entry chain and
`Reachable.entry` gives nothing).  Its concrete instantiation runs through
`Coverage.loanDecl`, whose single constructor field is `.mutLoan (some ⟨"a"⟩) (.tuple [])` —
**mutable**.  A reachable *shared* witness needs the declaration below.

⭐ The step that could genuinely have failed is `WfVarianceCond`: `loanDecl`'s proof uses
`WfVariance.mutLoan`, and shared loans need not admit the same lifetime-variance condition.  They do —
`WfVariance.shrLoanRegular` (`BC/DeclWellFormed.lean:157`) is the exact mirror of `WfVariance.mutLoan`
(`:149`), same lifetime index, same `p.reverse ≤ variance` premise, at `shared = false`. -/

def shrLoanDecl : TypeDecl where
  lifetimes := [⟨⟨"a"⟩, .invariant⟩]
  typeVars := []
  constructors := [⟨[.shrLoan (some ⟨"a"⟩) (.tuple [])]⟩]
  move := none
  forget := none
  «end» := []
  lifetimeConstraints := ∅

def shrLoanCtx : DeclCtx := ⟨fun T => if T = "T" then some shrLoanDecl else none⟩

theorem shrLoanDecl_consistent : shrLoanDecl.Consistent := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_1 =>
      intro C hC τ hτ
      simp only [shrLoanDecl, List.mem_singleton] at hC
      subst hC
      simp only [List.mem_singleton] at hτ
      subst hτ
      simp [shrLoanDecl, Value.allLifetimes, Value.typeVars,
        TypeDecl.boundLifetimes, TypeDecl.boundTypeVars]
  case refine_2 =>
      intro C hC τ hτ
      simp only [shrLoanDecl, List.mem_singleton] at hC
      subst hC
      simp only [List.mem_singleton] at hτ
      subst hτ
      simp [Value.noEmptyLifetime]
  case refine_3 => intro c hc; exact absurd hc (by simp [shrLoanDecl])
  case refine_4 => simp [shrLoanDecl]
  case refine_5 => simp [shrLoanDecl]
  case refine_6 => intro C hC; simp [shrLoanDecl] at hC
  case refine_7 => intro C hC; simp [shrLoanDecl] at hC
  case refine_8 => simp [shrLoanDecl]

theorem shrLoanDecl_ctors : shrLoanDecl.WellFormedCtors shrLoanCtx := by
  intro C hC i hi
  simp only [shrLoanDecl, List.mem_singleton] at hC
  subst hC
  have h0 : i = 0 := by simp only [List.length_singleton] at hi; omega
  subst h0
  simp [shrLoanDecl, Value.WellFormed]

/-- ⭐ **The mirror step.**  `WfVariance.shrLoanRegular` in place of `WfVariance.mutLoan`. -/
theorem shrLoanDecl_variance : shrLoanDecl.WfVarianceCond shrLoanCtx := by
  intro C hC τ hτ
  simp only [shrLoanDecl, List.mem_singleton] at hC
  subst hC
  simp only [List.mem_singleton] at hτ
  subst hτ
  exact WfVariance.shrLoanRegular (i := 0) (by simp [shrLoanDecl]) rfl rfl
    (by simp [shrLoanDecl, LE.le, Variance.Le])
    (WfVariance.tuple rfl (fun i hi => absurd hi (by simp)))

theorem shrLoanDecl_lft : shrLoanDecl.WfLftConstraints shrLoanCtx := by
  intro C hC τ hτ
  simp only [shrLoanDecl, List.mem_singleton] at hC
  subst hC
  simp only [List.mem_singleton] at hτ
  subst hτ
  simp only [WfEndable, WfEndables]

/-- ⭐⭐ **A well-formed declaration carrying a SHARED-loan constructor field** — the exact
    analogue of `Coverage.loanDecl_wf`, and the missing precondition for a reachable shared
    `[intro, block]` witness. -/
theorem shrLoanDecl_wf : shrLoanDecl.WellFormed shrLoanCtx :=
  ⟨shrLoanDecl_consistent, shrLoanDecl_ctors, shrLoanDecl_variance,
    (by intro C hC; simp [shrLoanDecl] at hC),
    ⟨by intro C hC; simp [shrLoanDecl] at hC,
      by intro C hC; simp [shrLoanDecl] at hC⟩,
    shrLoanDecl_lft⟩

theorem shrLoanCtx_wf : shrLoanCtx.WellFormed := by
  intro T hT
  simp only [DeclCtx.lookup, shrLoanCtx]
  split
  case isTrue => exact shrLoanDecl_wf
  case isFalse h =>
      exact absurd hT (by simp [DeclCtx.Mem, shrLoanCtx, h])

end ShrGapWitness

end EndReadServe
end BorrowCheck.BC
