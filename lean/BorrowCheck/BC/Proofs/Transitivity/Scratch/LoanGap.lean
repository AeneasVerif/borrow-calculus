/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.LoanGap —
  **a scratch experiment, not part of the construction.**

  §61.3 of `reports/report-nodes-gate-agent.md`.

  `Scratch/FieldCounterexample.lean` and `Scratch/FieldBlockWall.lean` measure
  the *field* case's measure obligation.  This module measures something else
  entirely: the **coverage** of `composeFuel`'s dispatch.

  Until now the residue in `composeFuel`'s fallback was described (§52, §60.7) as
  exotic — an all-block field chain, a `forgetBack` that cannot cross an element,
  "a normalised chain matching none of the fifteen views".  This module exhibits
  a chain in the fallback that is none of those: **the compose entry itself**,
  two `base` elements, no ADT, no block, no forgettability, no lifetime that is
  not `none`, at `covariant`, over `⊤`-free `i32`.

  The chain is `i32 ≤ &mut^∅ i32 ≤ i32`, its first element by
  `Subtype-MutableLoan-Same` and its second by `Subtype-MutableLoan-Dead-Left`.
  Every one of the loan views declines it, for a reason that is structural and
  not accidental:

  * `GenChain.asMutLoanSame?` / `asShrLoanRight?` / `asMutLoanRight?` walk to the
    chain's **last** element and ask it to introduce the loan.  Here the last
    element *eliminates* one.
  * `GenChain.asMutLoanDeadLeft?` / `asShrLoanDeadLeft?` head-match the chain's
    **first** element and ask it to eliminate a loan off the chain's left
    endpoint.  Here the first element *introduces* one.
  * `GenChain.asMutLoan?` / `asShrLoan?` ask **every** element to be a structural
    loan-to-loan comparison.  Neither of these two is.

  The loan is born and dies in the **middle** of the chain, and every view that
  existed before §61.4 reads an *end*.

  ⚠ **This module records the gap, and the gap is now closed.**  §61.4 adds
  `GenChain.asLoanCancel?` (`Step/Loans.lean`), `GenChain.Reachable.loanCancel`
  and `composeLoanCancel` — a **middle-pair** view, the only descent in the
  construction that reads neither end of the chain.  Everything below still
  holds verbatim: it is the record of *why* the case was needed, i.e. that all
  fifteen pre-existing views decline a chain the compose entry can build.  §6
  states the descent the new case performs.

  Nothing here is imported by `BorrowCheck.BC`.  It contains no `sorry`.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace LoanGap

/-! ## §1 — the setting

Nothing in the setting matters: no declaration is ever looked up, no lifetime is
ever named, and the only value former used is a literal. -/

/-- The empty declaration context. -/
def D : DeclCtx := ⟨fun _ => none⟩

abbrev Δ : TyVarCtx := TyVarCtx.empty
abbrev Γ : LftCtx := LftCtx.empty

/-- `u := i32`. -/
def u : Value := .lit .i32

/-- `uL := &mut^∅ i32` — a mutable loan at the *absent* lifetime, which
    `LftDead.empty` makes dead outright, so the elimination below needs no
    lifetime context at all. -/
def uL : Value := .mutLoan none u

theorem wf_u : u.WellFormed D Δ := by
  rw [u, Value.WellFormed.lit_iff]
  trivial

/-! ## §2 — the two derivations

Both are one-rule derivations over `Subtype-Refl`.  Neither is a reflexivity
element at the top, so normalisation keeps both. -/

/-- `gIntro : i32 ≤ &mut^∅ i32`, by **Subtype-MutableLoan-Same**. -/
def gIntro : SubtypeT D Δ Γ u uL := .mutLoanSame rfl rfl (.refl rfl)

/-- `gElim : &mut^∅ i32 ≤ i32`, by **Subtype-MutableLoan-Dead-Left**.  The
    lifetime is `none`, which `LftDead.empty` reports dead. -/
def gElim : SubtypeT D Δ Γ uL u := .mutLoanDeadLeft rfl rfl .empty (.refl rfl)

/-! ## §3 — the chain, and that it is a legitimate compose state -/

/-- **The gap chain** `i32 ≤ &mut^∅ i32 ≤ i32`. -/
def cG : GenChain D Δ Γ .covariant u u :=
  .cons (.base (.covariant gIntro)) (.single (.base (.covariant gElim)))

/-- **It is reachable — by `Reachable.entry`, not by assumption.**  This *is* the
    chain `Subtype.trans_of_compose` builds from the two hypotheses
    `h₀ : i32 ≤ &mut^∅ i32` and `h₁ : &mut^∅ i32 ≤ i32`. -/
theorem cG_reachable : cG.Reachable :=
  GenChain.Reachable.entry (.covariant gIntro) (.covariant gElim)

/-- Both elements are `base`, so nothing is handed out. -/
theorem cG_normal : cG.Normal := ⟨rfl, rfl⟩

/-- Neither element is a reflexivity element at the top. -/
theorem cG_noRefl : cG.NoRefl := ⟨rfl, rfl⟩

/-- Neither derivation holds an ADT-unfolding node: both are one ordinary rule
    over `Subtype-Refl`. -/
theorem nodes_gIntro : gIntro.nodes = [] := by
  simp only [gIntro, SubtypeT.nodes, SubtypeT.skel,
    DerivSkel.nodes_ordinary .mutLoanSame rfl, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  simp only [DerivSkel.nodes_ordinary .refl rfl, List.map_nil, List.flatten_nil]

theorem nodes_gElim : gElim.nodes = [] := by
  simp only [gElim, SubtypeT.nodes, SubtypeT.skel,
    DerivSkel.nodes_ordinary .mutLoanDeadLeft rfl, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  simp only [DerivSkel.nodes_ordinary .refl rfl, List.map_nil, List.flatten_nil]

/-- The chain holds no ADT-unfolding node at all. -/
theorem cG_nodes : cG.nodes = [] := by
  show (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (.covariant gIntro)).nodes
      ++ (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (.covariant gElim)).nodes = []
  show (SubtypeVT.covariant gIntro).nodes
      ++ (SubtypeVT.covariant gElim).nodes = []
  rw [SubtypeVT.nodes_covariant, SubtypeVT.nodes_covariant, nodes_gIntro,
    nodes_gElim]
  rfl

/-- …hence INV-F holds vacuously. -/
theorem cG_fresh : cG.Fresh := by
  show (DerivSkel.stamps cG.nodes).Nodup
  rw [cG_nodes]
  exact List.nodup_nil

/-- The chain carries no declared type, so `normaliseFull` has nothing to hand
    out and `dropRefls` nothing to drop: it returns `cG` itself. -/
theorem cG_decl : cG.decl = 0 := rfl

/-! ## §4 — every view declines

Fifteen dispatch cases before §61.4, of which `composeForgetGateContra` and
`composeForgetGateInv` answer `none` at `covariant` by their own `cases p`.  The
fourteen remaining views are below, and **each one is `rfl`**: they reduce on a
two-element chain of `base` elements whose derivations are given by constructor.

(The *positive* direction would not be `rfl` — an element view's `some` branch
destructures a subtype whose property is a conjunction, and the resulting
`And.rec` is stuck on an opaque proof.  Coverage of the new case is therefore
stated at the chain level, in `GenChain.asLoanCancel?_isSome_of_cancel_single`.) -/

theorem cG_asBox : GenChain.asBox? cG cG_noRefl = none := rfl

theorem cG_asTuple : GenChain.asTuple? cG cG_noRefl = none := rfl

theorem cG_asAdtHeader : GenChain.asAdtHeader? cG = none := rfl

theorem cG_asAdtField (hD : D.WellFormed) (ctor : Nat) :
    GenChain.asAdtField? hD ctor cG = none := rfl

/-- **The structural loan view declines**: `gIntro` is not a loan-to-loan
    comparison. -/
theorem cG_asMutLoan : GenChain.asMutLoan? cG = none := rfl

theorem cG_asShrLoan : GenChain.asShrLoan? cG = none := rfl

theorem cG_asMutBorrow : GenChain.asMutBorrow? cG = none := rfl

theorem cG_asShrBorrow : GenChain.asShrBorrow? cG = none := rfl

/-- **The loan-introduction view declines**: it reads the chain's *last*
    element, and that element eliminates a loan rather than introducing one.

    ⭐ **Survives `lanefg2`'s R1 fold** (unlike `cH`, see `cH_asMutLoanSame_isSome`):
    the new trailing-block arm needs `Gen.asMutLoanBlk?` to fire on the last
    element, and `gElim : &mut^∅ i32 ≤ i32` has a non-loan right end, so it
    declines and the arm still reduces to `none` by iota. -/
theorem cG_asMutLoanSame : GenChain.asMutLoanSame? cG = none := rfl

theorem cG_asShrLoanRight : GenChain.asShrLoanRight? cG = none := rfl

theorem cG_asMutLoanRight : GenChain.asMutLoanRight? cG = none := rfl

/-- **The dead-loan-elimination view declines**: it head-matches the chain's
    *first* element, and that element introduces a loan rather than eliminating
    one. -/
theorem cG_asMutLoanDeadLeft : GenChain.asMutLoanDeadLeft? cG = none := rfl

theorem cG_asShrLoanDeadLeft : GenChain.asShrLoanDeadLeft? cG = none := rfl

/-- **The forget-back gate declines**: the last element is neither `Subtype-Bot`
    nor either dead-borrow rule, so `Gen.asForgetGate?` answers `none` before
    `forgetBack` is ever called. -/
theorem cG_forgetGateBack (hD : D.WellFormed) (gc : FrozenGC D Δ) :
    GenChain.forgetGateBack? hD gc cG wf_u = none := rfl

/-! ## §5 — the summary

`cG` is `Reachable`, `Fresh`, `Normal`, `NoRefl`, well formed at both ends, and
**every pre-§61.4 view declines**.  So before `composeLoanCancel` was added,
`composeFuel` reached its fallback on it — on the compose entry, at fuel level
zero, over `i32`. -/

/-- **The gap.**  A reachable, fresh, normalised chain on which every one of
    `composeFuel`'s *pre-§61.4* views answers `none`. -/
theorem the_gap (hD : D.WellFormed) (gc : FrozenGC D Δ) :
    cG.Reachable ∧ cG.Fresh ∧ cG.Normal ∧ cG.NoRefl ∧
      u.WellFormed D Δ ∧
      GenChain.asBox? cG cG_noRefl = none ∧
      GenChain.asTuple? cG cG_noRefl = none ∧
      GenChain.asAdtHeader? cG = none ∧
      (∀ ctor, GenChain.asAdtField? hD ctor cG = none) ∧
      GenChain.asMutLoan? cG = none ∧
      GenChain.asShrLoan? cG = none ∧
      GenChain.asMutBorrow? cG = none ∧
      GenChain.asShrBorrow? cG = none ∧
      GenChain.asMutLoanSame? cG = none ∧
      GenChain.asShrLoanRight? cG = none ∧
      GenChain.asMutLoanRight? cG = none ∧
      GenChain.asMutLoanDeadLeft? cG = none ∧
      GenChain.asShrLoanDeadLeft? cG = none ∧
      GenChain.forgetGateBack? hD gc cG wf_u = none :=
  ⟨cG_reachable, cG_fresh, cG_normal, cG_noRefl, wf_u,
    cG_asBox, cG_asTuple, cG_asAdtHeader, cG_asAdtField hD,
    cG_asMutLoan, cG_asShrLoan, cG_asMutBorrow, cG_asShrBorrow,
    cG_asMutLoanSame, cG_asShrLoanRight, cG_asMutLoanRight,
    cG_asMutLoanDeadLeft, cG_asShrLoanDeadLeft, cG_forgetGateBack hD gc⟩

/-! ## §6 — what closes it (§61.4)

The composite is not hard: `gIntro`'s premise is `i32 ≤ i32` and `gElim`'s
premise is `i32 ≤ i32`, and the chain of the two premises has the same endpoints
as `cG` and is strictly smaller in `mass` (both elements shrink).  That is
exactly the **middle-pair** descent `GenChain.asLoanCancel?` performs — "an
element that introduces a loan on its right, followed by one that eliminates it
off its left, may be replaced by their two premises" — and it needs no new
measure theory: `comp₁` cannot rise (the child's nodes are a `Sublist` of the
parent's), `decl` is unchanged, and `mass` strictly drops.

The chain below is that child: it is what `composeFuel` now recurses into. -/

/-- The child a middle-pair view would produce: the two premises, composed. -/
def cG' : GenChain D Δ Γ .covariant u u :=
  .cons (.base (.covariant (.refl rfl)))
    (.single (.base (.covariant (.refl (D := D) (Δ := Δ) (Γ := Γ) (τ := u) rfl))))

/-- It has the same endpoints and holds no node either… -/
theorem cG'_nodes : cG'.nodes = [] := by
  show (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
        (.covariant (.refl (v₀ := u) (τ := u) rfl))).nodes
      ++ (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
        (.covariant (.refl (v₀ := u) (τ := u) rfl))).nodes = []
  show (SubtypeVT.covariant
        (SubtypeT.refl (D := D) (Δ := Δ) (Γ := Γ) (v₀ := u) (τ := u) rfl)).nodes
      ++ (SubtypeVT.covariant
        (SubtypeT.refl (D := D) (Δ := Δ) (Γ := Γ) (v₀ := u) (τ := u) rfl)).nodes
      = []
  rw [SubtypeVT.nodes_covariant, SubtypeT.nodes_refl]
  rfl

/-- …so `comp₁` does not rise: it is `0` on both. -/
theorem cG'_comp₁ : cG'.comp₁ = 0 ∧ cG.comp₁ = 0 :=
  ⟨by rw [GenChain.comp₁, cG'_nodes]; rfl,
   by rw [GenChain.comp₁, cG_nodes]; rfl⟩

/-- `decl` does not rise either: both chains are all-`base`. -/
theorem cG'_decl : cG'.decl = 0 ∧ cG.decl = 0 := ⟨rfl, rfl⟩

/-- …and `mass` strictly drops, which is what orders the descent. -/
theorem cG'_mass_lt : cG'.mass < cG.mass := by
  show (SubtypeVT.covariant
        (SubtypeT.refl (D := D) (Δ := Δ) (Γ := Γ) (v₀ := u) (τ := u) rfl)).size
      + ((SubtypeVT.covariant
        (SubtypeT.refl (D := D) (Δ := Δ) (Γ := Γ) (v₀ := u) (τ := u) rfl)).size
        + 0)
      < (SubtypeVT.covariant gIntro).size
        + ((SubtypeVT.covariant gElim).size + 0)
  simp only [SubtypeVT.size, gIntro, gElim, SubtypeT.size]
  omega

/-! ## §7 — the SECOND member of the family (§61.5 row 6), and that §62 catches it

§61.5 named a second, equally elementary member of the middle-rule family and
left it open: `a ≤ &mut^α τ ≤ &mut^β τ''`, a `Subtype-MutableLoan-Same`
**introduction** followed by a `Subtype-MutableLoan` **comparison**.  The loan is
born in the middle and never dies — the chain's right endpoint is a loan, but the
element that *introduces* it is not the last one — so:

* `asMutLoanSame?` reads the **last** element and wants an introduction: it sees
  a comparison, and declines — ⚠ **this bullet is HISTORICAL.**  `lanefg2`'s R1
  fold added the trailing-block end-read arm `GenChain.endReadArm?`, and this
  chain is exactly its intended shape, so `asMutLoanSame?` now **fires** on it
  (`cH_asMutLoanSame_isSome`).  Everything else in this section still holds, and
  the §62 route below is unchanged;
* `asMutLoan?` wants **every** element to be a comparison: the first is an
  introduction, and it declines;
* `asMutLoanDeadLeft?` head-matches the **first** element for an elimination, and
  declines;
* and the §61.4 cancellation declines too — nothing is eliminated, so no adjacent
  pair *cancels*.

§62 replaces the cancellation by a **local rewrite** that also commutes an
introduction one place to the right past a comparison, and `GenChain.asLoanCancel?`
scans for either.  Below: the chain, the four declines, and that the scan now
fires. -/

/-- `gCong : &mut^∅ i32 ≤ &mut^∅ i32`, by **Subtype-MutableLoan** — a
    loan-to-loan comparison.  `LftLe` at the absent lifetime is `LftLe.deadLe`
    over `LftDead.empty`. -/
def gCong : SubtypeT D Δ Γ uL uL :=
  .mutLoan rfl rfl (.deadLe .empty) (.refl rfl)

/-- **The second gap chain** `i32 ≤ &mut^∅ i32 ≤ &mut^∅ i32`: an introduction
    followed by a comparison. -/
def cH : GenChain D Δ Γ .covariant u uL :=
  .cons (.base (.covariant gIntro)) (.single (.base (.covariant gCong)))

/-- Reachable by `Reachable.entry`, exactly as `cG` is. -/
theorem cH_reachable : cH.Reachable :=
  GenChain.Reachable.entry (.covariant gIntro) (.covariant gCong)

theorem cH_normal : cH.Normal := ⟨rfl, rfl⟩

theorem cH_noRefl : cH.NoRefl := ⟨rfl, rfl⟩

/-- ⚠ **THE R1 FOLD CHANGED THIS FACT'S TRUTH VALUE — it is now `some`.**

    Before `lanefg2`'s R1 fold, `GenChain.asMutLoanSame?` read only the chain's
    *last* element, so it declined `cH` (whose last element is a comparison).
    The fold added the trailing-block arm `GenChain.endReadArm?`, and `cH` is
    exactly the shape that arm was written to serve — `[intro, block]`:

    * `gIntro`'s element answers `Gen.asMutLoanSameLast? = some` (it *is* a
      `Subtype-MutableLoan-Same` introduction), and
    * `gCong`'s element answers `Gen.asMutLoanBlk? = some` (it is a loan-to-loan
      comparison `&mut^∅ i32 ≤ &mut^∅ i32`),

    so `endReadArm?` fires and the view now returns the content chain.  Contrast
    `cG` (`cG_asMutLoanSame`, still `rfl`): its second element is the *dead-left
    elimination* `&mut^∅ i32 ≤ i32`, whose right end `i32` is not a loan, so
    `Gen.asMutLoanBlk?` declines there and the new arm still reduces to `none`.
    **That is the whole difference between the two shapes.** -/
theorem cH_asMutLoanSame_isSome :
    (GenChain.asMutLoanSame? cH).isSome = true := rfl

/-- The first element is not a comparison. -/
theorem cH_asMutLoan : GenChain.asMutLoan? cH = none := rfl

/-- The first element is not an elimination. -/
theorem cH_asMutLoanDeadLeft : GenChain.asMutLoanDeadLeft? cH = none := rfl

theorem cH_asMutLoanRight : GenChain.asMutLoanRight? cH = none := rfl

theorem cH_asShrLoanRight : GenChain.asShrLoanRight? cH = none := rfl

theorem cH_asShrLoanDeadLeft : GenChain.asShrLoanDeadLeft? cH = none := rfl

theorem cH_asShrLoan : GenChain.asShrLoan? cH = none := rfl

theorem cH_asBox : GenChain.asBox? cH cH_noRefl = none := rfl

theorem cH_asTuple : GenChain.asTuple? cH cH_noRefl = none := rfl

theorem cH_asAdtHeader : GenChain.asAdtHeader? cH = none := rfl

theorem cH_asAdtField (hD : D.WellFormed) (ctor : Nat) :
    GenChain.asAdtField? hD ctor cH = none := rfl

theorem cH_asMutBorrow : GenChain.asMutBorrow? cH = none := rfl

theorem cH_asShrBorrow : GenChain.asShrBorrow? cH = none := rfl

/-- **The §62 scan fires.**  This is the whole point: the same chain-level view,
    now looking for any *local rewrite* rather than only a cancellation, answers
    `some` on the chain §61.5 left open.

    ⚠ The §61.4 cancellation cannot fire here — nothing is eliminated, so no
    adjacent pair *cancels* — but that is an argument, not a `rfl`: `Gen.cancel?`
    calls `Gen.asMutLoanSameLast?`, which answers `some` on `gIntro`, and an
    element view does not reduce on a `some` answer (§61.7(4)).  What is
    machine-checked below is the positive half, through the coverage chain
    `SubtypeT.pairRewrite?_isSome_introLoan` →
    `SubtypeVT.pairRewrite?_isSome_covariant` →
    `Gen.pairRewriteStep?_isSome_base` → `Gen.pairStep?_isSome_of_rewrite` →
    `GenChain.asLoanCancel?_isSome_of_pairStep_single`, whose first link is the
    **commuting conversion**, not the cancellation. -/
theorem cH_asLoanCancel_isSome : (GenChain.asLoanCancel? cH).isSome = true :=
  GenChain.asLoanCancel?_isSome_of_pairStep_single _ _
    (Gen.pairStep?_isSome_of_rewrite _ _
      (Gen.pairRewriteStep?_isSome_base _ _
        (SubtypeVT.pairRewrite?_isSome_covariant _ _
          (SubtypeT.pairRewrite?_isSome_introLoan (.refl rfl) (.deadLe .empty)
            (.refl rfl)))))

/-- **The second gap, and its closure — ⚠ RESTATED AFTER THE R1 FOLD.**

    Originally this said that *every* view of the pre-§62 dispatch declines `cH`,
    so that only the §62 scan covered it.  `lanefg2`'s R1 fold of
    `GenChain.asMutLoanSame?` (the trailing-block end-read arm) **changed that**:
    `cH` is precisely the `[introduction, mutable-loan block]` shape the new arm
    serves, so the introduction view now fires on it too.

    ⭐ **This is a substantive finding, not a bookkeeping change.**  The second
    gap is now closed *twice over* — by the `asMutLoanSame?` end-read arm as well
    as by the §62 scan — so `cH` is no longer a witness that the pre-§62 dispatch
    was incomplete at the introduction view.  What survives unchanged is the
    §61.4 statement: the *cancellation* still does not fire, and the §62 scan
    does.  The first gap (`the_gap`, on `cG`) is untouched — see
    `cH_asMutLoanSame_isSome` for why the two shapes differ. -/
theorem the_second_gap (hD : D.WellFormed) :
    cH.Reachable ∧ cH.Normal ∧ cH.NoRefl ∧
      GenChain.asBox? cH cH_noRefl = none ∧
      GenChain.asTuple? cH cH_noRefl = none ∧
      GenChain.asAdtHeader? cH = none ∧
      (∀ ctor, GenChain.asAdtField? hD ctor cH = none) ∧
      GenChain.asMutLoan? cH = none ∧
      GenChain.asShrLoan? cH = none ∧
      GenChain.asMutBorrow? cH = none ∧
      GenChain.asShrBorrow? cH = none ∧
      (GenChain.asMutLoanSame? cH).isSome = true ∧
      GenChain.asShrLoanRight? cH = none ∧
      GenChain.asMutLoanRight? cH = none ∧
      GenChain.asMutLoanDeadLeft? cH = none ∧
      GenChain.asShrLoanDeadLeft? cH = none ∧
      (GenChain.asLoanCancel? cH).isSome = true :=
  ⟨cH_reachable, cH_normal, cH_noRefl,
    cH_asBox, cH_asTuple, cH_asAdtHeader, cH_asAdtField hD,
    cH_asMutLoan, cH_asShrLoan, cH_asMutBorrow, cH_asShrBorrow,
    cH_asMutLoanSame_isSome, cH_asShrLoanRight, cH_asMutLoanRight,
    cH_asMutLoanDeadLeft, cH_asShrLoanDeadLeft,
    cH_asLoanCancel_isSome⟩

#print axioms the_second_gap

#print axioms the_gap
#print axioms cG'_mass_lt

end LoanGap
end BorrowCheck.BC
