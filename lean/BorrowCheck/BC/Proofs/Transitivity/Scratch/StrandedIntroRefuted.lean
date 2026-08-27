import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ArmMatrix
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBlockRepair

/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.StrandedIntroRefuted —
  ⛔⛔ **`reachable_noStrandedIntro` IS FALSE, machine-checked.**

  `GenChain.NoStrandedIntro` was restated (Lane A admit-and-serve) with a third
  disjunct `GenChain.endReadFires`, which admits the intro-block witness
  (`Coverage.fallthrough_reachable_fresh_stamped`) whose tail is a `subst`
  **block**.  That repair does NOT rescue the theorem: `endReadFires` requires
  the tail element to satisfy `Gen.IsBlock` (`| .cons g (.single blk) =>
  Gen.IsMutLoanSameBase g ∧ Gen.IsBlock blk`), and a `Gen.base` tail is not a
  block.

  This module exhibits the surviving counterexample: the two-element covariant
  base chain

      [ mutLoanSame-intro : L → &mut^⊥ L,   bot : &mut^⊥ L → ⊥(&mut^⊥ L) ]

  (`L = .lit .bool`, `α = none` dead by `LftDead.empty`).  It is `Reachable`
  directly through `GenChain.Reachable.entry` — no `recur`/`composeFuel`, so the
  reachability is genuinely constructed and non-circular.  Its head is a
  `mutLoanSame` introduction (`Gen.IsIntro`, `rfl`), and the pair strands it:

    * the tail `bot` is not an introduction (`asMutLoanSameLast?`/
      `asShrLoanRightLast?` decline on `bot`);
    * the pair does not move — `Gen.pairStep?` declines (no `cancel?`: a `bot` is
      not a `mutLoanDeadLeft`; no `pairRewrite?`: `mutLoanSame`'s row fires only
      against `mutLoanDeadLeft`/`mutLoan`), and `Gen.pairContractBlk?` declines
      (`pairContract?` is `none`, and the block arms read a shared borrow the
      tail lacks — `pairContractBlk?_eq_none_of_noShrBorrow_base`);
    * `endReadFires` is `False` — the tail is a `Gen.base`, not a `Gen.IsBlock`.

  So all three `NoStrandedIntro` disjuncts fail on a `Reachable` chain: the
  theorem `reachable_noStrandedIntro` (`ReachStranded.lean:221`) is refuted.

  ⚠ No `sorry`, no `WellFormed` hypothesis, no witness through the
  `AdmittedState`/`recur` machinery.  The chain is well-formed and survives
  `NoRefl`/`Normal` (`bot` is no `refl` and normalises to itself), so the
  refutation cannot be undone by restricting the domain to normalised chains.
-/

namespace BorrowCheck.BC
namespace StrandedIntroRefuted

open GlobalCoverage

/-- The stranded introduction's inner type: a plain literal, forgettable with no
    premises. -/
abbrev L : Value := .lit .bool

/-- The chain's middle value: a mutable loan at the dead lifetime `none`. -/
abbrev mid : Value := .mutLoan none L

/-- The chain's end value: `⊥` forgetting the (dead) loan. -/
abbrev bt : Value := .bot mid

/-- The gate-free variant's end value: a nested mutable loan. -/
abbrev mid2 : Value := .mutLoan none mid

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- The head: a `Subtype-MutableLoan-Same` introduction `L → &mut^⊥ L`. -/
def hIntro : SubtypeT D Δ Γ L mid :=
  SubtypeT.mutLoanSame rfl rfl (SubtypeT.refl rfl)

/-- The tail: `bot`, forgetting the dead mutable loan. -/
def hBot : SubtypeT D Δ Γ mid bt :=
  SubtypeT.bot rfl rfl
    (ForgettableT.mutLoan rfl (ForgettableT.lit rfl) (Or.inr LftDead.empty))
    (Compat.refl rfl)

/-- The witness chain `[intro, bot]`, both covariant bases. -/
def wChain : GenChain D Δ Γ .covariant L bt :=
  GenChain.cons (Gen.base (.covariant hIntro))
    (GenChain.single (Gen.base (.covariant hBot)))

/-- ✅ The witness is `Reachable`, constructed directly by `entry`. -/
theorem wChain_reachable : (wChain (D := D) (Δ := Δ) (Γ := Γ)).Reachable :=
  GenChain.Reachable.entry (.covariant hIntro) (.covariant hBot)

/-- ✅ **The witness is in-domain: all three of its values are `WellFormed`** for
    any `D`, `Δ` (they are a literal, a loan of a literal, and a `bot` of that —
    none references a declaration).  So the refutation is not an out-of-domain
    artifact, and cannot be undone by restricting to well-formed types. -/
theorem wChain_values_wellFormed :
    (L.WellFormed D Δ) ∧ (mid.WellFormed D Δ) ∧ (bt.WellFormed D Δ) := by
  simp [L, mid, bt]

/-! ## The witness is a GATED block-3 state — but arm 15 SERVES it

`laneIntegrate` observed that `bot` is a forget-gate (`SubtypeVT.asForgetGate?`'s
`bot` arm fires, `ForgetBack.lean:225`), so `wChain` is **gated** and lands in the
gate block (2/3), never reaching `viewFires`.  This is *not* a counterexample to
`Hserve`/`GapArm19`: arm 15 (`composeForgetGate`) serves it, because it satisfies
arm 15's `rec`-free sufficient condition `EndsInGate ∧ Shaped`
(`GateBlockServe.composeForgetGate_isSome_of_endsInGate_of_shaped`). Both halves
are machine-checked below. -/

/-- ✅ **The witness ends in a gate** — its `bot` tail is a forget-gate. -/
theorem wChain_endsInGate : (wChain (D := D) (Δ := Δ) (Γ := Γ)).EndsInGate := by
  rfl

/-- ✅ **The witness is `Shaped`** — its front endpoint `L = .lit .bool` is
    forget-immediate (a literal), so no splice is ever reached. -/
theorem wChain_shaped : ArmMatrix.Shaped (wChain (D := D) (Δ := Δ) (Γ := Γ)) :=
  ⟨rfl, trivial⟩

/-- ✅ The `[intro, bot]` pair does not admit a local step: neither `pairStep?`
    (no cancellation — `bot` is no dead-left elimination; no rewrite —
    `mutLoanSame`'s row fires only against `mutLoanDeadLeft`/`mutLoan`) nor
    `pairContractBlk?` (the block arms read a shared borrow the `bot` lacks). -/
theorem not_headMoves :
    ¬ GenChain.headMoves (Gen.base (SubtypeVT.covariant (hIntro (D := D) (Δ := Δ) (Γ := Γ))))
        (GenChain.single (Gen.base (SubtypeVT.covariant (hBot (D := D) (Δ := Δ) (Γ := Γ))))) := by
  have hstep : (Gen.base (SubtypeVT.covariant (hIntro (D := D) (Δ := Δ) (Γ := Γ)))).pairStep?
      (Gen.base (SubtypeVT.covariant (hBot (D := D) (Δ := Δ) (Γ := Γ)))) = none := rfl
  have hcontr : (Gen.base (SubtypeVT.covariant (hIntro (D := D) (Δ := Δ) (Γ := Γ)))).pairContractBlk?
      (Gen.base (SubtypeVT.covariant (hBot (D := D) (Δ := Δ) (Γ := Γ)))) = none := by
    apply Gen.pairContractBlk?_eq_none_of_noShrBorrow_base
    · simp only [Gen.pairContract?]; split <;> rfl
    · rfl
    · rfl
  simp only [GenChain.headMoves, Gen.PairMovesBlk, hstep, hcontr, Option.isSome_none,
    Bool.false_eq_true, or_self, not_false_eq_true]

/-- ⛔⛔ **The refutation.**  `reachable_noStrandedIntro`'s statement is false. -/
theorem not_reachable_noStrandedIntro :
    ¬ (∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}
        {c : GenChain D Δ Γ p a b}, c.Reachable → c.NoStrandedIntro) := by
  intro H
  have hns := H (c := wChain (D := DeclCtx.empty) (Δ := TyVarCtx.empty)
    (Γ := LftCtx.empty)) wChain_reachable
  obtain ⟨himp, -⟩ := hns
  have hrhs := himp (Or.inl rfl)
  rcases hrhs with h | h | h
  · -- the tail `bot` is not an introduction
    rcases h with h | h <;>
      simp only [Gen.asMutLoanSameLast?, Gen.asShrLoanRightLast?,
        SubtypeVT.descMutLoanSame?, SubtypeVT.descShrLoanRight?, hBot,
        Option.map_none, Option.isSome_none, Bool.false_eq_true] at h
  · -- the pair does not move
    exact absurd h not_headMoves
  · -- `endReadFires` is false: the tail is a base, not a block
    exact h.2

/-! ## §GF — a GATE-FREE stranding witness (⛔ implicates `h4R` itself, not `Hserve`)

The `bot` witness above is a **forget-gate** (`asForgetGate?` fires on `bot`), so it lands in
`GateBlockR` (served by arm 15) and is out of `h4R`'s `¬GateBlockR` domain.  This second witness
replaces the `bot` tail with a **`Subtype-MutableLoan-Right`** — which is **not** a forget-gate
(`asForgetGate?` declines), so the chain is **gate-free** (`¬ AnyGate`, hence `¬ GateBlockR` at
covariant, `GateBlockRepair.gateBlockCov_covariant`).  Yet the introduction is still stranded:
`mutLoanRight` is not an introduction, does not move against `mutLoanSame`
(`pairRewrite?`'s `mutLoanSame` row fires only against `mutLoanDeadLeft`/`mutLoan`), and is no block.

⇒ **`NoStrandedIntro` is false on a gate-free reachable chain**, i.e. exactly `h4R`'s own domain. -/

/-- The gate-free tail: `Subtype-MutableLoan-Right`, nesting the loan (needs the inner loan
    forgettable-at-`true` and the premise at the killed context — both trivial here). -/
def hMLR : SubtypeT D Δ Γ mid mid2 :=
  SubtypeT.mutLoanRight rfl rfl (SubtypeT.refl rfl)
    (ForgettableT.mutLoan rfl (ForgettableT.lit rfl) (Or.inl rfl))

/-- The gate-free witness chain `[mutLoanSame-intro, mutLoanRight]`, both covariant bases. -/
def wChainGF : GenChain D Δ Γ .covariant L mid2 :=
  GenChain.cons (Gen.base (.covariant hIntro))
    (GenChain.single (Gen.base (.covariant hMLR)))

/-- ✅ The gate-free witness is `Reachable`, constructed directly by `entry`. -/
theorem wChainGF_reachable : (wChainGF (D := D) (Δ := Δ) (Γ := Γ)).Reachable :=
  GenChain.Reachable.entry (.covariant hIntro) (.covariant hMLR)

/-- ✅⛔ **The witness is GATE-FREE** — no element is a forget-gate, so it is `¬ AnyGate`
    (hence `¬ GateBlockR` at covariant), i.e. squarely in `h4R`'s domain. -/
theorem wChainGF_gateFree : ¬ (wChainGF (D := D) (Δ := Δ) (Γ := Γ)).AnyGate := by
  simp only [wChainGF, GenChain.AnyGate, Gen.asForgetGate?, SubtypeVT.asForgetGate?,
    hIntro, hMLR, Option.isSome_none, Bool.false_eq_true, or_self, not_false_eq_true]

/-- ✅ The gate-free pair does not move. -/
theorem not_headMovesGF :
    ¬ GenChain.headMoves (Gen.base (SubtypeVT.covariant (hIntro (D := D) (Δ := Δ) (Γ := Γ))))
        (GenChain.single (Gen.base (SubtypeVT.covariant (hMLR (D := D) (Δ := Δ) (Γ := Γ))))) := by
  have hstep : (Gen.base (SubtypeVT.covariant (hIntro (D := D) (Δ := Δ) (Γ := Γ)))).pairStep?
      (Gen.base (SubtypeVT.covariant (hMLR (D := D) (Δ := Δ) (Γ := Γ)))) = none := rfl
  have hcontr : (Gen.base (SubtypeVT.covariant (hIntro (D := D) (Δ := Δ) (Γ := Γ)))).pairContractBlk?
      (Gen.base (SubtypeVT.covariant (hMLR (D := D) (Δ := Δ) (Γ := Γ)))) = none := by
    apply Gen.pairContractBlk?_eq_none_of_noShrBorrow_base
    · simp only [Gen.pairContract?]; split <;> rfl
    · rfl
    · rfl
  simp only [GenChain.headMoves, Gen.PairMovesBlk, hstep, hcontr, Option.isSome_none,
    Bool.false_eq_true, or_self, not_false_eq_true]

/-- ⛔⛔ **The gate-free stranding.**  A `Reachable`, gate-free (`¬ GateBlockR`) chain whose
    introduction is stranded: `NoStrandedIntro` fails on it.  ⇒ `reachable_noStrandedIntro` is
    false even restricted to `h4R`'s gate-free domain. -/
theorem wChainGF_not_noStrandedIntro :
    ¬ (wChainGF (D := D) (Δ := Δ) (Γ := Γ)).NoStrandedIntro := by
  intro hns
  obtain ⟨himp, -⟩ := hns
  rcases himp (Or.inl rfl) with h | h | h
  · -- tail `mutLoanRight` is not an introduction
    rcases h with h | h <;>
      simp only [Gen.asMutLoanSameLast?, Gen.asShrLoanRightLast?,
        SubtypeVT.descMutLoanSame?, SubtypeVT.descShrLoanRight?, hMLR,
        Option.map_none, Option.isSome_none, Bool.false_eq_true] at h
  · exact absurd h not_headMovesGF
  · exact h.2

/-! ## §LEN — the length-≥3 discriminator (why the exhaustion is PAIR-level, not length-level)

`NoStrandedIntro` is an **adjacent-pair** property, so the exhaustion "what may follow an
introduction" is length-independent *at the pair level*: the successor's SOURCE is always the
intro's loan output.  Length only controls which `Gen` **shapes** appear.  At the 2-element
`entry` level both elements are forced `base` (`Reachable.entry` builds `cons (base _) (single
(base _))`), so the successor is a base rule — enumerated and closed.  At length ≥3 the descent
constructors (`adtField`, …) can make the successor a `subst` / `declSub` / `both` (never a
`flip` — `w.1` is `FlipFree`).  The lemma below is the discriminator among those: an intro's tail
successor fires the `endReadFires` admit-and-serve disjunct **iff** it is a block (`= subst`). -/

/-- ⭐⭐ **The discriminator.**  For the introduction `hIntro`, a tail successor `h` fires
    `endReadFires` **iff** `h` is a block (`Gen.IsBlock h`, i.e. `h` is a `subst`).  So of the
    non-base gate-free successors an intro can only acquire at length ≥3: a `subst` block **is**
    served (Lane A's `endReadFires`), whereas a `both`/`declSub` (`IsBlock = False`, and — like
    every loan/positional view — invisible to `asMutLoanRightLast?`) is served by **neither**
    `endReadFires` **nor** a view — the genuine gate-free stranding risk. -/
theorem endReadFires_introTail_iff_isBlock {b : Value} (h : Gen D Δ Γ .covariant mid b) :
    (GenChain.cons (Gen.base (SubtypeVT.covariant (hIntro (D := D) (Δ := Δ) (Γ := Γ))))
        (GenChain.single h)).endReadFires ↔ Gen.IsBlock h := by
  simp only [GenChain.endReadFires, hIntro, Gen.IsMutLoanSameBase, true_and]

end StrandedIntroRefuted
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.StrandedIntroRefuted.wChain_reachable
#print axioms BorrowCheck.BC.StrandedIntroRefuted.wChain_values_wellFormed
#print axioms BorrowCheck.BC.StrandedIntroRefuted.wChain_endsInGate
#print axioms BorrowCheck.BC.StrandedIntroRefuted.wChain_shaped
#print axioms BorrowCheck.BC.StrandedIntroRefuted.not_headMoves
#print axioms BorrowCheck.BC.StrandedIntroRefuted.not_reachable_noStrandedIntro
#print axioms BorrowCheck.BC.StrandedIntroRefuted.wChainGF_reachable
#print axioms BorrowCheck.BC.StrandedIntroRefuted.wChainGF_gateFree
#print axioms BorrowCheck.BC.StrandedIntroRefuted.wChainGF_not_noStrandedIntro
#print axioms BorrowCheck.BC.StrandedIntroRefuted.endReadFires_introTail_iff_isBlock
end Audit
