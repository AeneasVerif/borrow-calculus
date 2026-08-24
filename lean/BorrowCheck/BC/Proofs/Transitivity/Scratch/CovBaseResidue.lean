/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.CovBaseResidue —
  **was a scratch experiment; now load-bearing.**

  ⛔ **STALE AS OF THE PROMOTION — this module IS now in the shipped `BC`
  closure** (`lake build BC`, via `BC/Proofs/Transitivity.lean` →
  `Scratch/Assembly.lean`).  It stays under `Scratch/` and stays registered in
  `Scratch.lean`, so it is now checked by **both** targets; but it is no longer
  "outside the construction", and a change here can redden `lake build BC`.

  §80 of `reports/report-nodes-gate-agent.md`.

  `GenChain.AllCovBase` (`Scratch/ChainCombination.lean:1334`) is the hypothesis
  of every theorem in §5–§9 of that module, and nothing anywhere concludes it.
  This module reduces it to something much smaller.

  The reduction rests on one observation about the *definition layer* that the
  reports had not used: `SubtypeVT`'s variance is a **constructor index**
  (`SubtypeT.lean:199`), so at `p = .covariant` a `SubtypeVT D Δ Γ .covariant a b`
  is a `.covariant _` and nothing else.  Hence

      Gen.IsCovBase g   ↔   g is a `Gen.base`,   at `p = .covariant`

  and `AllCovBase` carries **no variance content at all** beyond fixing `p`.

  What is left is the constructor-set invariant `GenKinds.allBase`.  And on a
  chain that is `NoRefl` and `FlipFree` — both of which `Normalised` supplies at
  `composeFuel`'s dispatch — `allBase` follows from the *weaker* `noBlock`:

  * a `Gen.declSub` is forbidden by `noBlock` (and, on reachable chains,
    unconditionally absent — `Coverage.reachable_allUses_noDeclSub_uncond`);
  * a `Gen.flip` wrapping a `Gen.base` is **impossible**: `Gen.pushFlip?` fires
    on it unless the reversed element is a `refl`, and `Gen.isRefl?` on a `base`
    is invariant under `SubtypeVT.reverseVariance`, so `FlipFree` and `NoRefl`
    contradict each other there;
  * a `Gen.both` of two `Gen.base`s is likewise impossible — its two halves sit
    at `.covariant` by the constructor's own telescope, so `Gen.pushFlip?`'s
    first `both` alternative always matches.

  So `flip` and `both` can only survive normalisation by wrapping a **symbolic
  block**, and with `declSub` gone that means a `Gen.subst`.

  > **`AllCovBase` = "`p = .covariant`" + "no `Gen.subst` anywhere".**

  This is a *sharpening*, not a closure: `Gen.subst` blocks are created by the
  ADT descents, so "no `Gen.subst`" is not a theorem about reachable chains.
  But it removes `flip`, `both` and `declSub` from the residue outright — three
  of the five element shapes — and it shows that R3/R3′/R4/R6/R7 (the
  `flip`/`both` rows of §69–§71) describe shapes that a normalised chain
  **cannot hold** unless a block is present.

  Nothing here is imported by `BorrowCheck.BC`.  It contains **no `sorry`** and
  **no `axiom`**.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ChainCombination

namespace BorrowCheck.BC
namespace Coverage

open BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — `Gen.pushFlip?` propagates downwards

Both facts are read off `Gen.pushFlip?`'s body (`PushFlip.lean:95`).  Neither
needs the certificate the view carries, only the `Option`'s shape. -/

/-- Under a `flip`, a `FlipFree` element has a `FlipFree` child.  ⚠ The `.base`
    alternative is *not* excluded here — it is `none` for a different reason
    (`Gen.pushFlip?` declines every `base`), and that is exactly what makes the
    statement unconditional. -/
theorem Gen.pushFlip?_of_flip_eq_none {p : Variance} {a b : Value}
    {g : Gen D Δ Γ p a b} (h : (Gen.flip g).pushFlip? = none) :
    g.pushFlip? = none := by
  cases g with
  | base h₀ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip g₀ => exact Option.map_eq_none_iff.mp h
  | both g₀ g₁ => exact Option.map_eq_none_iff.mp h

/-! ## §2 — `Gen.isRefl?` on a `base` is invariant under `SubtypeVT.reverseVariance`

`SubtypeVT.reverseVariance` swaps `covariant`/`contravariant` and *exchanges* the
two halves of an `invariant` (`SubtypeTVariance.lean:81`), while `Gen.isRefl?` on
a `base` answers `some` when the covariant half, the contravariant half, or
**either** half of an invariant is a `Subtype-Refl` (`Step/Normalise.lean:484`).
Both readings are symmetric in exactly the way the swap is, so the answer's
`isSome` is unchanged.  The invariant arm is `Gen.isRefl?_base_invariant`'s
(`PushFlip.lean:71`) case split, transposed. -/

/-- **Reversing a `base` element's variance does not change whether it is a
    reflexivity.** -/
theorem Gen.base_reverseVariance_isRefl?_eq_none {p : Variance} {a b : Value}
    {h : SubtypeVT D Δ Γ p a b} (hn : (Gen.base (Γ := Γ) h).isRefl? = none) :
    (Gen.base (Γ := Γ) (p := p.reverse) h.reverseVariance).isRefl? = none := by
  cases h with
  | covariant h₀ =>
      cases h₀ with
      | refl he => exact absurd hn (Option.some_ne_none _)
      | _ => rfl
  | contravariant h₀ =>
      cases h₀ with
      | refl he => exact absurd hn (Option.some_ne_none _)
      | _ => rfl
  | invariant h₀ h₁ =>
      cases h₀ with
      | refl he => exact absurd hn (Option.some_ne_none _)
      | _ =>
          cases h₁ with
          | refl he => exact absurd hn (Option.some_ne_none _)
          | _ => rfl

/-! ## §3 — a `flip` over a `base` cannot survive normalisation -/

/-- ⚠ **`Gen.pushFlip?` always fires on a `flip` over a non-reflexive `base`.**
    So a `NoRefl`, `FlipFree` chain holds no such element at all. -/
theorem Gen.pushFlip?_flip_base_ne_none {p : Variance} {a b : Value}
    {h : SubtypeVT D Δ Γ p a b} (hn : (Gen.base (Γ := Γ) h).isRefl? = none) :
    (Gen.flip (Gen.base (Γ := Γ) h)).pushFlip? ≠ none := by
  have hrev := Gen.base_reverseVariance_isRefl?_eq_none hn
  intro hc
  cases h with
  | covariant h₀ =>
      cases h₀ with
      | refl he => exact absurd hn (Option.some_ne_none _)
      | _ => exact absurd hc (Option.some_ne_none _)
  | contravariant h₀ =>
      cases h₀ with
      | refl he => exact absurd hn (Option.some_ne_none _)
      | _ => exact absurd hc (Option.some_ne_none _)
  | invariant h₀ h₁ =>
      cases h₀ with
      | refl he => exact absurd hn (Option.some_ne_none _)
      | _ =>
          cases h₁ with
          | refl he => exact absurd hn (Option.some_ne_none _)
          | _ => exact absurd hc (Option.some_ne_none _)

/-- ⚠ **…and on a `both` of two `base`s.**  `Gen.both`'s two halves sit at
    `.covariant` by the constructor's own telescope (`SubtypeTGen.lean`), so a
    `base` half is a `SubtypeVT.covariant` and `Gen.pushFlip?`'s first `both`
    alternative always matches. -/
theorem Gen.pushFlip?_both_base_ne_none {a b : Value}
    {h₀ : SubtypeT D Δ Γ a b} {h₁ : SubtypeT D Δ Γ b a} :
    (Gen.both (Γ := Γ) (Gen.base (.covariant h₀))
      (Gen.base (.covariant h₁))).pushFlip? ≠ none :=
  fun hc => absurd hc (Option.some_ne_none _)

/-! ## §4 — the element theorem

`Gen.both` concludes at `.invariant` and nowhere else (`SubtypeTGen.lean`), and
`Gen.flip` at `p₀.reverse`, which is `.invariant` exactly when `p₀` is.  So an
element of a `.covariant` (or `.contravariant`) chain holds **no `Gen.both` at
any depth**, and the hypothesis `p ≠ .invariant` below is free wherever
`AllCovBase` is wanted.

⚠ The `.invariant` case is genuinely open here, and for a mechanical reason
worth recording: `Gen.both`'s halves are typed at the *literal* variance
`.covariant`, and `cases` on a `Gen` whose variance index is a literal fails
dependent elimination on the `flip` constructor — Lean cannot invert
`Variance.reverse`.  See §80.4 of `reports/report-nodes-gate-agent.md`. -/

/-- `Variance.reverse` fixes `invariant` and nothing else maps onto it. -/
theorem variance_ne_invariant_of_reverse {q : Variance}
    (h : q.reverse ≠ .invariant) : q ≠ .invariant := by
  intro he
  subst he
  exact h rfl

/-- ✅ **On a `NoRefl`, `FlipFree` element outside the invariant polarity, "no
    symbolic block" upgrades to "is a `base`".**

    The two wrappers cannot survive normalisation over a `base`: `Gen.pushFlip?`
    fires on `flip`-over-`base` (§3) and on `both`-of-two-`base`s, and with
    `noBlock` there is nothing else underneath for them to wrap. -/
theorem Gen.uses_allBase_of_noBlock :
    {p : Variance} → {a b : Value} → (g : Gen D Δ Γ p a b) → p ≠ .invariant →
    g.isRefl? = none → g.pushFlip? = none → g.Uses GenKinds.noBlock →
    g.Uses GenKinds.allBase
  | _, _, _, .base _, _, _, _, _ => trivial
  | _, _, _, .subst _ _ _ _ _ _ _ _ _ _ _ _ _, _, _, _, hu => absurd hu id
  | _, _, _, .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, _, _, _, hu => absurd hu id
  | _, _, _, .flip g₀, hp, hnr, hff, hu => by
      have hnr₀ := Gen.isRefl?_of_flip_eq_none hnr
      have h0 := Gen.uses_allBase_of_noBlock g₀
        (variance_ne_invariant_of_reverse hp) hnr₀
        (Gen.pushFlip?_of_flip_eq_none hff) hu.2
      cases g₀ with
      | base h => exact absurd hff (Gen.pushFlip?_flip_base_ne_none hnr₀)
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h0.elim
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h0.elim
      | flip _ => exact h0.1.elim
      | both _ _ => exact h0.1.elim
  | _, _, _, .both _ _, hp, _, _, _ => absurd rfl hp

/-! ## §5 — the chain lift, and `AllCovBase` -/

/-- …along a chain.  `GenChain.cons` keeps the polarity, so `hp` is carried
    unchanged. -/
theorem GenChain.allUses_allBase_of_noBlock :
    {p : Variance} → {a b : Value} → (c : GenChain D Δ Γ p a b) →
    p ≠ .invariant → c.NoRefl → c.FlipFree →
    c.AllUses GenKinds.noBlock → c.AllUses GenKinds.allBase
  | _, _, _, .single g, hp, hnr, hff, hu =>
      Gen.uses_allBase_of_noBlock g hp hnr hff hu
  | _, _, _, .cons g t, hp, hnr, hff, hu =>
    ⟨Gen.uses_allBase_of_noBlock g hp hnr.1 hff.1 hu.1,
      GenChain.allUses_allBase_of_noBlock t hp hnr.2 hff.2 hu.2⟩

/-- ✅ **`Gen.IsCovBase` is `GenKinds.allBase` at `covariant`.**  `SubtypeVT`'s
    variance is a *constructor index* (`SubtypeT.lean:199`), so a
    `SubtypeVT D Δ Γ .covariant a b` is a `SubtypeVT.covariant` and nothing
    else — `Gen.IsCovBase` carries no information beyond "is a `Gen.base`". -/
theorem Gen.isCovBase_of_uses_allBase {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p = .covariant)
    (h : g.Uses GenKinds.allBase) : g.IsCovBase := by
  cases g with
  | base hb =>
      subst hp
      cases hb with
      | covariant _ => trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h.elim
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h.elim
  | flip _ => exact h.1.elim
  | both _ _ => exact h.1.elim

/-- …and the converse, which is what makes §5 an *equivalence* rather than a
    weakening. -/
theorem Gen.uses_allBase_of_isCovBase {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (h : g.IsCovBase) : g.Uses GenKinds.allBase := by
  cases g with
  | base _ => trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | flip _ => exact absurd h id
  | both _ _ => exact absurd h id

/-- …along a chain. -/
theorem GenChain.allCovBase_of_allUses_allBase :
    {p : Variance} → {a b : Value} → (c : GenChain D Δ Γ p a b) →
    p = .covariant → c.AllUses GenKinds.allBase → c.AllCovBase
  | _, _, _, .single g, hp, hu => Gen.isCovBase_of_uses_allBase g hp hu
  | _, _, _, .cons g t, hp, hu =>
    ⟨Gen.isCovBase_of_uses_allBase g hp hu.1,
      GenChain.allCovBase_of_allUses_allBase t hp hu.2⟩

/-- …and back. -/
theorem GenChain.allUses_allBase_of_allCovBase :
    {p : Variance} → {a b : Value} → (c : GenChain D Δ Γ p a b) →
    c.AllCovBase → c.AllUses GenKinds.allBase
  | _, _, _, .single g, hcb => Gen.uses_allBase_of_isCovBase g hcb
  | _, _, _, .cons g t, hcb =>
    ⟨Gen.uses_allBase_of_isCovBase g hcb.1,
      GenChain.allUses_allBase_of_allCovBase t hcb.2⟩

/-! ## §6 — the residue is exactly `Gen.subst`

`GenKinds.noBlock` forbids both symbolic blocks.  Its `declSub` half is already
**unconditional** on reachable chains
(`Coverage.reachable_allUses_noDeclSub_uncond`, §73.13), so what §5 actually
needs from a reachable chain is only that it holds no `Gen.subst`. -/

/-- **No `Gen.subst` block** — `flip`, `both` and `declSub` all still allowed. -/
def _root_.BorrowCheck.BC.GenKinds.noSubst : GenKinds := ⟨False, True, True, True⟩

/-- `noSubst` and `noDeclSub` together are `noBlock`. -/
theorem Gen.uses_noBlock_of_noSubst :
    {p : Variance} → {a b : Value} → (g : Gen D Δ Γ p a b) →
    g.Uses GenKinds.noSubst → g.Uses NDS → g.Uses GenKinds.noBlock
  | _, _, _, .base _, _, _ => trivial
  | _, _, _, .subst _ _ _ _ _ _ _ _ _ _ _ _ _, hs, _ => hs.elim
  | _, _, _, .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, _, hd => hd.elim
  | _, _, _, .flip g₀, hs, hd =>
    ⟨trivial, Gen.uses_noBlock_of_noSubst g₀ hs.2 hd.2⟩
  | _, _, _, .both g₀ g₁, hs, hd =>
    ⟨trivial, Gen.uses_noBlock_of_noSubst g₀ hs.2.1 hd.2.1,
      Gen.uses_noBlock_of_noSubst g₁ hs.2.2 hd.2.2⟩

/-- …along a chain. -/
theorem GenChain.allUses_noBlock_of_noSubst :
    {p : Variance} → {a b : Value} → (c : GenChain D Δ Γ p a b) →
    c.AllUses GenKinds.noSubst → c.AllUses NDS → c.AllUses GenKinds.noBlock
  | _, _, _, .single g, hs, hd => Gen.uses_noBlock_of_noSubst g hs hd
  | _, _, _, .cons g t, hs, hd =>
    ⟨Gen.uses_noBlock_of_noSubst g hs.1 hd.1,
      GenChain.allUses_noBlock_of_noSubst t hs.2 hd.2⟩

/-- An `allBase` element satisfies every constructor-set invariant — the
    direction that makes §6 an equivalence. -/
theorem Gen.uses_of_uses_allBase {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) {S : GenKinds} (h : g.Uses GenKinds.allBase) :
    g.Uses S := by
  cases g with
  | base _ => trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h.elim
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h.elim
  | flip _ => exact h.1.elim
  | both _ _ => exact h.1.elim

/-- …along a chain. -/
theorem GenChain.allUses_of_allUses_allBase :
    {p : Variance} → {a b : Value} → (c : GenChain D Δ Γ p a b) →
    {S : GenKinds} → c.AllUses GenKinds.allBase → c.AllUses S
  | _, _, _, .single g, _, h => Gen.uses_of_uses_allBase g h
  | _, _, _, .cons g t, _, h =>
    ⟨Gen.uses_of_uses_allBase g h.1, GenChain.allUses_of_allUses_allBase t h.2⟩

/-! ### The headline -/

/-- ✅✅ **`AllCovBase` reduces to "no `Gen.subst`".**

    On a covariant chain that `GenChain.normaliseFullFlip` has certified
    (`NoRefl` and `FlipFree`) and that holds no `Gen.subst` block,
    `GenChain.AllCovBase` — the hypothesis of every theorem of §5–§9 of
    `Scratch/ChainCombination.lean`, and the one nothing in the development
    concluded — **holds**.

    The `declSub` half comes free from `Coverage.reachable_allUses_noDeclSub_uncond`
    (§73.13); the `flip` and `both` halves are §3–§4, which show those two
    wrappers cannot survive normalisation over a `base`. -/
theorem GenChain.allCovBase_of_reachable_of_noSubst {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hnr : c.NoRefl)
    (hff : c.FlipFree) (hns : c.AllUses GenKinds.noSubst) : c.AllCovBase :=
  GenChain.allCovBase_of_allUses_allBase c rfl
    (GenChain.allUses_allBase_of_noBlock c (by simp) hnr hff
      (GenChain.allUses_noBlock_of_noSubst c hns
        (reachable_allUses_noDeclSub_uncond hr)))

/-- …and the converse: `AllCovBase` **implies** every constructor-set invariant,
    so the reduction of §6 is an equivalence, not a weakening.  There is no
    slack left in `AllCovBase` beyond `p = .covariant` and the absence of a
    `Gen.subst`. -/
theorem GenChain.noSubst_of_allCovBase {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (hcb : c.AllCovBase) :
    c.AllUses GenKinds.noSubst ∧ c.AllUses NDS ∧ p = .covariant :=
  ⟨GenChain.allUses_of_allUses_allBase c
      (GenChain.allUses_allBase_of_allCovBase c hcb),
    GenChain.allUses_of_allUses_allBase c
      (GenChain.allUses_allBase_of_allCovBase c hcb),
    allCovBase_covariant c hcb⟩

/-- ✅✅ **…at `composeFuel`'s dispatch.**  `Normalised` supplies `NoRefl`,
    `FlipFree` and the constructor-set transfer, and `Reachable.normalise`
    supplies reachability, so the hypotheses reduce to the *parent* chain
    holding no `Gen.subst`. -/
theorem GenChain.allCovBase_of_normalised {a b : Value}
    {c : GenChain D Δ Γ .covariant a b} (hr : c.Reachable) (w : Normalised c)
    (hns : c.AllUses GenKinds.noSubst) : w.1.AllCovBase :=
  GenChain.allCovBase_of_reachable_of_noSubst w.1
    (GenChain.Reachable.normalise c hr w) w.2.2.2.1 w.2.2.2.2.2.2.1
    (w.2.2.2.2.2.2.2 GenKinds.noSubst hns)

/-- ✅✅ **§74.3's conclusion, with `AllCovBase` discharged.**

    ⚠ What this does *not* do — and it is the whole of what is left on this
    fragment — is decide the second and third alternatives.  Both feed a guard
    that asks `forgetBack` to carry a `ForgettableT` premise across the elements
    in front of a gate (row 4).  §6 moves nothing there. -/
theorem coveredOrLastGate_of_noSubst (hD : D.WellFormed) {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (hwa : a.WellFormed D Δ)
    (hr : c.Reachable) (hnr : c.NoRefl) (hff : c.FlipFree)
    (hns : c.AllUses GenKinds.noSubst) :
    GenChain.CoveredC c hnr ∨ c.asMutLoanRight?.isSome = true ∨
      GenChain.LastIsGate c :=
  covBase_coveredOrLastGate hD c hwa hnr
    (GenChain.allCovBase_of_reachable_of_noSubst c hr hnr hff hns)

/-! ## §7 — ⚠ the residue is REAL: the ADT-argument descent BUILDS `Gen.subst`

§6 leaves `AllCovBase` resting on `AllUses GenKinds.noSubst`, and it is worth
recording, in the discipline of `Scratch/LoanGap.lean` and
`Scratch/FieldCounterexample.lean`, that this is **not** a constructor-set
invariant of the construction — it is *exhibited* false, not argued.

`Gen.substArg` (`Step/Adt.lean:1158`) is the element the type-argument descent
hands `composeFuel`, and its body is a `Gen.subst` under one `Gen.castRoots`.
`GenChain.Reachable.adtArg` descends into exactly those elements
(`SubtypeTReachable.lean`), so a reachable chain can hold a `Gen.subst` however
far normalisation is pushed — no pass removes a block (`Coverage.lean` §12–§13).

> **`AllUses GenKinds.noSubst` is therefore NOT provable of reachable chains,
> and by §6's converse neither is `AllCovBase`.**  "Prove `AllCovBase`" is dead
> as a global statement; what survives is the *conditional* form of §6, plus a
> separate argument for chains that do hold a block. -/

/-- The reverse reading of `Coverage.castRoots_uses`, which §7 needs in order to
    push the refutation through the cast. -/
theorem castRoots_uses_rev {p : Variance} {x x' y y' : Value} (hx : x = x')
    (hy : y = y') (g : Gen D Δ Γ p x y) {S : GenKinds}
    (h : (Gen.castRoots hx hy g).1.Uses S) : g.Uses S := by
  subst hx; subst hy; exact h

/-- ⚠ **A type argument of a `subst` block is NOT `noSubst`** — the exact
    counterpart of `Coverage.substArg_uses`, which says the same element *is*
    `noDeclSub`.  So the two halves of `GenKinds.noBlock` behave differently on
    reachable chains: `declSub` is vacuous (§73.13), `subst` is not. -/
theorem substArg_not_uses_noSubst {p : Variance} {T_d : TypeDecl} {U : String}
    {βs : List (Option Lifetime)} {σs : List Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv : WfVariance D false p T_d (.adt U βs σs))
    (hwf : (Value.adt U βs σs).WellFormed D T_d.boundTyVarCtx)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))
    (j : Nat) (hj : j < (σs.map (Value.substDecl T_d αs τs)).length)
    (hj' : j < (σs.map (Value.substDecl T_d αs' τs')).length) :
    ¬ (Gen.substArg hv hwf hα hτsh hok ps j hj hj').1.Uses GenKinds.noSubst := by
  simp only [Gen.substArg]
  intro h
  exact castRoots_uses_rev _ _ _ h

end Coverage
end BorrowCheck.BC
