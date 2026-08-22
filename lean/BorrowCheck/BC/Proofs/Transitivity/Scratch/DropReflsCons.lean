/-
  Scratch.DropReflsCons — making the `cons`-ness of normalisation's output `[MC]`.

  Additive.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ No shipped file edited.

  The fact under test, previously `[D]` only:

  > `GenChain.dropRefls`' `.inr` branch always carries a `cons` chain — so the
  > chain `composeFuel` dispatches on is never a one-element chain.

  ⚠ Route 2 as requested: no induction over the *function*, only `cases`/`split`
  on its result, plus induction on the **fuel**, which is an ordinary `Nat`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

namespace BorrowCheck.BC
namespace DropReflsCons

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-- The chain has at least two elements. -/
def _root_.BorrowCheck.BC.GenChain.IsCons :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single _ => False
  | _, _, .cons _ _ => True

@[simp] theorem isCons_cons {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) : (GenChain.cons g t).IsCons := trivial

@[simp] theorem not_isCons_single {a b : Value} (g : Gen D Δ Γ p a b) :
    ¬ (GenChain.single g).IsCons := id

/-- ⚠⚠ **THE FACT, machine-checked.**

    Stated as an *implication* rather than as a `match` on the result: a `match`
    in the goal makes `split` pick the outermost one, which is the statement's
    own, not the definition's.  As an implication the equation lands in a
    hypothesis and `split at` reaches the definition's matches.

    ⚠ Route 2 as asked: **no induction over the function.**  Induction is on the
    fuel `n`, an ordinary `Nat`; `GenChain.dropRefls` is only ever `split at`. -/
theorem dropRefls_inr_isCons :
    ∀ (n : Nat) {a b : Value} (c : GenChain D Δ Γ p a b)
      (hnorm : c.Normal) (h : c.decl + c.mass < n) (w : _),
      GenChain.dropRefls n c hnorm h = .inr w → w.1.IsCons
  | 0, _, _, _, _, h, _, _ => absurd h (by omega)
  | n + 1, _, _, c, hnorm, h, w, hw => by
      cases c with
      | single g =>
          simp only [GenChain.dropRefls] at hw
          exact absurd hw (by simp)
      | cons g c' =>
          simp only [GenChain.dropRefls] at hw
          split at hw
          · cases hw; exact trivial
          · rename_i w' hdc
            split at hw
            · simp at hw
            · rename_i r hrec
              cases hw
              exact dropRefls_inr_isCons n w'.1 _ _ r hrec

/-- ✅ **The dispatched chain is never a one-element chain** — the form the
    coverage assembly needs.  Follows from the above plus the fact that
    `GenChain.normaliseFull`'s and `normaliseFullFlip`'s `.inr` payloads are
    `dropRefls`' own (they thread it through unchanged).  ⚠ Stated here only for
    `dropRefls`; the transport through `normalize`/`pushFlips` is length-neutral
    but is **not** proved here — see the report. -/
theorem dropRefls_isCons_of_mem {a b : Value} (n : Nat)
    (c : GenChain D Δ Γ p a b) (hnorm : c.Normal) (h : c.decl + c.mass < n)
    (w : _) (hw : GenChain.dropRefls n c hnorm h = .inr w) :
    ¬ ∃ g : Gen D Δ Γ p a b, w.1 = GenChain.single g := by
  rintro ⟨g, hg⟩
  have := dropRefls_inr_isCons n c hnorm h w hw
  rw [hg] at this
  exact this


/-! # §2 — from `dropRefls` to what `composeFuel` actually dispatches on

⚠ **Only ONE of the two anticipated sub-facts is needed.**
`GenChain.normaliseFull`'s `.inr` payload is *always* a `dropRefls` `.inr`
payload (`Step/Normalise.lean:735-748`): the `handOut = .inl` branch recurses and
forwards, the `handOut = .inr` branch **returns `dropRefls`' result directly**.
Since `dropRefls_inr_isCons` is **unconditional in its input**, `handOut`
length-neutrality never has to be proved. -/

/-- ✅ `normaliseFull`'s `.inr` payload is a `cons`. -/
theorem normaliseFull_inr_isCons :
    ∀ (n : Nat) {a b : Value} (c : GenChain D Δ Γ p a b) (h : c.decl < n) (w : _),
      GenChain.normaliseFull n c h = .inr w → w.1.IsCons
  | 0, _, _, _, h, _, _ => absurd h (by omega)
  | n + 1, _, _, c, h, w, hw => by
      simp only [GenChain.normaliseFull] at hw
      split at hw
      · rename_i w' hho
        split at hw
        · simp at hw
        · rename_i r hrec
          cases hw
          exact normaliseFull_inr_isCons n w'.1 _ r hrec
      · exact dropRefls_inr_isCons _ _ _ _ w hw

/-- ✅ **`pushFlipStep` is length-neutral.**  Every `.inl` payload of the `cons`
    case is itself a `cons`; the `single` case is vacuous. -/
theorem pushFlipStep_inl_isCons :
    ∀ {a b : Value} (c : GenChain D Δ Γ p a b) (hn : c.Normal) (hr : c.NoRefl)
      (w : _), GenChain.pushFlipStep c hn hr = .inl w → c.IsCons → w.1.IsCons
  | _, _, .single g, hn, hr, w, hw, hc => absurd hc id
  | _, _, .cons g t, hn, hr, w, hw, _ => by
      simp only [GenChain.pushFlipStep] at hw
      split at hw
      · simp at hw
      · cases hw; exact trivial
      · cases hw; exact trivial
      · cases hw; exact trivial

/-- ✅ **`pushFlips` is length-neutral.** -/
theorem pushFlips_isCons :
    ∀ (n : Nat) {a b : Value} (c : GenChain D Δ Γ p a b) (hn : c.Normal)
      (hr : c.NoRefl) (h : c.flipCount < n),
      c.IsCons → (GenChain.pushFlips n c hn hr h).1.IsCons
  | 0, _, _, _, _, _, h, _ => absurd h (by omega)
  | n + 1, _, _, c, hn, hr, h, hc => by
      simp only [GenChain.pushFlips]
      split
      · exact hc
      · rename_i v hstep
        exact pushFlips_isCons n v.1 _ _ _
          (pushFlipStep_inl_isCons c hn hr v hstep hc)

/-- ✅✅ **THE FORM THE ASSEMBLY NEEDS.**  The chain `composeFuel` dispatches on
    is never a one-element chain — for an **arbitrary** input chain, with no
    hypothesis on its shape.

    ⚠ This is **not** `GlobalCoverage.normaliseFullFlip_eq_self`: that lemma
    *assumes* its input is `cons g t` and already `Normal ∧ NoRefl ∧ FlipFree`,
    and concludes normalisation is the identity on it.  Cons-ness is its
    **hypothesis**.  Here it is the **conclusion**. -/
theorem normaliseFullFlip_inr_isCons (n : Nat) {a b : Value}
    (c : GenChain D Δ Γ p a b) (h : c.decl < n) (w : _)
    (hw : GenChain.normaliseFullFlip n c h = .inr w) : w.1.IsCons := by
  simp only [GenChain.normaliseFullFlip] at hw
  split at hw
  · simp at hw
  · rename_i v hnf
    cases hw
    exact pushFlips_isCons _ v.1 _ _ _ (normaliseFull_inr_isCons n c h v hnf)


/-! # §3 — ⚠ bearing on the wall endgame: `pairRewrite?` declines on head rule alone

**[D]** `SubtypeT.pairRewrite?` (`Step/Loans.lean:2650-2780`) is
`cases hg with` over exactly **five** outer rules — `mutLoanSame`, `mutLoan`,
`mutLoanRight`, `shrLoanRight`, `shrLoan` — and then `| _ => exact none`.
**The ADT family (`adt`, `cons`, `consAdt`, `adtStruct`) is not among them.**

So on the §36.2 wall (`cons → adt`), the redex layer declines **on the left
element's rule alone** — the same "head constructors only" argument F1 used for
its fourteen `forgetDispatch` arms. -/

/-- ✅ **`SubtypeT.pairRewrite?` declines whenever the LEFT derivation is
    `Subtype-Adt`** — for an arbitrary right derivation, by `rfl`. -/
theorem pairRewrite?_none_of_adtLeft {a m b : Value} {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv : a = .adt T αs τs) (hv' : m = .adt T αs' τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] τs'[j])
    (hh : SubtypeT D Δ Γ m b) :
    SubtypeT.pairRewrite?
      (SubtypeT.adt hv hv' hlenα hα hlenτ hτ) hh = none := rfl

/-- ✅ …and whenever it is `Subtype-Cons-Adt`, the rule whose endpoints are
    literally `cons → adt` — the wall's own left element. -/
theorem pairRewrite?_none_of_consAdtLeft {a m b : Value} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' υs : List Value} {τf : List Value}
    (st : Nat) (hv : a = .cons T n αs τs υs) (hv' : m = .adt T αs' τs')
    (hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlenυ : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k])
    (hh : SubtypeT D Δ Γ m b) :
    SubtypeT.pairRewrite?
      (SubtypeT.consAdt st hv hv' hadt hn hft hlenυ hf) hh = none := rfl

end DropReflsCons
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.DropReflsCons.dropRefls_inr_isCons
#print axioms BorrowCheck.BC.DropReflsCons.normaliseFull_inr_isCons
#print axioms BorrowCheck.BC.DropReflsCons.pushFlipStep_inl_isCons
#print axioms BorrowCheck.BC.DropReflsCons.pushFlips_isCons
#print axioms BorrowCheck.BC.DropReflsCons.normaliseFullFlip_inr_isCons
#print axioms BorrowCheck.BC.DropReflsCons.pairRewrite?_none_of_adtLeft
#print axioms BorrowCheck.BC.DropReflsCons.pairRewrite?_none_of_consAdtLeft
end Audit
