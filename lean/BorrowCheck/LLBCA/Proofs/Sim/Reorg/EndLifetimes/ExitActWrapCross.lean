module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.LoanSpineCross

/-!
# The crossings of the activated WRAP (design v17 R27.13 §1 item 1, "crossTracked twin")

`Env.ActWrapStep` writes `⊥(some n) τ_b` at the loan spine `P` of an activated content `c`. The
mutable borrows `E` it crosses (between `c` and `n`) sit inside an activated content, so they are
header-less (`Env.BCHeaderAt`: an activated node is not visible) and keep **stored** forms
`Θ ⊢ w_E : τ_E`; the WRAP must re-establish them: the loan-spine crossing premise
(`Value.LoanSpineCrossTracked`, w1's plug-in form, `LoanSpineCross.lean`), with `u`'s stored type
as the header.

Unlike a NORM (whose leaf is a subtype of the old node, `Value.LoanSpineCrossFact.of_le`), the
leaf `⊥ τ_b` of a WRAP is no subtype of the node's BC view. A crossing survives exactly when the
crossed promise has a `⊥` at the image of the rest of the path (the loan-spine analogue of the
post-phase wrap's `Cross′`, `WrapCrossPre`): Subtype-Bot-Bot there
(`Value.LoanSpineCrossFact.of_botAt`, `BC.SubtypeTF.replaceBot`).

* `Value.LoanSpineCrossFact.of_botAt`: the crossing fact of one crossed borrow whose content
  reaches `n` along a structural path where its promise has `⊥ A`, `A ~ ⊥ τ_b`;
* `Value.WrapSpineBot`: that premise for every selected crossed borrow;
* `Value.LoanSpineCrossTracked.of_wrapBot`: the plug-in form from it;
* `Env.ActWrapStep.crossTracked`: the twin of `Env.ActNormStep.crossTracked`.

Proof-only. No rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **One WRAP crossing at a `⊥` of the crossed promise**: a crossed borrow of content `w` and
    promise `τ` keeps its form `Θ ⊢ w : τ` when `n`, at the structural path `S` of `w`, is wrapped
    as `⊥(some n) τ_b` (`n ~ τ_b`) and `τ` has `⊥ A` at the image of `S` with `A ~ ⊥ τ_b`
    (Subtype-Bot-Bot, `BC.SubtypeTF.replaceBot_wrp`); the borrows crossed by `S` in `toBC w`
    have a `⊥` in their promise at the image of the rest of `S` (`hbp`, the crossing fact at a
    Dead-Right crossing). -/
theorem Value.LoanSpineCrossFact.of_botAt (hD : D.WellFormed) {Θ : LftCtx} {w n : Value}
    {S : PathElems} {τ τ_b A : BC.Ty} (hwfσ : w.toBC.WellFormed D Δ.toBC)
    (hS : w.StructAlong S) (hr : Read w S n) (hτwf : τ.WellFormed D Δ.toBC)
    (hτS : BC.Ty.StructAt τ (PathElems.toBCS S) (.bot A)) (hc : BC.Compat D A (.bot τ_b))
    (hcn : BC.Compat D n.toBC τ_b)
    (hbp : BC.Ty.BotPromisesAlong D τ_b w.toBC (PathElems.toBCS S)) :
    Value.LoanSpineCrossFact D Δ Θ w S (.bot (some n) τ_b) τ := by
  intro w' hw h
  have hrep := Write.toBC_replaceAt_struct S hS hr hw
  simp only [Value.toBC] at hrep
  exact (BC.SubtypeTF.replaceBot_wrp hD hc hcn hrep hwfσ (h.toTransFree hD hwfσ) hτwf hτS
    fun _ => hbp).toSubtype

/-- Proof-only: **the WRAP crossing premise** for every crossed borrow selected by `Sel`: its
    content reaches the wrapped node along a structural path, at whose image its promise has a
    `⊥ A` with `A ~ ⊥ τ_b`, and every mutable borrow crossed below it in the content's BC view has
    a `⊥` in its promise at the image of the rest of the path (`BC.Ty.BotPromisesAlong`: the
    crossing fact at a nested Dead-Right crossing, `reports/bc3-inv-deadright.md` #18).
    Crossings whose rest of path goes through a shared, fake or reserved loan or a conditional
    are **not** covered here (open in this file); see `Env.ActWrapStep.crossTracked_img`
    (`ExitActWrapImg.lean`) for the loan-spine form. -/
def Value.WrapSpineBot (D : BC.DeclCtx) (Sel : PathElems → Lifetime → Option Lifetime → Prop)
    (f : Value) (P : PathElems) (τ_b : BC.Ty) : Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value), P = P₁ ++ .deref :: P₂ →
    Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Sel P₁ α₀ α →
    w.StructAlong P₂ ∧ (∃ A, BC.Ty.StructAt τ_p (PathElems.toBCS P₂) (.bot A) ∧
      BC.Compat D A (.bot τ_b)) ∧ BC.Ty.BotPromisesAlong D τ_b w.toBC (PathElems.toBCS P₂)

/-- **Every crossing of a WRAP, in the plug-in form** (`Value.LoanSpineCrossTracked`), in every
    clause context, from the WRAP crossing premise: the twin of
    `Value.LoanSpineCrossTracked.of_hiddenFree`. -/
theorem Value.LoanSpineCrossTracked.of_wrapBot (hD : D.WellFormed)
    {Sel : PathElems → Lifetime → Option Lifetime → Prop}
    {Θs : Lifetime → Option Lifetime → LftCtx → Prop} {f n : Value} {P : PathElems}
    {τ_b : BC.Ty} (hr : Read f P n) (hcn : BC.Compat D n.toBC τ_b)
    (hwf : ∀ P₁ P₂ ℓ' α₀' α' τ0' τ' w, P = P₁ ++ .deref :: P₂ →
      Read f P₁ (.mutBorrow ℓ' α₀' α' τ0' τ' w) →
      w.toBC.WellFormed D Δ.toBC ∧ τ'.WellFormed D Δ.toBC)
    (hcross : Value.WrapSpineBot D Sel f P τ_b) :
    Value.LoanSpineCrossTracked D Δ Sel Θs f P (.bot (some n) τ_b) := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hPe hr₁ hsel Θ _
  obtain ⟨hS, ⟨A, hτS, hc⟩, hbp⟩ := hcross P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hPe hr₁ hsel
  obtain ⟨hwσ, hτ⟩ := hwf P₁ P₂ _ _ _ _ _ _ hPe hr₁
  subst hPe
  obtain ⟨y, hy, hyr⟩ := Read.split hr
  cases Read.det hy hr₁
  obtain ⟨c, hc', hrc⟩ := Read.cons_iff.mp hyr
  simp only [Value.childAt, Option.some.injEq] at hc'
  subst hc'
  exact Value.LoanSpineCrossFact.of_botAt hD hwσ hS hrc hτ hτS hc hcn hbp

/-- **The activated WRAP crossing** (R27.13 §1 item 1, the twin of `Env.ActNormStep.crossTracked`):
    an `Env.ActWrapStep` wraps `n` along the loan spine `P` of an activated node's content `c`
    (header-less: every borrow crossed there has a stored form). Each selected crossing is
    harmless, in every clause context, under the WRAP crossing premise `Value.WrapSpineBot`. -/
theorem Env.ActWrapStep.crossTracked {Γ : LftCtx} {i : Nat} {Ω Ω' : Env}
    (h : Env.ActWrapStep D Δ Γ i Ω Ω') :
    ∃ (x : String) (root out : Value) (Q : PathElems) (u c c' : Value) (τ_s : BC.Ty)
      (P : PathElems) (n : Value) (τ_b : BC.Ty),
      Ω.bindings[i]? = some (.named x, root) ∧ Read root Q u ∧ u.childAt .loan = some c ∧
      Write root Q (u.actSet c') out ∧ u.actStored = some τ_s ∧
      c.LoanSpineAlong false P ∧ Read c P n ∧ Write c P (.bot (some n) τ_b) c' ∧
      Ω' = Ω.update i out ∧
      ∀ (Sel : PathElems → Lifetime → Option Lifetime → Prop)
        (Θs : Lifetime → Option Lifetime → LftCtx → Prop), D.WellFormed →
        (∀ P₁ P₂ ℓ' α₀' α' τ0' τ' w', P = P₁ ++ .deref :: P₂ →
          Read c P₁ (.mutBorrow ℓ' α₀' α' τ0' τ' w') →
          w'.toBC.WellFormed D Δ.toBC ∧ τ'.WellFormed D Δ.toBC) →
        Value.WrapSpineBot D Sel c P τ_b →
        c.LoanSpineCrossTracked D Δ Sel Θs P (.bot (some n) τ_b) := by
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, hP, hrc,
    hwP, -, -, hcomp, -, -, hΩ⟩ := h
  exact ⟨x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, hrK, hc, hwK, hs, hP, hrc, hwP, hΩ,
    fun Sel Θs hD hwf hcross => Value.LoanSpineCrossTracked.of_wrapBot hD hrc hcomp hwf
      hcross⟩

/-- A folded spine continues along any prefix. -/
theorem Value.FoldedSpineAlong.prefix :
    ∀ (P₁ : PathElems) {P₂ : PathElems} {v : Value}, v.FoldedSpineAlong (P₁ ++ P₂) →
      v.FoldedSpineAlong P₁
  | [], _, _, _ => trivial
  | e :: P₁, P₂, v, h => by
      cases v with
      | box w =>
          cases e with
          | deref => exact Value.FoldedSpineAlong.prefix P₁ (v := w) h
          | _ => exact h.elim
      | mutBorrow _ _ _ _ _ w =>
          cases e with
          | deref => exact Value.FoldedSpineAlong.prefix P₁ (v := w) h
          | _ => exact h.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP⟩ := h
              exact ⟨w, hw, Value.FoldedSpineAlong.prefix P₁ hP⟩
          | _ => exact h.elim
      | adt T n cons αs τs vs ηs ζ φ =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP⟩ := h
              exact ⟨w, hw, Value.FoldedSpineAlong.prefix P₁ hP⟩
          | _ => exact h.elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP⟩ := h
              exact ⟨w, hw, Value.FoldedSpineAlong.prefix P₁ hP⟩
          | _ => exact h.elim
      | fakeMutLoan _ w =>
          cases e with
          | loan => exact Value.FoldedSpineAlong.prefix P₁ (v := w) h
          | _ => exact h.elim
      | shrLoan _ _ _ w =>
          cases e with
          | loan => exact Value.FoldedSpineAlong.prefix P₁ (v := w) h
          | _ => exact h.elim
      | resLoan res _ _ _ _ w _ _ _ _ _ =>
          cases res with
          | true =>
              cases e with
              | loan => exact Value.FoldedSpineAlong.prefix P₁ (v := w) h
              | _ => exact h.elim
          | false =>
              cases e with
              | _ => exact h.elim
      | activatedResLoan _ _ _ _ _ w =>
          cases e with
          | loan => exact Value.FoldedSpineAlong.prefix P₁ (v := w) h
          | _ => exact h.elim
      | activatedResBorrow _ _ _ _ w =>
          cases e with
          | loan => exact Value.FoldedSpineAlong.prefix P₁ (v := w) h
          | _ => exact h.elim
      | ifThenElse _ _ w _ _ =>
          cases e with
          | ifThenElse => exact Value.FoldedSpineAlong.prefix P₁ (v := w) h
          | _ => exact h.elim
      | _ =>
          cases e with
          | _ => exact h.elim

/-- **The `hwf` of `Env.ActWrapStep.crossTracked` / `Value.LoanSpineCrossTracked.of_wrapBot`**:
    every borrow crossed along a loan spine `P` of a well-formed value (a prefix `P₁` with
    `P = P₁ ++ deref :: P₂`, along which the spine is folded, `Value.FoldedSpineAlong.prefix`) has
    a well-formed BC content and promise. -/
theorem Value.WellFormed.crossed_mutBorrow_wf {Γ : LftCtx} {Α : BC.LftSet} {ad : Bool}
    (hD : D.WellFormed) {f : Value} {P : PathElems} {act : Bool} (hP : f.LoanSpineAlong act P)
    (hwf : f.WellFormed D Δ Γ Α ad) :
    ∀ P₁ P₂ ℓ α₀ α τ_p_0 τ_p w, P = P₁ ++ .deref :: P₂ →
      Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      w.toBC.WellFormed D Δ.toBC ∧ τ_p.WellFormed D Δ.toBC := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hPe hr
  subst hPe
  have hF : f.FoldedSpineAlong P₁ :=
    Value.FoldedSpineAlong.prefix P₁ (Value.LoanSpineAlong.foldedSpine _ hP)
  have h := Value.WellFormed.read_at_spine hr hwf hF
  exact ⟨(h.2.2.2.1.weak hD).toBCWF, h.2.2.2.2⟩

end BorrowCheck.LLBCA

end
