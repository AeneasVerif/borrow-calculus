/-
  BorrowCheck.LLBCA.Typing — Typing of an LLBC^α value as a BC type

  `HasType` is defined in `LLBCA.Subtyping`:
    D, Δ, Γ, Α ⊢ v ⊑ τ := BC.Subtype D Δ.toBC Γ Α v.toBC τ
-/
module

public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
/-- `Γ ⊢ valid(v)` — every inspected lifetime is empty or live in `Γ`.
    Bottom and unfolded constructor layout annotations are ignored. -/
@[typst "jallvalid" [true, true]]
def Value.AllValidLifetimes (Γ : BC.LftCtx) : Value → Prop
  | .lit _ _ => True
  | .var _ v => v.AllValidLifetimes Γ
  | .tuple vs => Values.AllValidLifetimes Γ vs
  | .mutLoan _ _ α₀ α τ_f τs =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧
      τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .mutBorrow _ α₀ α τ_p_0 τ_p v_cur =>
      BC.LftLive Γ α₀ ∧ BC.LftLiveOpt Γ α ∧ τ_p_0.AllValidLifetimes Γ ∧
      τ_p.AllValidLifetimes Γ ∧ Value.AllValidLifetimes Γ v_cur
  | .deadMutBorrow α τ_p τ_c none =>
      BC.LftLiveOpt Γ α ∧ τ_p.AllValidLifetimes Γ ∧ τ_c.AllValidLifetimes Γ
  | .deadMutBorrow α τ_p τ_c (some v) =>
      BC.LftLiveOpt Γ α ∧ τ_p.AllValidLifetimes Γ ∧
      τ_c.AllValidLifetimes Γ ∧ Value.AllValidLifetimes Γ v
  | .virtualMutLoan α₀ α v τ_f τs =>
      BC.LftLiveOpt Γ α₀ ∧ BC.LftLiveOpt Γ α ∧
      Value.AllValidLifetimes Γ v ∧
      τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .cyclicMutLoan _ _ Α_c α τ_f τs =>
      BC.LftLiveOpt Γ α ∧ (∀ γ ∈ Α_c, BC.LftLiveOpt Γ γ) ∧
      τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .cyclicMutBorrow _ Α_c β τ_p τ_c v_cur =>
      BC.LftLiveOpt Γ β ∧ (∀ γ ∈ Α_c, BC.LftLiveOpt Γ γ) ∧ τ_p.AllValidLifetimes Γ ∧ τ_c.AllValidLifetimes Γ ∧
      Value.AllValidLifetimes Γ v_cur
  | .fakeMutLoan α v =>
      BC.LftLiveOpt Γ α ∧ Value.AllValidLifetimes Γ v
  | .shrLoan _ _ α v => BC.LftLiveOpt Γ α ∧ Value.AllValidLifetimes Γ v
  | .shrBorrow _ α₀ τ₀ α τ =>
      BC.LftLive Γ α₀ ∧ τ₀.AllValidLifetimes Γ ∧
      BC.LftLiveOpt Γ α ∧ τ.AllValidLifetimes Γ
  | .deadShrBorrow α τ none => BC.LftLiveOpt Γ α ∧ τ.AllValidLifetimes Γ
  | .deadShrBorrow α τ (some v) =>
      BC.LftLiveOpt Γ α ∧ τ.AllValidLifetimes Γ ∧
      Value.AllValidLifetimes Γ v
  | .resBorrow _ _ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧ BC.LftLive Γ β₀ ∧
        BC.LftLiveOpt Γ β ∧ τ_p.AllValidLifetimes Γ ∧ τ_f_0.AllValidLifetimes Γ ∧
        τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .activatedResBorrow α τ_p β τ_f v_b =>
      BC.LftLiveOpt Γ α ∧ BC.LftLiveOpt Γ β ∧ v_b.AllValidLifetimes Γ ∧
        τ_p.AllValidLifetimes Γ ∧ τ_f.AllValidLifetimes Γ
  | .cyclicResBorrow _ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      BC.LftLive Γ β₀ ∧ BC.LftLiveOpt Γ β ∧ (∀ γ ∈ Α_c, BC.LftLiveOpt Γ γ) ∧
        τ_f_0.AllValidLifetimes Γ ∧ τ_f.AllValidLifetimes Γ ∧
        τ_p.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .resLoan _ _ α₀ α τ_p v_c _ β₀ β τ_f τs =>
      BC.LftLive Γ α₀ ∧ BC.LftLiveOpt Γ α ∧
        BC.LftLive Γ β₀ ∧ BC.LftLiveOpt Γ β ∧ v_c.AllValidLifetimes Γ ∧
        τ_p.AllValidLifetimes Γ ∧ τ_f.AllValidLifetimes Γ ∧
        ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      BC.LftLiveOpt Γ α ∧ BC.LftLiveOpt Γ β ∧ v_l.AllValidLifetimes Γ ∧
        τ_p.AllValidLifetimes Γ ∧ τ_c.AllValidLifetimes Γ ∧ τ_f.AllValidLifetimes Γ
  | .cyclicResLoan _ _ Α_c β₀ β τ_f τs v_c =>
      BC.LftLive Γ β₀ ∧ BC.LftLive Γ β ∧ (∀ γ ∈ Α_c, BC.LftLiveOpt Γ γ) ∧ v_c.AllValidLifetimes Γ ∧
        τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .box v => Value.AllValidLifetimes Γ v
  | .adt _ _ _ none _ vs => Values.AllValidLifetimes Γ vs
  | .adt _ _ _ (some αs) τs vs =>
      (∀ α ∈ αs, BC.LftLiveOpt Γ α) ∧
      (∀ τ ∈ τs, τ.AllValidLifetimes Γ) ∧ Values.AllValidLifetimes Γ vs
  | .bot none _ => True
  | .bot (some v) _ => Value.AllValidLifetimes Γ v
  | .ifThenElse _ _ v τ => v.AllValidLifetimes Γ ∧ τ.AllValidLifetimes Γ

def Values.AllValidLifetimes (Γ : BC.LftCtx) : List Value → Prop
  | [] => True
  | v :: vs =>
      Value.AllValidLifetimes Γ v ∧ Values.AllValidLifetimes Γ vs
end

/-- `Γ ⊢ valid(Ω)` — every binding value has only valid lifetime occurrences. -/
@[typst "jallvalid" [true, true]]
def Env.AllValidLifetimes (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, Value.AllValidLifetimes Γ p.2

mutual
/-- `v` with the lifetime of every hidden shared loan replaced by `∅`. -/
def Value.eraseHiddenLoanLifetimes : Value → Value
  | .var a v => .var a v.eraseHiddenLoanLifetimes
  | .tuple vs => .tuple (Values.eraseHiddenLoanLifetimes vs)
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v => .mutBorrow ℓ α₀ α τ_p_0 τ_p v.eraseHiddenLoanLifetimes
  | .deadMutBorrow α τ_p τ_c (some v) =>
      .deadMutBorrow α τ_p τ_c (some v.eraseHiddenLoanLifetimes)
  | .cyclicMutBorrow ℓ Α_c β τ_p τ_c v =>
      .cyclicMutBorrow ℓ Α_c β τ_p τ_c v.eraseHiddenLoanLifetimes
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α v.eraseHiddenLoanLifetimes τ_f τs
  | .fakeMutLoan α v => .fakeMutLoan α v.eraseHiddenLoanLifetimes
  | .shrLoan vis ℓ α v =>
      .shrLoan vis ℓ (if vis then α else none) v.eraseHiddenLoanLifetimes
  | .deadShrBorrow α τ (some v) => .deadShrBorrow α τ (some v.eraseHiddenLoanLifetimes)
  | .activatedResBorrow α τ_p β τ_f v_b =>
      .activatedResBorrow α τ_p β τ_f v_b.eraseHiddenLoanLifetimes
  | .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      .resLoan res ℓ α₀ α τ_p v_c.eraseHiddenLoanLifetimes vis β₀ β τ_f τs
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      .activatedResLoan α τ_p τ_c β τ_f v_l.eraseHiddenLoanLifetimes
  | .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c.eraseHiddenLoanLifetimes
  | .box v => .box v.eraseHiddenLoanLifetimes
  | .adt T n cons αs? τs vs => .adt T n cons αs? τs (Values.eraseHiddenLoanLifetimes vs)
  | .bot (some v) τ => .bot (some v.eraseHiddenLoanLifetimes) τ
  | .ifThenElse s b v τ => .ifThenElse s b v.eraseHiddenLoanLifetimes τ
  | v@(.lit ..) | v@(.mutLoan ..) | v@(.cyclicMutLoan ..) | v@(.shrBorrow ..)
  | v@(.deadMutBorrow _ _ _ none) | v@(.deadShrBorrow _ _ none) | v@(.resBorrow ..)
  | v@(.cyclicResBorrow ..) | v@(.bot none _) => v

def Values.eraseHiddenLoanLifetimes : List Value → List Value
  | [] => []
  | v :: vs => v.eraseHiddenLoanLifetimes :: Values.eraseHiddenLoanLifetimes vs
end

mutual
/-- `v` with the set `Α_c` stored in every cyclic value replaced by `∅`. -/
def Value.eraseCyclicSets : Value → Value
  | .var a v => .var a v.eraseCyclicSets
  | .tuple vs => .tuple (Values.eraseCyclicSets vs)
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v => .mutBorrow ℓ α₀ α τ_p_0 τ_p v.eraseCyclicSets
  | .deadMutBorrow α τ_p τ_c (some v) =>
      .deadMutBorrow α τ_p τ_c (some v.eraseCyclicSets)
  | .cyclicMutLoan vis ℓ _ α τ_f τs => .cyclicMutLoan vis ℓ ∅ α τ_f τs
  | .cyclicMutBorrow ℓ _ β τ_p τ_c v =>
      .cyclicMutBorrow ℓ ∅ β τ_p τ_c v.eraseCyclicSets
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α v.eraseCyclicSets τ_f τs
  | .fakeMutLoan α v => .fakeMutLoan α v.eraseCyclicSets
  | .shrLoan vis ℓ α v => .shrLoan vis ℓ α v.eraseCyclicSets
  | .deadShrBorrow α τ (some v) => .deadShrBorrow α τ (some v.eraseCyclicSets)
  | .activatedResBorrow α τ_p β τ_f v_b =>
      .activatedResBorrow α τ_p β τ_f v_b.eraseCyclicSets
  | .cyclicResBorrow ℓ _ β₀ β τ_f_0 τ_f τ_p τs =>
      .cyclicResBorrow ℓ ∅ β₀ β τ_f_0 τ_f τ_p τs
  | .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      .resLoan res ℓ α₀ α τ_p v_c.eraseCyclicSets vis β₀ β τ_f τs
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      .activatedResLoan α τ_p τ_c β τ_f v_l.eraseCyclicSets
  | .cyclicResLoan vis ℓ _ β₀ β τ_f τs v_c =>
      .cyclicResLoan vis ℓ ∅ β₀ β τ_f τs v_c.eraseCyclicSets
  | .box v => .box v.eraseCyclicSets
  | .adt T n cons αs? τs vs => .adt T n cons αs? τs (Values.eraseCyclicSets vs)
  | .bot (some v) τ => .bot (some v.eraseCyclicSets) τ
  | .ifThenElse s b v τ => .ifThenElse s b v.eraseCyclicSets τ
  | v@(.lit ..) | v@(.mutLoan ..) | v@(.shrBorrow ..)
  | v@(.deadMutBorrow _ _ _ none) | v@(.deadShrBorrow _ _ none) | v@(.resBorrow ..)
  | v@(.bot none _) => v

def Values.eraseCyclicSets : List Value → List Value
  | [] => []
  | v :: vs => v.eraseCyclicSets :: Values.eraseCyclicSets vs
end

/-- `frozen_lifetimes(Γ, v)` — every lifetime occurrence of `v` is empty or
    *frozen* in `Γ`, i.e. `v` has all-valid lifetimes in the context whose live
    set is `Γ`'s frozen set, except the lifetimes of hidden shared loans, which
    are invisible to BC, and the sets `Α_c` stored in cyclic values, which BC
    does not see either. As for `Value.AllValidLifetimes` itself, the BC type
    carried by a bottom is *not* constrained: it is only a memory-layout witness.

    See `doc/Proofs/llbca.typ` (§ Environments). -/
@[typst "pfrozenlfts" [true, true] false]
def Value.FrozenLifetimes (Γ : BC.LftCtx) (v : Value) : Prop :=
  Value.AllValidLifetimes Γ.frozenOnly v.eraseHiddenLoanLifetimes.eraseCyclicSets

/-- **Invariant (outer frames are frozen).** Under the ambient lifetime context
    `Γ`, every value bound outside the current frame has frozen lifetimes.
    Bottom layout annotations, hidden shared loans and stored cyclic sets retain
    the exemptions of `Value.FrozenLifetimes`.

    A lifetime the caller still relies on must, from the callee's point of view,
    outlive the callee's body — which is exactly what `Γ.frozen` means. See
    `doc/Proofs/llbca.typ` (§ Environments). -/
def Env.OuterFramesFrozen (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.outFrames.bindings,
    Value.FrozenLifetimes Γ p.2

/-! ### DocGen annotations -/

end BorrowCheck.LLBCA

end
