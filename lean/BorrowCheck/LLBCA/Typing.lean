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
  | .lit _ => True
  | .var _ v => v.AllValidLifetimes Γ
  | .tuple vs => Values.AllValidLifetimes Γ vs
  | .mutLoan _ _ α₀ α τ_f τs =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧
      τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .mutBorrow _ α₀ α τ_p v_cur =>
      BC.LftLive Γ α₀ ∧ BC.LftLiveOpt Γ α ∧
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
  | .cyclicMutLoan _ _ α τ_f τs =>
      BC.LftLiveOpt Γ α ∧
      τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .cyclicMutBorrow _ β τ_p τ_c v_cur =>
      BC.LftLiveOpt Γ β ∧ τ_p.AllValidLifetimes Γ ∧ τ_c.AllValidLifetimes Γ ∧
      Value.AllValidLifetimes Γ v_cur
  | .fakeMutLoan α v =>
      BC.LftLiveOpt Γ α ∧ Value.AllValidLifetimes Γ v
  | .shrLoan _ _ α v => BC.LftLiveOpt Γ α ∧ Value.AllValidLifetimes Γ v
  | .shrBorrow _ _ α₀ τ₀ α τ =>
      BC.LftLive Γ α₀ ∧ τ₀.AllValidLifetimes Γ ∧
      BC.LftLiveOpt Γ α ∧ τ.AllValidLifetimes Γ
  | .deadShrBorrow α τ none => BC.LftLiveOpt Γ α ∧ τ.AllValidLifetimes Γ
  | .deadShrBorrow α τ (some v) =>
      BC.LftLiveOpt Γ α ∧ τ.AllValidLifetimes Γ ∧
      Value.AllValidLifetimes Γ v
  | .resBorrow _ _ α₀ α τ_p τs β₀ β τ_f =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧ BC.LftLive Γ β₀ ∧
        BC.LftLiveOpt Γ β ∧ τ_p.AllValidLifetimes Γ ∧
        τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .activatedResBorrow α τ_p β τ_f v_b =>
      BC.LftLiveOpt Γ α ∧ BC.LftLiveOpt Γ β ∧ v_b.AllValidLifetimes Γ ∧
        τ_p.AllValidLifetimes Γ ∧ τ_f.AllValidLifetimes Γ
  | .cyclicResBorrow _ β₀ β τ_f τ_p τs =>
      BC.LftLive Γ β₀ ∧ BC.LftLiveOpt Γ β ∧ τ_f.AllValidLifetimes Γ ∧
        τ_p.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .resLoan _ _ α₀ α τ_p v_c _ β₀ β τ_f τs =>
      BC.LftLive Γ α₀ ∧ BC.LftLiveOpt Γ α ∧
        BC.LftLive Γ β₀ ∧ BC.LftLiveOpt Γ β ∧ v_c.AllValidLifetimes Γ ∧
        τ_p.AllValidLifetimes Γ ∧ τ_f.AllValidLifetimes Γ ∧
        ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      BC.LftLiveOpt Γ α ∧ BC.LftLiveOpt Γ β ∧ v_l.AllValidLifetimes Γ ∧
        τ_p.AllValidLifetimes Γ ∧ τ_c.AllValidLifetimes Γ ∧ τ_f.AllValidLifetimes Γ
  | .cyclicResLoan _ _ β₀ β τ_f τs v_c =>
      BC.LftLive Γ β₀ ∧ BC.LftLive Γ β ∧ v_c.AllValidLifetimes Γ ∧
        τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .box v => Value.AllValidLifetimes Γ v
  | .adt _ _ _ none _ vs => Values.AllValidLifetimes Γ vs
  | .adt _ _ _ (some αs) τs vs =>
      (∀ α ∈ αs, BC.LftLiveOpt Γ α) ∧
      (∀ τ ∈ τs, τ.AllValidLifetimes Γ) ∧ Values.AllValidLifetimes Γ vs
  | .bot none _ => True
  | .bot (some v) _ => Value.AllValidLifetimes Γ v
  | .symbolic _ _ => True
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

/-- `frozen_lifetimes(Γ, v)` — every lifetime occurrence of `v` is empty or
    *frozen* in `Γ`, i.e. `v` has all-valid lifetimes in the context whose live
    set is `Γ`'s frozen set. As for `Value.AllValidLifetimes` itself, the BC type
    carried by a bottom is *not* constrained: it is only a memory-layout witness.

    See `doc/Proofs/llbca.typ` (§ Environments). -/
@[typst "pfrozenlfts" [true, true] false]
def Value.FrozenLifetimes (Γ : BC.LftCtx) (v : Value) : Prop :=
  Value.AllValidLifetimes Γ.frozenOnly v

/-- **Invariant (outer frames are frozen).** Under the ambient lifetime context
    `Γ`, every value bound outside the current frame has frozen lifetimes.
    Bottom layout annotations retain the exemption of `Value.FrozenLifetimes`.

    A lifetime the caller still relies on must, from the callee's point of view,
    outlive the callee's body — which is exactly what `Γ.frozen` means. See
    `doc/Proofs/llbca.typ` (§ Environments). -/
def Env.OuterFramesFrozen (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.outFrames.bindings,
    Value.FrozenLifetimes Γ p.2

/-! ### DocGen annotations -/

end BorrowCheck.LLBCA

end
