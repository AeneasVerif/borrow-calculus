/-
  BorrowCheck.LLBCA.Typing — Typing of an LLBC^α value as a BC type

  `HasType` is defined in `LLBCA.Subtyping`:
    has_type(D, Δ, Γ, Α, v, τ) := HasTypeY D Δ (ext Γ) Α hidden(v) hidden(v) v τ
  (the positional budgeted typing judgement, both root budgets `hidden(v)`)
-/
module

public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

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
  | .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v.eraseHiddenLoanLifetimes
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α v.eraseHiddenLoanLifetimes τ_f τs
  | .fakeMutLoan α v => .fakeMutLoan α v.eraseHiddenLoanLifetimes
  | .shrLoan vis ℓ α v =>
      .shrLoan vis ℓ (if vis then α else none) v.eraseHiddenLoanLifetimes
  | .activatedResBorrow α τ_p β τ_f v_b =>
      .activatedResBorrow α τ_p β τ_f v_b.eraseHiddenLoanLifetimes
  | .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      .resLoan res ℓ α₀ α τ_p v_c.eraseHiddenLoanLifetimes vis β₀ β τ_f τs
  | .activatedResLoan α τ_p τ_c β τ_f v_l ηs =>
      .activatedResLoan α τ_p τ_c β τ_f v_l.eraseHiddenLoanLifetimes ηs
  | .ghost v ηs => .ghost v.eraseHiddenLoanLifetimes ηs
  | .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c.eraseHiddenLoanLifetimes
  | .box v => .box v.eraseHiddenLoanLifetimes
  | .adt T n cons αs? τs vs ηs =>
      .adt T n cons αs? τs (Values.eraseHiddenLoanLifetimes vs) ηs
  | .bot (some v) τ => .bot (some v.eraseHiddenLoanLifetimes) τ
  | .ifThenElse s b v τ_i_0 τ => .ifThenElse s b v.eraseHiddenLoanLifetimes τ_i_0 τ
  | v@(.lit ..) | v@(.mutLoan ..) | v@(.cyclicMutLoan ..) | v@(.shrBorrow ..)
  | v@(.deadMutBorrow ..) | v@(.deadShrBorrow ..) | v@(.resBorrow ..)
  | v@(.cyclicResBorrow ..) | v@(.bot none _) | v@(.fnPtr ..) => v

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
  | .cyclicMutLoan vis ℓ _ α τ_f τs => .cyclicMutLoan vis ℓ ∅ α τ_f τs
  | .cyclicMutBorrow ℓ _ β τ_p_0 τ_p τ_c_0 τ_c v =>
      .cyclicMutBorrow ℓ ∅ β τ_p_0 τ_p τ_c_0 τ_c v.eraseCyclicSets
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α v.eraseCyclicSets τ_f τs
  | .fakeMutLoan α v => .fakeMutLoan α v.eraseCyclicSets
  | .shrLoan vis ℓ α v => .shrLoan vis ℓ α v.eraseCyclicSets
  | .activatedResBorrow α τ_p β τ_f v_b =>
      .activatedResBorrow α τ_p β τ_f v_b.eraseCyclicSets
  | .cyclicResBorrow ℓ _ β₀ β τ_f_0 τ_f τ_p τs =>
      .cyclicResBorrow ℓ ∅ β₀ β τ_f_0 τ_f τ_p τs
  | .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      .resLoan res ℓ α₀ α τ_p v_c.eraseCyclicSets vis β₀ β τ_f τs
  | .activatedResLoan α τ_p τ_c β τ_f v_l ηs =>
      .activatedResLoan α τ_p τ_c β τ_f v_l.eraseCyclicSets ηs
  | .ghost v ηs => .ghost v.eraseCyclicSets ηs
  | .cyclicResLoan vis ℓ _ β₀ β τ_f τs v_c =>
      .cyclicResLoan vis ℓ ∅ β₀ β τ_f τs v_c.eraseCyclicSets
  | .box v => .box v.eraseCyclicSets
  | .adt T n cons αs? τs vs ηs => .adt T n cons αs? τs (Values.eraseCyclicSets vs) ηs
  | .bot (some v) τ => .bot (some v.eraseCyclicSets) τ
  | .ifThenElse s b v τ_i_0 τ => .ifThenElse s b v.eraseCyclicSets τ_i_0 τ
  | v@(.lit ..) | v@(.mutLoan ..) | v@(.shrBorrow ..)
  | v@(.deadMutBorrow ..) | v@(.deadShrBorrow ..) | v@(.resBorrow ..)
  | v@(.bot none _) | v@(.fnPtr ..) => v

def Values.eraseCyclicSets : List Value → List Value
  | [] => []
  | v :: vs => v.eraseCyclicSets :: Values.eraseCyclicSets vs
end

/-- The frozen context of `Γ` (`BC.LftCtx.frozenOnly`) in which the hidden
    lifetimes are live as well. -/
noncomputable def LftCtx.frozenOrHidden (Γ : LftCtx) : BC.LftCtx :=
  { Γ.toLftCtx.frozenOnly with
    live := Γ.toLftCtx.frozenOnly.live ∪ Γ.hidden
    frozenLive := fun _ h => Finset.mem_union_left _ (Γ.toLftCtx.frozenOnly.frozenLive h)
    liveValid := fun c hc =>
      ⟨Finset.mem_union_left _ (Γ.toLftCtx.frozenOnly.liveValid c hc).1,
        Finset.mem_union_left _ (Γ.toLftCtx.frozenOnly.liveValid c hc).2⟩ }

/-- `frozen_lifetimes(Γ, v)` — every lifetime occurrence of `v` is empty or
    *frozen* in `Γ`, i.e. `v` has all-valid lifetimes in the context whose live
    set is `Γ`'s frozen set, except the lifetimes of hidden shared loans, which
    are invisible to BC, and the sets `Α_c` stored in cyclic values, which BC
    does not see either, and the hidden lifetimes (`Γ.hidden`, § Lifetime
    contexts), which are made live in that context. As for
    `Value.AllValidLifetimes` itself, the BC type carried by a bottom is *not*
    constrained: it is only a memory-layout witness.

    See `doc/Proofs/llbca.typ` (§ Environments). -/
@[typst "pfrozenlfts" [true, true] false]
def Value.FrozenLifetimes (Γ : LftCtx) (v : Value) : Prop :=
  Value.AllValidLifetimes Γ.frozenOrHidden v.eraseHiddenLoanLifetimes.eraseCyclicSets

/-- **Invariant (outer frames are frozen).** Under the ambient lifetime context
    `Γ`, every value bound outside the current frame has frozen lifetimes.
    Bottom layout annotations, hidden shared loans, stored cyclic sets and the
    hidden lifetimes retain the exemptions of `Value.FrozenLifetimes`.

    A lifetime the caller still relies on must, from the callee's point of view,
    outlive the callee's body — which is exactly what `Γ.frozen` means. See
    `doc/Proofs/llbca.typ` (§ Environments). -/
def Env.OuterFramesFrozen (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.outFrames.bindings,
    Value.FrozenLifetimes Γ p.2

/-! ### DocGen annotations -/

end BorrowCheck.LLBCA

end
