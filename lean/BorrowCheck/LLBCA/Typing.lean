/-
  BorrowCheck.LLBCA.Typing — Typing of an LLBC^α value as a BC type

  `HasType` is defined in `LLBCA.Subtyping`:
    D, Δ, Γ, Α ⊢ v ≤ τ := BC.Subtype D Δ.toBC Γ Α v.toBC τ
-/
module

public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.LLBCA.Anchors
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

open Classical in
/-- The frozen context `Γ_fr`: retain every derivable ordering between frozen
    lifetimes. See `doc/Proofs/llbca.typ`, § Local consistency of a binding. -/
noncomputable def LftCtx.frozenOnly (Γ : LftCtx) : LftCtx :=
  { live := Γ.frozen
    frozen := Γ.frozen
    constraints :=
      ((Γ.frozen.product Γ.frozen).image (fun (α, β) => (⟨α, β⟩ : LftConstraint))).filter
        (fun c => LftLe Γ (some c.shorter) (some c.longer))
    frozenLive := by grind
    liveValid := by grind only [Finset.mem_filter, LftConstraint.mem_endpointPairs] }

/-- `frozen_lifetimes(Γ, τ)` — every optional free lifetime occurring in `τ` is
    empty or *frozen* in `Γ` (defined like `Γ ⊢ valid(τ)`,
    `doc/BC/04-lifetimes.typ`, with the frozen set in place of the live set);
    bound lifetimes are ignored.

    See `doc/Proofs/llbca.typ` (§ Environments). -/
@[typst "pfrozenlfts" [true, true] false]
def Ty.FrozenLifetimes (Γ : LftCtx) (τ : Ty) : Prop :=
  τ.allLifetimes (fun α => match α with
    | some (.free α) => α ∈ Γ.frozen
    | _ => True)

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- `Γ ⊢ valid(Ω)` — every binding value has only valid lifetime occurrences. -/
@[typst "jallvalid" [true, true]]
def Env.AllValidLifetimes (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, Value.AllValidLifetimes (Env.hctx Γ Ω) p.2

mutual
/-- `v` with the lifetime of every hidden shared loan replaced by `∅`. -/
def Value.eraseHiddenLoanLifetimes : Value → Value
  | .var a v => .var a v.eraseHiddenLoanLifetimes
  | .tuple vs => .tuple (Values.eraseHiddenLoanLifetimes vs)
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v => .mutBorrow ℓ α₀ α τ_p_0 τ_p v.eraseHiddenLoanLifetimes
  | .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v.eraseHiddenLoanLifetimes
  | .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v =>
      .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v.eraseHiddenLoanLifetimes
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α v.eraseHiddenLoanLifetimes τ_f τs
  | .fakeMutLoan α v => .fakeMutLoan α v.eraseHiddenLoanLifetimes
  | .shrLoan vis ℓ α v =>
      .shrLoan vis ℓ (if vis then α else none) v.eraseHiddenLoanLifetimes
  | .activatedResBorrow α τ_p β τ_f v_b =>
      .activatedResBorrow α τ_p β τ_f v_b.eraseHiddenLoanLifetimes
  | .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      .resLoan res ℓ α₀ α τ_p v_c.eraseHiddenLoanLifetimes vis β₀ β τ_f τs
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      .activatedResLoan α τ_p τ_c β τ_f v_l.eraseHiddenLoanLifetimes
  | .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c.eraseHiddenLoanLifetimes
  | .box v => .box v.eraseHiddenLoanLifetimes
  | .adt T n cons αs? τs vs ηs ζ φ =>
      .adt T n cons αs? τs (Values.eraseHiddenLoanLifetimes vs) ηs ζ φ
  | .variants T n τs vs V => .variants T n τs (Values.eraseHiddenLoanLifetimes vs) V
  | .bot (some v) τ => .bot (some v.eraseHiddenLoanLifetimes) τ
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v) =>
      .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v.eraseHiddenLoanLifetimes)
  | .deadShrBorrow α τ₀ τ (some v) => .deadShrBorrow α τ₀ τ (some v.eraseHiddenLoanLifetimes)
  | .ifThenElse s b v τ_i_0 τ => .ifThenElse s b v.eraseHiddenLoanLifetimes τ_i_0 τ
  | v@(.lit ..) | v@(.mutLoan ..) | v@(.cyclicMutLoan ..) | v@(.shrBorrow ..)
  | v@(.deadMutBorrow _ _ _ _ _ none) | v@(.deadShrBorrow _ _ _ none) | v@(.resBorrow ..)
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
  | .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v =>
      .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v.eraseCyclicSets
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
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      .activatedResLoan α τ_p τ_c β τ_f v_l.eraseCyclicSets
  | .cyclicResLoan vis ℓ _ β₀ β τ_f τs v_c =>
      .cyclicResLoan vis ℓ ∅ β₀ β τ_f τs v_c.eraseCyclicSets
  | .box v => .box v.eraseCyclicSets
  | .adt T n cons αs? τs vs ηs ζ φ => .adt T n cons αs? τs (Values.eraseCyclicSets vs) ηs ζ φ
  | .variants T n τs vs V => .variants T n τs (Values.eraseCyclicSets vs) V
  | .bot (some v) τ => .bot (some v.eraseCyclicSets) τ
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v) =>
      .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v.eraseCyclicSets)
  | .deadShrBorrow α τ₀ τ (some v) => .deadShrBorrow α τ₀ τ (some v.eraseCyclicSets)
  | .ifThenElse s b v τ_i_0 τ => .ifThenElse s b v.eraseCyclicSets τ_i_0 τ
  | v@(.lit ..) | v@(.mutLoan ..) | v@(.shrBorrow ..)
  | v@(.deadMutBorrow _ _ _ _ _ none) | v@(.deadShrBorrow _ _ _ none) | v@(.resBorrow ..)
  | v@(.bot none _) | v@(.fnPtr ..) => v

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

/-- `frozen_lifetimes(Γ, X, v)`: as `Value.FrozenLifetimes`, every lifetime occurrence of
    `v` outside the same exemptions is empty, frozen in `Γ`, or in `X`
    (`doc/Proofs/llbca.typ`, § Environments). -/
@[typst "pfrozenlftsh" [true, true, true] false]
def Value.FrozenLifetimesH (Γ : BC.LftCtx) (X : List Lifetime) (v : Value) : Prop :=
  Value.AllValidLifetimes (Γ.frozenOnly.extend X []) v.eraseHiddenLoanLifetimes.eraseCyclicSets

/-- **Invariant (outer frames are frozen)** `outer_frozen(Γ, Ω)`. The lifetimes that BC sees in
    every named binding outside the current frame, and the initial lifetimes of its borrows and
    loans that BC sees (`Value.initLfts`), are frozen in the hidden extension `Γ^Ω`.

    A lifetime the caller still relies on must, from the callee's point of view,
    outlive the callee's body — which is exactly what `Γ.frozen` means; a hidden initial
    lifetime is frozen when a frozen anchor reaches it (`frz(Γ, Ω)`). See
    `doc/Proofs/llbca.typ` (§ Environments). -/
@[typst "pouterfrozen" [true, true] false]
def Env.OuterFrozen (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ x v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings →
    v.toBC.lifetimes ∪ v.initLfts ⊆ (Env.hctx Γ Ω).frozen

/-! ### DocGen annotations -/

end BorrowCheck.LLBCA

end
