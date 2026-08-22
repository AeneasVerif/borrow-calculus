/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.SizeIndexedHeader —
  **a scratch experiment, not part of the construction.**

  §67 of `reports/report-nodes-gate-agent.md`.  §65.6 proposed, as a *conjecture*,
  a **size-indexed `SubstHdrT`**: the same header structure with its four
  subtyping transports restated on `SubtypeT` and the **input** derivation
  bounded, `Subtype D Δ Γ' w x` replaced by `(h : SubtypeT D Δ Γ' w x) → h.size ≤ n → …`.
  The reason to hope was that every derivation ever fed to `post`/`pre` is a
  sub-derivation of the `ForgettableT` being transported, hence bounded by the
  `F` state's third component.

  This module **tests the conjecture** rather than assuming it, by writing the
  size-indexed structure out and putting each of `SubstHdrT`'s two consumers
  through it:

  * §2 — consumer 1, `SubstHdrT.varTrans` (`Proofs/SubtypeTransport.lean:139–166`):
    the input *is* the derivation the recursor is at, so a bound comes with it.
    `varTransN` below is proved with **no extra hypothesis**.  ✅ conjecture right.
  * §3 — consumer 2, `SubstHdrT.eqInst` (`:257–290`, reached from
    `Subtype.substDeclTrans`'s `Subtype-Refl` case at `:774`/`:777`, which
    `Forgettable.substDeclTrans`'s `fmutBorrow` genuinely uses at `:2802`):
    the input is `hdr.transport`, which is built out of `hdr.tyV`, which is
    `hdr.post … (.refl rfl)` — **the header's own output**.  `eqInstVarN` below
    is the same step at the `var`/`var` leaf, and it needs one hypothesis that
    the structure does not supply and that no producer can supply: `hout`, a
    bound on `postN`/`preRevN`'s **output**.

  So the index has to be a **fixpoint**: `n` must bound both the derivations fed
  in from outside *and* the header's own composites.  §4 states that as
  `SubstHdrTN.OutBounded` and shows `eqInstVarN` is exactly its consumer.

  Nothing here is imported by `BorrowCheck.BC`.  It contains **no `sorry`** and
  **no `axiom`**.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTMeasure

namespace BorrowCheck.BC
namespace SizeIndexedHeader

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ## §1 — the size-indexed header, written out

A local copy of `SubtypeTransport`'s `private def tyDT`, so the two structures
can be compared side by side.  Only the four *subtyping* transports are carried:
the shared, lifetime and forgettability fields of `SubstHdrT` are untouched by
the proposal and play no part in the question. -/

/-- The instantiated `j`-th type argument of `T_d`, as `WfVariance.substDecl`
    reads it.  Verbatim `SubtypeTransport.lean:29`. -/
def tyDT (T_d : TypeDecl) (τs : List Value) (j : Nat)
    (hj : j < T_d.typeVars.length) : Value :=
  (T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)

/-- **§65.6's proposal.**  `SubstHdrT`'s four subtyping transports, restated on
    `SubtypeT` with the incoming derivation bounded by `n`.

    Note it must live in `Type`, not `Prop`: its fields produce `SubtypeT`
    data.  That is intrinsic — a size index is meaningless on `Prop`
    derivations, which is why this cannot be a patch to `SubstHdrT` itself but
    has to be a `Type`-level mirror. -/
structure SubstHdrTN (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (n : Nat)
    (T_d : TypeDecl) (αs αs' : List (Option Lifetime)) (τs τs' : List Value) :
    Type where
  postN : ∀ j (hj : j < T_d.typeVars.length),
    Variance.covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      (h : SubtypeT D Δ Γ' w (tyDT T_d τs j hj)) → h.size ≤ n →
        SubtypeT D Δ Γ' w (tyDT T_d τs' j hj)
  postRevN : ∀ j (hj : j < T_d.typeVars.length),
    Variance.contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      (h : SubtypeT D Δ Γ' w (tyDT T_d τs' j hj)) → h.size ≤ n →
        SubtypeT D Δ Γ' w (tyDT T_d τs j hj)
  preN : ∀ j (hj : j < T_d.typeVars.length),
    Variance.covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      (h : SubtypeT D Δ Γ' (tyDT T_d τs' j hj) w) → h.size ≤ n →
        SubtypeT D Δ Γ' (tyDT T_d τs j hj) w
  preRevN : ∀ j (hj : j < T_d.typeVars.length),
    Variance.contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      (h : SubtypeT D Δ Γ' (tyDT T_d τs j hj) w) → h.size ≤ n →
        SubtypeT D Δ Γ' (tyDT T_d τs' j hj) w

/-! ## §2 — Consumer 1: the `var` leaf reached by structural descent

`SubstHdrT.varTrans` (`SubtypeTransport.lean:139–166`) passes its `d` argument
straight to `post`/`postRev`/`pre`/`preRev`.  Every call of it from the
*structural* cases of `Subtype.substDeclTrans` and `Forgettable.substDeclTrans`
passes the derivation the recursor is currently at — a sub-derivation of the
input, so a size bound travels with it.

`varTransN` is that step under the size index.  It takes the bound as an
argument, exactly as the recursor would supply it, and needs **nothing else**.
✅ **§65.6's conjecture is right about this consumer.** -/

/-- **Consumer 1, size-indexed — it goes through.**  The four conjuncts of
    `SubstHdrT.varTrans` at the type variable whose declared position is `i`,
    with the incoming derivation's bound taken as a hypothesis. -/
def SubstHdrTN.varTransN {Γ Γ' : LftCtx} {n : Nat} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrTN D Δ Γ n T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {i : Nat} (hi : i < T_d.typeVars.length) {p : Variance}
    (hle : p ≤ (T_d.typeVars[i]).variance)
    {v w : Value} (d : SubtypeT D Δ Γ' v w) (hd : d.size ≤ n) :
    (Variance.covariant ≤ p → (hw : w = tyDT T_d τs i hi) →
       SubtypeT D Δ Γ' v (tyDT T_d τs' i hi)) ×'
    (Variance.contravariant ≤ p → (hw : w = tyDT T_d τs' i hi) →
       SubtypeT D Δ Γ' v (tyDT T_d τs i hi)) ×'
    (Variance.covariant ≤ p → (hv : v = tyDT T_d τs' i hi) →
       SubtypeT D Δ Γ' (tyDT T_d τs i hi) w) ×'
    (Variance.contravariant ≤ p → (hv : v = tyDT T_d τs i hi) →
       SubtypeT D Δ Γ' (tyDT T_d τs' i hi) w) :=
  ⟨fun hp hw => by subst hw; exact hdr.postN i hi (Variance.le_trans hp hle) hΓ d hd,
   fun hp hw => by subst hw; exact hdr.postRevN i hi (Variance.le_trans hp hle) hΓ d hd,
   fun hp hv => by subst hv; exact hdr.preN i hi (Variance.le_trans hp hle) hΓ d hd,
   fun hp hv => by subst hv; exact hdr.preRevN i hi (Variance.le_trans hp hle) hΓ d hd⟩

/-! ## §3 — Consumer 2: `eqInst`, and where the index fails

`SubstHdrT.eqInst`'s two `var` branches (`SubtypeTransport.lean:279`, `:285`)
feed `varTrans` the derivation

```lean
((hdr.transport hΓ hf₂).of_le hp₂).out_contra
```

and `SubstHdrT.transport` (`:114–123`) is `hf.variance.substDecl … (hdr.tyV …)`,
while `SubstHdrT.tyV` (`:94–111`) is `hdr.post … (Ctx.Le.refl _) (.refl rfl)`.
So the derivation fed back in is built from **the header's own output**.

`eqInstVarN` is that step at the smallest instance — `f = .var a`, `f₂ = .var b`
— where `transport` *is* `tyV` and no `WfVariance.substDecl` recursion
intervenes.  The `hout` hypothesis is the whole content of §67: it is a bound on
`preRevN`'s **output**, and the structure supplies bounds only on inputs. -/

/-- Casting a derivation's *left* endpoint along an equality does not change its
    size.  Needed only to move `eqInst`'s `σ'(f) = σ'(f₂)` across; it is pure
    plumbing and carries no content. -/
private theorem size_left_cast {Γ : LftCtx} {b : Value} :
    ∀ {a a' : Value} (h : a = a') (d : SubtypeT D Δ Γ a b),
      (h ▸ d : SubtypeT D Δ Γ a' b).size = d.size
  | _, _, rfl, _ => rfl

/-- The header's own contravariant transport at position `i₂`, in the size-indexed
    setting: `SubstHdrT.tyV`'s `out_contra`, spelled out.  Its input is
    `SubtypeT.refl`, of size `1`; its **output has no bound**. -/
def SubstHdrTN.tyVContraN {Γ : LftCtx} {n : Nat} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrTN D Δ Γ n T_d αs αs' τs τs') {i : Nat}
    (hi : i < T_d.typeVars.length)
    (hcon : Variance.contravariant ≤ (T_d.typeVars[i]).variance) (hone : 1 ≤ n) :
    SubtypeT D Δ Γ (tyDT T_d τs' i hi) (tyDT T_d τs i hi) :=
  hdr.preRevN i hi hcon (Ctx.Le.refl Γ) (.refl rfl) (by simpa [SubtypeT.size] using hone)

/-- **Consumer 2, size-indexed — and the obligation it cannot discharge.**

    This is `SubstHdrT.eqInst`'s first conjunct at `f = .var a`, `f₂ = .var b`:
    from `σ'(f) = σ'(f₂)` produce `σ(f) ≤ σ(f₂)`, by composing the header's own
    transport at `i₂` with the header's transport at `i`.

    Everything goes through **except** `hout`, which is a bound on the output of
    `preRevN` — i.e. on the header's own composite.  The structure of §1 bounds
    inputs only, so `hout` cannot be discharged from `hdr`; and `hout` is not
    an artefact of this presentation, it is the literal precondition
    `SubstHdrTN.preN` asks for at `SubtypeTransport.lean:279`. -/
def SubstHdrTN.eqInstVarN {Γ : LftCtx} {n : Nat} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrTN D Δ Γ n T_d αs αs' τs τs') {i i₂ : Nat}
    (hi : i < T_d.typeVars.length) (hi₂ : i₂ < T_d.typeVars.length)
    (hcov : Variance.covariant ≤ (T_d.typeVars[i]).variance)
    (hcon₂ : Variance.contravariant ≤ (T_d.typeVars[i₂]).variance)
    (hone : 1 ≤ n)
    (he : tyDT T_d τs' i hi = tyDT T_d τs' i₂ hi₂)
    (hout : (hdr.tyVContraN hi₂ hcon₂ hone).size ≤ n) :
    SubtypeT D Δ Γ (tyDT T_d τs i hi) (tyDT T_d τs i₂ hi₂) :=
  hdr.preN i hi hcov (Ctx.Le.refl Γ)
    (he.symm ▸ hdr.tyVContraN hi₂ hcon₂ hone)
    (by rw [size_left_cast he.symm]; exact hout)

/-! ## §4 — the fixpoint condition, named

`eqInstVarN`'s `hout` is not a one-off.  Every `var` leaf of `eqInst` needs the
same thing, at every declared position, and — once `f`/`f₂` are not variables —
at the composite `WfVariance.substDecl` builds *out of* those outputs, which is
strictly larger.  Collected, the condition is: -/

/-- **The index must be a fixpoint.**  `n` bounds `postN`/`preRevN`'s inputs by
    construction; `OutBounded` says it also bounds their *outputs* at the header's
    own reflexivity seeds — which is what `eqInst` consumes. -/
def SubstHdrTN.OutBounded {Γ : LftCtx} {n : Nat} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrTN D Δ Γ n T_d αs αs' τs τs') (hone : 1 ≤ n) : Prop :=
  ∀ j (hj : j < T_d.typeVars.length)
    (hcon : Variance.contravariant ≤ (T_d.typeVars[j]).variance),
    (hdr.tyVContraN hj hcon hone).size ≤ n

/-- `eqInst`'s `var`/`var` leaf **is** a consumer of `OutBounded`, and of nothing
    else: given it, the step is unconditional. -/
def SubstHdrTN.eqInstVarN_of_outBounded {Γ : LftCtx} {n : Nat} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrTN D Δ Γ n T_d αs αs' τs τs') (hone : 1 ≤ n)
    (hob : hdr.OutBounded hone) {i i₂ : Nat}
    (hi : i < T_d.typeVars.length) (hi₂ : i₂ < T_d.typeVars.length)
    (hcov : Variance.covariant ≤ (T_d.typeVars[i]).variance)
    (hcon₂ : Variance.contravariant ≤ (T_d.typeVars[i₂]).variance)
    (he : tyDT T_d τs' i hi = tyDT T_d τs' i₂ hi₂) :
    SubtypeT D Δ Γ (tyDT T_d τs i hi) (tyDT T_d τs i₂ hi₂) :=
  hdr.eqInstVarN hi hi₂ hcov hcon₂ hone he (hob i₂ hi₂ hcon₂)

end SizeIndexedHeader
end BorrowCheck.BC
