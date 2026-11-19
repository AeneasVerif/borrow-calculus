module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FormTransfer
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldContext

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # Form transfer across a hiding Fold (S1, R27.26 §1.2)

`reports/bc3-hcs-design-v17.md` R27.26 §1.2. At a hiding Fold, the S1 subjects (`α₀ ∈ γ⃗`, or
anchored through `γ⃗`) are E2 subjects *before* the Fold. Their form, read there from BC's Fold
premise `endable(Γ, Ω)` (route (P)), is moved to the post-Fold context by
`Env.form_fold_transfer`:

* `Env.hctx_fold_le`: `Γ₀^Ω ≤ kill(Γ, γ⃗)^Ω'` for `Γ₀ = hideBase(Γ, γ⃗)`, when `Ω'` hides
  `hidden(Ω) ⧺ γ⃗` and keeps the anchor pairs of `Ω`. The plain Fold adds no anchor constraint, and
  `HideCtx` leaves `γ⃗` only reflexively constrained, so no constraint is dropped: residue
  **R-S1-XFER** (a form needing a dropped constraint between a `γ ∈ γ⃗` and a non-hidden lifetime)
  is empty at Reorg-Fold.
* `Env.form_fold_transfer`: the form transfers along it.
(Round m215B: the pre-Fold form `Env.SimInvariant.form_fold_atStep`, read from the state-local
derivation of `dead_forms`, was not reached from the top theorem and is deleted with it.) -/

/-- **The hidden extension only weakens across a hiding Fold**: hiding `γ⃗` from
    `Γ₀ = hideBase(Γ, γ⃗)` moves `Γ₀^Ω` to a weakening `kill(Γ, γ⃗)^Ω'`, when `Ω'` hides exactly
    `hidden(Ω) ⧺ γ⃗` and keeps the anchor pairs of `Ω`. -/
theorem Env.hctx_fold_le {Γ : LftCtx} {γs : List Lifetime} (hh : HideCtx Γ γs) {Ω Ω' : Env}
    (hmemH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden ∨ a ∈ γs)
    (hanch : ∀ q ∈ Ω.anchors, q ∈ Ω'.anchors) :
    BC.Ctx.Le (Env.hctx (hideBase Γ γs) Ω) (Env.hctx (Γ.kill γs.toFinset) Ω') :=
  Env.hctx_le (by rw [hh.kill_extend hmemH]; exact BC.Ctx.Le.refl _)
    fun _ _ h _ => .inl (hanch _ h)

/-- **`Env.form_fold_transfer`** (R27.26 §1.2): a form in the pre-Fold context `Γ₀^Ω` holds in the
    post-Fold context `kill(Γ, γ⃗)^Ω'`. -/
theorem Env.form_fold_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) {Ω Ω' : Env} (hmemH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden ∨ a ∈ γs)
    (hanch : ∀ q ∈ Ω.anchors, q ∈ Ω'.anchors) {Α : BC.LftSet} {w : Value} {τ : BC.Ty}
    (h : HasType D Δ (Env.hctx (hideBase Γ γs) Ω) Α w τ) :
    HasType D Δ (Env.hctx (Γ.kill γs.toFinset) Ω') Α w τ :=
  HasType.mono (Env.hctx_fold_le hh hmemH hanch) h

end BorrowCheck.LLBCA

end
