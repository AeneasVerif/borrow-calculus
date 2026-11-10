module

public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.Anchors

/-!
# Pinnable positions

Definition (`doc/Proofs/llbca.typ`, § Self-referential values, *Anchors and protection*;
`reports/bc3-hcs-design-v16.md` §3.3, LLBCα change L1): `Env.PinnablePath Ω α₀ π`, and its
value-level form `Value.PinnableAlong`.

Stage-7 invariant conjuncts (design v16 §5.2 L7.2, §5.7 L10), introduced behind `True`-bodied
irreducible aliases that the flip-kit `bodies7.diff` switches to the real bodies at stage S7d:
`Env.HiddenPinned2W` (body `Env.HiddenPinned2`) and `Env.AnchorsAcyclicW` (body
`Env.AnchorsAcyclic`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A path that continues below `v` is not pinnable for the lifetimes `H` (§3.3): `v` is a
    bottom, a pinned or cyclic mutable borrow, a cyclic reserved loan, a virtual mutable loan, a
    reserved loan that is no longer reserved, or a fold whose own hidden list meets `H`. -/
def Value.PinBlocks (H : Lifetime → Prop) : Value → Prop
  | .bot .. | .deadMutBorrow .. | .deadShrBorrow .. | .pinnedMutBorrow .. | .cyclicMutBorrow ..
  | .cyclicResLoan .. | .virtualMutLoan .. =>
      True
  | .resLoan false .. => True
  | v => ∃ η ∈ v.ownHidden, H η

/-- `π` is _pinnable for `α₀`_ in `Ω` (§3.3): it lies in a named binding and enters no content of
    a bottom, PMB, CMB, CRL, VML or non-reserved reserved loan, and no field of a folded value
    hiding `α₀` or a lifetime of `chain_Ω(α₀)`. -/
def Env.PinnablePath (Ω : Env) (α₀ : Lifetime) (π : Path) : Prop :=
  ∃ x root, Ω.bindings[π.pos]? = some (BC.Binder.named x, root) ∧
    ∀ P₁ e P₂ w, π.projs = P₁ ++ e :: P₂ → Read root P₁ w →
      ¬ w.PinBlocks (fun η => η = α₀ ∨ η ∈ Ω.chain α₀)

/-- The path `P` inside `v` is _pinnable for the lifetimes `H`_ (§3.3, value level): no strict
    prefix of `P` reads a value whose content `P` then enters and that blocks pinning
    (`Value.PinBlocks H`). -/
def Value.PinnableAlong (H : Lifetime → Prop) (v : Value) (P : PathElems) : Prop :=
  ∀ P₁ e P₂ w, P = P₁ ++ e :: P₂ → Read v P₁ w → ¬ w.PinBlocks H

/-- `Env.PinnablePath` is `Value.PinnableAlong` below a named root. -/
theorem Env.pinnablePath_iff {Ω : Env} {α₀ : Lifetime} {π : Path} :
    Ω.PinnablePath α₀ π ↔ ∃ x root, Ω.bindings[π.pos]? = some (BC.Binder.named x, root) ∧
      root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs :=
  Iff.rfl

/-- `hidden_pinned`, conjunct 2 (design v16 §5.2, LLBCα change L7.2): an unpinned mutable borrow
    at a position pinnable for its initial lifetime `α₀`, with `α₀` hidden, has `α₀` protected. -/
def Env.HiddenPinned2 (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Ω.PinnablePath α₀ π → α₀ ∈ Ω.hidden →
      α₀ ∈ Env.prot Γ Ω

/-- Stage-7 alias of `Env.HiddenPinned2`, `True`-bodied until the flip S7d (`bodies7.diff`). -/
@[irreducible] def Env.HiddenPinned2W (_Γ : BC.LftCtx) (_Ω : Env) : Prop := True

/-- `Env.HiddenPinned2W` under its `True` body (deleted at S7d). -/
theorem Env.HiddenPinned2W.intro {Γ : BC.LftCtx} {Ω : Env} : Env.HiddenPinned2W Γ Ω := by
  unfold Env.HiddenPinned2W; trivial

/-- Producers state L7.2 on its real body (`Env.HiddenPinned2`); `bodies7.diff` makes this `id`. -/
theorem Env.HiddenPinned2W.ofReal {Γ : BC.LftCtx} {Ω : Env} (_h : Env.HiddenPinned2 Γ Ω) :
    Env.HiddenPinned2W Γ Ω :=
  Env.HiddenPinned2W.intro

/-- Bridge (stage 7): consumers read L7.2 on its real body. False under the `True` body;
    `bodies7.diff` makes it `id` at S7d. -/
theorem Env.HiddenPinned2W.real {Γ : BC.LftCtx} {Ω : Env} (_h : Env.HiddenPinned2W Γ Ω) :
    Env.HiddenPinned2 Γ Ω := by
  sorry

/-- Stage-7 alias of `Env.AnchorsAcyclic` (L10), `True`-bodied until the flip S7d
    (`bodies7.diff`). -/
@[irreducible] def Env.AnchorsAcyclicW (_Ω : Env) : Prop := True

/-- `Env.AnchorsAcyclicW` under its `True` body (deleted at S7d). -/
theorem Env.AnchorsAcyclicW.intro {Ω : Env} : Env.AnchorsAcyclicW Ω := by
  unfold Env.AnchorsAcyclicW; trivial

/-- Producers state L10 on its real body (`Env.AnchorsAcyclic`); `bodies7.diff` makes this `id`. -/
theorem Env.AnchorsAcyclicW.ofReal {Ω : Env} (_h : Env.AnchorsAcyclic Ω) : Env.AnchorsAcyclicW Ω :=
  Env.AnchorsAcyclicW.intro

/-- Bridge (stage 7): consumers read L10 on its real body. False under the `True` body;
    `bodies7.diff` makes it `id` at S7d. -/
theorem Env.AnchorsAcyclicW.real {Ω : Env} (_h : Env.AnchorsAcyclicW Ω) : Env.AnchorsAcyclic Ω := by
  sorry

end BorrowCheck.LLBCA

end
