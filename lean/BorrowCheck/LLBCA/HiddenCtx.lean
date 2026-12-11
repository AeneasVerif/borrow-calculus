module

public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.Anchors

/-!
# Pinnable positions

Definition (`doc/Proofs/llbca.typ`, § Self-referential values, *Anchors and protection*;
`reports/bc3-hcs-design-v16.md` §3.3, LLBCα change L1): `Env.PinnablePath Ω α₀ π`, and its
value-level form `Value.PinnableAlong`.

Stage-7 invariant conjuncts (design v16 §5.2 L7.2, §5.7 L10), through the aliases
`Env.HiddenPinned2W` (`Env.HiddenPinned2`) and `Env.AnchorsAcyclicW` (`Env.AnchorsAcyclic`).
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

/-- `hidden_pinned`, conjunct 2 (design v16 §5.2, LLBCα change L7.2): a mutable borrow at a
    position pinnable for its initial lifetime `α₀`, with `α₀` hidden, has `α₀` protected. -/
def Env.HiddenPinned2 (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Ω.PinnablePath α₀ π → α₀ ∈ Ω.hidden →
      α₀ ∈ Env.prot Γ Ω

/-- Stage-7 alias of `Env.HiddenPinned2` (flipped at S7d). -/
@[reducible] def Env.HiddenPinned2W (Γ : BC.LftCtx) (Ω : Env) : Prop := Env.HiddenPinned2 Γ Ω

/-- Producers state L7.2 on its real body (`Env.HiddenPinned2`). -/
theorem Env.HiddenPinned2W.ofReal {Γ : BC.LftCtx} {Ω : Env} (h : Env.HiddenPinned2 Γ Ω) :
    Env.HiddenPinned2W Γ Ω :=
  h

/-- Consumers read L7.2 on its real body. -/
theorem Env.HiddenPinned2W.real {Γ : BC.LftCtx} {Ω : Env} (h : Env.HiddenPinned2W Γ Ω) :
    Env.HiddenPinned2 Γ Ω :=
  h

/-- Stage-7 alias of `Env.AnchorsAcyclic` (L10, flipped at S7d). -/
@[reducible] def Env.AnchorsAcyclicW (Ω : Env) : Prop := Env.AnchorsAcyclic Ω

/-- Producers state L10 on its real body (`Env.AnchorsAcyclic`). -/
theorem Env.AnchorsAcyclicW.ofReal {Ω : Env} (h : Env.AnchorsAcyclic Ω) : Env.AnchorsAcyclicW Ω :=
  h

/-- Consumers read L10 on its real body. -/
theorem Env.AnchorsAcyclicW.real {Ω : Env} (h : Env.AnchorsAcyclicW Ω) : Env.AnchorsAcyclic Ω :=
  h

end BorrowCheck.LLBCA

end
