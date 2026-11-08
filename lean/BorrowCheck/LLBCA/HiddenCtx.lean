module

public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.Anchors

/-!
# Pinnable positions

Definition (`doc/Proofs/llbca.typ`, § Self-referential values, *Anchors and protection*;
`reports/bc3-hcs-design-v16.md` §3.3, LLBCα change L1): `Env.PinnablePath Ω α₀ π`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A path that continues below `v` is not pinnable for the lifetimes `H` (§3.3): `v` is a
    bottom, a pinned or cyclic mutable borrow, a cyclic reserved loan, a virtual mutable loan, a
    reserved loan that is no longer reserved, or a fold whose own hidden list meets `H`. -/
def Value.PinBlocks (H : Lifetime → Prop) : Value → Prop
  | .bot .. | .pinnedMutBorrow .. | .cyclicMutBorrow .. | .cyclicResLoan .. | .virtualMutLoan .. =>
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

end BorrowCheck.LLBCA

end
