module

public import BorrowCheck.BL.Spec.Congr

@[expose] public section

/-! The dues clause of the owner's order on its own: the dues of `σ` chained to the dues of `τ` at every later
    world. With the reader's order it is the owner's order under a lender that never ends. -/

namespace BorrowCheck.BL

variable {W : Type*} {A : Type} {K B : Type*} [Worlds W A] [Leaf K B] [LeafLe W K]
  {w v : W} {σ σ' τ τ' ρ C C' P P' : Share A K B} {σs τs : List (Share A K B)} {a a' : A} {t : B}

open Worlds (dead)

def DuesLe (w : W) (σ τ : Share A K B) : Prop :=
  ∀ v, w ≤ v → ∀ x ∈ σ.duesG (dead v), Chain (Le v) (τ.duesUnder (dead v) x.1) x.2.1 x.2.2

end BorrowCheck.BL
