module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchStored

@[expose] public section

/-!
# The per-depth anchor carry: definitions (round m167B)

m155I's joint form of the per-depth carry of `outer_anchor` (with the BC-view half of
`outer_frozen` at the same depth), the field `anch` of `Call.Env.KillCarry`. The lemmas are in
`Call/Frame/AnchCarry.lean` and `Call/Frame/AnchEndCarry.lean`; the definitions live here so that
the invariant kit (`Env.SimKitOpen`) can state its temporary row on them.
-/

namespace BorrowCheck.LLBCA.Call

/-- Proof-only: the BC-view half of `Q_k^F(Ω)`: the BC views and initial lifetimes of the named
    bindings of the frames below the current one of `Env.outFrames^[k] Ω` lie in `F` and the
    lifetimes reached from `F` along the anchor pairs of `Ω`. -/
def Env.OuterFrzB_m155I (F : Finset Lifetime) (k : Nat) (Ω : Env) : Prop :=
  ∀ (x : String) (v : Value), (BC.Binder.named x, v) ∈ (Env.outFrames^[k + 1] Ω).bindings →
    v.toBC.lifetimes ∪ v.initLfts ⊆ F ∪ Ω.reach F

/-- Proof-only: the anchor half of `Q_k^F(Ω)`: the named bindings of the frames below the current
    one of `Env.outFrames^[k] Ω` satisfy the peeled per-root form of `outer_anchor` against `F`
    and the lifetimes reached from `F` along the anchor pairs of `Ω`. -/
def Env.OuterAnchFrzP_m155I (F : Finset Lifetime) (k : Nat) (Ω : Env) : Prop :=
  ∀ (x : String) (root : Value), (BC.Binder.named x, root) ∈ (Env.outFrames^[k + 1] Ω).bindings →
    root.AnchStoredP_m155I (F ∪ Ω.reach F)

/-- Proof-only: **the anchor half of the frames below a caller is carried** from `Ω` to `Ω'`, at
    every depth, for every set `F` of tracked lifetimes in `L`, jointly with the BC-view half of
    `outer_frozen` (field `anch` of `Env.KillCarry`; twin of `Env.FrzCarry`). -/
def Env.AnchCarryP_m155I (L : Nat → Finset Lifetime) (Ω Ω' : Env) : Prop :=
  ∀ (k : Nat) (F : Finset Lifetime), F ⊆ L k →
    Env.OuterFrzB_m155I F k Ω → Env.OuterAnchFrzP_m155I F k Ω →
    Env.OuterFrzB_m155I F k Ω' ∧ Env.OuterAnchFrzP_m155I F k Ω'

end BorrowCheck.LLBCA.Call

end
