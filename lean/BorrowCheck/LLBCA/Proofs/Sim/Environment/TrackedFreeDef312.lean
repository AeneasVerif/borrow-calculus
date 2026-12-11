module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MembersUnexposedDef

/-!
# The tracked-free fact (round m312A, `reports/bc3-wA-m312.md`)

F2 + RES-L (L1) of `reports/bc3-wC-m308.md` / `reports/bc3-wB-m295.md` in one predicate: the twin
of P3-N (`Env.TrackedUnexposed`) for the two node kinds whose lifetimes a walk step of the End
may read at an exposed outer position — a fold header (its lifetime and type arguments) and a
live reservation `RL(true)` (its hard initial lifetimes `α₀`, `β₀`). m308C's "unburied
folded-spine position" is exactly `Value.ExposedMB`. Proof-only definitions; the lemmas are in
`Call/Frame/TrackedFree312.lean`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m312A): **the node `v` names `a` at the spine level**: a folded or
    constructed ADT value with a header whose lifetime arguments or type arguments name `a`, or a
    live reservation `RL(true)` whose initial lifetime `α₀` or initial future lifetime `β₀` is
    `a`. -/
def Value.SpineNames_m312A (a : Lifetime) : Value → Prop
  | .adt _ _ _ (some (αs, _)) τs _ _ _ _ => some a ∈ αs ∨ ∃ τ ∈ τs, a ∈ τ.lifetimes
  | .resLoan true _ α₀ _ _ _ _ β₀ _ _ _ => a = α₀ ∨ a = β₀
  | _ => False

/-- Proof-only (round m312A; F2 of `reports/bc3-wC-m308.md` and RES-L of `reports/bc3-wB-m295.md`
    in one fact): **a node of a named binding of the frames below the current one of
    `Env.outFrames^[k] Ω` that names (`Value.SpineNames_m312A`) a lifetime tracked at depth `k`
    (in `L k`, outside `Φ k`) is not exposed** (`Value.ExposedMB`: on a folded spine, not deep
    below `⊥`, not in activated content). The shape of P3-N (`Env.TrackedUnexposed`). -/
def Env.TrackedFree_m312A (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (k : Nat) (π : Path) (x : String) (root v : Value) (a : Lifetime),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    Read root π.projs v → v.SpineNames_m312A a → a ∈ L k → a ∉ Φ k →
    ¬ root.ExposedMB D π.projs

end BorrowCheck.LLBCA

end
