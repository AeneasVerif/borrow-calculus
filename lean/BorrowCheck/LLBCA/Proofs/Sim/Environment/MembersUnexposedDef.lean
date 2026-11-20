module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeepBot
public import BorrowCheck.LLBCA.Proofs.Anchors

/-!
# The predicate of the stored conjunct `outer_unexposed` (round m244B)

The definitions read by the field `outerUnexposed` of `Env.SimInvariant` (m238I's R1,
`reports/bc3-wI-m238.md` cp. 2, 8): moved here unchanged (names, namespaces, bodies) from
`Call/Frame/TrackedNotExposed.lean` (`Env.TrackedUnexposed`, round m159D) and
`Call/Frame/MembersUnexposed.lean` (`Env.memLfts_m210C`, `Env.famAt0_m210C`,
`Env.MembersUnexposed_m210C`, round m213A), so that `Environment/Invariant.lean` can state the
field. Their lemmas stay in those files. Proof-only definitions.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m159D; m156C's `Env.TrackedUnexposed_m156C`): **P3-N** —
    `Env.TrackedUncrossableX` with the conclusion "not wrap-crossable" dropped: a tracked mutable
    borrow of a named binding of the frames below the current one is not exposed. -/
def Env.TrackedUnexposed (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k) →
    ¬ root.ExposedMB D π.projs

/-- **The member lifetimes** of `(Γ, Ω)`: live or protected, and neither frozen nor
    frozen-reached. -/
noncomputable def Env.memLfts_m210C (Γ : BC.LftCtx) (Ω : Env) : Finset Lifetime :=
  (Γ.live ∪ Env.prot Γ Ω) \ (Γ.frozen ∪ Env.frz Γ Ω)

/-- A family that tracks `M` at depth `0` only. -/
def Env.famAt0_m210C (M : Finset Lifetime) : Nat → Finset Lifetime :=
  fun k => if k = 0 then M else ∅

/-- **The member fact (depth 0)**: P3-N at the member lifetimes: a mutable borrow of a named
    binding outside the current frame whose initial lifetime or view is a member lifetime is not
    exposed. Stored as `outer_unexposed(𝒟, Γ, Ω)` (field `outerUnexposed` of
    `Env.SimInvariant`, round m244B). -/
def Env.MembersUnexposed_m210C (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  Env.TrackedUnexposed D (Env.famAt0_m210C (Env.memLfts_m210C Γ Ω)) (fun _ => ∅) Ω

end BorrowCheck.LLBCA

end
