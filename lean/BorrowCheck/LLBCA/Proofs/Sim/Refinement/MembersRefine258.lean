module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MembersUnexposedWriteKit248
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.SpineFixedLanding

/-!
# `outer_unexposed` across the checked refinements, low (round m258B)

The member twins of `Call/Frame/TrackedUncrossableXPrep.lean` (outer refinements of a binding of
any frame), low in the import graph (they read `Environment/MembersUnexposedWriteKit248.lean` and
`Refinement/SpineFixedLanding.lean` only), so that `Refinement/Refinement.lean` can supply the
field `outerUnexposed` of `Env.SimInvariant`:
- `Value.ExposedMB.of_spineFixed_m258B`: the exposure pulls back across a spine-fixed rewrite
  (`DirectRefine.cyclic`'s premise `Value.SpineFixed v v'`), with the landing kit's
  `Value.BelowBotD.spineFixed_m21` / `Value.InArlArbContent.spineFixed_m21`;
- `Env.MembersUnexposed_m210C.spineFixed_m258B` (the cyclic representation);
- `Env.MembersUnexposed_m210C.shrBorrowRetype_m258B` (the initial and current views: a shared
  borrow's annotations rewritten, a leaf write).
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- `outer_unexposed` of a `sim_inv` state with no held value. -/
theorem Env.SimInvariant.outerUnexposed_nil_m258B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) : Env.MembersUnexposed_m210C D Γ Ω := by
  have h := hinv.outerUnexposed
  rwa [Env.consAnonList_nil] at h

/-- **The exposure pulls back across a spine-fixed rewrite**: the folded spines are the same
    (`Value.SpineFixed.path_m21`), deep-⊥ and activated content are kept along them. -/
theorem Value.ExposedMB.of_spineFixed_m258B {v v' : Value} {S : PathElems}
    (hsf : Value.SpineFixed v v') (h : v'.ExposedMB D S) : v.ExposedMB D S := by
  obtain ⟨hs, hb, ha⟩ := h
  exact ⟨(hsf.path_m21 hs).1, fun hb₀ => hb (hb₀.spineFixed_m21 hsf hs),
    fun ha₀ => ha (ha₀.spineFixed_m21 hsf hs)⟩

/-- **`outer_unexposed` across a spine-fixed rewrite of a binding of any frame** (the cyclic
    representation, `DirectRefine.cyclic`): an exposed borrow of the new value is on a folded
    spine, along which the old value reads a spine-fixed node, a mutable borrow with the same
    initial lifetime and view (a mutable borrow is not spine-inert). -/
theorem Env.MembersUnexposed_m210C.spineFixed_m258B {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : BC.Binder} {root out : Value} (h : Env.MembersUnexposed_m210C D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hsf : Value.SpineFixed root out)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.MembersUnexposed_m210C D Γ (Ω.update i out) := by
  refine h.update_m248B hget (fun _ _ S ℓ α₀ α τ_p_0 τ_p w hr hx => ?_)
    (Env.memLfts_m210C_subset_m244B subset_rfl subset_rfl hA)
  obtain ⟨-, hback, -⟩ := hsf.path_m21 hx.1
  obtain ⟨y, hy, hyy⟩ := hback _ hr
  cases hyy with
  | inert _ hx' _ _ => exact (hx' .deref trivial).elim
  | mutBorrow => exact ⟨S, α, _, _, _, hy, .inr rfl, hx.of_spineFixed_m258B hsf⟩

/-- **`outer_unexposed` across the retype of one shared borrow** of a binding of any frame (the
    initial and current views): a leaf write (`Env.MembersUnexposed_m210C.leaf_m248B`). -/
theorem Env.MembersUnexposed_m210C.shrBorrowRetype_m258B {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u : Value} {W : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {τ'₀ τ' : BC.Ty} {α : Option Lifetime} (h : Env.MembersUnexposed_m210C D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hm : Read root W u)
    (hw : Write root W (.shrBorrow ℓ α₀ τ'₀ α τ') out)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.MembersUnexposed_m210C D Γ (Ω.update i out) :=
  h.leaf_m248B hget hm hw (fun e Y hY => by simp [Value.FoldedSpineAlong] at hY)
    (fun _ _ _ _ _ _ he => by cases he) (by simp [Value.HoldsLiveRes]) hA

end BorrowCheck.LLBCA

end
