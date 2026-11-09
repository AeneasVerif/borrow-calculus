module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Output
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.EntryReloc
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.Acyclic

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem borrowDepAcyclic_read_origin {Ω Ω' : Env}
    (ha : Ω.BorrowDepAcyclic)
    (hr : ∀ {π v}, EnvRead Ω' π v → ∃ π₀, EnvRead Ω π₀ v) :
    Ω'.BorrowDepAcyclic := by
  apply ha.of_direct_origin
  intro ℓ ℓ' n hd
  cases hd with
  | borrow hread hb hi ht hn =>
      obtain ⟨π, hread'⟩ := hr hread
      exact .single (.borrow hread' hb hi ht hn)
  | loan hread hb hi ht hn =>
      obtain ⟨π, hread'⟩ := hr hread
      exact .single (.loan hread' hb hi ht hn)

/-- Restoration of an already-held moveable result: the result has no zero-distance loan
    (moveability), so writing it at the destination and keeping the displaced value anonymously
    preserves counted acyclicity. -/
theorem held_moveable_write_acyclic
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {v old : Value} {τ : BC.Value} {p : BC.Place} {π : Path}
    (hi : Env.SimInvariant D Δ Γ [v] Ω)
    (ht : v.toBC = τ) (hm : τ.isMoveable D Δ.toBC)
    (hp : Place Γ Ω p .mut old π)
    (hw : EnvWrite Ω π v Ω') :
    (Ω'.pushAnon old).BorrowDepAcyclic := by
  have hwf := hi.core.wellFormedAndLive
  have hmem : (BC.Binder.anon, v) ∈ (Env.consAnonList [v] Ω).bindings := by
    simp [Env.consAnonList, Env.bindings_consAnon]
  have hwv := (hwf.bindingsWf _ hmem).to_allowDead hwf.declsWf
  have hal := hwf.allLive _ hmem
  have hr : EnvRead (Env.consAnonList [v] Ω) ⟨0, []⟩ v := .base rfl (.base rfl rfl)
  have hout : Env.OutsideCycleContent (Env.consAnonList [v] Ω) ⟨0, []⟩ := by
    constructor
    · intro π_b _ _ _ _ _ _ _ _ _ hpre
      have hl := List.IsPrefix.length_le hpre.2
      simp at hl
    · intro π_l _ _ _ _ _ _ _ _ _ hpre
      have hl := List.IsPrefix.length_le hpre.2
      simp at hl
  have hmv := toBC_moveable hwf hwf.tyVarsWf.move hi.closedCycles hout hr hwv
    (Value.AllValidLifetimes.hctx_iff.mpr (Value.AllValidLifetimes.hctx_iff.mp hal))
    (hi.hiddenWf.2.2.2 _ v hmem) ht hm
    (fun η hη => (Env.hctx_live_mem_iff _ _ η).2 (Or.inr (hr.hidden_subset η hη)))
  intro ℓ n hd
  exact Env.BorrowDepAcyclic.assign_restore_of_zeroLoans hi.borrowDepAcyclic
    (hmv.zeroLoans hwv (Value.AllValidLifetimes.hctx_iff.mpr (Value.AllValidLifetimes.hctx_iff.mp hal))
      (Env.ClosedCycles.head_consAnon hi.closedCycles)) hp hw hd

end BorrowCheck.LLBCA.Call
