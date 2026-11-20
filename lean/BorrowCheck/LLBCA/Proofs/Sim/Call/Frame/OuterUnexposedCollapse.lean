module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MembersUnexposedDef
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableD
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackLanding
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackCarry

/-!
# The stored conjunct `outer_unexposed` at any depth, and the collapse (round m244B)

Low in the import graph (below `Call/Source/PreparedRuntimeReorganization.lean`): the stored form
`Env.MembersUnexposed_m210C` read at a borrow of the frames at depth `k`
(`Env.MembersUnexposed_m210C.atDepth_m244B`), and m238I's `collapseRow_m238I`: under the stored
conjunct, the former row `Env.P3DTransportOpen.p3CollapseTracked_m55A` (deleted, round m244B) has
no instance. Port of `Tests/M238IStatementsScratch.lean` (tree `w4`), the depth step inlined.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **The stored form at any depth** (round m244B): a mutable borrow of a named binding outside
    the current frame of `Env.outFrames^[k] Ω` whose initial lifetime or view is a member lifetime
    of `(Γ, Ω)` is not exposed. -/
theorem Env.MembersUnexposed_m210C.atDepth_m244B {Γ : BC.LftCtx} {Ω : Env}
    (hM : Env.MembersUnexposed_m210C D Γ Ω) {k : Nat} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (ho : (Env.outFrames^[k] Ω).OutsideCurFrame π)
    (hb : (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root))
    (hr : Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (htr : α₀ ∈ Env.memLfts_m210C Γ Ω ∨ ∃ a, α = some a ∧ a ∈ Env.memLfts_m210C Γ Ω) :
    ¬ root.ExposedMB D π.projs := by
  have ho' : Ω.OutsideCurFrame ⟨Call.Env.outOffset k Ω + π.pos, π.projs⟩ := by
    have h₁ := Env.outsideCurFrame_iterate_tuD ho
    have h₂ := Env.curFrame_length_le_outOffset_tuD Ω k
    show Ω.curFrame.bindings.length ≤ Call.Env.outOffset k Ω + π.pos
    omega
  have hb' : Ω.bindings[Call.Env.outOffset k Ω + π.pos]? = some (.named x, root) := by
    rw [← Env.iterate_outFrames_getElem?]
    exact hb
  refine hM 0 ⟨Call.Env.outOffset k Ω + π.pos, π.projs⟩ x root ℓ α₀ α τ_p_0 τ_p w ho' hb' hr ?_
  rcases htr with h₀ | ⟨a, ha, h₁⟩
  · exact .inl ⟨by simpa [Env.famAt0_m210C] using h₀, by simp⟩
  · exact .inr ⟨a, ha, by simpa [Env.famAt0_m210C] using h₁, by simp⟩

/-- **Row `p3CollapseTracked_m55A` has no instance under the stored conjunct** (m238I, port
    m244B): at a state of `outer_unexposed`, no exposed mutable borrow of a frame below the current
    one carries a lifetime `α` that is neither frozen nor hidden (the collapsed lifetime of
    Reorg-CollapseLifetimes): `α` is valid at the borrow, hence live (not hidden), hence a member
    lifetime. -/
theorem Env.MembersUnexposed_m210C.collapseRow_m238I {Γ : BC.LftCtx} {Ω : Env}
    (hM : Env.MembersUnexposed_m210C D Γ Ω) (hval : Env.AllValidLifetimes Γ Ω) {α : Lifetime}
    (hnot : α ∉ Γ.frozen) (hnh : α ∉ Ω.hidden) {k : Nat} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α' : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (ho : (Env.outFrames^[k] Ω).OutsideCurFrame π)
    (hb : (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root))
    (hr : Read root π.projs (.mutBorrow ℓ α₀ α' τ_p_0 τ_p w)) (hx : root.ExposedMB D π.projs)
    (hα : α₀ = α ∨ α' = some α) : False := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings :=
    Call.Env.mem_bindings_of_mem_iterate_outFrames k (List.mem_of_getElem? hb)
  have hv := (hval _ hmem).read hr
  have hlive : BC.LftLive (Env.hctx Γ Ω) α → α ∈ Γ.live := fun ha => by
    rcases (Env.hctx_live_mem_iff Γ Ω α).mp ha with h | h
    · exact h
    · exact absurd h hnh
  have hmemα : α ∈ Γ.live → α ∈ Env.memLfts_m210C Γ Ω := fun hl =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hl, fun hm => by
      rcases Finset.mem_union.mp hm with h | h
      · exact hnot h
      · exact hnh (List.mem_toFinset.mp (Env.reach_subset_hidden Ω _ h))⟩
  refine hM.atDepth_m244B ho hb hr ?_ hx
  rcases hα with h₀ | h₁
  · subst h₀
    exact .inl (hmemα (hlive (And.left hv)))
  · subst h₁
    exact .inr ⟨α, rfl, hmemα (hlive (BC.LftValid_some.mp (And.left (And.right hv))))⟩

end BorrowCheck.LLBCA

end
