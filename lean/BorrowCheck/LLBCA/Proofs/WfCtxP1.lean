module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport

/-!
# More facts on the context `Env.hctx Γ Ω` of the simulation invariant

Proof-only, as `LLBCA/Proofs/WfCtx.lean`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)


/-- A value well formed in `Env.hctx Γ Ω` is well formed in `Γ^Ω` (twin: `id`). -/
theorem Value.WellFormed.hctx_hctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {Α : BC.LftSet} {ad : Bool} {v : Value} (hD : D.WellFormed)
    (h : v.WellFormed D Δ (Env.hctx Γ Ω) Α ad) : v.WellFormed D Δ (Env.hctx Γ Ω) Α ad :=
  h.mono hD (Env.hctx_le_hctx Γ Ω) subset_rfl
    (fun _ _ hd => Iff.rfl.mpr hd)
    (fun η _ hl => (Env.hctx_live_iff Γ Ω η).mpr
      ((BC.LftCtx.extend_nil_live Γ Ω.hidden η).mpr ((Env.hctx_live_mem_iff Γ Ω η).mp hl)))

/-- `filter_le` grows along a weakening of the context that keeps the live lifetimes. -/
theorem BC.LftSet.filterLe_mono_ctx {Ξ Ξ' : LftCtx} (h : BC.Ctx.Le Ξ Ξ')
    (hl : Ξ.live ⊆ Ξ'.live) (μ : Option Lifetime) {Α Α' : BC.LftSet} (hA : Α ⊆ Α') :
    BC.LftSet.filterLe Ξ μ Α ⊆ BC.LftSet.filterLe Ξ' μ Α' := by
  intro β hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
  refine BC.LftSet.mem_filterLe.mpr ⟨?_, h.lftLe hle, γ, hA hγ, h.lftLe hβγ⟩
  cases β with
  | none => exact absurd hv id
  | some b => exact hl hv

/-- The index of a path grows along a weakening of the context that keeps the live lifetimes. -/
theorem Value.alphaAt_mono_ctx {Ξ Ξ' : LftCtx} (h : BC.Ctx.Le Ξ Ξ') (hl : Ξ.live ⊆ Ξ'.live) :
    ∀ (P : PathElems) (v : Value) {Α Α' : BC.LftSet}, Α ⊆ Α' →
      Value.alphaAt Ξ Α v P ⊆ Value.alphaAt Ξ' Α' v P := by
  intro P
  induction P with
  | nil => intro v Α Α' hA; simpa only [Value.alphaAt] using hA
  | cons e P ih =>
    intro v Α Α' hA
    cases v <;> cases e <;> (try simp only [Value.alphaAt]) <;>
      first
      | exact hA
      | exact ih _ hA
      | exact ih _ (BC.LftSet.filterLe_mono_ctx h hl _ hA)
      | exact ih _ subset_rfl
      | split <;> first | exact ih _ (Finset.insert_subset_insert _ hA) | exact ih _ hA
      | (split <;> first | exact ih _ hA | exact hA)
      | (rename_i o _; cases o <;> simp only [Value.alphaAt] <;> first | exact hA | exact ih _ hA)
      | (rename_i o
         cases o with
         | none => exact hA
         | some w => exact ih _ hA)

/-- The index of a path grows along a weakening of the context that keeps the live lifetimes. -/
theorem Env.alphaAt_mono_ctx {Ξ Ξ' : LftCtx} (h : BC.Ctx.Le Ξ Ξ') (hl : Ξ.live ⊆ Ξ'.live)
    (Ω : Env) (π : Path) : Ω.alphaAt Ξ π ⊆ Ω.alphaAt Ξ' π := by
  unfold Env.alphaAt
  split
  · exact Value.alphaAt_mono_ctx h hl _ _ subset_rfl
  · exact subset_rfl

/-- The live lifetimes of `Γ ∪ {hidden(Ω), ∅}` are live in `Env.hctx Γ Ω` (twin: `Env.hctx_live_iff`). -/
theorem Env.extend_live_subset_hctx (Γ : LftCtx) (Ω : Env) :
    ∀ x, x ∈ (Γ.extend Ω.hidden []).live → x ∈ (Env.hctx Γ Ω).live :=
  fun x hx => (Env.hctx_live_mem_iff Γ Ω x).mpr ((BC.LftCtx.extend_nil_live Γ Ω.hidden x).mp hx)

/-- A weakening keeps the live lifetimes of its target live in its source. -/
theorem BC.Ctx.Le.mem_live_of_live {X Y : LftCtx} (h : BC.Ctx.Le X Y) {x : Lifetime}
    (hx : x ∈ Y.live) : x ∈ X.live := by
  by_contra hn
  exact (h.lftDead (BC.LftDead.dead rfl hn)).not_live hx

end BorrowCheck.LLBCA

end
