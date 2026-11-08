module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant

/-!
# More facts on the context `Env.wfCtx Γ Ω` of the simulation invariant

Proof-only, as `LLBCA/Proofs/WfCtx.lean`: each lemma also holds of the hidden extension `Γ^Ω`
(`Env.hctx`), and its docstring names that twin.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Extending first with the hidden lifetimes of `Ω` does not change `Env.wfCtx Γ Ω` (twin:
    `Env.hctx_extend_hidden`). -/
theorem Env.wfCtx_extend_hidden (Γ : LftCtx) (Ω : Env) :
    Env.wfCtx (Γ.extend Ω.hidden []) Ω = Env.wfCtx Γ Ω := by
  rw [Env.wfCtx_eq_extend, Env.wfCtx_eq_extend]
  exact BC.LftCtx.extend_nil_of_live fun x hx =>
    (BC.LftCtx.extend_nil_live Γ Ω.hidden x).2 (Or.inr hx)

/-- `Env.wfCtx` is idempotent (twin: `Env.hctx_idem`). -/
theorem Env.wfCtx_idem (Γ : LftCtx) (Ω : Env) :
    Env.wfCtx (Env.wfCtx Γ Ω) Ω = Env.wfCtx Γ Ω := by
  conv_lhs => rw [Env.wfCtx_eq_extend Γ Ω]
  exact Env.wfCtx_extend_hidden Γ Ω

/-- Deadness only reads the live lifetimes (twin: `BC.LftDead.hctx_iff`). -/
theorem BC.LftDead.wfCtx_iff {Γ : LftCtx} {Ω : Env} {x : Option Lifetime} :
    BC.LftDead (Env.wfCtx Γ Ω) x ↔ BC.LftDead (Γ.extend Ω.hidden []) x := by
  constructor
  · intro h
    cases h with
    | empty => exact .empty
    | mem hn => exact .mem fun hl => hn ((Env.wfCtx_live_iff Γ Ω _).mpr
        ((BC.LftCtx.extend_nil_live Γ Ω.hidden _).mp hl))
  · intro h
    cases h with
    | empty => exact .empty
    | mem hn => exact .mem fun hl => hn ((BC.LftCtx.extend_nil_live Γ Ω.hidden _).mpr
        ((Env.wfCtx_live_iff Γ Ω _).mp hl))

/-- `Env.wfCtx Γ Ω` and `Γ^Ω` have the same dead lifetimes (twin: `Iff.rfl`). -/
theorem BC.LftDead.wfCtx_iff_hctx {Γ : LftCtx} {Ω : Env} {x : Option Lifetime} :
    BC.LftDead (Env.wfCtx Γ Ω) x ↔ BC.LftDead (Env.hctx Γ Ω) x :=
  BC.LftDead.wfCtx_iff.trans BC.LftDead.hctx_iff.symm

/-- The frozen lifetimes of `Env.wfCtx Γ Ω` are frozen in `Γ^Ω` (twin: `subset_refl`). -/
theorem Env.wfCtx_frozen_subset_hctx (Γ : LftCtx) (Ω : Env) :
    (Env.wfCtx Γ Ω).frozen ⊆ (Env.hctx Γ Ω).frozen := by
  rw [Env.hctx_frozen]
  exact (Env.wfCtx_frozen_subset Γ Ω).trans Finset.subset_union_left

/-- A value well formed in `Env.wfCtx Γ Ω` is well formed in `Γ^Ω` (twin: `id`). -/
theorem Value.WellFormed.wfCtx_hctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {Α : BC.LftSet} {ad : Bool} {v : Value} (hD : D.WellFormed)
    (h : v.WellFormed D Δ (Env.wfCtx Γ Ω) Α ad) : v.WellFormed D Δ (Env.hctx Γ Ω) Α ad :=
  h.mono hD (Env.wfCtx_le_hctx Γ Ω) (Env.wfCtx_frozen_subset_hctx Γ Ω)
    (fun _ _ hd => BC.LftDead.wfCtx_iff_hctx.mpr hd)
    (fun η _ hl => (Env.hctx_live_iff Γ Ω η).mpr
      ((BC.LftCtx.extend_nil_live Γ Ω.hidden η).mpr ((Env.wfCtx_live_iff Γ Ω η).mp hl)))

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

/-- The index of a path grows along a weakening of the context that keeps the live lifetimes. -/
theorem Env.alphaAt_mono_ctx {Ξ Ξ' : LftCtx} (h : BC.Ctx.Le Ξ Ξ') (hl : Ξ.live ⊆ Ξ'.live)
    (Ω : Env) (π : Path) : Ω.alphaAt Ξ π ⊆ Ω.alphaAt Ξ' π := by
  unfold Env.alphaAt
  split
  · exact Value.alphaAt_mono_ctx h hl _ _ subset_rfl
  · exact subset_rfl

/-- An anonymous binding without hidden lifetimes does not change `Env.wfCtx Γ Ω` (twin:
    `Env.hctx_consAnon_of_hidden_nil`). -/
theorem Env.wfCtx_consAnon_of_hidden_nil {Γ : LftCtx} {Ω : Env} {v : Value} (hv : v.hidden = []) :
    Env.wfCtx Γ (Env.consAnon v Ω) = Env.wfCtx Γ Ω := by
  rw [Env.wfCtx_eq_extend, Env.wfCtx_eq_extend, Env.hidden_consAnon, hv, List.nil_append]

/-- The live lifetimes of `Γ ∪ {hidden(Ω), ∅}` are live in `Env.wfCtx Γ Ω` (twin: `Env.hctx_live_iff`). -/
theorem Env.extend_live_subset_wfCtx (Γ : LftCtx) (Ω : Env) :
    ∀ x, x ∈ (Γ.extend Ω.hidden []).live → x ∈ (Env.wfCtx Γ Ω).live :=
  fun x hx => (Env.wfCtx_live_iff Γ Ω x).mpr ((BC.LftCtx.extend_nil_live Γ Ω.hidden x).mp hx)

/-- A weakening keeps the live lifetimes of its target live in its source. -/
theorem BC.Ctx.Le.mem_live_of_live {X Y : LftCtx} (h : BC.Ctx.Le X Y) {x : Lifetime}
    (hx : x ∈ Y.live) : x ∈ X.live := by
  by_contra hn
  exact (h.lftDead (BC.LftDead.mem hn)).not_live hx

end BorrowCheck.LLBCA

end
