module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.PlaceNoVar
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.OperandFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem empty_payloads_var_frozen {Γ₀ : BC.LftCtx} {v : Value}
    (he : varPayloads v = []) :
    ∀ {P name w}, Read v P (.var name w) → w.Frozen Γ₀ := by
  intro P name w hr
  have hm := read_var_mem_payloads hr
  simp only [he, List.not_mem_nil] at hm

theorem read_payloads_var_frozen {Γ₀ : BC.LftCtx} {Ω : Env} {π : Path}
    {old new : Value}
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hr : EnvRead Ω π old) (he : varPayloads new = varPayloads old) :
    ∀ {P name w}, Read new P (.var name w) → w.Frozen Γ₀ := by
  intro P name w hnew
  have hm := read_var_mem_payloads hnew
  rw [he] at hm
  obtain ⟨name', Q, hold⟩ := mem_payloads_read old hm
  exact binding_var_frozen_iff.mp hvars (hr.append hold)

theorem mut_borrow_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place} {out : Value}
    (hw : Env.WellFormed D Δ Γ S Ω) (hc : Ω.ClosedCycles)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (h : EvalRv D Δ Γ S Ω (.mutBorrow p) out Ω') :
    Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon out Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  cases h with
  | mutBorrow he hp hcompat hav hl hle hf hwrite hv =>
      subst out
      have hr := place_envRead hp
      have hn := place_no_var hw hc hp (by simp) (by simp)
      refine ⟨write_outFrames_current (mutable_place_current hw hc hp) hwrite, ?_⟩
      exact consAnon_var_frozen
        (read_payloads_var_frozen hvars hr (by simp [varPayloads]))
        (write_var_frozen_no_var hvars hwrite hn
          (empty_payloads_var_frozen (by simp [varPayloads])))
  | op he => cases he
  | resBorrow he => cases he
  | shrBorrowFresh he => cases he
  | shrBorrowBorrow he => cases he
  | shrBorrowLoan he => cases he
  | boolNeg he => cases he
  | u32Add he => cases he
  | new he => cases he

theorem reserved_borrow_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place} {out : Value}
    (hw : Env.WellFormed D Δ Γ S Ω) (hc : Ω.ClosedCycles)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (h : EvalRv D Δ Γ S Ω (.resBorrow p) out Ω') :
    Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon out Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  cases h with
  | resBorrow he hp hf hα hβ hab hpc hpf halp half hwrite hv =>
      subst out
      have hr := place_envRead hp
      have hn := place_no_var hw hc hp (by simp) (by simp)
      refine ⟨write_outFrames_current (mutable_place_current hw hc hp) hwrite, ?_⟩
      exact consAnon_var_frozen
        (empty_payloads_var_frozen (by simp [varPayloads]))
        (write_var_frozen_no_var hvars hwrite hn
          (read_payloads_var_frozen hvars hr (by simp [varPayloads])))
  | op he | mutBorrow he | shrBorrowFresh he | shrBorrowBorrow he | shrBorrowLoan he
  | boolNeg he | u32Add he | new he => cases he

/-- All actual shared-borrow rules retain original opaque provenance. Fresh
creation writes the accessed payload itself; reuse only produces a leaf.
No claim that the new loan's lifetime is originally frozen is needed. -/
theorem shared_borrow_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place} {out : Value}
    (hw : Env.WellFormed D Δ Γ S Ω) (hc : Ω.ClosedCycles)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (h : EvalRv D Δ Γ S Ω (.shrBorrow p) out Ω') :
    Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon out Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  cases h with
  | shrBorrowFresh he hp hl hge hsub hav hf hwrite hv =>
      subst out
      have hr := place_noShrDeref_envRead hc hp
      have hn := place_no_var hw hc hp (by simp) (by simp)
      refine ⟨write_outFrames_current (noShrDeref_place_current hw hc hp) hwrite, ?_⟩
      exact consAnon_var_frozen
        (empty_payloads_var_frozen (by simp [varPayloads]))
        (write_var_frozen_no_var hvars hwrite hn
          (read_payloads_var_frozen hvars hr (by simp [varPayloads])))
  | shrBorrowBorrow he hp hr hl hge hplace hsub hav hv =>
      subst out
      exact ⟨rfl, consAnon_var_frozen
        (empty_payloads_var_frozen (by simp [varPayloads])) hvars⟩
  | shrBorrowLoan he hp hl hge hplace hsub hav hv =>
      subst out
      exact ⟨rfl, consAnon_var_frozen
        (empty_payloads_var_frozen (by simp [varPayloads])) hvars⟩
  | op he => cases he
  | resBorrow he => cases he
  | mutBorrow he => cases he
  | boolNeg he => cases he
  | u32Add he => cases he
  | new he => cases he

end BorrowCheck.LLBCA.Call
