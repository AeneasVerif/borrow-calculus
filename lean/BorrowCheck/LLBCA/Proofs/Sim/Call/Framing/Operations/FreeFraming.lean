module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.AssignFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The actual free operation retains the box contents anonymously, without
altering any caller frame or any original opaque payload. -/
theorem free_realization {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Ω : Env} {n : Nat} {p : BC.Place} {τ τ_b : BC.Value} {π_r : BC.Path}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut (.box τ) π_r)
    (hdrop : BC.Forgettable D Δ.toBC Γ ∅ false τ)
    (hcompat : BC.Compat D τ_b (.box τ))
    (hwr : BC.EnvWrite Ω.toBC π_r (.bot τ_b) Ω_r') :
    ∃ Ω', EvalStmt D Δ Γ Ω n (.free p) (.state .unit Γ Ω') ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω_r' ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨i_r, Pi⟩ := π_r
  have hinv₀ := hinv
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc⟩ := hinv
  have hD := hwf.declsWf
  have hnb : PathElem.bot ∉ BC.PathElems.toLLBCA Pi :=
    BC.PathElems.bot_not_mem_toLLBCA Pi
  have hnc : PathElem.cycle ∉ BC.PathElems.toLLBCA Pi :=
    BC.PathElems.cycle_not_mem_toLLBCA Pi
  obtain ⟨v_box, i_l, hpl, hto_box, hal_box, hup⟩ :=
    access_toBC_mut hwf hclosed hacc
  have hwf_box : v_box.WellFormed D Δ Γ ∅ := by
    cases hpl with
    | base hfind hlook hpe =>
        rcases place_mut_read hpe rfl with ⟨Pi₀, hπ, hread⟩ | hcyc
        case inr => exact absurd hcyc hnc
        simp only [Path.mk.injEq, List.nil_append] at hπ
        obtain ⟨rfl, rfl⟩ := hπ
        obtain ⟨q, hget, hvalue⟩ := Option.map_eq_some_iff.mp hlook
        have hrootWf := hwf.bindingsWf q (List.mem_of_getElem? hget)
        rw [hvalue] at hrootWf
        exact hrootWf.mutRead hread
  obtain ⟨v, rfl, hto_v⟩ :=
    (toBC_box_inv hto_box).resolve_right
      (hidden_absurd_empty hclosed hnc (place_envRead hpl) hwf_box hal_box)
  have hwf_v : v.WellFormed D Δ Γ ∅ := hwf_box
  have hforget_v : Forgettable D Δ Γ ∅ false v :=
    Forgettable.of_toBC hD hwf_v hto_v hdrop
  obtain ⟨Ω₁, hwl⟩ := writeExists_of_place hpl (.bot none τ_b)
  have hΩ₁ : Ω₁.toBC = Ω_r' :=
    envWrite_toBC hpl hacc hwl hwr (by simp only [Value.toBC])
  have hwfMoved : Env.WellFormedAndLive D Δ Γ (Env.consAnon (.box v) Ω₁) :=
    wf_move_relocate hwf hpl hto_box hcompat hwl hup hnb hnc
  have hclosedMoved : Env.ClosedCycles (Env.consAnon (.box v) Ω₁) :=
    Env.ClosedCycles.movePlace hclosed hpl hnc hwl
      (Value.ClosedCycles.bot (by simp))
  have hclosedOut : Env.ClosedCycles (Ω₁.pushAnon v) := by
    have hcons : Env.ClosedCycles (Env.consAnon v Ω₁) :=
      Env.ClosedCycles.consAnon hclosedMoved.tail_consAnon
        (Value.ClosedCycles.unbox (Env.ClosedCycles.head_consAnon hclosedMoved))
    intro π_l vis ℓ α τ_f τs hreadLoan
    obtain ⟨π_b, β, τ_p, τ_c, v_c, hborrow, hpre⟩ :=
      hcons hreadLoan.pushAnon_to_consAnon
    exact ⟨π_b, β, τ_p, τ_c, v_c, hborrow.consAnon_to_pushAnon, hpre⟩
  have hout := write_outFrames_current
    (mutable_place_current hwf.toWellFormed hclosed hpl) hwl
  have hnvar := place_no_var hwf.toWellFormed hpl (by simp) (by simp)
  have hv : ∀ b ∈ (Ω₁.pushAnon v).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀ :=
    consAnon_var_frozen
      (read_payloads_var_frozen hvars (place_envRead hpl) (by simp [varPayloads]))
      (write_var_frozen_no_var hvars hwl hnvar
        (empty_payloads_var_frozen (by simp [varPayloads])))
  have hcompat_v : BC.Compat D τ_b (.box v.toBC) := by
    simpa only [hto_v] using hcompat
  refine ⟨Ω₁.pushAnon v,
    .free rfl hpl hforget_v
      (hinv₀.overwritable_box_payload hpl hforget_v) hcompat_v hwl rfl rfl,
    ⟨⟨Env.WellFormedAndLive.pushAnon_of_consAnon (wf_consAnon_unbox hwfMoved),
      Env.AnonDroppable.pushAnon (hanon.write_place hpl hnc hwl) hforget_v,
      Env.OuterFramesFrozen.pushAnon (hfrozen.write_place hpl hnc hwl) _⟩,
      hclosedOut, Env.BorrowDepAcyclic.free_relocate hacyc hpl hnc hwl⟩,
    ?_, hout, hv⟩
  simpa using hΩ₁

end BorrowCheck.LLBCA.Call
