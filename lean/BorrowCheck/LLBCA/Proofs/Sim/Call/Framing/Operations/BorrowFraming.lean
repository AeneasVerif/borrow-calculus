module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.PlaceNoVar
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.OperandFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameRelations
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RvalueBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.HiddenWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViews
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.EnlargeCycle
public import BorrowCheck.LLBCA.Proofs.StrongToWeak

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
    (hw : Env.WellFormed D Δ Γ Ω) (hc : Ω.ClosedCycles)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (h : EvalRv D Δ Γ Ω (.mutBorrow p) out Ω') :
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
  | boolNot he => cases he
  | binOpArith he => cases he
  | binOpCmp he => cases he
  | binOpBoolCmp he => cases he
  | intNot he => cases he
  | intNeg he => cases he
  | binOpBit he => cases he
  | binOpBoolBit he => cases he
  | binOpShift he => cases he
  | intCast he => cases he
  | boolCast he => cases he
  | new he => cases he
  | fnPtr he => cases he

theorem reserved_borrow_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place} {out : Value}
    (hw : Env.WellFormed D Δ Γ Ω) (hc : Ω.ClosedCycles)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (h : EvalRv D Δ Γ Ω (.resBorrow p) out Ω') :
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
  | boolNot he | binOpArith he | binOpCmp he | binOpBoolCmp he | intNot he | intNeg he
  | binOpBit he | binOpBoolBit he | binOpShift he | intCast he | boolCast he
  | new he | fnPtr he => cases he

theorem envRead_enterSharedLoan {Ω : Env} {π : Path} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {v : Value} (h : EnvRead Ω π (.shrLoan vis ℓ α v)) :
    EnvRead Ω (π ++ [PathElem.loan]) v := by
  obtain ⟨i, Q⟩ := π
  exact h.append (.shrLoan rfl rfl (.base rfl rfl))

/-- Framing of the hidden-loan wrap performed by `Rv-SharedBorrow-Borrow` and
`Rv-SharedBorrow-Loan`. Caller frames are only transported (`FrameTransport`):
they may gain the hidden wrapper. -/
theorem hiddenWrap_framed {Γ₀ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {v : Value}
    {ℓ : LoanId} {β : Lifetime} {τ : BC.Value}
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π (.shrLoan false ℓ (some β) v) Ω') :
    FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ b ∈ (Env.consAnon (.shrBorrow ℓ β τ (some β) τ) Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  refine ⟨(hiddenWrap_frameTransport hr hw).outFrames, ?_⟩
  exact consAnon_var_frozen
    (empty_payloads_var_frozen (by simp [varPayloads]))
    (write_var_frozen hvars hr hw
      (read_payloads_var_frozen hvars hr (by simp [varPayloads]))
      (fun h => ⟨Or.inl rfl, h⟩))

/-- A write that changes neither the BC image nor the erased value of the
overwritten value transports every binding. -/
theorem erasedEq_write_frameTransport {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hbc : new.toBC = old.toBC)
    (he : new.eraseHiddenLoanLifetimes.eraseCyclicSets =
      old.eraseHiddenLoanLifetimes.eraseCyclicSets) :
    FrameTransport Ω Ω' := by
  have hhid : List.Forall₂ (fun p q : Binder × Value => q.2.hidden = p.2.hidden)
      Ω.bindings Ω'.bindings := by
    refine EnvWrite.forall₂_hidden hw hr ?_
    have h := congrArg Value.hidden he
    simpa only [Value.hidden_eraseCyclicSets, Value.hidden_eraseHiddenLoanLifetimes] using h
  cases hw with
  | @base root target hl hwr hΩ =>
      subst Ω'
      cases hr with
      | @base root' hl' hrd =>
          have hroot := Option.some.inj (hl'.symm.trans hl)
          subst root'
          obtain ⟨⟨b, w₀⟩, hg, heq⟩ := Option.map_eq_some_iff.mp hl
          change w₀ = root at heq
          subst w₀
          refine ⟨(Env.frames_update _ _ _).symm, ?_, hhid, ?_⟩
          · rw [Env.bindings_update _ _ _ hg]
            apply List.forall₂_iff_get.mpr
            refine ⟨by simp, ?_⟩
            intro i hi hi'
            simp only [List.get_eq_getElem]
            by_cases hpos : i = π.pos
            · subst i
              simp only [List.getElem_set_self]
              rw [(List.getElem?_eq_some_iff.mp hg).2]
              refine ⟨rfl, hwr.toBC_congr hrd hbc, fun Ξ hv => ?_⟩
              exact Value.AllValidLifetimes.write hv hwr.eraseHidden.eraseCyclicSets
                (he ▸ Value.AllValidLifetimes.read hv hrd.eraseHidden.eraseCyclicSets)
            · simp [Ne.symm hpos]
          · rw [Env.bindings_update _ _ _ hg]
            apply List.forall₂_iff_get.mpr
            refine ⟨by simp, ?_⟩
            intro i hi hi'
            simp only [List.get_eq_getElem]
            by_cases hpos : i = π.pos
            · subst i
              simp only [List.getElem_set_self]
              rw [(List.getElem?_eq_some_iff.mp hg).2]
              refine hwr.initLfts_congr hrd ?_
              have h := congrArg Value.initLfts he
              simpa only [Value.initLfts_eraseCyclicSets,
                Value.initLfts_eraseHiddenLoanLifetimes] using h
            · simp [Ne.symm hpos]

/-- Enlarging stored cyclic sets transports every binding. -/
theorem enlargeCyclicSets_frameTransport {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : EnlargeCyclicSets Γ Ω Ω') : FrameTransport Ω Ω' := by
  refine EnlargeCyclicSets.lift FrameTransport.refl FrameTransport.trans ?_ h
  intro Ω Ω' hd
  cases hd with
  | @mutable π_b π_l vis _ _ _ _ _ _ _ _ _ _ _ _ _ hb hl _ _ hwb hwl =>
      have hbc : ∀ {ℓ A A' α τ_f τs},
          (Value.cyclicMutLoan vis ℓ A' α τ_f τs).toBC =
            (Value.cyclicMutLoan vis ℓ A α τ_f τs).toBC := by
        cases vis with
        | true => simp [Value.toBC]
        | false => simp [Value.toBC]
      exact (erasedEq_write_frameTransport hb hwb (by simp [Value.toBC])
        (by simp [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets])).trans
        (erasedEq_write_frameTransport (hwb.enlargeMut_loan_read hb hl) hwl hbc
          (by simp [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets]))
  | @reserved π_l π_b vis _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl hb _ _ hwl hwb =>
      have hbc : ∀ {ℓ A A' β₀ β τ_f τs v},
          (Value.cyclicResLoan vis ℓ A' β₀ β τ_f τs v).toBC =
            (Value.cyclicResLoan vis ℓ A β₀ β τ_f τs v).toBC := by
        cases vis with
        | true => simp [Value.toBC]
        | false => simp [Value.toBC]
      exact (erasedEq_write_frameTransport hl hwl hbc
        (by simp [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets])).trans
        (erasedEq_write_frameTransport (hwl.enlargeRes_borrow_read hl hb) hwb
          (by simp [Value.toBC])
          (by simp [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets]))

/-- Enlarging stored cyclic sets keeps original opaque provenance: the
rewritten values have the same payloads and the same frozenness. -/
theorem enlargeCyclicSets_var_frozen {Γ Γ₀ : BC.LftCtx} {Ω Ω' : Env}
    (h : EnlargeCyclicSets Γ Ω Ω')
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀ := by
  refine EnlargeCyclicSets.preserve
    (P := fun Ω => ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) ?_ h hvars
  intro Ω Ω' hd hvars
  cases hd with
  | mutable hb hl _ _ hwb hwl =>
      have h₁ := write_var_frozen hvars hb hwb
        (read_payloads_var_frozen hvars hb (by simp [varPayloads])) (fun h => h)
      have hl₁ := hwb.enlargeMut_loan_read hb hl
      exact write_var_frozen h₁ hl₁ hwl
        (read_payloads_var_frozen h₁ hl₁ (by simp [varPayloads])) (fun h => h)
  | reserved hl hb _ _ hwl hwb =>
      have h₁ := write_var_frozen hvars hl hwl
        (read_payloads_var_frozen hvars hl (by simp [varPayloads])) (fun h => h)
      have hb₁ := hwl.enlargeRes_borrow_read hl hb
      exact write_var_frozen h₁ hb₁ hwb
        (read_payloads_var_frozen h₁ hb₁ (by simp [varPayloads])) (fun h => h)

/-- All actual shared-borrow rules retain original opaque provenance. Fresh
creation writes the accessed payload itself; reuse wraps the reached value in a
hidden loan, so caller frames are only transported (`FrameTransport`). -/
theorem shared_borrow_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place} {out : Value}
    (hw : Env.WellFormed D Δ Γ Ω) (hc : Ω.ClosedCycles)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (h : EvalRv D Δ Γ Ω (.shrBorrow p) out Ω') :
    FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ b ∈ (Env.consAnon out Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  cases h with
  | shrBorrowFresh he hp hl hge hsub hav hf hwrite hv =>
      subst out
      have hr := place_noShrDeref_envRead hc hp
      have hn := place_no_var hw hc hp (by simp) (by simp)
      refine ⟨.of_outFrames_eq (write_outFrames_current (noShrDeref_place_current hw hc hp)
        hwrite), ?_⟩
      exact consAnon_var_frozen
        (empty_payloads_var_frozen (by simp [varPayloads]))
        (write_var_frozen_no_var hvars hwrite hn
          (read_payloads_var_frozen hvars hr (by simp [varPayloads])))
  | shrBorrowBorrow he hen hp hl hβ hge hpe hss hal hf hwrite hv =>
      subst out
      obtain ⟨hft, hv'⟩ := hiddenWrap_framed (enlargeCyclicSets_var_frozen hen hvars)
        (hpe.read_at_output (envRead_enterSharedLoan hl)) hwrite
      exact ⟨(enlargeCyclicSets_frameTransport hen).outFrames.trans hft, hv'⟩
  | shrBorrowLoan he hen hp hβ hge hpe hss hal hf hwrite hv =>
      subst out
      have hc₁ := (Env.ClosedCycles.enlargeCyclicSets hen ⟨hw.weak, hc⟩).2
      obtain ⟨hft, hv'⟩ := hiddenWrap_framed (enlargeCyclicSets_var_frozen hen hvars)
        (hpe.read_at_output
          (envRead_enterSharedLoan (place_noShrDeref_envRead hc₁ hp))) hwrite
      exact ⟨(enlargeCyclicSets_frameTransport hen).outFrames.trans hft, hv'⟩
  | op he => cases he
  | resBorrow he => cases he
  | mutBorrow he => cases he
  | boolNot he => cases he
  | binOpArith he => cases he
  | binOpCmp he => cases he
  | binOpBoolCmp he => cases he
  | intNot he => cases he
  | intNeg he => cases he
  | binOpBit he => cases he
  | binOpBoolBit he => cases he
  | binOpShift he => cases he
  | intCast he => cases he
  | boolCast he => cases he
  | new he => cases he
  | fnPtr he => cases he

end BorrowCheck.LLBCA.Call
