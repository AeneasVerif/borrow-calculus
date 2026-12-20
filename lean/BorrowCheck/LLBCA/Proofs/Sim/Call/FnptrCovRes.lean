module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.FnptrCovResBC
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.DyingLoansCallPtr

/-!
# N2: no reserved-loan type of a dead reservation lifetime below an all-live output (round m205B)

Port of investigator m204I's `Tests/M204IN2Scratch.lean` (`reports/bc3-wI-m204.md`, Checkpoints 1–2).
**N2**: in `Γ.freshBelow γ`, a type `fnptr`-below a well-formed type whose lifetimes are all live in
`Γ` has no reserved-loan type of reservation lifetime `γ` or `∅` at a covariant position
(`BC.SubtypeM.fnptr_covRes_live_m204I`). The BC half (in `Reorg/EndLifetimes/FnptrCovResBC.lean` since
round m207B; the `Value`/`Read` twins of `CovView` in `Reorg/EndLifetimes/DyingLoans.lean`) is a renamed copy of
`BC/Proofs/HR/FnptrViews.lean` (`Ty.CovView` ↦ `Ty.CovRes_m204I`: the two head constructors of
`CovView` replaced by the reservation lifetime of a reserved-loan type); it states no BC
definition and touches no BC file. The LLBCα half: the value written at the destination of a
pointer call has no activated reserved loan at a visible path (`Call.callPtr_output_no_arl_m204I`,
R2 of `reports/bc3-wI-m201.md`), and a value given back at one of its visible mutable loans has no
reserved-loan type of a reservation lifetime outside `Γ.live` at a visible path
(`Call.callPtr_output_giveBack_covRes_m204I`, route S*).
-/

@[expose] public section


/-! ## The LLBCα side: the output of a pointer call has no visible activated reserved loan, and no
    visible reserved loan of view `γ` or `∅` -/

namespace BorrowCheck.LLBCA

open Call

/-- **N2 at the output of a pointer call**: no value read at a visible path of the output has, at a
    covariant position of its BC view, a reserved-loan type of reservation lifetime `γ` or `∅`.
    Same hypotheses as `callPtr_output_view_not_fresh`. -/
theorem Call.callPtr_output_covRes_not_fresh_m204I {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_bc Γ_l : BC.LftCtx}
    {γ : Lifetime} {ν : SymbolicId → SymbolicId} {f : String} {lγ : List Lifetime}
    {τs_i : List BC.Ty} {v : Value} {f_d : BC.FunDecl} {τ_out : BC.Ty}
    (hD : D.WellFormed) (hγ : γ ∉ Γ_bc.live) (hdecl : D.HasFunDecl f f_d)
    (hτsym : ∀ τ ∈ τs_i, τ.symbolicIds = ∅)
    (hsigF : BC.SubtypeM D Δ.toBC (Γ_bc.freshBelow γ) ∅ .fnptr
      (BC.Ty.substFunDecl f_d lγ τs_i f_d.output) τ_out)
    (hwout : τ_out.WellFormed D Δ.toBC) (hliveout : τ_out.LiveLifetimes Γ_bc)
    (hPv : CallOutputValue D Δ Γ_l ν f lγ τs_i v)
    {S : PathElems} {r : Value} (hvis : v.VisibleAlong S) (hr : Read v S r)
    {g : Option Lifetime} (hg : BC.Ty.CovRes_m204I D (r.toBC.substSymbolicIds ν) g) :
    ∃ x, g = some x ∧ x ∈ Γ_bc.live := by
  have hτsγ : τs_i.map (BC.Ty.substSymbolicIds ν) = τs_i :=
    (List.map_congr_left (fun τ hτ =>
      BC.Ty.substSymbolicIds_eq_self_of_symbolicIds τ (hτsym τ hτ))).trans (List.map_id _)
  have heq := hPv.2 f_d hdecl
  rw [hτsγ, Value.toBCWithSymbolicIds] at heq
  have hcov := Read.covRes_toBC_m204I (D := D) ν hvis hr hg
  rw [heq] at hcov
  obtain ⟨t, ht, hle⟩ := hsigF.fnptr_covRes_m204I hD hcov
  obtain ⟨x, rfl, hx⟩ := BC.Ty.CovRes_m204I.live hD τ_out hwout hliveout ht
  cases g with
  | none => exact (BC.LftLe.freshBelow_live_not_le hγ hx (.inl rfl) hle).elim
  | some y =>
      refine ⟨y, rfl, ?_⟩
      have hy : BC.LftLive (Γ_bc.freshBelow γ) y := hle.live (Finset.mem_insert_of_mem hx)
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (BC.LftLe.freshBelow_live_not_le hγ hx (.inr rfl) hle).elim
      · exact hy

/-- **R2, complete (both halves), from N2**: the output written at the destination of a pointer
    call has NO visible activated reserved loan. Its reservation lifetime would be live in `Γ_bc`
    (N2), and well-formedness asks it dead. -/
theorem Call.callPtr_output_no_arl_m204I {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_bc Γ_l : BC.LftCtx}
    {γ : Lifetime} {ν : SymbolicId → SymbolicId} {f : String} {lγ : List Lifetime}
    {τs_i : List BC.Ty} {v : Value} {f_d : BC.FunDecl} {τ_out : BC.Ty}
    (hD : D.WellFormed) (hγ : γ ∉ Γ_bc.live) (hbc_l : Γ_bc.live ⊆ Γ_l.live)
    (hdecl : D.HasFunDecl f f_d)
    (hτsym : ∀ τ ∈ τs_i, τ.symbolicIds = ∅)
    (hsigF : BC.SubtypeM D Δ.toBC (Γ_bc.freshBelow γ) ∅ .fnptr
      (BC.Ty.substFunDecl f_d lγ τs_i f_d.output) τ_out)
    (hwout : τ_out.WellFormed D Δ.toBC) (hliveout : τ_out.LiveLifetimes Γ_bc)
    (hPv : CallOutputValue D Δ Γ_l ν f lγ τs_i v)
    {S : PathElems} {a : Option Lifetime} {τ_p τ_c : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {c : Value} (hvis : v.VisibleAlong S) (hr : Read v S (.activatedResLoan a τ_p τ_c β τ_f c)) :
    False := by
  obtain ⟨x, rfl, hx⟩ := Call.callPtr_output_covRes_not_fresh_m204I hD hγ hdecl hτsym hsigF hwout
    hliveout hPv hvis hr (Value.covRes_activatedResLoan_m204I ν)
  obtain ⟨⟨Γ_out, Ω, hsub, hwf, -⟩, -⟩ := hPv
  obtain ⟨Αc, hw⟩ := hwf.read hr hD
  unfold Value.WellFormed at hw
  obtain ⟨hd, -⟩ := hw
  exact LftDead.not_mem_live hd
    (Finset.mem_union_left _ (hsub (hbc_l hx)))

/-- The view of a visible reserved loan (with a reserved content) of the output is live in `Γ_bc`:
    neither `γ` nor `∅`, so it is not activated by the End of `γ`. -/
theorem Call.callPtr_output_resLoan_view_m204I {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_bc Γ_l : BC.LftCtx}
    {γ : Lifetime} {ν : SymbolicId → SymbolicId} {f : String} {lγ : List Lifetime}
    {τs_i : List BC.Ty} {v : Value} {f_d : BC.FunDecl} {τ_out : BC.Ty}
    (hD : D.WellFormed) (hγ : γ ∉ Γ_bc.live) (hdecl : D.HasFunDecl f f_d)
    (hτsym : ∀ τ ∈ τs_i, τ.symbolicIds = ∅)
    (hsigF : BC.SubtypeM D Δ.toBC (Γ_bc.freshBelow γ) ∅ .fnptr
      (BC.Ty.substFunDecl f_d lγ τs_i f_d.output) τ_out)
    (hwout : τ_out.WellFormed D Δ.toBC) (hliveout : τ_out.LiveLifetimes Γ_bc)
    (hPv : CallOutputValue D Δ Γ_l ν f lγ τs_i v)
    {S : PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c : Value} {vis : Bool} (hvis : v.VisibleAlong S)
    (hr : Read v S (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)) :
    ∃ x, α = some x ∧ x ∈ Γ_bc.live :=
  Call.callPtr_output_covRes_not_fresh_m204I hD hγ hdecl hτsym hsigF hwout hliveout hPv hvis hr
    (Value.covRes_resLoan_m204I ν)

/-- **Route S\* at the type level**: the value `v_f` given back at a visible mutable loan of the
    output (its BC view is the loan's latest type, `subtypedValSequence.toBC_latest`) has, at its
    visible paths, no reserved-loan type of a reservation lifetime outside `Γ_bc.live`: in
    particular no activated reserved loan (well-formedness asks its reservation lifetime dead) and
    no reserved loan that the End of `γ` could activate. -/
theorem Call.callPtr_output_giveBack_covRes_m204I {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_bc Γ_l : BC.LftCtx}
    {γ : Lifetime} {ν : SymbolicId → SymbolicId} {f : String} {lγ : List Lifetime}
    {τs_i : List BC.Ty} {v : Value} {f_d : BC.FunDecl} {τ_out : BC.Ty}
    (hD : D.WellFormed) (hγ : γ ∉ Γ_bc.live) (hdecl : D.HasFunDecl f f_d)
    (hτsym : ∀ τ ∈ τs_i, τ.symbolicIds = ∅)
    (hsigF : BC.SubtypeM D Δ.toBC (Γ_bc.freshBelow γ) ∅ .fnptr
      (BC.Ty.substFunDecl f_d lγ τs_i f_d.output) τ_out)
    (hwout : τ_out.WellFormed D Δ.toBC) (hliveout : τ_out.LiveLifetimes Γ_bc)
    (hPv : CallOutputValue D Δ Γ_l ν f lγ τs_i v)
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α_l : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hvis : v.VisibleAlong S) (hr : Read v S (.mutLoan true ℓ α₀ α_l τ_f τs))
    {v_f : Value} (hvf : v_f.toBC = latestFuture τ_f τs)
    {S' : PathElems} {r : Value} (hvis' : v_f.VisibleAlong S') (hr' : Read v_f S' r)
    {g : Option Lifetime} (hg : BC.Ty.CovRes_m204I D (r.toBC.substSymbolicIds ν) g) :
    ∃ x, g = some x ∧ x ∈ Γ_bc.live := by
  have h1 := Read.covRes_toBC_m204I (D := D) ν hvis' hr' hg
  rw [hvf] at h1
  refine Call.callPtr_output_covRes_not_fresh_m204I hD hγ hdecl hτsym hsigF hwout hliveout hPv
    hvis hr ?_
  rw [BC.Ty.CovRes_m204I.iff]
  simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covResChild_m204I]
  exact h1

end BorrowCheck.LLBCA

end
