module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.RuntimeMetadata
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.FutureSequence
public import BorrowCheck.LLBC.Proofs.Sim.Operand.RawRelocation
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Relocation
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedActivate

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Read.weakActivation_leaf {leaf v : Value} {P : PathElems}
    (hr : Read leaf P v) (hleaf : ∀ e, leaf.childAt e = none) : v = leaf := by
  cases P with
  | nil => exact hr.det (.base rfl rfl)
  | cons e P =>
      obtain ⟨child, hc, hi⟩ := Read.cons_iff.mp hr
      rw [hleaf e] at hc
      cases hc

theorem identity_links (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Λ : Finset LoanId) (v : Value) : SequenceLinks D Δ Γ Λ v v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ReservedRecords.rel_refl _⟩
  · constructor
    intro Q res ℓ α₀ α tf ts hr
    exact ⟨Q, res, α, ts, hr, rfl, .refl rfl, ∅, .refl rfl⟩
  · constructor
    intro Q res ℓ α₀ α tf ts hr
    exact ⟨Q, res, α, ts, hr, rfl, .refl rfl, ∅, .refl rfl⟩
  · constructor
    intro Q ℓ α₀ α p₀ p c hr
    exact ⟨Q, α, p, c, hr, rfl, .refl rfl, .refl rfl, .refl⟩
  · exact (Subtype.refl (D := D) (Δ := Δ) (Γ := Γ) (Α := ∅) (Λ := Λ) (v := v) rfl).mutBorrowOrigins
  · exact (Subtype.refl (D := D) (Δ := Δ) (Γ := Γ) (Α := ∅) (Λ := Λ) (v := v) rfl).sharedLoanTargets
  · exact (Subtype.refl (D := D) (Δ := Δ) (Γ := Γ) (Α := ∅) (Λ := Λ) (v := v) rfl).sharedLoanOriginsOrFresh
  · constructor
    intro Q ℓ α₀ τ₀ α τ hr
    exact ⟨Q, α, τ, hr, rfl, .refl rfl, .refl rfl⟩
  · exact (Subtype.refl (D := D) (Δ := Δ) (Γ := Γ) (Α := ∅) (Λ := Λ) (v := v) rfl).cyclicLinks

theorem Env.activateReserved_identity_weak
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
    {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value}
    {current : Value}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hcurrent : BC.Compat D current.toBC (latestFuture p_b ts_b))
    (hwLoan : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
    (hwBorrow : EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b current)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b current) Ω₂) :
    Ω₂.WeakWellFormed D Δ Γ := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem Env.activateReserved_weak
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
    {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value}
    {current returned : Value}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdisj : Path.Disjoint π_l π_b)
    {Αs : BC.LftSet}
    (hseq : subtypedValSequence D Δ Γ Αs Ω.loanSet current (p_b :: ts_b) returned)
    (hwLoan : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
    (hwBorrow : EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂) :
    Ω₂.WeakWellFormed D Δ Γ := by
  have hwc := (hs.read hloan).1
  have hwret : returned.WeakWellFormed D Δ := by
    obtain ⟨vl, hlen, hfirst, hlast, hsubs, htos⟩ := subtypedValSequence.exists_chain hseq
    have hwalk : ∀ i (hi : i < vl.length), vl[i].WeakWellFormed D Δ := by
      intro i
      induction i with
      | zero => intro hi; rw [hfirst]; exact hwc
      | succ i ih =>
          intro hi
          exact ((hsubs i (by omega)).weak_compat hs.declsWf (ih (by omega))).1
    rw [← hlast]
    exact hwalk _ (by omega)
  have hcomp : BC.Compat D current.toBC returned.toBC :=
    BC.Compat.ofShapeRec hwc.toBC hwret.toBC (hseq.toBC_shape hs.declsWf hwc)
  have hcurrent : BC.Compat D current.toBC (latestFuture p_b ts_b) := by
    simpa only [hseq.latest_toBC] using hcomp
  have hborrow₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
  obtain ⟨Ωpre, hpre⟩ := hborrow₁.write_exists
    (new := if res_b then
      .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.mutBorrow ℓ β₀ β_b f_b_0 f_b current)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b current)
  have hsp := Env.activateReserved_identity_weak hs hloan hborrow hdisj hcurrent hwLoan hpre
  have hown : ℓ ∈ Ω.loanSet := hloan.loanSet_subset (Value.loanId_mem_loanSet rfl)
  have hcids : current.loanSet ⊆ Ω.loanSet :=
    (hloan.append (.resLoan rfl rfl (.base rfl rfl))).loanSet_subset
  have hfirstCover : Ω₁.loanSet ⊆ Ω.loanSet := by
    apply hwLoan.loanSet_cover (Finset.Subset.refl _)
    cases res with
    | false => simpa [Value.loanSet, Value.loans] using hown
    | true => simpa [Value.loanSet, Value.loans] using hown
  have hcover : Ωpre.loanSet ⊆ Ω.loanSet := by
    apply hpre.loanSet_cover hfirstCover
    intro k hk
    simp only [Value.loanSet, apply_ite, Value.loans, ite_self,
      List.toFinset_cons, Finset.mem_insert] at hk
    rcases hk with rfl | hk
    · exact hown
    · exact hcids hk
  have hreplace := hpre.replace hwBorrow
  have hinner : Write
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b current)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b current)
      (if res_b then [.loan, .deref] else [.deref]) returned
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) := by
    cases res_b with
    | false => exact .derefMutBorrow rfl rfl rfl (.base rfl rfl)
    | true => exact .activatedResBorrow rfl rfl rfl (.derefMutBorrow rfl rfl rfl (.base rfl rfl))
  have hcurrentRead : Read
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b current)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b current)
      (if res_b then [.loan, .deref] else [.deref]) current := by
    cases res_b with
    | false => exact .derefMutBorrow rfl rfl (.base rfl rfl)
    | true => exact .activatedResBorrow rfl rfl (.derefMutBorrow rfl rfl (.base rfl rfl))
  have hread := hpre.readback.append hcurrentRead
  exact hseq.write_weak hcover hsp hread (EnvWrite.append hpre.readback hinner hreplace)

end BorrowCheck.LLBCA

end
