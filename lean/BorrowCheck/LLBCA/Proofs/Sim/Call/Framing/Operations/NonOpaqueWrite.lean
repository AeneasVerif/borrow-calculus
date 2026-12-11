module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.WriteProvenance

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem writeRead_no_var {v w : Value} {P : PathElems} (h : WriteRead v P w) :
    PathElem.var ∉ P := by
  induction h with
  | ifThenElse hv hp hr ih => simp [hp, ih]
  | base hp hv => simp [hp]
  | derefBox hv hp hr ih => simp [hp, ih]
  | derefMutBorrow hv hp hr ih => simp [hp, ih]
  | shrLoan hv hp hr ih => simp [hp, ih]
  | fakeMutLoan hv hp hr ih => simp [hp, ih]
  | virtualBottom hv hp hr ih => simp [hp, ih]
  | deadMutBorrow hv hp hr ih => simp [hp, ih]
  | deadShrBorrow hv hp hr ih => simp [hp, ih]
  | fieldTuple hv hg hp hr ih => simp [hp, ih]
  | fieldAdt hv hg hp hr ih => simp [hp, ih]
  | fieldVariants hv hg hp hr ih => simp [hp, ih]
  | resLoan hv hp hr ih => simp [hp, ih]
  | activatedResLoan hv hp hr ih => simp [hp, ih]
  | activatedResBorrow hv hp hr ih => simp [hp, ih]

/-- A physical path without `var` cannot rewrite an opaque ancestor.
Only the replacement's actual opaque payloads need to be checked. -/
theorem write_var_frozen_no_var {Γ₀ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {new : Value}
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w},
      Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (hw : EnvWrite Ω π new Ω') (hpath : PathElem.var ∉ π.projs)
    (hnew : ∀ {Q name w}, Read new Q (.var name w) → w.Frozen Γ₀) :
    ∀ b ∈ Ω'.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀ := by
  apply binding_var_frozen_iff.mpr
  intro ρ name w hr
  rcases hw.read_cases hr with ⟨hd, hs⟩ | ⟨S, he, hs⟩ |
    ⟨S, he, hn, root, hs, hwrite⟩
  · exact binding_var_frozen_iff.mp hvars hs
  · exact hnew hs
  · have hvar : PathElem.var ∈ S := by
      cases hwrite with
      | ifThenElse hv hp ht hw => cases ht
      | base hp ht => exact (hn hp).elim
      | var hv hp ht hw => simp [hp]
      | derefBox hv hp ht hw => cases ht
      | derefMutBorrow hv hp ht hw => cases ht
      | cyclicMutBorrow hv hp ht hw => cases ht
      | pinnedMutBorrow hv hp ht hw => cases ht
      | virtualMutLoan hv hp ht hw => cases ht
      | fakeMutLoan hv hp ht hw => cases ht
      | bot hv hp ht hw => cases ht
      | deadMutBorrow hv hp ht hw => cases ht
      | deadShrBorrow hv hp ht hw => cases ht
      | shrLoan hv hp ht hw => cases ht
      | fieldTuple hv hg hp ht hw => cases ht
      | fieldAdt hv hg hp ht hw => cases ht
      | fieldVariants hv hg hp ht hw => cases ht
      | resLoan hv hp ht hw => cases ht
      | cyclicResLoan hv hp ht hw => cases ht
      | activatedResLoan hv hp ht hw => cases ht
      | activatedResBorrow hv hp ht hw => cases ht
    apply (hpath ?_).elim
    rw [he]
    exact List.mem_append_right _ hvar

theorem write_subtype_var_frozen_no_var {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    {Α : BC.LftSet} {Λ : Finset LoanId}
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w},
      Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hpath : PathElem.var ∉ π.projs) (hsub : Subtype D Δ Γ Α Λ old new) :
    ∀ b ∈ Ω'.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀ := by
  apply write_var_frozen_no_var hvars hw hpath
  intro Q name w hread
  have hm := read_var_mem_payloads hread
  rw [subtype_varPayloads hsub] at hm
  obtain ⟨name', P, hold⟩ := mem_payloads_read old hm
  exact binding_var_frozen_iff.mp hvars (hr.append hold)

end BorrowCheck.LLBCA.Call
