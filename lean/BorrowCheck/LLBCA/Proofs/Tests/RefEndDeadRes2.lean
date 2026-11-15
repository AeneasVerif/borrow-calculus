module

public import BorrowCheck.LLBCA.WellFormed
public import BorrowCheck.BC.Endable

@[expose] public section

/-! Scratch (never imported, never committed): `reports/refute-enddead.md` §6.
The evidence channels for the Res-2 positions of `reports/enddead-design.md` §3.4: the local
well-formedness of an activated reserved borrow (and loan) stores a `has_type` link from its
retained value to its BC view, and BC's `endable` recurses into that view; an RL with
`res = false` stores the forgettability (hence every kill-step) of its content. -/

namespace BorrowCheck.LLBCA.Tests.RefEndDeadRes2

open BorrowCheck

/-- ARB: the retained value is typed against the `resb` view's `τ_p` (as the current of a
    mutable borrow). -/
theorem arb_hasType {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {b : Bool}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {v_b : Value}
    (h : (Value.activatedResBorrow α τ_p β τ_f v_b).WellFormed D Δ Γ Α b) :
    HasType D Δ Γ Α v_b (.mutBorrow β τ_f τ_p) := by
  simp only [Value.WellFormed] at h
  exact h.2.2

/-- BC `endable` of a reserved-borrow view recurses into its `τ_p`. -/
theorem resb_endable_tp {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value}
    (h : (BC.Value.resBorrow α τ_p β τ_f).Endable D Δ Γ) : τ_p.Endable D Δ Γ := by
  generalize hv : BC.Value.resBorrow (BC.LftVar.ofOpt α) τ_p (BC.LftVar.ofOpt β) τ_f = v at h
  cases h with
  | resBorrow heq hp _ =>
      subst hv
      injection heq with _ h2
      rw [h2]
      exact hp
  | _ => simp_all

/-- ARL: the retained loan value is typed against the `resl` view's future `τ_f`. -/
theorem arl_hasType {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {b : Bool}
    {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value} {v_l : Value}
    (h : (Value.activatedResLoan α τ_p τ_c β τ_f v_l).WellFormed D Δ Γ Α b) :
    HasType D Δ Γ Α v_l (.mutLoan β τ_f) := by
  simp only [Value.WellFormed] at h
  exact h.2.2.2

/-- BC `endable` of a reserved-loan view recurses into its future `τ_f`. -/
theorem resl_endable_tf {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value}
    (h : (BC.Value.resLoan α τ_p τ_c β τ_f).Endable D Δ Γ) : τ_f.Endable D Δ Γ := by
  generalize hv : BC.Value.resLoan (BC.LftVar.ofOpt α) τ_p τ_c (BC.LftVar.ofOpt β) τ_f = v at h
  cases h with
  | resLoan heq _ hf _ =>
      subst hv
      injection heq with _ _ _ _ h5
      rw [h5]
      exact hf
  | _ => simp_all

/-- RL with `res = false`: the content's forgettability (which contains the kill-step of every
    BC-dead borrow in it) is stored locally. -/
theorem rl_mut_forgettable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {b : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Value}
    {τs : List BC.Value} {v_c : Value} {vis : Bool}
    (h : (Value.resLoan false ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).WellFormed D Δ Γ Α b) :
    HasType D Δ Γ ∅ v_c τ_p ∧ Forgettable D Δ Γ ∅ true v_c := by
  simp only [Value.WellFormed] at h
  obtain ⟨-, -, -, -, -, -, -, hres, -⟩ := h
  exact ⟨(hres trivial).2.1, (hres trivial).2.2⟩

end BorrowCheck.LLBCA.Tests.RefEndDeadRes2
#print axioms BorrowCheck.LLBCA.Tests.RefEndDeadRes2.arb_hasType
#print axioms BorrowCheck.LLBCA.Tests.RefEndDeadRes2.resb_endable_tp
#print axioms BorrowCheck.LLBCA.Tests.RefEndDeadRes2.rl_mut_forgettable
