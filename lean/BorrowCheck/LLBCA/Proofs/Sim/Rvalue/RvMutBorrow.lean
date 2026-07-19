/-
  BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvMutBorrow — Rvalue simulation: mutable borrow
  (Rv-MutableBorrow).

  From BC's `EnvAccess Ω_r p .mut τ_c π`, `Compat τ_p τ_c`, `LftLive Γ α`, `LftGe Γ α β`, and
  `EnvWrite Ω_r π (.mutLoan α τ_p) Ω_r'`, build the LLBC^α mutable borrow. The access
  (`access_sim_mut`), fresh loan (`exists_freshLoan`), write (`writeExists_of_place`),
  env-subtyping (`envSubtype_write`), and typing are all proved; the `WellFormedVal` invariant
  preservation is a documented `sorry` (see below).
-/
import BorrowCheck.LLBCA.Proofs.Sim.Operand
import BorrowCheck.LLBCA.Proofs.Sim.MoveInfra
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.MutBorrowReloc

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems LftLive LftGe LftLe)


/-! ### Fresh loan existence -/

theorem exists_freshLoan (Ω : Env) : ∃ ℓ, Ω.FreshLoan ℓ := by
  refine ⟨⟨(Ω.loans.map LLBC.LoanId.id).foldr Nat.max 0 + 1⟩, ?_⟩
  simp only [Env.FreshLoan]
  intro hmem
  have h1 : ((Ω.loans.map LLBC.LoanId.id).foldr Nat.max 0 + 1) ∈ Ω.loans.map LLBC.LoanId.id :=
    List.mem_map.mpr ⟨_, hmem, rfl⟩
  have h2 : ∀ (l : List Nat) (n : Nat), n ∈ l → n ≤ l.foldr Nat.max 0 := by
    intro l
    induction l with
    | nil => intro n hn; simp at hn
    | cons a l ih =>
        intro n hn
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hn with rfl | hn'
        · exact Nat.le_max_left _ _
        · exact le_trans (ih n hn') (Nat.le_max_right _ _)
  exact absurd (h2 _ _ h1) (by omega)

/-- Rv-MutableBorrow simulation. -/
theorem rvMutBorrow_sim {Γ : LftCtx} {Ω_l : Env} {Ω_r Ω_r' : BC.Env} {p : BC.Place}
    {τ_p τ_c : BC.Value} {π : Path} {α β : Lifetime}
    (hwf : Env.WellFormed Γ Ω_l) (hsub : EnvSubtype Γ Ω_l Ω_r)
    (hacc : BC.EnvAccess Ω_r p .mut τ_c π)
    (hcompat : BC.Compat τ_p τ_c)
    (hwfτ : BC.Value.AllLive Γ τ_p)
    (hα : LftLive Γ α) (hαβ : LftGe Γ α β) (hβ : LftLive Γ β)
    (hwr : BC.EnvWrite Ω_r π (.mutLoan α τ_p) Ω_r') :
    RvSim Γ Ω_l (.mutBorrow p) (.mutBorrow β τ_p τ_c) Ω_r' := by
  obtain ⟨i_r, Pi⟩ := π
  obtain ⟨v_c, i_l, hpl, hty, hal⟩ := access_sim_mut hwf hsub hacc
  obtain ⟨σ_c, hto_c, hsub_c⟩ := hty
  -- Compat τ_p σ_c from Compat τ_p τ_c and σ_c ≤ τ_c
  have hcompat_σ : BC.Compat τ_p σ_c :=
    BC.Compat.trans hcompat (BC.Compat.symm (BC.Subtype.toCompat hsub_c))
  obtain ⟨ℓ, hfresh⟩ := exists_freshLoan Ω_l
  obtain ⟨Ω_l', hwl⟩ := writeExists_of_place hpl (.mutLoan ℓ α τ_p)
  refine ⟨Ω_l', .mutBorrow ℓ β τ_p v_c, ?_, ?_, ?_, ?_⟩
  · -- EvalRv.mutBorrow
    exact EvalRv.mutBorrow rfl hpl hto_c hcompat_σ hwfτ hα hαβ hβ hfresh hwl rfl
  · -- WellFormedVal: the fresh matched ML↔MB pair, established by `wf_mutBorrow_relocate`.
    exact wf_mutBorrow_relocate hwf hpl hto_c hwfτ hcompat_σ hα hβ hαβ hfresh hwl
  · -- EnvSubtype via envSubtype_write
    exact envSubtype_write hwf hsub hpl hacc hwl hwr
      ⟨.mutLoan α τ_p, ToBC.mutLoan rfl rfl, BC.Subtype.refl rfl⟩
  · -- HasType (.mutBorrow ℓ β τ_p v_c) (.mutBorrow β τ_p τ_c)
    exact ⟨.mutBorrow β τ_p σ_c, ToBC.mutBorrow rfl hto_c rfl,
      BC.Subtype.mutBorrow rfl rfl (LftLe.refl rfl) (BC.Subtype.refl rfl) hsub_c⟩

end BorrowCheck.LLBCA
