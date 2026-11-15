module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsLinks
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBackSharedEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Basic
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsReorg
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Values.endHardShrBorrows_eq_map
    (Ξ : BC.LftCtx) (vs : List Value) :
    Values.endHardShrBorrows Ξ vs =
      vs.map (Value.endHardShrBorrows Ξ) := by
  induction vs with
  | nil => rfl
  | cons head tail ih =>
      simp only [Values.endHardShrBorrows, List.map_cons, ih]

private theorem Values.AllValidLifetimes.of_get
    {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      vs[i].AllValidLifetimes Γ) :
    Values.AllValidLifetimes Γ vs := by
  induction vs with
  | nil => trivial
  | cons head tail ih =>
      constructor
      · exact h 0 (by simp)
      · exact ih (fun i hi => by
          have hsucc := h (i + 1) (by simpa using hi)
          rw [List.getElem_cons_succ] at hsucc
          exact hsucc)

private theorem Values.Endable.of_get {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      vs[i].Endable D Δ (Γ.killSet Alpha)) :
    Values.Endable D Δ (Γ.killSet Alpha) vs := by
  simp only [Values.Endable]
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact h i hi

private theorem Values.Endable.get {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {vs : List Value}
    (h : Values.Endable D Δ (Γ.killSet Alpha) vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].Endable D Δ (Γ.killSet Alpha) := by
  simp only [Values.Endable] at h
  exact h vs[i] (List.getElem_mem hi)

private theorem Value.endHardShrBorrows_mutLoan_inv
    {Ξ : BC.LftCtx} {v : Value}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : v.endHardShrBorrows Ξ =
      .mutLoan vis ℓ α₀ α τ_f τs) :
    v = .mutLoan vis ℓ α₀ α τ_f τs := by
  cases v with
  | ifThenElse => simp [Value.endHardShrBorrows] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | fnPtr =>
      simp [Value.endHardShrBorrows] at h
  | cyclicMutLoan => simp [Value.endHardShrBorrows] at h
  | cyclicMutBorrow => simp [Value.endHardShrBorrows] at h
  | lit => simp [Value.endHardShrBorrows] at h
  | var => simp [Value.endHardShrBorrows] at h
  | tuple => simp [Value.endHardShrBorrows] at h
  | mutLoan =>
      simpa [Value.endHardShrBorrows] using h
  | mutBorrow => simp [Value.endHardShrBorrows] at h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp [Value.endHardShrBorrows] at h
  | virtualMutLoan => simp [Value.endHardShrBorrows] at h
  | fakeMutLoan => simp [Value.endHardShrBorrows] at h
  | shrLoan => simp [Value.endHardShrBorrows] at h
  | shrBorrow ℓ α₀ τ₀ α τ =>
      by_cases! hmem : ¬ BC.LftLive Ξ α₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadShrBorrow α τ₀ τ => simp [Value.endHardShrBorrows] at h
  | box => simp [Value.endHardShrBorrows] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | adt => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_resLoan_inv
    {Ξ : BC.LftCtx} {v current : Value} {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {β α : Option Lifetime} {p f : BC.Value} {ts : List BC.Value}
    (h : v.endHardShrBorrows Ξ = .resLoan res ℓ α₀ α p current vis β₀ β f ts) :
    ∃ source, v = .resLoan res ℓ α₀ α p source vis β₀ β f ts ∧
      current = source.endHardShrBorrows Ξ := by
  cases v with
  | ifThenElse => simp [Value.endHardShrBorrows] at h
  | resLoan =>
      simp only [Value.endHardShrBorrows, Value.resLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, he, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨_, rfl, he.symm⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      by_cases hh : ¬ BC.LftLive Ξ α₀
      · simp [Value.endHardShrBorrows, hh] at h
      · simp [Value.endHardShrBorrows, hh] at h
  | deadMutBorrow | deadShrBorrow => simp [Value.endHardShrBorrows] at h
  | bot inner t =>
      cases inner with
      | none | some => simp [Value.endHardShrBorrows] at h
  | lit | var | tuple | box | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | adt | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | fnPtr =>
      simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_resBorrow_inv
    {Ξ : BC.LftCtx} {v : Value} {res_b : Bool} {ℓ : LoanId}
    {α₀ α β₀ : Lifetime} {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value}
    (h : v.endHardShrBorrows Ξ = .resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f) :
    v = .resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f := by
  cases v with
  | ifThenElse => simp [Value.endHardShrBorrows] at h
  | resBorrow => exact h
  | shrBorrow ℓ α₀ τ₀ α τ =>
      by_cases hh : ¬ BC.LftLive Ξ α₀
      · simp [Value.endHardShrBorrows, hh] at h
      · simp [Value.endHardShrBorrows, hh] at h
  | deadMutBorrow | deadShrBorrow => simp [Value.endHardShrBorrows] at h
  | bot inner t =>
      cases inner with
      | none | some => simp [Value.endHardShrBorrows] at h
  | lit | var | tuple | box | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | adt | resLoan | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | fnPtr =>
      simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_cyclicResLoan_inv
    {Ξ : BC.LftCtx} {v current : Value} {vis : Bool} {ℓ : LoanId}
    {β₀ β : Lifetime} {f : BC.Value} {ts : List BC.Value}
    (h : v.endHardShrBorrows Ξ = .cyclicResLoan vis ℓ Α_c β₀ β f ts current) :
    ∃ source, v = .cyclicResLoan vis ℓ Α_c β₀ β f ts source ∧
      current = source.endHardShrBorrows Ξ := by
  cases v with
  | ifThenElse => simp [Value.endHardShrBorrows] at h
  | cyclicResLoan =>
      simp only [Value.endHardShrBorrows, Value.cyclicResLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, he⟩ := h
      exact ⟨_, rfl, he.symm⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      by_cases hh : ¬ BC.LftLive Ξ α₀
      · simp [Value.endHardShrBorrows, hh] at h
      · simp [Value.endHardShrBorrows, hh] at h
  | deadMutBorrow | deadShrBorrow => simp [Value.endHardShrBorrows] at h
  | bot inner t =>
      cases inner with
      | none | some => simp [Value.endHardShrBorrows] at h
  | lit | var | tuple | box | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | adt | resLoan | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResBorrow | fnPtr =>
      simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_cyclicResBorrow_inv
    {Ξ : BC.LftCtx} {v : Value} {ℓ : LoanId}
    {β₀ : Lifetime} {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value}
    (h : v.endHardShrBorrows Ξ = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) :
    v = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts := by
  cases v with
  | ifThenElse => simp [Value.endHardShrBorrows] at h
  | cyclicResBorrow => exact h
  | shrBorrow ℓ α₀ τ₀ α τ =>
      by_cases hh : ¬ BC.LftLive Ξ α₀
      · simp [Value.endHardShrBorrows, hh] at h
      · simp [Value.endHardShrBorrows, hh] at h
  | deadMutBorrow | deadShrBorrow => simp [Value.endHardShrBorrows] at h
  | bot inner t =>
      cases inner with
      | none | some => simp [Value.endHardShrBorrows] at h
  | lit | var | tuple | box | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | adt | resLoan | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan | fnPtr =>
      simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_mutBorrow_inv
    {Ξ : BC.LftCtx} {v : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {current : Value}
    (h : v.endHardShrBorrows Ξ =
      .mutBorrow ℓ α₀ α τ_p_0 τ_p current) :
    ∃ sourceCurrent,
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p sourceCurrent ∧
      current = sourceCurrent.endHardShrBorrows Ξ := by
  cases v with
  | ifThenElse => simp [Value.endHardShrBorrows] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | fnPtr =>
      simp [Value.endHardShrBorrows] at h
  | cyclicMutLoan => simp [Value.endHardShrBorrows] at h
  | cyclicMutBorrow => simp [Value.endHardShrBorrows] at h
  | lit => simp [Value.endHardShrBorrows] at h
  | var => simp [Value.endHardShrBorrows] at h
  | tuple => simp [Value.endHardShrBorrows] at h
  | mutLoan => simp [Value.endHardShrBorrows] at h
  | mutBorrow ℓ' α'₀ α' τ'_p_0 τ'_p sourceCurrent =>
      simp only [Value.endHardShrBorrows] at h
      injection h
      subst_vars
      exact ⟨sourceCurrent, rfl, rfl⟩
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp [Value.endHardShrBorrows] at h
  | virtualMutLoan => simp [Value.endHardShrBorrows] at h
  | fakeMutLoan => simp [Value.endHardShrBorrows] at h
  | shrLoan => simp [Value.endHardShrBorrows] at h
  | shrBorrow ℓ α₀ τ₀ α τ =>
      by_cases! hmem : ¬ BC.LftLive Ξ α₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadShrBorrow α τ₀ τ => simp [Value.endHardShrBorrows] at h
  | box => simp [Value.endHardShrBorrows] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | adt => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_shrLoan_inv
    {Ξ : BC.LftCtx} {v : Value} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} {inner : Value}
    (h : v.endHardShrBorrows Ξ = .shrLoan vis ℓ α inner) :
    ∃ sourceInner,
      v = .shrLoan vis ℓ α sourceInner ∧
      inner = sourceInner.endHardShrBorrows Ξ := by
  cases v with
  | ifThenElse => simp [Value.endHardShrBorrows] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | fnPtr =>
      simp [Value.endHardShrBorrows] at h
  | cyclicMutLoan => simp [Value.endHardShrBorrows] at h
  | cyclicMutBorrow => simp [Value.endHardShrBorrows] at h
  | lit => simp [Value.endHardShrBorrows] at h
  | var => simp [Value.endHardShrBorrows] at h
  | tuple => simp [Value.endHardShrBorrows] at h
  | mutLoan => simp [Value.endHardShrBorrows] at h
  | mutBorrow => simp [Value.endHardShrBorrows] at h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp [Value.endHardShrBorrows] at h
  | virtualMutLoan => simp [Value.endHardShrBorrows] at h
  | fakeMutLoan => simp [Value.endHardShrBorrows] at h
  | shrLoan vis' ℓ' α' sourceInner =>
      simp only [Value.endHardShrBorrows] at h
      injection h
      subst_vars
      exact ⟨sourceInner, rfl, rfl⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      by_cases! hmem : ¬ BC.LftLive Ξ α₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadShrBorrow α τ₀ τ => simp [Value.endHardShrBorrows] at h
  | box => simp [Value.endHardShrBorrows] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | adt => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_shrBorrow_inv
    {Ξ : BC.LftCtx} {v : Value}
    {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
    (h : v.endHardShrBorrows Ξ =
      .shrBorrow ℓ α₀ τ₀ α τ) :
    v = .shrBorrow ℓ α₀ τ₀ α τ ∧ BC.LftLive Ξ α₀ := by
  cases v with
  | ifThenElse => simp [Value.endHardShrBorrows] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | fnPtr =>
      simp [Value.endHardShrBorrows] at h
  | cyclicMutLoan => simp [Value.endHardShrBorrows] at h
  | cyclicMutBorrow => simp [Value.endHardShrBorrows] at h
  | lit => simp [Value.endHardShrBorrows] at h
  | var => simp [Value.endHardShrBorrows] at h
  | tuple => simp [Value.endHardShrBorrows] at h
  | mutLoan => simp [Value.endHardShrBorrows] at h
  | mutBorrow => simp [Value.endHardShrBorrows] at h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp [Value.endHardShrBorrows] at h
  | virtualMutLoan => simp [Value.endHardShrBorrows] at h
  | fakeMutLoan => simp [Value.endHardShrBorrows] at h
  | shrLoan => simp [Value.endHardShrBorrows] at h
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp only [Value.endHardShrBorrows, hmem, not_true_eq_false, ↓reduceIte] at h
        injection h
        subst_vars
        exact ⟨rfl, hmem⟩
  | deadShrBorrow α τ₀ τ => simp [Value.endHardShrBorrows] at h
  | box => simp [Value.endHardShrBorrows] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | adt => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_cyclicMutLoan_inv
    {Ξ : BC.LftCtx} {v : Value}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : v.endHardShrBorrows Ξ =
      .cyclicMutLoan vis ℓ Α_c α τ_f τs) :
    v = .cyclicMutLoan vis ℓ Α_c α τ_f τs := by
  cases v with
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α τ₀ τ => simp [Value.endHardShrBorrows] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | cyclicMutLoan => simpa [Value.endHardShrBorrows] using h
  | _ => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_cyclicMutBorrow_inv
    {Ξ : BC.LftCtx} {v : Value}
    {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (h : v.endHardShrBorrows Ξ =
      .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) :
    ∃ sourceCurrent,
      v = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c sourceCurrent ∧
      v_c = sourceCurrent.endHardShrBorrows Ξ := by
  cases v with
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α τ₀ τ => simp [Value.endHardShrBorrows] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | cyclicMutBorrow ℓ' Α_c β' τ'_p_0 τ'_p τ'_c_0 τ'_c sourceCurrent =>
      simp only [Value.endHardShrBorrows] at h
      injection h
      subst_vars
      exact ⟨sourceCurrent, rfl, rfl⟩
  | _ => simp [Value.endHardShrBorrows] at h

/-- Ending hard shared borrows never changes a loan identifier: the only
    constructor it rewrites is a shared *borrow*, which owns no loan. -/
private theorem Value.endHardShrBorrows_loanId
    {Ξ : BC.LftCtx} {v : Value} {ℓ : LoanId}
    (h : (v.endHardShrBorrows Ξ).loanId = some ℓ) :
    v.loanId = some ℓ := by
  cases v with
  | resLoan | cyclicResLoan => simpa only [Value.endHardShrBorrows, Value.loanId] using h
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, Value.loanId, hmem] at h
      · simp [Value.endHardShrBorrows, Value.loanId, hmem] at h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp_all [Value.endHardShrBorrows, Value.loanId]
  | deadShrBorrow α τ₀ τ => simp_all [Value.endHardShrBorrows, Value.loanId]
  | bot inner τ =>
      cases inner with
      | none => simp_all [Value.endHardShrBorrows, Value.loanId]
      | some inner => simp_all [Value.endHardShrBorrows, Value.loanId]
  | mutLoan vis' ℓ' α'₀ α' τ'_f τ's =>
      simpa [Value.endHardShrBorrows, Value.loanId] using h
  | cyclicMutLoan vis' ℓ' Α_c α' τ'_f τ's =>
      simpa [Value.endHardShrBorrows, Value.loanId] using h
  | shrLoan vis' ℓ' α' inner =>
      simpa [Value.endHardShrBorrows, Value.loanId] using h
  | _ => simp [Value.endHardShrBorrows, Value.loanId] at h

/-- Ending hard shared borrows never changes a mutable-borrow identifier. -/
private theorem Value.endHardShrBorrows_mutBorrowId
    {Ξ : BC.LftCtx} {v : Value} {ℓ : LoanId}
    (h : (v.endHardShrBorrows Ξ).mutBorrowId = some ℓ) :
    v.mutBorrowId = some ℓ := by
  cases v with
  | resBorrow | cyclicResBorrow =>
      simpa only [Value.endHardShrBorrows, Value.mutBorrowId] using h
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, Value.mutBorrowId, hmem] at h
      · simp [Value.endHardShrBorrows, Value.mutBorrowId, hmem] at h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp_all [Value.endHardShrBorrows, Value.mutBorrowId]
  | deadShrBorrow α τ₀ τ => simp_all [Value.endHardShrBorrows, Value.mutBorrowId]
  | bot inner τ =>
      cases inner with
      | none => simp_all [Value.endHardShrBorrows, Value.mutBorrowId]
      | some inner => simp_all [Value.endHardShrBorrows, Value.mutBorrowId]
  | mutBorrow ℓ' α'₀ α' τ'_p_0 τ'_p inner =>
      simpa [Value.endHardShrBorrows, Value.mutBorrowId] using h
  | cyclicMutBorrow ℓ' Α_c β' τ'_p_0 τ'_p τ'_c_0 τ'_c inner =>
      simpa [Value.endHardShrBorrows, Value.mutBorrowId] using h
  | _ => simp [Value.endHardShrBorrows, Value.mutBorrowId] at h

mutual
/-- Ending hard shared borrows commutes with erasing hidden-loan lifetimes. -/
private theorem Value.eraseHidden_endHardShrBorrows (Ξ : BC.LftCtx) :
    ∀ v : Value, (v.endHardShrBorrows Ξ).eraseHiddenLoanLifetimes =
      v.eraseHiddenLoanLifetimes.endHardShrBorrows Ξ
  | .lit .. | .resBorrow .. | .cyclicResBorrow .. | .mutLoan .. | .cyclicMutLoan ..
  | .deadMutBorrow _ _ _ _ _ | .deadShrBorrow _ _ _ | .bot none _ | .fnPtr .. => rfl
  | .resLoan _ _ _ _ _ c _ _ _ _ _ | .activatedResLoan _ _ _ _ _ c
  | .activatedResBorrow _ _ _ _ c | .cyclicResLoan _ _ Α_c _ _ _ _ c | .var _ c
  | .mutBorrow _ _ _ _ _ c | .cyclicMutBorrow _ Α_c _ _ _ _ _ c
  | .virtualMutLoan _ _ c _ _ | .fakeMutLoan _ c | .box c
  | .bot (some c) _ | .ifThenElse _ _ c _ _ => by
      simp only [Value.endHardShrBorrows, Value.eraseHiddenLoanLifetimes,
        Value.eraseHidden_endHardShrBorrows Ξ c]
  | .shrLoan vis _ _ c => by
      cases vis with
      | false =>
          simp only [Value.endHardShrBorrows, Value.eraseHiddenLoanLifetimes,
            Value.eraseHidden_endHardShrBorrows Ξ c]
      | true =>
          simp only [Value.endHardShrBorrows, Value.eraseHiddenLoanLifetimes,
            Value.eraseHidden_endHardShrBorrows Ξ c]
  | .tuple vs | .adt _ _ _ _ _ vs _ _ => by
      simp only [Value.endHardShrBorrows, Value.eraseHiddenLoanLifetimes,
        Values.eraseHidden_endHardShrBorrows Ξ vs]
  | .shrBorrow _ α₀ _ _ _ => by
      by_cases h : BC.LftLive Ξ α₀
      · simp only [Value.endHardShrBorrows, Value.eraseHiddenLoanLifetimes, h,
          not_true_eq_false, if_false]
      · simp only [Value.endHardShrBorrows, Value.eraseHiddenLoanLifetimes, h,
          not_false_eq_true, if_true]

private theorem Values.eraseHidden_endHardShrBorrows (Ξ : BC.LftCtx) :
    ∀ vs : List Value, Values.eraseHiddenLoanLifetimes (Values.endHardShrBorrows Ξ vs) =
      Values.endHardShrBorrows Ξ (Values.eraseHiddenLoanLifetimes vs)
  | [] => rfl
  | v :: vs => by
      simp only [Values.endHardShrBorrows, Values.eraseHiddenLoanLifetimes,
        Value.eraseHidden_endHardShrBorrows Ξ v, Values.eraseHidden_endHardShrBorrows Ξ vs]
end

mutual
/-- Ending hard shared borrows commutes with erasing stored cyclic sets. -/
private theorem Value.eraseCyclicSets_endHardShrBorrows (Ξ : BC.LftCtx) :
    ∀ v : Value, (v.endHardShrBorrows Ξ).eraseCyclicSets =
      v.eraseCyclicSets.endHardShrBorrows Ξ
  | .lit .. | .resBorrow .. | .cyclicResBorrow .. | .mutLoan .. | .cyclicMutLoan ..
  | .deadMutBorrow _ _ _ _ _ | .deadShrBorrow _ _ _ | .bot none _ | .fnPtr .. => rfl
  | .resLoan _ _ _ _ _ c _ _ _ _ _ | .activatedResLoan _ _ _ _ _ c
  | .activatedResBorrow _ _ _ _ c | .cyclicResLoan _ _ Α_c _ _ _ _ c | .var _ c
  | .mutBorrow _ _ _ _ _ c | .cyclicMutBorrow _ Α_c _ _ _ _ _ c
  | .virtualMutLoan _ _ c _ _ | .fakeMutLoan _ c | .box c
  | .bot (some c) _ | .ifThenElse _ _ c _ _ | .shrLoan _ _ _ c => by
      simp only [Value.endHardShrBorrows, Value.eraseCyclicSets,
        Value.eraseCyclicSets_endHardShrBorrows Ξ c]
  | .tuple vs | .adt _ _ _ _ _ vs _ _ => by
      simp only [Value.endHardShrBorrows, Value.eraseCyclicSets,
        Values.eraseCyclicSets_endHardShrBorrows Ξ vs]
  | .shrBorrow _ α₀ _ _ _ => by
      by_cases h : BC.LftLive Ξ α₀
      · simp only [Value.endHardShrBorrows, Value.eraseCyclicSets, h,
          not_true_eq_false, if_false]
      · simp only [Value.endHardShrBorrows, Value.eraseCyclicSets, h,
          not_false_eq_true, if_true]

private theorem Values.eraseCyclicSets_endHardShrBorrows (Ξ : BC.LftCtx) :
    ∀ vs : List Value, Values.eraseCyclicSets (Values.endHardShrBorrows Ξ vs) =
      Values.endHardShrBorrows Ξ (Values.eraseCyclicSets vs)
  | [] => rfl
  | v :: vs => by
      simp only [Values.endHardShrBorrows, Values.eraseCyclicSets,
        Value.eraseCyclicSets_endHardShrBorrows Ξ v,
        Values.eraseCyclicSets_endHardShrBorrows Ξ vs]
end

private theorem Value.HardHeadLive.endHardShrBorrows {Γ : LftCtx} {v : Value}
    (h : v.HardHeadLive Γ) : (v.endHardShrBorrows Γ).HardHeadLive Γ := by
  cases v with
  | shrBorrow ℓ α₀ τ₀ α τ =>
      have hl : BC.LftLive Γ α₀ := h
      simp only [Value.endHardShrBorrows, hl, not_true_eq_false, if_false]
      exact hl
  | bot o τ =>
      cases o with
      | none => trivial
      | some _ => trivial
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | deadShrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt
  | fnPtr | ifThenElse => exact h

/-- Ending the hard shared borrows keeps the unkept edges of a node. -/
private theorem Value.unkeptEdge_endHardShrBorrows (Γ : BC.LftCtx) (v : Value) :
    (v.endHardShrBorrows Γ).unkeptEdge = v.unkeptEdge := by
  cases v with
  | shrBorrow ℓ α₀ τ₀ α τ =>
      by_cases h : BC.LftLive Γ α₀
      · simp only [Value.endHardShrBorrows, h, not_true_eq_false, ↓reduceIte]
      · simp only [Value.endHardShrBorrows, h, not_false_eq_true, ↓reduceIte]
        rfl
  | bot w τ =>
      cases w with
      | none | some =>
          funext e
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.endHardShrBorrows, Value.unkeptEdge]
  | lit | fnPtr | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | deadShrBorrow | box | adt
  | ifThenElse =>
      funext e
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.endHardShrBorrows, Value.unkeptEdge]

/-- Ending the hard shared borrows keeps a value covered by endable sources: an
    endable source stays one, since the ended value is BC-below the original. -/
private theorem Value.HardCovered.endHardShrBorrows {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) (hdead : ∀ α, ¬ BC.LftLive Γ α → BC.LftDead Γ (some α))
    (hhidLive : Γ.hidden ⊆ Γ.live)
    {v : Value} (hcov : v.HardCovered D Δ Γ) :
    ∀ {Α : BC.LftSet} {allowDead : Bool}, v.WellFormed D Δ Γ Α allowDead →
      ∀ {Γv : BC.LftCtx}, v.AllValidLifetimes Γv → v.ListsFree Γ.toLftCtx →
      (v.endHardShrBorrows Γ).HardCovered D Δ Γ := by
  induction hcov with
  | source hsub hend hvalid =>
      intro Α allowDead hwf Γv hval hfree
      exact .source
        ((Value.endHardShrBorrows_result hD hdead hhidLive hwf hval hfree).subtypeBack.trans hsub)
        hend hvalid
  | @node v hh _ ih =>
      intro Α allowDead hwf Γv hval hfree
      refine .node hh.endHardShrBorrows fun e c' h hk => ?_
      have h' := h
      rw [Value.childAt_endHardShrBorrows] at h
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      have hr : Read _ [e] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
      exact ih e c hc
        (fun hu => hk (hu.transfer (congrFun (Value.unkeptEdge_endHardShrBorrows Γ v).symm e) h'))
        (hwf.read_at hr hD) (hval.read hr) (hfree.read hr)

private theorem Value.Endable.endHardShrBorrows {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Alpha : Finset Lifetime}
    {allowDead : Bool} {v : Value}
    (hD : D.WellFormed)
    (hdead : ∀ α, ¬ BC.LftLive (Γ.killSet Alpha) α →
      BC.LftDead (Γ.killSet Alpha) (some α))
    (hwf : v.WellFormed D Δ (Γ.killSet Alpha) Α allowDead)
    {Γv : BC.LftCtx} (hval : v.AllValidLifetimes Γv)
    (hfree : v.ListsFree (Γ.killSet Alpha).toLftCtx)
    (hend : v.Endable D Δ (Γ.killSet Alpha)) :
    (v.endHardShrBorrows (Γ.killSet Alpha)).Endable D Δ (Γ.killSet Alpha) := by
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v Α with
  | h n ih =>
    cases v with
    | ifThenElse s b child τ_i_0 τ =>
        simp only [Value.endHardShrBorrows, Value.Endable] at hend ⊢
        exact ⟨ih (sizeOf child) (by simp at hsize ⊢; omega) hwf.1 hval.1
          (hfree.read (.ifThenElse rfl rfl (.base rfl rfl))) hend.1 rfl, hend.2⟩
    | resBorrow | cyclicResBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan =>
        simpa only [Value.endHardShrBorrows, Value.Endable] using hend
    | fnPtr => simp only [Value.endHardShrBorrows, Value.Endable]
    | resLoan res ℓ α₀ α p current vis β₀ β f ts =>
        simp only [Value.endHardShrBorrows, Value.Endable] at hend ⊢
        refine ⟨hend.1, ?_⟩
        intro hv
        have hc := (hend.2 hv).1
        have hfc := hfree.read (.resLoan rfl rfl (.base rfl rfl))
        have hcurrent := ih (sizeOf current) (by simp at hsize ⊢; omega)
          hwf.2.2.2.1 hval.2.2.2.2.1 hfc hc rfl
        have hresult := Value.endHardShrBorrows_result hD hdead Finset.inter_subset_right
          hwf.2.2.2.1 hval.2.2.2.2.1 hfc
        refine ⟨hcurrent, ?_⟩
        intro hd
        have hmb : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (.mutBorrow α p (current.endHardShrBorrows (Γ.killSet Alpha)).toBC)
            (.mutBorrow α p current.toBC) :=
          .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
            (hresult.subtypeBack.mono_alpha (Finset.empty_subset _))
        have hwmbF : (BC.Value.mutBorrow α p current.toBC).WellFormed D Δ.toBC :=
          BC.Value.WellFormed.mutBorrow_iff.mpr
            ⟨hwf.2.2.2.2.1.symm, hwf.2.2.2.2.2.2.2.2.2.1, (hwf.2.2.2.1.weak hD).toBCWF,
              lftVar_LC_bind α []⟩
        exact hmb.selfBot_of_subtype
          ((hend.2 hv).2 hd)
    | lit =>
        trivial
    | var name inner =>
        obtain ⟨_, _, hwfInner, _, hfrozen, _⟩ := hwf
        have heq :=
          Value.Frozen.endHardShrBorrows_eq hdead Finset.inter_subset_right hfrozen.frozen
        change inner.endHardShrBorrows (Γ.killSet Alpha) = inner at heq
        simpa only [Value.endHardShrBorrows, Value.Endable, heq] using hend
    | mutLoan =>
        exact hend
    | shrBorrow ℓ α₀ τ₀ α τ =>
        by_cases hmem : ¬ BC.LftLive (Γ.killSet Alpha) α₀
        · simp only [Value.endHardShrBorrows]
          rw [if_pos hmem]
          simp [Value.Endable]
        · simp only [Value.endHardShrBorrows]
          rw [if_neg hmem]
          exact hend
    | tuple vs =>
        rw [Value.endHardShrBorrows,
          Values.endHardShrBorrows_eq_map]
        simp only [Value.Endable] at hend ⊢
        exact Values.Endable.of_get (fun i hi => by
          have hiSource : i < vs.length := by simpa using hi
          simpa only [List.getElem_map] using
            ih (sizeOf vs[i]) (by
              have hlt := Value.getElem_size_lt vs i hiSource
              omega)
              (Values.WellFormed.get hwf i hiSource)
              (Values.AllValidLifetimes.get hval i hiSource)
              (hfree.read (.fieldTuple rfl (List.getElem?_eq_getElem hiSource) rfl (.base rfl rfl)))
              (by
                exact Values.Endable.get hend i hiSource)
              rfl)
    | mutBorrow ℓ α₀ α τ_p_0 τ_p current =>
        change (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p
          (current.endHardShrBorrows (Γ.killSet Alpha))).Endable
            D Δ (Γ.killSet Alpha)
        simp only [Value.Endable] at hend ⊢
        have hfc := hfree.read (.derefMutBorrow rfl rfl (.base rfl rfl))
        have hresult :=
          Value.endHardShrBorrows_result hD
            hdead Finset.inter_subset_right hwf.2.2.2.1 hval.2.2.2.2 hfc
        have hinner := ih (sizeOf current) (by
            simp at hsize ⊢
            omega) hwf.2.2.2.1 hval.2.2.2.2 hfc hend.2 rfl
        refine ⟨fun hpending => ?_, hinner⟩
        exact BC.Subtype.trans hresult.subtypeBack (hend.1 hpending)
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
        /- Ending the hard shared borrows does not touch `α`, `τ_p` or `τ_c`,
           which is all `Value.Endable` reads here. -/
        simpa only [Value.endHardShrBorrows, Value.Endable] using hend
    | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
        exact hend
    | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner =>
        simpa only [Value.endHardShrBorrows, Value.Endable] using hend
    | virtualMutLoan α₀ α inner τ_f τs =>
        simpa only [Value.endHardShrBorrows, Value.Endable] using hend
    | fakeMutLoan α inner =>
        simp only [Value.Endable] at hend
        simpa only [Value.endHardShrBorrows,
          Value.Endable] using
          ih (v := inner) (sizeOf inner) (by
            simp at hsize ⊢
            omega) hwf hval.2 (hfree.read (.fakeMutLoan rfl rfl (.base rfl rfl))) hend rfl
    | shrLoan vis ℓ α inner =>
        simp only [Value.Endable] at hend
        simpa only [Value.endHardShrBorrows,
          Value.Endable] using
          ih (v := inner) (sizeOf inner) (by
            simp at hsize ⊢
            omega) hwf.2 hval.2 (hfree.read (.shrLoan rfl rfl (.base rfl rfl))) hend rfl
    | box inner =>
        simp only [Value.Endable] at hend
        simpa only [Value.endHardShrBorrows,
          Value.Endable] using
          ih (v := inner) (sizeOf inner) (by
            simp at hsize ⊢
            omega) hwf hval (hfree.read (.derefBox rfl rfl (.base rfl rfl))) hend rfl
    | deadShrBorrow α τ₀ τ => simp [Value.endHardShrBorrows, Value.Endable]
    | bot inner τ =>
        cases inner with
        | none => simp [Value.endHardShrBorrows, Value.Endable]
        | some _ => simp [Value.endHardShrBorrows, Value.Endable]
    | adt T n? cons αs τs vs ηs τ_h_0? =>
        rw [Value.endHardShrBorrows,
          Values.endHardShrBorrows_eq_map]
        cases cons with
        | false =>
            simpa [Value.Endable] using hend
        | true =>
            have hvsA : Values.AllValidLifetimes Γv vs := by
              cases αs with
              | none => exact hval.1
              | some _ => exact hval.2.2.1
            simp only [Value.Endable] at hend ⊢
            intro w hw
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
            have hiSource : i < vs.length := by simpa using hi
            simpa only [List.getElem_map] using
              ih (sizeOf vs[i]) (by
                have hlt := Values.getElem_sizeOf_lt vs i hiSource
                simp at hsize
                omega)
                (Values.WellFormed.get hwf.1 i hiSource)
                (Values.AllValidLifetimes.get hvsA i hiSource)
                (hfree.read (.fieldAdt rfl (List.getElem?_eq_getElem hiSource) rfl (.base rfl rfl)))
                (hend vs[i] (List.getElem_mem hiSource))
                rfl

private theorem Env.SharedTransform.endHardShrBorrows {Δ : TyVarCtx}
    {Γ : LftCtx} {Ξ : BC.LftCtx} {allowDead : Bool}
    (hdead : ∀ α, ¬ BC.LftLive Ξ α → BC.LftDead Γ (some α))
    (hhidLive : Γ.hidden ⊆ Γ.live)
    {Ω : Env} (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    (hfree : ∀ {π : Path} {v : Value}, EnvRead Ω π v → v.ListsFree Γ.toLftCtx) :
    Env.SharedTransform D Δ Γ Ω (Ω.endHardShrBorrows Ξ) := {
  cyclicResLoanTarget := by
    intro π vis ℓ A β₀ β f ts current hr
    obtain ⟨Α, hw⟩ := hwf.wellFormed_read
      (hr.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
    exact ⟨π, vis, β, ts, current.endHardShrBorrows Ξ,
      hr.endHardShrBorrows, (Value.endHardShrBorrows_result hwf.declsWf hdead hhidLive hw
        (hval.read (hr.append (.cyclicResLoan rfl rfl (.base rfl rfl))))
        (hfree (hr.append (.cyclicResLoan rfl rfl (.base rfl rfl))))).shared⟩
  sharedLoanTarget := by
    intro π vis ℓ α inner hread husable
    have htarget :=
      EnvRead.endHardShrBorrows (Γ := Ξ) hread
    obtain ⟨Α, hinnerWf⟩ :=
      hwf.wellFormed_read
        (hread.append (.shrLoan rfl rfl (.base rfl rfl)))
    have hresult :=
      Value.endHardShrBorrows_result hwf.declsWf hdead hhidLive hinnerWf
        (hval.read (hread.append (.shrLoan rfl rfl (.base rfl rfl))))
        (hfree (hread.append (.shrLoan rfl rfl (.base rfl rfl))))
    exact ⟨π, vis, α, inner.endHardShrBorrows Ξ,
      htarget, .refl rfl, hresult.shared⟩
  sharedBorrowOrigin := by
    intro π ℓ α₀ τ₀ β τ hread
    obtain ⟨source, hsource, hvalue⟩ :=
      hread.endHardShrBorrows_inv
    have hinv :=
      source.endHardShrBorrows_shrBorrow_inv hvalue.symm
    rw [hinv.1] at hsource
    exact ⟨π, β, τ, hsource, .refl rfl, .refl rfl⟩
  cyclicMutBorrowTarget := by
    intro π ℓ A α τ_p_0 τ_p τ_c_0 τ_c v_c hread
    have htarget :=
      EnvRead.endHardShrBorrows (Γ := Ξ) hread
    obtain ⟨Α, hinnerWf⟩ :=
      hwf.wellFormed_read
        (hread.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
    have hresult :=
      Value.endHardShrBorrows_result hwf.declsWf hdead hhidLive hinnerWf
        (hval.read (hread.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))))
        (hfree (hread.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))))
    exact ⟨π, α, τ_p_0, τ_p, τ_c_0, τ_c, v_c.endHardShrBorrows Ξ,
      htarget, hresult.shared⟩
}

/-- The retained value of a cyclic mutable borrow keeps its type when hard
    shared borrows are ended: `Value.endHardShrBorrows` only ever moves a value
    *down* the BC subtyping order. -/
private theorem endHardShrBorrows_hasType {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hdead : ∀ α, ¬ BC.LftLive (Γ.killSet Alpha) α → BC.LftDead (Γ.killSet Alpha) (some α))
    {π_b : Path} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {v_c : Value}
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (htype : HasType D Δ (Γ.killSet Alpha) ∅ v_c τ_f) :
    HasType D Δ (Γ.killSet Alpha) ∅
      (v_c.endHardShrBorrows (Γ.killSet Alpha)) τ_f := by
  obtain ⟨Α, hwf_vc⟩ :=
    hinv.wellFormed.wellFormed_read
      (hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
  have hresult :=
    Value.endHardShrBorrows_result (Ξ := Γ.killSet Alpha)
      hinv.wellFormed.declsWf hdead Finset.inter_subset_right hwf_vc
      (hinv.allValid.read (hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))))
      (hinv.hiddenListsWf.listsFree_killSet Alpha
        (hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))))
  exact BC.Subtype.trans hresult.subtypeBack htype

private theorem Value.endHardShrBorrows_symbolic_inv
    {Ξ : BC.LftCtx} {v : Value} {s : SymbolId} {transparent : Bool} {lv : Literal}
    (h : v.endHardShrBorrows Ξ = .lit (some (s, transparent)) lv) :
    v = .lit (some (s, transparent)) lv := by
  cases v with
  | lit => exact h
  | shrBorrow ℓ α₀ initial α current =>
      simp only [Value.endHardShrBorrows] at h
      split at h
      · cases h
      · cases h
  | deadMutBorrow | deadShrBorrow => simp [Value.endHardShrBorrows] at h
  | bot inner τ =>
      cases inner with
      | none | some => simp [Value.endHardShrBorrows] at h
  | ifThenElse | var | tuple | box | mutLoan | mutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | adt | resLoan
  | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | fnPtr =>
      simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_conditional_inv
    {Ξ : BC.LftCtx} {v child : Value} {s : SymbolId} {b : Bool} {τ_i_0 τ : BC.Value}
    (h : v.endHardShrBorrows Ξ = .ifThenElse s b child τ_i_0 τ) :
    ∃ old, v = .ifThenElse s b old τ_i_0 τ := by
  cases v with
  | ifThenElse s' b' old τ'_i_0 τ' =>
      simp only [Value.endHardShrBorrows, Value.ifThenElse.injEq] at h
      obtain ⟨rfl, rfl, hc, rfl, rfl⟩ := h
      exact ⟨old, rfl⟩
  | shrBorrow ℓ α₀ initial α current =>
      simp only [Value.endHardShrBorrows] at h
      split at h
      · cases h
      · cases h
  | deadMutBorrow | deadShrBorrow => simp [Value.endHardShrBorrows] at h
  | bot inner τ =>
      cases inner with
      | none | some => simp [Value.endHardShrBorrows] at h
  | lit | var | tuple | box | mutLoan | mutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | adt | resLoan
  | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | fnPtr =>
      simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_box_inv
    {Ξ : BC.LftCtx} {v : Value} {inner : Value}
    (h : v.endHardShrBorrows Ξ = .box inner) :
    ∃ source, v = .box source ∧ inner = source.endHardShrBorrows Ξ := by
  cases v with
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadMutBorrow α' τ'_p_0 τ_p' τ'_c_0 τ_c' => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α' τ'₀ τ' => simp [Value.endHardShrBorrows] at h
  | bot inner τ' =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | box source =>
      simp only [Value.endHardShrBorrows, Value.box.injEq] at h
      exact ⟨source, rfl, h.symm⟩
  | _ => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_fakeMutLoan_inv
    {Ξ : BC.LftCtx} {v : Value} {α : Option Lifetime} {inner : Value}
    (h : v.endHardShrBorrows Ξ = .fakeMutLoan α inner) :
    ∃ source, v = .fakeMutLoan α source ∧ inner = source.endHardShrBorrows Ξ := by
  cases v with
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadMutBorrow α' τ'_p_0 τ_p' τ'_c_0 τ_c' => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α' τ'₀ τ' => simp [Value.endHardShrBorrows] at h
  | bot inner τ' =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | fakeMutLoan α' source =>
      simp only [Value.endHardShrBorrows, Value.fakeMutLoan.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨source, rfl, rfl⟩
  | _ => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_virtualMutLoan_inv
    {Ξ : BC.LftCtx} {v : Value} {α₀ α : Lifetime} {inner : Value} {τ_f : BC.Value}
    {τs : List BC.Value}
    (h : v.endHardShrBorrows Ξ = .virtualMutLoan α₀ α inner τ_f τs) :
    ∃ source, v = .virtualMutLoan α₀ α source τ_f τs ∧ inner = source.endHardShrBorrows Ξ := by
  cases v with
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadMutBorrow α' τ'_p_0 τ_p' τ'_c_0 τ_c' => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α' τ'₀ τ' => simp [Value.endHardShrBorrows] at h
  | bot inner τ' =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | virtualMutLoan α₀' α' source τ_f' τs' =>
      simp only [Value.endHardShrBorrows, Value.virtualMutLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨source, rfl, rfl⟩
  | _ => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_activatedResBorrow_inv
    {Ξ : BC.LftCtx} {v : Value} {α β : Option Lifetime} {p f : BC.Value} {inner : Value}
    (h : v.endHardShrBorrows Ξ = .activatedResBorrow α p β f inner) :
    ∃ source, v = .activatedResBorrow α p β f source ∧ inner = source.endHardShrBorrows Ξ := by
  cases v with
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadMutBorrow α' τ'_p_0 τ_p' τ'_c_0 τ_c' => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α' τ'₀ τ' => simp [Value.endHardShrBorrows] at h
  | bot inner τ' =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | activatedResBorrow α' p' β' f' source =>
      simp only [Value.endHardShrBorrows, Value.activatedResBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨source, rfl, rfl⟩
  | _ => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_activatedResLoan_inv
    {Ξ : BC.LftCtx} {v : Value} {α β : Option Lifetime} {p c f : BC.Value} {inner : Value}
    (h : v.endHardShrBorrows Ξ = .activatedResLoan α p c β f inner) :
    ∃ source, v = .activatedResLoan α p c β f source ∧ inner = source.endHardShrBorrows Ξ := by
  cases v with
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadMutBorrow α' τ'_p_0 τ_p' τ'_c_0 τ_c' => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α' τ'₀ τ' => simp [Value.endHardShrBorrows] at h
  | bot inner τ' =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | activatedResLoan α' p' c' β' f' source =>
      simp only [Value.endHardShrBorrows, Value.activatedResLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨source, rfl, rfl⟩
  | _ => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_tuple_inv
    {Ξ : BC.LftCtx} {v : Value} {ws : List Value}
    (h : v.endHardShrBorrows Ξ = .tuple ws) :
    ∃ vs, v = .tuple vs ∧ ws = vs.map (Value.endHardShrBorrows Ξ) := by
  cases v with
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadMutBorrow α' τ'_p_0 τ_p' τ'_c_0 τ_c' => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α' τ'₀ τ' => simp [Value.endHardShrBorrows] at h
  | bot inner τ' =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | tuple vs =>
      simp only [Value.endHardShrBorrows, Value.tuple.injEq] at h
      exact ⟨vs, rfl, h ▸ Values.endHardShrBorrows_eq_map Ξ vs⟩
  | _ => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_adt_inv
    {Ξ : BC.LftCtx} {v : Value} {T : String} {n : Nat} {c : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {ws : List Value}
    {ηs : List Lifetime} {τ_h_0? : Option BC.Value}
    (h : v.endHardShrBorrows Ξ = .adt T n c αs τs ws ηs τ_h_0?) :
    ∃ vs, v = .adt T n c αs τs vs ηs τ_h_0? ∧ ws = vs.map (Value.endHardShrBorrows Ξ) := by
  cases v with
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadMutBorrow α' τ'_p_0 τ_p' τ'_c_0 τ_c' => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α' τ'₀ τ' => simp [Value.endHardShrBorrows] at h
  | bot inner τ' =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | adt T' n' c' αs' τs' vs ηs' τ'_h_0? =>
      simp only [Value.endHardShrBorrows, Value.adt.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, h, rfl, rfl⟩ := h
      exact ⟨vs, rfl, h ▸ Values.endHardShrBorrows_eq_map Ξ vs⟩
  | _ => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_botSome_inv
    {Ξ : BC.LftCtx} {v : Value} {τ : BC.Value} {inner : Value}
    (h : v.endHardShrBorrows Ξ = .bot (some inner) τ) :
    ∃ source, v = .bot (some source) τ ∧ inner = source.endHardShrBorrows Ξ := by
  cases v with
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadMutBorrow α' τ'_p_0 τ_p' τ'_c_0 τ_c' => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α' τ'₀ τ' => simp [Value.endHardShrBorrows] at h
  | bot inner τ' =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some source =>
          simp only [Value.endHardShrBorrows, Value.bot.injEq,
            Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨source, rfl, rfl⟩
  | _ => simp [Value.endHardShrBorrows] at h

/-- Ending the hard shared borrows keeps every walk under a live `deref`
    capability: such a walk only crosses shared borrows of live lifetimes, which
    the map keeps. -/
private theorem PlaceEval.endHardShrBorrows {Ξ : LftCtx} {Ω : Env}
    {π π' : Path} {v out : Value} {P : Projs} {k : Capa}
    (hpe : PlaceEval Ξ Ω π v P k out π')
    (hk : ∃ g, k = .deref g ∧ BC.LftLive Ξ g) :
    PlaceEval Ξ (Ω.endHardShrBorrows Ξ) π (v.endHardShrBorrows Ξ) P k
      (out.endHardShrBorrows Ξ) π' := by
  induction hpe with
  | base hP hout =>
      subst hout
      exact .base hP rfl
  | ifThenElse hsrc _ ih =>
      subst hsrc
      exact .ifThenElse (by rw [Value.endHardShrBorrows]) (ih hk)
  | derefBox hv hP _ ih =>
      subst hv
      exact .derefBox (by rw [Value.endHardShrBorrows]) hP (ih hk)
  | derefMutBorrow hv hP hallow _ ih =>
      subst hv
      exact .derefMutBorrow (by rw [Value.endHardShrBorrows]) hP hallow (ih hk)
  | derefMutBorrowDerefCapa hv hP hk' hle _ ih =>
      subst hv
      exact .derefMutBorrowDerefCapa (by rw [Value.endHardShrBorrows]) hP hk' hle
        (ih hk)
  | @derefShrBorrow _ _ _ _ _ _ ℓ α₀ τ₀ α _ τ _ _ _ hv hread hallow _ ih =>
      subst hv
      obtain ⟨g, hkg, hg⟩ := hk
      rcases hallow with himm | ⟨γ, hγ, hle⟩
      · rw [hkg] at himm
        cases himm
      · rw [hkg] at hγ
        injection hγ with hγ
        subst hγ
        have hα₀ := BC.LftLe.live hle hg
        have hsb : Value.endHardShrBorrows Ξ (.shrBorrow ℓ α₀ τ₀ α τ) =
            .shrBorrow ℓ α₀ τ₀ α τ := by
          simp only [Value.endHardShrBorrows, hα₀, not_true_eq_false, ↓reduceIte]
        exact .derefShrBorrow hsb
          (by simpa only [Value.endHardShrBorrows] using hread.endHardShrBorrows)
          (Or.inr ⟨g, hkg, hle⟩) (ih ⟨g, hkg, hg⟩)
  | enterSharedLoan hv hnotMut _ ih =>
      subst hv
      exact .enterSharedLoan (by rw [Value.endHardShrBorrows]) hnotMut (ih hk)
  | enterVirtualMutLoan hv hallow _ ih =>
      subst hv
      exact .enterVirtualMutLoan (by rw [Value.endHardShrBorrows]) hallow (ih hk)
  | enterFakeMutLoan hv _ ih =>
      subst hv
      exact .enterFakeMutLoan (by rw [Value.endHardShrBorrows]) (ih hk)
  | cyclicMutLoan hv hborrow _ ih =>
      subst hv
      exact .cyclicMutLoan (by rw [Value.endHardShrBorrows])
        (by simpa only [Value.endHardShrBorrows] using hborrow.endHardShrBorrows) (ih hk)
  | enterVirtualBottom hv _ ih =>
      subst hv
      exact .enterVirtualBottom (by rw [Value.endHardShrBorrows]) (ih hk)
  | enterActivatedResBorrow hv _ ih =>
      subst hv
      exact .enterActivatedResBorrow (by rw [Value.endHardShrBorrows]) (ih hk)
  | cyclicResBorrow hv hP hk' hloan _ ih =>
      subst hv
      exact .cyclicResBorrow (by rw [Value.endHardShrBorrows]) hP hk'
        (by simpa only [Value.endHardShrBorrows] using hloan.endHardShrBorrows) (ih hk)
  | enterReservedLoan hv hk' _ ih =>
      subst hv
      exact .enterReservedLoan (by rw [Value.endHardShrBorrows]) hk' (ih hk)
  | enterActivatedResLoan hv _ ih =>
      subst hv
      exact .enterActivatedResLoan (by rw [Value.endHardShrBorrows]) (ih hk)
  | @fieldTuple _ _ _ _ _ vs _ _ _ _ hv hlookup hP _ ih =>
      subst hv
      exact .fieldTuple (vs := Values.endHardShrBorrows Ξ vs)
        (by rw [Value.endHardShrBorrows])
        (by rw [Values.endHardShrBorrows_eq_map, List.getElem?_map, hlookup]; rfl) hP (ih hk)
  | @fieldAdt _ _ _ _ _ _ _ _ _ _ υs _ _ _ _ _ _ hv hlookup hP _ ih =>
      subst hv
      exact .fieldAdt (υs := Values.endHardShrBorrows Ξ υs)
        (by rw [Value.endHardShrBorrows])
        (by rw [Values.endHardShrBorrows_eq_map, List.getElem?_map, hlookup]; rfl) hP (ih hk)

/-- Converse of `PlaceEval.endHardShrBorrows`: every walk of the mapped
    environment replays in the original one (an ended shared borrow has no
    content to enter). -/
private theorem PlaceEval.endHardShrBorrows_inv {Ξ : LftCtx} {Ω : Env}
    {π π' : Path} {v' out' : Value} {P : Projs} {k : Capa}
    (hpe : PlaceEval Ξ (Ω.endHardShrBorrows Ξ) π v' P k out' π')
    {v : Value} (hv : v' = v.endHardShrBorrows Ξ) :
    ∃ out, PlaceEval Ξ Ω π v P k out π' := by
  induction hpe generalizing v with
  | base hP hout =>
      exact ⟨v, .base hP rfl⟩
  | ifThenElse hsrc _ ih =>
      subst hsrc
      obtain ⟨old, rfl⟩ := Value.endHardShrBorrows_conditional_inv hv.symm
      simp only [Value.endHardShrBorrows] at hv
      injection hv with h₁ h₂ hc h₄
      obtain ⟨w, hw⟩ := ih hc
      exact ⟨w, .ifThenElse rfl hw⟩
  | derefBox hv' hP _ ih =>
      subst hv'
      obtain ⟨s, rfl, hs⟩ := Value.endHardShrBorrows_box_inv hv.symm
      obtain ⟨w, hw⟩ := ih hs
      exact ⟨w, .derefBox rfl hP hw⟩
  | derefMutBorrow hv' hP hallow _ ih =>
      subst hv'
      obtain ⟨s, rfl, hs⟩ := Value.endHardShrBorrows_mutBorrow_inv hv.symm
      obtain ⟨w, hw⟩ := ih hs
      exact ⟨w, .derefMutBorrow rfl hP hallow hw⟩
  | derefMutBorrowDerefCapa hv' hP hk' hle _ ih =>
      subst hv'
      obtain ⟨s, rfl, hs⟩ := Value.endHardShrBorrows_mutBorrow_inv hv.symm
      obtain ⟨w, hw⟩ := ih hs
      exact ⟨w, .derefMutBorrowDerefCapa rfl hP hk' hle hw⟩
  | derefShrBorrow hv' hread hallow _ ih =>
      subst hv'
      obtain ⟨rfl, -⟩ := Value.endHardShrBorrows_shrBorrow_inv hv.symm
      obtain ⟨l, hl, hle⟩ := hread.endHardShrBorrows_inv
      obtain ⟨s, rfl, hs⟩ := Value.endHardShrBorrows_shrLoan_inv hle.symm
      obtain ⟨w, hw⟩ := ih hs
      exact ⟨w, .derefShrBorrow rfl hl hallow hw⟩
  | enterSharedLoan hv' hnotMut _ ih =>
      subst hv'
      obtain ⟨s, rfl, hs⟩ := Value.endHardShrBorrows_shrLoan_inv hv.symm
      obtain ⟨w, hw⟩ := ih hs
      exact ⟨w, .enterSharedLoan rfl hnotMut hw⟩
  | enterVirtualMutLoan hv' hallow _ ih =>
      subst hv'
      obtain ⟨s, rfl, hs⟩ := Value.endHardShrBorrows_virtualMutLoan_inv hv.symm
      obtain ⟨w, hw⟩ := ih hs
      exact ⟨w, .enterVirtualMutLoan rfl hallow hw⟩
  | enterFakeMutLoan hv' _ ih =>
      subst hv'
      obtain ⟨s, rfl, hs⟩ := Value.endHardShrBorrows_fakeMutLoan_inv hv.symm
      obtain ⟨w, hw⟩ := ih hs
      exact ⟨w, .enterFakeMutLoan rfl hw⟩
  | cyclicMutLoan hv' hborrow _ ih =>
      subst hv'
      have hvl := Value.endHardShrBorrows_cyclicMutLoan_inv hv.symm
      subst hvl
      obtain ⟨b, hb, hbe⟩ := hborrow.endHardShrBorrows_inv
      obtain ⟨s, rfl, hs⟩ := Value.endHardShrBorrows_cyclicMutBorrow_inv hbe.symm
      obtain ⟨w, hw⟩ := ih hs
      exact ⟨w, .cyclicMutLoan rfl hb hw⟩
  | enterVirtualBottom hv' _ ih =>
      subst hv'
      obtain ⟨s, rfl, hs⟩ := Value.endHardShrBorrows_botSome_inv hv.symm
      obtain ⟨w, hw⟩ := ih hs
      exact ⟨w, .enterVirtualBottom rfl hw⟩
  | enterActivatedResBorrow hv' _ ih =>
      subst hv'
      obtain ⟨s, rfl, hs⟩ := Value.endHardShrBorrows_activatedResBorrow_inv hv.symm
      obtain ⟨w, hw⟩ := ih hs
      exact ⟨w, .enterActivatedResBorrow rfl hw⟩
  | cyclicResBorrow hv' hP hk' hloan _ ih =>
      subst hv'
      have hvb := Value.endHardShrBorrows_cyclicResBorrow_inv hv.symm
      subst hvb
      obtain ⟨l, hl, hle⟩ := hloan.endHardShrBorrows_inv
      obtain ⟨s, rfl, hs⟩ := Value.endHardShrBorrows_cyclicResLoan_inv hle.symm
      obtain ⟨w, hw⟩ := ih hs
      exact ⟨w, .cyclicResBorrow rfl hP hk' hl hw⟩
  | enterReservedLoan hv' hk' _ ih =>
      subst hv'
      obtain ⟨s, rfl, hs⟩ := Value.endHardShrBorrows_resLoan_inv hv.symm
      obtain ⟨w, hw⟩ := ih hs
      exact ⟨w, .enterReservedLoan rfl hk' hw⟩
  | enterActivatedResLoan hv' _ ih =>
      subst hv'
      obtain ⟨s, rfl, hs⟩ := Value.endHardShrBorrows_activatedResLoan_inv hv.symm
      obtain ⟨w, hw⟩ := ih hs
      exact ⟨w, .enterActivatedResLoan rfl hw⟩
  | fieldTuple hv' hlookup hP _ ih =>
      subst hv'
      obtain ⟨vs, rfl, rfl⟩ := Value.endHardShrBorrows_tuple_inv hv.symm
      rw [List.getElem?_map] at hlookup
      obtain ⟨w₀, hget, hw₀⟩ := Option.map_eq_some_iff.mp hlookup
      obtain ⟨w, hw⟩ := ih hw₀.symm
      exact ⟨w, .fieldTuple rfl hget hP hw⟩
  | fieldAdt hv' hlookup hP _ ih =>
      subst hv'
      obtain ⟨vs, rfl, rfl⟩ := Value.endHardShrBorrows_adt_inv hv.symm
      rw [List.getElem?_map] at hlookup
      obtain ⟨w₀, hget, hw₀⟩ := Option.map_eq_some_iff.mp hlookup
      obtain ⟨w, hw⟩ := ih hw₀.symm
      exact ⟨w, .fieldAdt rfl hget hP hw⟩

/-! ### The framing rule across the end of the hard shared borrows -/

private theorem mem_foldl_lifetimes_map {f : Value → Value} {vs : List Value} {z : Lifetime}
    (hf : ∀ v ∈ vs, (f v).toBC.lifetimes ⊆ v.toBC.lifetimes)
    (hz : z ∈ ((vs.map f).map Value.toBC).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅) :
    z ∈ (vs.map Value.toBC).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
  obtain ⟨τ, hτ, hzτ⟩ := (BC.Values.mem_foldl_lifetimes_iff.mp hz).resolve_left
    (Finset.notMem_empty z)
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hτ
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  exact BC.Values.mem_foldl_lifetimes_iff.mpr
    (Or.inr ⟨v.toBC, List.mem_map.mpr ⟨v, hv, rfl⟩, hf v hv hzτ⟩)

/-- Ending the hard shared borrows only removes lifetimes from the BC view. -/
theorem Value.toBC_lifetimes_endHardShrBorrows (Ξ : BC.LftCtx) :
    ∀ (v : Value), (v.endHardShrBorrows Ξ).toBC.lifetimes ⊆ v.toBC.lifetimes := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    cases v with
    | lit q lv => simp only [Value.endHardShrBorrows, subset_refl]
    | fnPtr f τs τ_fn τ_fn_0 => simp only [Value.endHardShrBorrows, subset_refl]
    | resLoan res ℓ α₀ α p v vis β₀ β f ts =>
        cases res with
        | false =>
            cases vis with
            | true => simp only [Value.endHardShrBorrows, Value.toBC, subset_refl]
            | false => simp only [Value.endHardShrBorrows, Value.toBC, subset_refl]
        | true =>
            simp only [Value.endHardShrBorrows, Value.toBC, BC.Value.lifetimes]
            refine Finset.union_subset_union (Finset.union_subset_union
              (Finset.union_subset_union (subset_refl _) ?_) (subset_refl _)) (subset_refl _)
            exact ih (sizeOf v) (by simp at hsize; omega) v rfl
    | resBorrow res ℓ α₀ α p ts β₀ β f₀ f => simp only [Value.endHardShrBorrows, subset_refl]
    | activatedResLoan α p c β f v =>
        simp only [Value.endHardShrBorrows, Value.toBC, subset_refl]
    | activatedResBorrow α p β f v =>
        simp only [Value.endHardShrBorrows, Value.toBC, subset_refl]
    | cyclicResLoan vis ℓ Α_c β₀ β f ts v =>
        cases vis with
        | true => simp only [Value.endHardShrBorrows, Value.toBC, subset_refl]
        | false => simp only [Value.endHardShrBorrows, Value.toBC, subset_refl]
    | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts => simp only [Value.endHardShrBorrows, subset_refl]
    | var name v => simp only [Value.endHardShrBorrows, Value.toBC, subset_refl]
    | tuple vs =>
        simp only [Value.endHardShrBorrows, Values.endHardShrBorrows_eq_map, Value.toBC,
          BC.Value.lifetimes]
        intro z hz
        refine mem_foldl_lifetimes_map (fun w hw => ?_) hz
        have := List.sizeOf_lt_of_mem hw
        exact ih (sizeOf w) (by simp at hsize; omega) w rfl
    | mutLoan vis ℓ α₀ α τ_f τs => simp only [Value.endHardShrBorrows, subset_refl]
    | mutBorrow ℓ α₀ α τ_p₀ τ_p current =>
        simp only [Value.endHardShrBorrows, Value.toBC, BC.Value.lifetimes]
        exact Finset.union_subset_union (subset_refl _)
          (ih (sizeOf current) (by simp at hsize; omega) current rfl)
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp only [Value.endHardShrBorrows, subset_refl]
    | cyclicMutLoan vis ℓ Α_c α τ_f τs => simp only [Value.endHardShrBorrows, subset_refl]
    | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current =>
        simp only [Value.endHardShrBorrows, Value.toBC, subset_refl]
    | virtualMutLoan α₀ α inner τ_f τs =>
        simp only [Value.endHardShrBorrows, Value.toBC, subset_refl]
    | fakeMutLoan α inner =>
        simp only [Value.endHardShrBorrows, Value.toBC, BC.Value.lifetimes]
        exact Finset.union_subset_union (subset_refl _)
          (ih (sizeOf inner) (by simp at hsize; omega) inner rfl)
    | shrLoan vis ℓ α inner =>
        cases vis with
        | true =>
            simp only [Value.endHardShrBorrows, Value.toBC, BC.Value.lifetimes]
            exact Finset.union_subset_union (subset_refl _)
              (ih (sizeOf inner) (by simp at hsize; omega) inner rfl)
        | false =>
            simp only [Value.endHardShrBorrows, Value.toBC]
            exact ih (sizeOf inner) (by simp at hsize; omega) inner rfl
    | shrBorrow ℓ α₀ τ₀ α τ =>
        simp only [Value.endHardShrBorrows]
        split
        · simp only [Value.toBC, BC.Value.lifetimes]
          exact Finset.union_subset_union (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
            (subset_refl _)
        · exact subset_refl _
    | deadShrBorrow α τ₀ τ => simp only [Value.endHardShrBorrows, subset_refl]
    | box inner =>
        simp only [Value.endHardShrBorrows, Value.toBC, BC.Value.lifetimes]
        exact ih (sizeOf inner) (by simp at hsize; omega) inner rfl
    | adt T n cons αs τs vs ηs τ_h_0? =>
        cases cons with
        | true =>
            simp only [Value.endHardShrBorrows, Values.endHardShrBorrows_eq_map, Value.toBC,
              BC.Value.lifetimes]
            intro z hz
            refine mem_foldl_lifetimes_map (fun w hw => ?_) hz
            have := List.sizeOf_lt_of_mem hw
            exact ih (sizeOf w) (by simp at hsize; omega) w rfl
        | false =>
            cases αs with
            | none => simp only [Value.endHardShrBorrows, Value.toBC, subset_refl]
            | some a => simp only [Value.endHardShrBorrows, Value.toBC, subset_refl]
    | bot v? τ =>
        cases v? with
        | none => simp only [Value.endHardShrBorrows, subset_refl]
        | some inner => simp only [Value.endHardShrBorrows, Value.toBC, subset_refl]
    | ifThenElse s b v τ_i_0 τ =>
        cases b with
        | true =>
            simp only [Value.endHardShrBorrows, Value.toBC, if_true, BC.Value.lifetimes]
            exact Finset.union_subset_union (ih (sizeOf v) (by simp at hsize; omega) v rfl)
              (subset_refl _)
        | false =>
            simp only [Value.endHardShrBorrows, Value.toBC, Bool.false_eq_true, if_false,
              BC.Value.lifetimes]
            exact Finset.union_subset_union (subset_refl _)
              (ih (sizeOf v) (by simp at hsize; omega) v rfl)

/-- Ending the hard shared borrows keeps `inits_frozen`: a shared borrow either stays or
    becomes a dead shared borrow, which is always accepted. -/
theorem Value.InitsFrozen.endHardShrBorrows {Γ Ξ : BC.LftCtx} {X : Finset Lifetime}
    {v : Value} (h : v.InitsFrozen Γ X) : (v.endHardShrBorrows Ξ).InitsFrozen Γ X := by
  induction h with
  | lit hv => subst hv; simp only [Value.endHardShrBorrows]; exact .lit rfl
  | var hv => subst hv; simp only [Value.endHardShrBorrows]; exact .var rfl
  | @bot _ v? _ hv =>
      subst hv
      cases v? with
      | none => simp only [Value.endHardShrBorrows]; exact .bot rfl
      | some w => simp only [Value.endHardShrBorrows]; exact .bot rfl
  | fnPtr hv => subst hv; simp only [Value.endHardShrBorrows]; exact .fnPtr rfl
  | deadMutBorrow hv => subst hv; simp only [Value.endHardShrBorrows]; exact .deadMutBorrow rfl
  | deadShrBorrow hv => subst hv; simp only [Value.endHardShrBorrows]; exact .deadShrBorrow rfl
  | cyclicMutLoan hv => subst hv; simp only [Value.endHardShrBorrows]; exact .cyclicMutLoan rfl
  | cyclicMutBorrow hv =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .cyclicMutBorrow rfl
  | cyclicResBorrow hv =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .cyclicResBorrow rfl
  | activatedResBorrow hv =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .activatedResBorrow rfl
  | adtFolded hv => subst hv; simp only [Value.endHardShrBorrows]; exact .adtFolded rfl
  | tuple hv _ ih =>
      subst hv
      simp only [Value.endHardShrBorrows, Values.endHardShrBorrows_eq_map]
      refine .tuple rfl (fun i hi => ?_)
      simp only [List.getElem_map]
      exact ih i (by simpa using hi)
  | adt hv _ ih =>
      subst hv
      simp only [Value.endHardShrBorrows, Values.endHardShrBorrows_eq_map]
      refine .adt rfl (fun k hk => ?_)
      simp only [List.getElem_map]
      exact ih k (by simpa using hk)
  | box hv _ ih => subst hv; simp only [Value.endHardShrBorrows]; exact .box rfl ih
  | fakeMutLoan hv _ ih =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .fakeMutLoan rfl ih
  | shrLoan hv _ ih => subst hv; simp only [Value.endHardShrBorrows]; exact .shrLoan rfl ih
  | ifThenElse hv _ ih =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .ifThenElse rfl ih
  | mutBorrow hv hα _ ih =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .mutBorrow rfl hα ih
  | shrBorrow hv hα =>
      subst hv
      simp only [Value.endHardShrBorrows]
      split
      · exact .deadShrBorrow rfl
      · exact .shrBorrow rfl hα
  | mutLoan hv hα => subst hv; simp only [Value.endHardShrBorrows]; exact .mutLoan rfl hα
  | virtualMutLoan hv hα =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .virtualMutLoan rfl hα
  | resBorrow hv hα hβ =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .resBorrow rfl hα hβ
  | activatedResLoan hv =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .activatedResLoan rfl
  | resLoan hv hα hβ _ ih =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .resLoan rfl hα hβ ih
  | cyclicResLoan hv hβ =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .cyclicResLoan rfl hβ

/-- Ending the hard shared borrows keeps `inits_kept`. -/
theorem Value.InitsKept.endHardShrBorrows {Γ Ξ : BC.LftCtx} {X : Finset Lifetime}
    {v : Value} (h : v.InitsKept Γ X) : (v.endHardShrBorrows Ξ).InitsKept Γ X := by
  induction h with
  | lit hv => subst hv; simp only [Value.endHardShrBorrows]; exact .lit rfl
  | var hv => subst hv; simp only [Value.endHardShrBorrows]; exact .var rfl
  | @bot _ _ v? _ hv =>
      subst hv
      cases v? with
      | none => simp only [Value.endHardShrBorrows]; exact .bot rfl
      | some w => simp only [Value.endHardShrBorrows]; exact .bot rfl
  | fnPtr hv => subst hv; simp only [Value.endHardShrBorrows]; exact .fnPtr rfl
  | deadMutBorrow hv => subst hv; simp only [Value.endHardShrBorrows]; exact .deadMutBorrow rfl
  | deadShrBorrow hv => subst hv; simp only [Value.endHardShrBorrows]; exact .deadShrBorrow rfl
  | cyclicMutLoan hv => subst hv; simp only [Value.endHardShrBorrows]; exact .cyclicMutLoan rfl
  | cyclicMutBorrow hv =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .cyclicMutBorrow rfl
  | cyclicResBorrow hv =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .cyclicResBorrow rfl
  | shrBorrow hv =>
      subst hv
      simp only [Value.endHardShrBorrows]
      split
      · exact .deadShrBorrow rfl
      · exact .shrBorrow rfl
  | tuple hv _ ih =>
      subst hv
      simp only [Value.endHardShrBorrows, Values.endHardShrBorrows_eq_map]
      refine .tuple rfl (fun i hi => ?_)
      simp only [List.getElem_map]
      exact ih i (by simpa using hi)
  | adt hv _ ih =>
      subst hv
      simp only [Value.endHardShrBorrows, Values.endHardShrBorrows_eq_map]
      refine .adt rfl (fun k hk => ?_)
      simp only [List.getElem_map]
      exact ih k (by simpa using hk)
  | adtFolded hv _ ih =>
      subst hv
      simp only [Value.endHardShrBorrows, Values.endHardShrBorrows_eq_map]
      refine .adtFolded rfl (fun k hk => ?_)
      simp only [List.getElem_map]
      exact ih k (by simpa using hk)
  | box hv _ ih => subst hv; simp only [Value.endHardShrBorrows]; exact .box rfl ih
  | fakeMutLoan hv _ ih =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .fakeMutLoan rfl ih
  | shrLoan hv _ ih => subst hv; simp only [Value.endHardShrBorrows]; exact .shrLoan rfl ih
  | ifThenElse hv _ ih =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .ifThenElse rfl ih
  | activatedResBorrow hv _ ih =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .activatedResBorrow rfl ih
  | activatedResLoan hv _ ih =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .activatedResLoan rfl ih
  | mutBorrow hv hα _ ih =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .mutBorrow rfl hα ih
  | mutLoan hv hα => subst hv; simp only [Value.endHardShrBorrows]; exact .mutLoan rfl hα
  | virtualMutLoan hv hα₀ hα =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .virtualMutLoan rfl hα₀ hα
  | resBorrow hv hα hβ =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .resBorrow rfl hα hβ
  | resLoan hv hα hβ _ ih =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .resLoan rfl hα hβ ih
  | cyclicResLoan hv hβ =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .cyclicResLoan rfl hβ

/-- Ending the hard shared borrows lists no new hidden lifetime. -/
theorem Env.hiddenLists_endHardShrBorrows_subset (Ξ : BC.LftCtx) (Ω : Env) :
    (Ω.endHardShrBorrows Ξ).hiddenLists ⊆ Ω.hiddenLists := by
  intro η hη
  obtain ⟨p, hp, hηp⟩ := Env.mem_hiddenLists.mp hη
  obtain ⟨S, T, n, c, a, t, u, ηs, τh, hr, hm⟩ := Value.mem_hiddenLists.mp hηp
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hp
  have hl : (Ω.endHardShrBorrows Ξ).lookup i = some p.2 := by
    simp only [Env.lookup, List.getElem?_eq_getElem hi, hget, Option.map_some]
  obtain ⟨w, hw, hwe⟩ := EnvRead.endHardShrBorrows_inv (π := ⟨i, S⟩) (.base hl hr)
  obtain ⟨vs, rfl, -⟩ := Value.endHardShrBorrows_adt_inv hwe.symm
  cases hw with
  | base hl' hr' =>
      exact Env.hiddenLists_subset_of_lookup hl'
        (Value.mem_hiddenLists.mpr ⟨S, _, _, _, _, _, _, _, _, hr', hm⟩)

/-- **The framing rule across the end of the hard shared borrows**, which maps every binding,
    outer ones included. -/
theorem Env.OuterFramesViewFrozen.endHardShrBorrows {Γ : LftCtx} {Ξ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterFramesViewFrozen Γ Ω) :
    Env.OuterFramesViewFrozen Γ (Ω.endHardShrBorrows Ξ) := by
  have hX : Γ.hidden \ Ω.hiddenLists ⊆ Γ.hidden \ (Ω.endHardShrBorrows Ξ).hiddenLists :=
    Finset.sdiff_subset_sdiff (subset_refl _) (Env.hiddenLists_endHardShrBorrows_subset Ξ Ω)
  intro x v hm
  rw [Env.outFrames_bindings_endHardShrBorrows] at hm
  obtain ⟨q, hq, hpq⟩ := List.mem_map.mp hm
  obtain ⟨x₀, v₀⟩ := q
  simp only [Prod.mk.injEq] at hpq
  obtain ⟨rfl, rfl⟩ := hpq
  obtain ⟨hview, hinits⟩ := h x v₀ hq
  exact ⟨(Value.toBC_lifetimes_endHardShrBorrows Ξ v₀).trans hview,
    hinits.endHardShrBorrows.mono (subset_refl _) hX⟩

/-- `Env.OuterFramesViewFrozen.endHardShrBorrows` for the third conjunct. -/
theorem Env.OuterFramesInitsKept.endHardShrBorrows {Γ : LftCtx} {Ξ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterFramesInitsKept Γ Ω) :
    Env.OuterFramesInitsKept Γ (Ω.endHardShrBorrows Ξ) := by
  have hX : Γ.hidden \ Ω.hiddenLists ⊆ Γ.hidden \ (Ω.endHardShrBorrows Ξ).hiddenLists :=
    Finset.sdiff_subset_sdiff (subset_refl _) (Env.hiddenLists_endHardShrBorrows_subset Ξ Ω)
  intro x v hm
  rw [Env.outFrames_bindings_endHardShrBorrows] at hm
  obtain ⟨q, hq, hpq⟩ := List.mem_map.mp hm
  obtain ⟨x₀, v₀⟩ := q
  simp only [Prod.mk.injEq] at hpq
  obtain ⟨rfl, rfl⟩ := hpq
  exact (h x v₀ hq).endHardShrBorrows.mono (subset_refl _) hX

/-- Killing the hard shared borrows keeps an entry `inits_kept` does not descend into. -/
theorem Value.UnkeptChild.endHardShrBorrows {Ξ : BC.LftCtx} {u c : Value} {e : PathElem}
    (hu : Value.UnkeptChild u e c) :
    Value.UnkeptChild (u.endHardShrBorrows Ξ) e (c.endHardShrBorrows Ξ) := by
  cases hu with
  | var hv he => subst hv he; exact .var (by simp only [Value.endHardShrBorrows]; rfl) rfl
  | bot hv he => subst hv he; exact .bot (by simp only [Value.endHardShrBorrows]; rfl) rfl
  | virtualMutLoan hv he =>
      subst hv he; exact .virtualMutLoan (by simp only [Value.endHardShrBorrows]; rfl) rfl
  | cyclicMutBorrow hv he =>
      subst hv he; exact .cyclicMutBorrow (by simp only [Value.endHardShrBorrows]; rfl) rfl
  | cyclicResLoan hv he =>
      subst hv he; exact .cyclicResLoan (by simp only [Value.endHardShrBorrows]; rfl) rfl

/-- `Read.endHardShrBorrows`, through the public `EnvRead.endHardShrBorrows` on a one-binding
    environment. -/
private theorem read_endHardShrBorrows {Ξ : BC.LftCtx} {v r : Value} {Q : PathElems}
    (h : Read v Q r) : Read (v.endHardShrBorrows Ξ) Q (r.endHardShrBorrows Ξ) := by
  have hl : (Env.mk [.binding .anon v]).lookup (⟨0, Q⟩ : Path).pos = some v := rfl
  cases EnvRead.endHardShrBorrows (Γ := Ξ) (EnvRead.base hl h) with
  | base hl' hr =>
      rw [Env.lookup, Env.bindings_endHardShrBorrows] at hl'
      simp [Env.bindings] at hl'
      subst hl'
      exact hr

/-- `Read.endHardShrBorrows_inv`, through the public `EnvRead.endHardShrBorrows_inv` on a
    one-binding environment. -/
private theorem read_endHardShrBorrows_inv (Ξ : BC.LftCtx) {v r' : Value} {Q : PathElems}
    (h : Read (v.endHardShrBorrows Ξ) Q r') : ∃ r, Read v Q r ∧ r' = r.endHardShrBorrows Ξ := by
  have hl : ((Env.mk [.binding .anon v]).endHardShrBorrows Ξ).lookup (⟨0, Q⟩ : Path).pos =
      some (v.endHardShrBorrows Ξ) := by
    rw [Env.lookup, Env.bindings_endHardShrBorrows]
    simp [Env.bindings]
  obtain ⟨r, hr, rfl⟩ := EnvRead.endHardShrBorrows_inv (EnvRead.base hl h)
  cases hr with
  | base hl' hr =>
      simp [Env.lookup, Env.bindings] at hl'
      subst hl'
      exact ⟨r, hr, rfl⟩

/-- Killing the hard shared borrows keeps the cycle targets off the kept paths. -/
theorem Value.KeptTargetsFree.endHardShrBorrows {Ξ : BC.LftCtx} {v : Value}
    (h : v.KeptTargetsFree) : (v.endHardShrBorrows Ξ).KeptTargetsFree := by
  intro P w hk
  obtain ⟨w₀, hr₀, rfl⟩ := read_endHardShrBorrows_inv Ξ hk.read
  have hk₀ : Value.KeptPath v P w₀ := by
    rcases Read.keptPath_or_unkept hr₀ with hk₀ | ⟨Q, R, e, u, c, hP, hq, hu, -⟩
    · exact hk₀
    · subst hP
      exact (hk.not_unkept (read_endHardShrBorrows hq.read) hu.endHardShrBorrows).elim
  have ht := h P w₀ hk₀
  cases hw : w₀.endHardShrBorrows Ξ with
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      rw [Value.endHardShrBorrows_cyclicMutLoan_inv hw] at ht
      simp at ht
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      rw [Value.endHardShrBorrows_cyclicResBorrow_inv hw] at ht
      simp at ht
  | _ => simp

/-- `Env.OuterCycleTargetsUnkept` across the killing of the hard shared borrows. -/
theorem Env.OuterCycleTargetsUnkept.endHardShrBorrows {Ξ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterCycleTargetsUnkept Ω) :
    Env.OuterCycleTargetsUnkept (Ω.endHardShrBorrows Ξ) := by
  intro x v hm
  rw [Env.outFrames_bindings_endHardShrBorrows] at hm
  obtain ⟨q, hq, hpq⟩ := List.mem_map.mp hm
  obtain ⟨x₀, v₀⟩ := q
  simp only [Prod.mk.injEq] at hpq
  obtain ⟨rfl, rfl⟩ := hpq
  exact Value.KeptTargetsFree.endHardShrBorrows (h x v₀ hq)

mutual
/-- Killing the hard shared borrows keeps a value without hard heads so: a
    shared borrow is either kept or replaced by an inert dead one. -/
theorem Value.NoHardPendingIn.endHardShrBorrows {Γ Ξ : BC.LftCtx} :
    ∀ {v : Value}, v.NoHardPendingIn Ξ → (v.endHardShrBorrows Γ).NoHardPendingIn Ξ
  | .lit _ _, _ => by simp only [Value.endHardShrBorrows, Value.NoHardPendingIn]
  | .var _ w, h => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn] at h ⊢
      exact Value.NoHardPendingIn.endHardShrBorrows h
  | .tuple ws, h => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn] at h ⊢
      exact Values.NoHardPendingIn.endHardShrBorrows h
  | .mutLoan .., h => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn] at h ⊢
      exact h
  | .mutBorrow _ _ _ _ _ w, h => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn] at h ⊢
      exact ⟨h.1, Value.NoHardPendingIn.endHardShrBorrows h.2⟩
  | .deadMutBorrow .., _ => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn]
  | .cyclicMutLoan .., h => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn] at h ⊢
      exact h
  | .cyclicMutBorrow _ _ _ _ _ _ _ w, h => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn] at h ⊢
      exact Value.NoHardPendingIn.endHardShrBorrows h
  | .virtualMutLoan _ _ w _ _, h => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn] at h ⊢
      exact ⟨h.1, h.2.1, Value.NoHardPendingIn.endHardShrBorrows h.2.2⟩
  | .fakeMutLoan _ w, h => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn] at h ⊢
      exact Value.NoHardPendingIn.endHardShrBorrows h
  | .shrLoan _ _ _ w, h => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn] at h ⊢
      exact Value.NoHardPendingIn.endHardShrBorrows h
  | .shrBorrow _ α₀ _ _ _, h => by
      simp only [Value.endHardShrBorrows]
      split
      · simp only [Value.NoHardPendingIn]
      · exact h
  | .deadShrBorrow .., _ => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn]
  | .resBorrow .., h => by
      simp only [Value.endHardShrBorrows]
      exact h
  | .activatedResBorrow _ _ _ _ w, h => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn] at h ⊢
      exact Value.NoHardPendingIn.endHardShrBorrows h
  | .cyclicResBorrow .., h => by
      simp only [Value.endHardShrBorrows]
      exact h
  | .resLoan _ _ _ _ _ w _ _ _ _ _, h => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, Value.NoHardPendingIn.endHardShrBorrows h.2.2.2⟩
  | .activatedResLoan _ _ _ _ _ w, h => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn] at h ⊢
      exact Value.NoHardPendingIn.endHardShrBorrows h
  | .cyclicResLoan _ _ _ _ _ _ _ w, h => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn] at h ⊢
      exact ⟨h.1, h.2.1, Value.NoHardPendingIn.endHardShrBorrows h.2.2⟩
  | .box w, h => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn] at h ⊢
      exact Value.NoHardPendingIn.endHardShrBorrows h
  | .adt _ _ _ _ _ ws _ _, h => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn] at h ⊢
      exact Values.NoHardPendingIn.endHardShrBorrows h
  | .bot none _, _ => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn]
  | .bot (some w) _, h => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn] at h ⊢
      exact Value.NoHardPendingIn.endHardShrBorrows h
  | .fnPtr .., _ => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn]
  | .ifThenElse _ _ w _ _, h => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn] at h ⊢
      exact Value.NoHardPendingIn.endHardShrBorrows h

theorem Values.NoHardPendingIn.endHardShrBorrows {Γ Ξ : BC.LftCtx} :
    ∀ {vs : List Value}, Values.NoHardPendingIn Ξ vs →
      Values.NoHardPendingIn Ξ (Values.endHardShrBorrows Γ vs)
  | [], _ => by simp only [Values.endHardShrBorrows, Values.NoHardPendingIn]
  | _ :: _, h => by
      simp only [Values.endHardShrBorrows, Values.NoHardPendingIn] at h ⊢
      exact ⟨Value.NoHardPendingIn.endHardShrBorrows h.1,
        Values.NoHardPendingIn.endHardShrBorrows h.2⟩
end

theorem Env.ReorgInvariant.endHardShrTarget {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hendTarget : BC.Env.EndLifetimes D (Γ.killSet Alpha)
      (Ω.endHardShrBorrows (Γ.killSet Alpha)).toBC Ω'_r) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r
      (Ω.endHardShrBorrows (Γ.killSet Alpha)) := by
  have hD : D.WellFormed := hinv.wellFormed.declsWf
  let Γ' := Γ.killSet Alpha
  have hdead : ∀ α, ¬ BC.LftLive Γ' α → BC.LftDead Γ' (some α) :=
    fun _ hα => .mem hα
  have hhidLive : Γ'.hidden ⊆ Γ'.live := Finset.inter_subset_right
  have hbindingSource : ∀ p' ∈
      (Ω.endHardShrBorrows (Γ.killSet Alpha)).bindings,
      ∃ p ∈ Ω.bindings,
        p'.1 = p.1 ∧
        p'.2 = p.2.endHardShrBorrows (Γ.killSet Alpha) := by
    intro p' hp'
    rw [Env.bindings_endHardShrBorrows] at hp'
    obtain ⟨p, hp, heq⟩ := List.mem_map.mp hp'
    subst p'
    exact ⟨p, hp, rfl, rfl⟩
  have hbindingsWf :
      ∀ p ∈ (Ω.endHardShrBorrows (Γ.killSet Alpha)).bindings,
        p.2.WellFormed D Δ Γ' ∅ true := by
    intro p hp
    obtain ⟨source, hsource, hb, hv⟩ :=
      hbindingSource p hp
    rw [hv]
    exact (Value.endHardShrBorrows_result hinv.wellFormed.declsWf hdead hhidLive
      (hinv.wellFormed.bindingsWf source hsource) (hinv.allValid source hsource)
      ((hinv.hiddenListsWf.listsFree_of_mem hsource).killSet Alpha)).wellFormed
  have hvalid :
      Env.AllValidLifetimes Γ
        (Ω.endHardShrBorrows (Γ.killSet Alpha)) := by
    intro p hp
    obtain ⟨source, hsource, hb, hv⟩ :=
      hbindingSource p hp
    rw [hv]
    exact (hinv.allValid source hsource).endHardShrBorrows
  have hendable :
      Env.EndableOrNoHard D Δ (Γ.killSet Alpha)
        (Ω.endHardShrBorrows (Γ.killSet Alpha)) := by
    intro x v hp
    rw [Env.curFrame_bindings_endHardShrBorrows] at hp
    obtain ⟨⟨b₀, v₀⟩, hsource, hpq⟩ := List.mem_map.mp hp
    injection hpq with hbinder hvalue
    subst hbinder
    subst hvalue
    rcases hinv.endable hsource with hend | hnoHard | hcov
    · exact Or.inl (hend.endHardShrBorrows
        hinv.wellFormed.declsWf hdead
        (hinv.wellFormed.bindingsWf _
          (Env.mem_bindings_of_mem_curFrame hsource))
        (hinv.allValid _ (Env.mem_bindings_of_mem_curFrame hsource))
        ((hinv.hiddenListsWf.listsFree_of_mem
          (Env.mem_bindings_of_mem_curFrame hsource)).killSet Alpha))
    · exact Or.inr (Or.inl hnoHard.endHardShrBorrows)
    · exact Or.inr (Or.inr (hcov.endHardShrBorrows hinv.wellFormed.declsWf hdead hhidLive
        (hinv.wellFormed.bindingsWf _ (Env.mem_bindings_of_mem_curFrame hsource))
        (hinv.allValid _ (Env.mem_bindings_of_mem_curFrame hsource))
        ((hinv.hiddenListsWf.listsFree_of_mem
          (Env.mem_bindings_of_mem_curFrame hsource)).killSet Alpha)))
  have hdrop :
      Env.AnonDroppable D Δ Γ'
        (Ω.endHardShrBorrows (Γ.killSet Alpha)) := by
    intro b v hp hb
    obtain ⟨source, hsource, hbinder, hvalue⟩ :=
      hbindingSource (b, v) hp
    obtain ⟨sourceBinder, sourceValue⟩ := source
    change b = sourceBinder at hbinder
    change v = sourceValue.endHardShrBorrows (Γ.killSet Alpha) at hvalue
    subst b
    subst v
    have hsourceDrop :=
      hinv.anonDroppable hsource
        hbinder.symm
    have hsourceWf :=
      hinv.wellFormed.bindingsWf
        (sourceBinder, sourceValue) hsource
    have hsv := hinv.allValid (sourceBinder, sourceValue) hsource
    have hresult :=
      Value.endHardShrBorrows_result hinv.wellFormed.declsWf hdead hhidLive hsourceWf hsv
        ((hinv.hiddenListsWf.listsFree_of_mem hsource).killSet Alpha)
    have hrv := Value.AllValidLifetimes.endHardShrBorrows (Ξ := Γ.killSet Alpha) hsv
    have hfree : (sourceValue.endHardShrBorrows (Γ.killSet Alpha)).ListsFree
        Γ'.toLftCtx := by
      refine (hinv.hiddenListsWf.listsFree_of_subset fun η hη => ?_).killSet Alpha
      exact hinv.hiddenListsWf.2.envHiddenLists_subset
        (Env.hiddenLists_endHardShrBorrows_subset _ Ω (Env.mem_hiddenLists.mpr ⟨_, hp, hη⟩))
    exact transportForgettableBackward_of_listsFree hinv.wellFormed.declsWf
      hresult.wellFormed hrv hfree rfl
      (hresult.subtypeBack.forgettable_leftRecCS
        (hsourceDrop.toBC hsourceWf))
  have hshared :=
    Env.SharedTransform.endHardShrBorrows
      hdead hhidLive hinv.wellFormed hinv.allValid
      (fun hr => hinv.hiddenListsWf.listsFree_killSet Alpha hr)
  have hshrLive : ∀ {π π' : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α α' : Option Lifetime} {τ τ' : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ) →
      EnvRead (Ω.endHardShrBorrows (Γ.killSet Alpha)) π'
        (.shrBorrow ℓ α₀ τ₀ α' τ') →
      BC.LftLive Γ' α₀ := by
    intro π π' ℓ α₀ τ₀ α α' τ τ' hsource htarget
    obtain ⟨sourceValue, hsourceValue, hvalue⟩ :=
      htarget.endHardShrBorrows_inv
    have hinvValue :=
      sourceValue.endHardShrBorrows_shrBorrow_inv hvalue.symm
    exact hinvValue.2
  have hwfTarget : Env.WellFormed D Δ Γ'
      (Ω.endHardShrBorrows (Γ.killSet Alpha)) true := {
    declsWf := hinv.wellFormed.declsWf
    tyVarsWf := hinv.wellFormed.tyVarsWf
    bindingsWf := hbindingsWf
    symbolicAgreement := fun hr hr' => by
      obtain ⟨old, hs, he⟩ := hr.endHardShrBorrows_inv
      obtain ⟨old', hs', he'⟩ := hr'.endHardShrBorrows_inv
      rw [old.endHardShrBorrows_symbolic_inv he.symm] at hs
      rw [old'.endHardShrBorrows_symbolic_inv he'.symm] at hs'
      exact hinv.wellFormed.symbolicAgreement hs hs'
    symbolicConditionalAgreement := fun hr hr' => by
      obtain ⟨old, hs, he⟩ := hr.endHardShrBorrows_inv
      obtain ⟨old', hs', he'⟩ := hr'.endHardShrBorrows_inv
      rw [old.endHardShrBorrows_symbolic_inv he.symm] at hs
      obtain ⟨child, hv⟩ := old'.endHardShrBorrows_conditional_inv he'.symm
      rw [hv] at hs'
      exact hinv.wellFormed.symbolicConditionalAgreement hs hs'
    conditionalAgreement := fun hr hr' => by
      obtain ⟨old, hs, he⟩ := hr.endHardShrBorrows_inv
      obtain ⟨old', hs', he'⟩ := hr'.endHardShrBorrows_inv
      obtain ⟨child, hv⟩ := old.endHardShrBorrows_conditional_inv he.symm
      obtain ⟨child', hv'⟩ := old'.endHardShrBorrows_conditional_inv he'.symm
      rw [hv] at hs
      rw [hv'] at hs'
      exact hinv.wellFormed.conditionalAgreement hs hs'
    rlToRb := by
      intro π res vis ℓ α₀ β₀ β α p f ts current hr
      obtain ⟨source, hs, he⟩ := hr.endHardShrBorrows_inv
      obtain ⟨c₀, hv, hc⟩ := source.endHardShrBorrows_resLoan_inv he.symm
      subst source
      obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b₀, f_b, ts_b, hb, hp, hf⟩ := hinv.wellFormed.rlToRb hs
      exact ⟨π_b, res_b, α_b, β_b, p_b, f_b₀, f_b, ts_b, hb.endHardShrBorrows, hp, hf⟩
    rbToRl := by
      intro π res_b ℓ α₀ α β₀ β p f₀ f ts hr
      obtain ⟨source, hs, he⟩ := hr.endHardShrBorrows_inv
      have hv := source.endHardShrBorrows_resBorrow_inv he.symm
      subst source
      obtain ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, current, hl, hp, hf⟩ :=
        hinv.wellFormed.rbToRl hs
      exact ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, current.endHardShrBorrows (Γ.killSet Alpha),
        hl.endHardShrBorrows, hp, hf⟩
    crlToCrb := by
      intro π vis ℓ A β₀ β f ts current hr
      obtain ⟨source, hs, he⟩ := hr.endHardShrBorrows_inv
      obtain ⟨c₀, hv, hc⟩ := source.endHardShrBorrows_cyclicResLoan_inv he.symm
      subst source
      obtain ⟨π_b, β_b, f_b₀, f_b, p, ts_b, hb, ht, hf⟩ := hinv.wellFormed.crlToCrb hs
      have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf
        (hs.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
      have hresult := Value.endHardShrBorrows_result hinv.wellFormed.declsWf hdead hhidLive hw
        (hinv.allValid.read (hs.append (.cyclicResLoan rfl rfl (.base rfl rfl))))
        (hinv.hiddenListsWf.listsFree_killSet Alpha
          (hs.append (.cyclicResLoan rfl rfl (.base rfl rfl))))
      refine ⟨π_b, β_b, f_b₀, f_b, p, ts_b, hb.endHardShrBorrows, ?_, hf⟩
      rw [hc]
      exact BC.Subtype.trans hresult.subtypeBack ht
    crbToCrl := by
      intro π ℓ A β₀ β f₀ f p ts hr
      obtain ⟨source, hs, he⟩ := hr.endHardShrBorrows_inv
      have hv := source.endHardShrBorrows_cyclicResBorrow_inv he.symm
      subst source
      obtain ⟨π_l, vis, β_l, f_l, ts_l, current, hl, ht, hf⟩ := hinv.wellFormed.crbToCrl hs
      have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf
        (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
      have hresult := Value.endHardShrBorrows_result hinv.wellFormed.declsWf hdead hhidLive hw
        (hinv.allValid.read (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))))
        (hinv.hiddenListsWf.listsFree_killSet Alpha
          (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))))
      exact ⟨π_l, vis, β_l, f_l, ts_l, current.endHardShrBorrows (Γ.killSet Alpha),
        hl.endHardShrBorrows, BC.Subtype.trans hresult.subtypeBack ht, hf⟩
    mlToMb := by
      intro π_l vis ℓ α_l₀ α_l τ_f τs hloan
      obtain ⟨sourceLoan, hsourceLoan, hvalue⟩ :=
        hloan.endHardShrBorrows_inv
      have hloanInv :=
        sourceLoan.endHardShrBorrows_mutLoan_inv hvalue.symm
      subst sourceLoan
      obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, current,
          hborrow, hrelated⟩ :=
        hinv.wellFormed.mlToMb hsourceLoan
      exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p,
        current.endHardShrBorrows (Γ.killSet Alpha),
        hborrow.endHardShrBorrows, hrelated⟩
    mbToMl := by
      intro π_b ℓ α_b₀ α_b τ_p_0 τ_p current hborrow
      obtain ⟨sourceBorrow, hsourceBorrow, hvalue⟩ :=
        hborrow.endHardShrBorrows_inv
      obtain ⟨sourceCurrent, hsourceEq, hcurrentEq⟩ :=
        sourceBorrow.endHardShrBorrows_mutBorrow_inv hvalue.symm
      subst sourceBorrow
      obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
          hloan, hrelated⟩ :=
        hinv.wellFormed.mbToMl hsourceBorrow
      exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
        hloan.endHardShrBorrows, hrelated⟩
    cmlToCmb := by
      intro π_l vis ℓ A α τ_f τs hloan
      obtain ⟨sourceLoan, hsourceLoan, hvalue⟩ :=
        hloan.endHardShrBorrows_inv
      have hloanInv :=
        sourceLoan.endHardShrBorrows_cyclicMutLoan_inv hvalue.symm
      subst sourceLoan
      obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩ :=
        hinv.wellFormed.cmlToCmb hsourceLoan
      refine ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c.endHardShrBorrows (Γ.killSet Alpha),
        hborrow.endHardShrBorrows, ?_⟩
      exact endHardShrBorrows_hasType hinv hdead hborrow htype
    cmbToCml := by
      intro π_b ℓ A β τ_p_0 τ_p τ_c_0 τ_c v_c hborrow
      obtain ⟨sourceBorrow, hsourceBorrow, hvalue⟩ :=
        hborrow.endHardShrBorrows_inv
      obtain ⟨sourceCurrent, hsourceEq, hcurrentEq⟩ :=
        sourceBorrow.endHardShrBorrows_cyclicMutBorrow_inv hvalue.symm
      subst sourceBorrow
      obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ :=
        hinv.wellFormed.cmbToCml hsourceBorrow
      subst hcurrentEq
      exact ⟨π_l, vis, α, τ_f, τs, hloan.endHardShrBorrows,
        endHardShrBorrows_hasType hinv hdead hsourceBorrow htype⟩
    loanUnique := by
      intro π π' ℓ v v' hread hread' hid hid'
      obtain ⟨source, hsource, hvalue⟩ :=
        hread.endHardShrBorrows_inv
      obtain ⟨source', hsource', hvalue'⟩ :=
        hread'.endHardShrBorrows_inv
      subst hvalue
      subst hvalue'
      exact hinv.wellFormed.loanUnique hsource hsource'
        (Value.endHardShrBorrows_loanId hid)
        (Value.endHardShrBorrows_loanId hid')
    borrowUnique := by
      intro π π' ℓ v v' hread hread' hid hid'
      obtain ⟨source, hsource, hvalue⟩ :=
        hread.endHardShrBorrows_inv
      obtain ⟨source', hsource', hvalue'⟩ :=
        hread'.endHardShrBorrows_inv
      subst hvalue
      subst hvalue'
      exact hinv.wellFormed.borrowUnique hsource hsource'
        (Value.endHardShrBorrows_mutBorrowId hid)
        (Value.endHardShrBorrows_mutBorrowId hid')
    sbToSl := hshared.sbToSl
      hinv.wellFormed hshrLive
  }
  exact ⟨hinv.hiddenLive, hinv.hiddenKillLive, hinv.group, hendable, hvalid,
    Env.OuterFramesViewFrozen.endHardShrBorrows hinv.outerView,
    Env.OuterFramesInitsKept.endHardShrBorrows hinv.outerKept,
    ⟨(Ω.endHardShrBorrows (Γ.killSet Alpha)).toBC, rfl, hendTarget⟩,
    hwfTarget, hdrop, hinv.outerCycleTargetsUnkept.endHardShrBorrows,
    (by
      intro π_l π_b vis ℓ Α_l Α_b β₀ β_l β_b f_l f_b₀ f_b p ts_l ts_b current hl hb
      obtain ⟨sourceLoan, hloan, hle⟩ := hl.endHardShrBorrows_inv
      obtain ⟨sourceBorrow, hborrow, hbe⟩ := hb.endHardShrBorrows_inv
      obtain ⟨c₀, hv, hc⟩ := sourceLoan.endHardShrBorrows_cyclicResLoan_inv hle.symm
      have hv' := sourceBorrow.endHardShrBorrows_cyclicResBorrow_inv hbe.symm
      subst sourceLoan
      subst sourceBorrow
      exact hinv.cyclicResPairsUnderVar hloan hborrow),
    (Env.endHardShrBorrows_reorg (D := D) (Δ := Δ)
      (Ξ := Γ.killSet Alpha) hdead Ω).borrowDepAcyclic hinv.borrowDepAcyclic,
    ⟨hinv.hiddenListsWf.1, hinv.hiddenListsWf.2.of_reads fun hr => by
      obtain ⟨source, hsource, hvalue⟩ := hr.endHardShrBorrows_inv
      obtain ⟨u₀, rfl, -⟩ := Value.endHardShrBorrows_adt_inv hvalue.symm
      exact ⟨_, _, _, _, _, _, _, hsource⟩⟩,
    Env.CmlCoverSource.transfer_ghosts hinv.cmlSource hinv.wellFormed
      ⟨fun hr => by
        obtain ⟨source, hsource, hvalue⟩ := hr.endHardShrBorrows_inv
        have hsourceEq := source.endHardShrBorrows_cyclicMutLoan_inv hvalue.symm
        subst source
        exact ⟨_, _, _, _, _, hsource⟩,
      fun hr => by
        obtain ⟨source, hsource, hvalue⟩ := hr.endHardShrBorrows_inv
        obtain ⟨c, rfl, -⟩ := source.endHardShrBorrows_cyclicMutBorrow_inv hvalue.symm
        exact ⟨_, _, _, _, _, _, _, _, hsource, .refl rfl⟩⟩⟩

end BorrowCheck.LLBCA

end
