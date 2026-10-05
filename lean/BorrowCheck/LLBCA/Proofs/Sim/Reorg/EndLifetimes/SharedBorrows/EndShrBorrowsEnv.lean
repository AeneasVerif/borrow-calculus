module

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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      vs[i].Endable D Δ (Γ.killSet Alpha)) :
    Values.Endable D Δ (Γ.killSet Alpha) vs := by
  simp only [Values.Endable]
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact h i hi

private theorem Values.Endable.get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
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
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow =>
      simp [Value.endHardShrBorrows] at h
  | cyclicMutLoan => simp [Value.endHardShrBorrows] at h
  | cyclicMutBorrow => simp [Value.endHardShrBorrows] at h
  | lit => simp [Value.endHardShrBorrows] at h
  | var => simp [Value.endHardShrBorrows] at h
  | tuple => simp [Value.endHardShrBorrows] at h
  | mutLoan =>
      simpa [Value.endHardShrBorrows] using h
  | mutBorrow => simp [Value.endHardShrBorrows] at h
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | virtualMutLoan => simp [Value.endHardShrBorrows] at h
  | fakeMutLoan => simp [Value.endHardShrBorrows] at h
  | shrLoan => simp [Value.endHardShrBorrows] at h
  | shrBorrow ℓ α₀ τ₀ α τ =>
      by_cases! hmem : ¬ BC.LftLive Ξ α₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadShrBorrow α τ inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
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
  | deadMutBorrow α p c inner | deadShrBorrow α t inner | bot inner t =>
      cases inner with
      | none | some => simp [Value.endHardShrBorrows] at h
  | lit | var | tuple | box | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | adt | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow =>
      simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_resBorrow_inv
    {Ξ : BC.LftCtx} {v : Value} {res_b : Bool} {ℓ : LoanId}
    {α₀ α β₀ : Lifetime} {β : Option Lifetime} {p f : BC.Value} {ts : List BC.Value}
    (h : v.endHardShrBorrows Ξ = .resBorrow res_b ℓ α₀ α p ts β₀ β f) :
    v = .resBorrow res_b ℓ α₀ α p ts β₀ β f := by
  cases v with
  | ifThenElse => simp [Value.endHardShrBorrows] at h
  | resBorrow => exact h
  | shrBorrow ℓ α₀ τ₀ α τ =>
      by_cases hh : ¬ BC.LftLive Ξ α₀
      · simp [Value.endHardShrBorrows, hh] at h
      · simp [Value.endHardShrBorrows, hh] at h
  | deadMutBorrow α p c inner | deadShrBorrow α t inner | bot inner t =>
      cases inner with
      | none | some => simp [Value.endHardShrBorrows] at h
  | lit | var | tuple | box | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | adt | resLoan | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow =>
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
  | deadMutBorrow α p c inner | deadShrBorrow α t inner | bot inner t =>
      cases inner with
      | none | some => simp [Value.endHardShrBorrows] at h
  | lit | var | tuple | box | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | adt | resLoan | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResBorrow =>
      simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_cyclicResBorrow_inv
    {Ξ : BC.LftCtx} {v : Value} {ℓ : LoanId}
    {β₀ : Lifetime} {β : Option Lifetime} {p f : BC.Value} {ts : List BC.Value}
    (h : v.endHardShrBorrows Ξ = .cyclicResBorrow ℓ Α_c β₀ β f p ts) :
    v = .cyclicResBorrow ℓ Α_c β₀ β f p ts := by
  cases v with
  | ifThenElse => simp [Value.endHardShrBorrows] at h
  | cyclicResBorrow => exact h
  | shrBorrow ℓ α₀ τ₀ α τ =>
      by_cases hh : ¬ BC.LftLive Ξ α₀
      · simp [Value.endHardShrBorrows, hh] at h
      · simp [Value.endHardShrBorrows, hh] at h
  | deadMutBorrow α p c inner | deadShrBorrow α t inner | bot inner t =>
      cases inner with
      | none | some => simp [Value.endHardShrBorrows] at h
  | lit | var | tuple | box | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | adt | resLoan | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan =>
      simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_mutBorrow_inv
    {Ξ : BC.LftCtx} {v : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {current : Value}
    (h : v.endHardShrBorrows Ξ =
      .mutBorrow ℓ α₀ α τ_p current) :
    ∃ sourceCurrent,
      v = .mutBorrow ℓ α₀ α τ_p sourceCurrent ∧
      current = sourceCurrent.endHardShrBorrows Ξ := by
  cases v with
  | ifThenElse => simp [Value.endHardShrBorrows] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow =>
      simp [Value.endHardShrBorrows] at h
  | cyclicMutLoan => simp [Value.endHardShrBorrows] at h
  | cyclicMutBorrow => simp [Value.endHardShrBorrows] at h
  | lit => simp [Value.endHardShrBorrows] at h
  | var => simp [Value.endHardShrBorrows] at h
  | tuple => simp [Value.endHardShrBorrows] at h
  | mutLoan => simp [Value.endHardShrBorrows] at h
  | mutBorrow ℓ' α'₀ α' τ'_p sourceCurrent =>
      simp only [Value.endHardShrBorrows] at h
      injection h
      subst_vars
      exact ⟨sourceCurrent, rfl, rfl⟩
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | virtualMutLoan => simp [Value.endHardShrBorrows] at h
  | fakeMutLoan => simp [Value.endHardShrBorrows] at h
  | shrLoan => simp [Value.endHardShrBorrows] at h
  | shrBorrow ℓ α₀ τ₀ α τ =>
      by_cases! hmem : ¬ BC.LftLive Ξ α₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadShrBorrow α τ inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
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
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow =>
      simp [Value.endHardShrBorrows] at h
  | cyclicMutLoan => simp [Value.endHardShrBorrows] at h
  | cyclicMutBorrow => simp [Value.endHardShrBorrows] at h
  | lit => simp [Value.endHardShrBorrows] at h
  | var => simp [Value.endHardShrBorrows] at h
  | tuple => simp [Value.endHardShrBorrows] at h
  | mutLoan => simp [Value.endHardShrBorrows] at h
  | mutBorrow => simp [Value.endHardShrBorrows] at h
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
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
  | deadShrBorrow α τ inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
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
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow =>
      simp [Value.endHardShrBorrows] at h
  | cyclicMutLoan => simp [Value.endHardShrBorrows] at h
  | cyclicMutBorrow => simp [Value.endHardShrBorrows] at h
  | lit => simp [Value.endHardShrBorrows] at h
  | var => simp [Value.endHardShrBorrows] at h
  | tuple => simp [Value.endHardShrBorrows] at h
  | mutLoan => simp [Value.endHardShrBorrows] at h
  | mutBorrow => simp [Value.endHardShrBorrows] at h
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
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
  | deadShrBorrow α τ inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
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
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α τ inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | cyclicMutLoan => simpa [Value.endHardShrBorrows] using h
  | _ => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_cyclicMutBorrow_inv
    {Ξ : BC.LftCtx} {v : Value}
    {ℓ : LoanId} {β : Option Lifetime}
    {τ_p τ_c : BC.Value} {v_c : Value}
    (h : v.endHardShrBorrows Ξ =
      .cyclicMutBorrow ℓ Α_c β τ_p τ_c v_c) :
    ∃ sourceCurrent,
      v = .cyclicMutBorrow ℓ Α_c β τ_p τ_c sourceCurrent ∧
      v_c = sourceCurrent.endHardShrBorrows Ξ := by
  cases v with
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α τ inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | cyclicMutBorrow ℓ' Α_c β' τ'_p τ'_c sourceCurrent =>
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
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none => simp_all [Value.endHardShrBorrows, Value.loanId]
      | some inner => simp_all [Value.endHardShrBorrows, Value.loanId]
  | deadShrBorrow α τ inner =>
      cases inner with
      | none => simp_all [Value.endHardShrBorrows, Value.loanId]
      | some inner => simp_all [Value.endHardShrBorrows, Value.loanId]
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
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none => simp_all [Value.endHardShrBorrows, Value.mutBorrowId]
      | some inner => simp_all [Value.endHardShrBorrows, Value.mutBorrowId]
  | deadShrBorrow α τ inner =>
      cases inner with
      | none => simp_all [Value.endHardShrBorrows, Value.mutBorrowId]
      | some inner => simp_all [Value.endHardShrBorrows, Value.mutBorrowId]
  | bot inner τ =>
      cases inner with
      | none => simp_all [Value.endHardShrBorrows, Value.mutBorrowId]
      | some inner => simp_all [Value.endHardShrBorrows, Value.mutBorrowId]
  | mutBorrow ℓ' α'₀ α' τ'_p inner =>
      simpa [Value.endHardShrBorrows, Value.mutBorrowId] using h
  | cyclicMutBorrow ℓ' Α_c β' τ'_p τ'_c inner =>
      simpa [Value.endHardShrBorrows, Value.mutBorrowId] using h
  | _ => simp [Value.endHardShrBorrows, Value.mutBorrowId] at h

mutual
/-- Ending hard shared borrows commutes with erasing hidden-loan lifetimes. -/
private theorem Value.eraseHidden_endHardShrBorrows (Ξ : BC.LftCtx) :
    ∀ v : Value, (v.endHardShrBorrows Ξ).eraseHiddenLoanLifetimes =
      v.eraseHiddenLoanLifetimes.endHardShrBorrows Ξ
  | .lit .. | .resBorrow .. | .cyclicResBorrow .. | .mutLoan .. | .cyclicMutLoan ..
  | .deadMutBorrow _ _ _ none | .deadShrBorrow _ _ none | .bot none _ => rfl
  | .resLoan _ _ _ _ _ c _ _ _ _ _ | .activatedResLoan _ _ _ _ _ c
  | .activatedResBorrow _ _ _ _ c | .cyclicResLoan _ _ Α_c _ _ _ _ c | .var _ c
  | .mutBorrow _ _ _ _ c | .deadMutBorrow _ _ _ (some c) | .cyclicMutBorrow _ Α_c _ _ _ c
  | .virtualMutLoan _ _ c _ _ | .fakeMutLoan _ c | .deadShrBorrow _ _ (some c) | .box c
  | .bot (some c) _ | .ifThenElse _ _ c _ => by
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
  | .tuple vs | .adt _ _ _ _ _ vs => by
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

private theorem Value.AllValidLifetimes.endHardShrBorrows
    {Γ : BC.LftCtx} {Ξ : BC.LftCtx}
    {v : Value}
    (hvalid : v.AllValidLifetimes Γ) :
    (v.endHardShrBorrows Ξ).AllValidLifetimes Γ := by
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | ifThenElse s b child τ =>
        exact ⟨ih (sizeOf child) (by simp at hsize ⊢; omega) hvalid.1 rfl, hvalid.2⟩
    | resBorrow | cyclicResBorrow => exact hvalid
    | resLoan res ℓ α₀ α p current vis β₀ β f ts =>
        exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1,
          ih (sizeOf current) (by simp at hsize ⊢; omega) hvalid.2.2.2.2.1 rfl,
          hvalid.2.2.2.2.2⟩
    | activatedResLoan α p c β f current | activatedResBorrow α p β f current =>
        exact ⟨hvalid.1, hvalid.2.1,
          ih (sizeOf current) (by simp at hsize ⊢; omega) hvalid.2.2.1 rfl,
          hvalid.2.2.2⟩
    | cyclicResLoan vis ℓ Α_c β₀ β f ts current =>
        exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1,
          ih (sizeOf current) (by simp at hsize ⊢; omega) hvalid.2.2.2.1 rfl,
          hvalid.2.2.2.2⟩
    | lit =>
        trivial
    | var name inner =>
        exact ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hvalid rfl
    | tuple vs =>
        rw [Value.endHardShrBorrows,
          Values.endHardShrBorrows_eq_map]
        exact Values.AllValidLifetimes.of_get (fun i hi => by
          have hiSource : i < vs.length := by simpa using hi
          simpa only [List.getElem_map] using
            ih (sizeOf vs[i]) (by
              have hlt := Value.getElem_size_lt vs i hiSource
              omega)
              (Values.AllValidLifetimes.get hvalid i hiSource) rfl)
    | mutLoan =>
        exact hvalid
    | mutBorrow ℓ α₀ α τ_p current =>
        exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1,
          ih (sizeOf current) (by
            simp at hsize ⊢
            omega) hvalid.2.2.2 rfl⟩
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none => exact hvalid
        | some inner =>
            exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1,
              ih (sizeOf inner) (by
                simp at hsize ⊢
                omega) hvalid.2.2.2 rfl⟩
    | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
        exact hvalid
    | cyclicMutBorrow ℓ Α_c β τ_p τ_c inner =>
        exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1,
          ih (sizeOf inner) (by
            simp at hsize ⊢
            omega) hvalid.2.2.2.2 rfl⟩
    | virtualMutLoan α₀ α inner τ_f τs =>
        exact ⟨hvalid.1, hvalid.2.1,
          ih (sizeOf inner) (by
            simp at hsize ⊢
            omega) hvalid.2.2.1 rfl,
          hvalid.2.2.2⟩
    | fakeMutLoan α inner =>
        exact ⟨hvalid.1, ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hvalid.2 rfl⟩
    | shrLoan vis ℓ α inner =>
        exact ⟨hvalid.1, ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hvalid.2 rfl⟩
    | shrBorrow ℓ α₀ τ₀ α τ =>
        by_cases! hmem : ¬ BC.LftLive Ξ α₀
        · simpa [Value.endHardShrBorrows, hmem] using
            (show (Value.deadShrBorrow none τ none).AllValidLifetimes Γ
              from ⟨trivial, hvalid.2.2.2⟩)
        · simpa [Value.endHardShrBorrows, hmem] using hvalid
    | deadShrBorrow α τ inner =>
        cases inner with
        | none => exact hvalid
        | some inner =>
            exact ⟨hvalid.1, hvalid.2.1,
              ih (sizeOf inner) (by
                simp at hsize ⊢
                omega) hvalid.2.2 rfl⟩
    | box inner =>
        exact ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hvalid rfl
    | bot inner τ =>
        cases inner with
        | none => exact hvalid
        | some inner =>
            exact ih (v := inner) (sizeOf inner) (by
              simp at hsize ⊢
              omega) hvalid rfl
    | adt T n? cons αs τs vs =>
        rw [Value.endHardShrBorrows,
          Values.endHardShrBorrows_eq_map]
        have hfields : Values.AllValidLifetimes Γ
            (vs.map (Value.endHardShrBorrows Ξ)) :=
          Values.AllValidLifetimes.of_get (fun i hi => by
            have hiSource : i < vs.length := by simpa using hi
            simpa only [List.getElem_map] using
              ih (sizeOf vs[i]) (by
                have hlt := Values.getElem_sizeOf_lt vs i hiSource
                simp at hsize
                omega)
                (hvalid.read (.fieldAdt rfl (List.getElem?_eq_getElem hiSource)
                  rfl (.base rfl rfl))) rfl)
        cases αs with
        | none => exact hfields
        | some lfts => exact ⟨hvalid.1, hvalid.2.1, hfields⟩

private theorem Value.Endable.endHardShrBorrows {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Alpha : Finset Lifetime}
    {allowDead : Bool} {v : Value}
    (hD : D.WellFormed)
    (hdead : ∀ α, ¬ BC.LftLive (Γ.killSet Alpha) α →
      BC.LftDead (Γ.killSet Alpha) (some α))
    (hwf : v.WellFormed D Δ (Γ.killSet Alpha) Α allowDead)
    (hend : v.Endable D Δ (Γ.killSet Alpha)) :
    (v.endHardShrBorrows (Γ.killSet Alpha)).Endable D Δ (Γ.killSet Alpha) := by
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v Α with
  | h n ih =>
    cases v with
    | ifThenElse s b child τ =>
        simp only [Value.endHardShrBorrows, Value.Endable] at hend ⊢
        exact ⟨ih (sizeOf child) (by simp at hsize ⊢; omega) hwf.1 hend.1 rfl, hend.2⟩
    | resBorrow | cyclicResBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan =>
        simpa only [Value.endHardShrBorrows, Value.Endable] using hend
    | resLoan res ℓ α₀ α p current vis β₀ β f ts =>
        simp only [Value.endHardShrBorrows, Value.Endable] at hend ⊢
        refine ⟨hend.1, ?_⟩
        intro hv
        have hc := (hend.2 hv).1
        have hcurrent := ih (sizeOf current) (by simp at hsize ⊢; omega)
          hwf.2.2.2.1 hc rfl
        have hresult := Value.endHardShrBorrows_result hD hdead hwf.2.2.2.1
        refine ⟨hcurrent, ?_⟩
        intro hd
        have hmb : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (.mutBorrow α p (current.endHardShrBorrows (Γ.killSet Alpha)).toBC)
            (.mutBorrow α p current.toBC) :=
          .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
            (hresult.subtypeBack.mono_alpha (Finset.empty_subset _))
        have hwmb : (BC.Value.mutBorrow α p current.toBC).WellFormed D Δ.toBC :=
          BC.Value.WellFormed.mutBorrow_iff.mpr
            ⟨hwf.2.2.2.2.1.symm, hwf.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.1.toBC⟩
        exact hmb.selfBot_of_subtype hD ((BC.Subtype.wellFormed_iff hD hmb).mpr hwmb)
          ((hend.2 hv).2 hd)
    | lit =>
        trivial
    | var name inner =>
        obtain ⟨_, _, hwfInner, _, hfrozen, _⟩ := hwf
        have heq :=
          Value.Frozen.endHardShrBorrows_eq hdead hfrozen
        change inner.endHardShrBorrows (Γ.killSet Alpha) = inner at heq
        simpa only [Value.endHardShrBorrows, Value.Endable, heq] using hend
    | mutLoan =>
        exact hend
    | shrBorrow ℓ α₀ τ₀ α τ =>
        by_cases! hmem : ¬ BC.LftLive (Γ.killSet Alpha) α₀
        · simp [Value.endHardShrBorrows,
            Value.Endable, hmem]
        · simp [Value.endHardShrBorrows,
            Value.Endable, hmem]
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
              (by
                exact Values.Endable.get hend i hiSource)
              rfl)
    | mutBorrow ℓ α₀ α τ_p current =>
        change (Value.mutBorrow ℓ α₀ α τ_p
          (current.endHardShrBorrows (Γ.killSet Alpha))).Endable
            D Δ (Γ.killSet Alpha)
        simp only [Value.Endable] at hend ⊢
        have hresult :=
          Value.endHardShrBorrows_result hD
            hdead hwf.2.2.1
        have hinner := ih (sizeOf current) (by
            simp at hsize ⊢
            omega) hwf.2.2.1 hend.2 rfl
        refine ⟨fun hpending => ?_, hinner⟩
        exact BC.Subtype.trans hresult.subtypeBack (hend.1 hpending)
    | deadMutBorrow α τ_p τ_c inner =>
        /- Ending the hard shared borrows does not touch `α`, `τ_p` or `τ_c`,
           which is all `Value.Endable` reads here. -/
        cases inner with
        | none =>
            simpa only [Value.endHardShrBorrows, Value.Endable] using hend
        | some _ =>
            simpa only [Value.endHardShrBorrows, Value.Endable] using hend
    | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
        exact hend
    | cyclicMutBorrow ℓ Α_c β τ_p τ_c inner =>
        simpa only [Value.endHardShrBorrows, Value.Endable] using hend
    | virtualMutLoan α₀ α inner τ_f τs =>
        simpa only [Value.endHardShrBorrows, Value.Endable] using hend
    | fakeMutLoan α inner =>
        simp only [Value.Endable] at hend
        simpa only [Value.endHardShrBorrows,
          Value.Endable] using
          ih (v := inner) (sizeOf inner) (by
            simp at hsize ⊢
            omega) hwf hend rfl
    | shrLoan vis ℓ α inner =>
        simp only [Value.Endable] at hend
        simpa only [Value.endHardShrBorrows,
          Value.Endable] using
          ih (v := inner) (sizeOf inner) (by
            simp at hsize ⊢
            omega) hwf.2 hend rfl
    | box inner =>
        simp only [Value.Endable] at hend
        simpa only [Value.endHardShrBorrows,
          Value.Endable] using
          ih (v := inner) (sizeOf inner) (by
            simp at hsize ⊢
            omega) hwf hend rfl
    | deadShrBorrow α τ inner =>
        cases inner with
        | none => simp [Value.endHardShrBorrows, Value.Endable]
        | some _ => simp [Value.endHardShrBorrows, Value.Endable]
    | bot inner τ =>
        cases inner with
        | none => simp [Value.endHardShrBorrows, Value.Endable]
        | some _ => simp [Value.endHardShrBorrows, Value.Endable]
    | adt T n? cons αs τs vs =>
        rw [Value.endHardShrBorrows,
          Values.endHardShrBorrows_eq_map]
        cases cons with
        | false =>
            simpa [Value.Endable] using hend
        | true =>
            simp only [Value.Endable] at hend ⊢
            intro w hw
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
            have hiSource : i < vs.length := by simpa using hi
            simpa only [List.getElem_map] using
              ih (sizeOf vs[i]) (by
                have hlt := Values.getElem_sizeOf_lt vs i hiSource
                simp at hsize
                omega)
                (Values.WellFormed.get hwf.2.1 i hiSource)
                (hend vs[i] (List.getElem_mem hiSource))
                rfl

private theorem Env.SharedTransform.endHardShrBorrows {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ξ : BC.LftCtx} {allowDead : Bool}
    (hdead : ∀ α, ¬ BC.LftLive Ξ α → BC.LftDead Γ (some α))
    {Ω : Env} (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    Env.SharedTransform D Δ Γ Ω (Ω.endHardShrBorrows Ξ) := {
  cyclicResLoanTarget := by
    intro π vis ℓ A β₀ β f ts current hr
    obtain ⟨Α, hw⟩ := hwf.wellFormed_read
      (hr.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
    exact ⟨π, vis, β, ts, current.endHardShrBorrows Ξ,
      hr.endHardShrBorrows, (Value.endHardShrBorrows_result hwf.declsWf hdead hw).shared⟩
  sharedLoanTarget := by
    intro π vis ℓ α inner hread husable
    have htarget :=
      EnvRead.endHardShrBorrows (Γ := Ξ) hread
    obtain ⟨Α, hinnerWf⟩ :=
      hwf.wellFormed_read
        (hread.append (.shrLoan rfl rfl (.base rfl rfl)))
    have hresult :=
      Value.endHardShrBorrows_result hwf.declsWf hdead hinnerWf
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
    intro π ℓ A α τ_p τ_c v_c hread
    have htarget :=
      EnvRead.endHardShrBorrows (Γ := Ξ) hread
    obtain ⟨Α, hinnerWf⟩ :=
      hwf.wellFormed_read
        (hread.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
    have hresult :=
      Value.endHardShrBorrows_result hwf.declsWf hdead hinnerWf
    exact ⟨π, α, τ_p, τ_c, v_c.endHardShrBorrows Ξ,
      htarget, hresult.shared⟩
}

/-- The retained value of a cyclic mutable borrow keeps its type when hard
    shared borrows are ended: `Value.endHardShrBorrows` only ever moves a value
    *down* the BC subtyping order. -/
private theorem endHardShrBorrows_hasType {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hdead : ∀ α, ¬ BC.LftLive (Γ.killSet Alpha) α → BC.LftDead (Γ.killSet Alpha) (some α))
    {π_b : Path} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {v_c : Value}
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p τ_c v_c))
    (htype : HasType D Δ (Γ.killSet Alpha) ∅ v_c τ_f) :
    HasType D Δ (Γ.killSet Alpha) ∅
      (v_c.endHardShrBorrows (Γ.killSet Alpha)) τ_f := by
  obtain ⟨Α, hwf_vc⟩ :=
    hinv.wellFormed.wellFormed_read
      (hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
  have hresult :=
    Value.endHardShrBorrows_result (Ξ := Γ.killSet Alpha)
      hinv.wellFormed.declsWf hdead hwf_vc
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
  | deadMutBorrow α p c inner | deadShrBorrow α τ inner | bot inner τ =>
      cases inner with
      | none | some => simp [Value.endHardShrBorrows] at h
  | ifThenElse | var | tuple | box | mutLoan | mutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | adt | resLoan
  | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow =>
      simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_conditional_inv
    {Ξ : BC.LftCtx} {v child : Value} {s : SymbolId} {b : Bool} {τ : BC.Value}
    (h : v.endHardShrBorrows Ξ = .ifThenElse s b child τ) :
    ∃ old, v = .ifThenElse s b old τ := by
  cases v with
  | ifThenElse s' b' old τ' =>
      simp only [Value.endHardShrBorrows, Value.ifThenElse.injEq] at h
      obtain ⟨rfl, rfl, hc, rfl⟩ := h
      exact ⟨old, rfl⟩
  | shrBorrow ℓ α₀ initial α current =>
      simp only [Value.endHardShrBorrows] at h
      split at h
      · cases h
      · cases h
  | deadMutBorrow α p c inner | deadShrBorrow α τ inner | bot inner τ =>
      cases inner with
      | none | some => simp [Value.endHardShrBorrows] at h
  | lit | var | tuple | box | mutLoan | mutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | adt | resLoan
  | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow =>
      simp [Value.endHardShrBorrows] at h

theorem Env.ReorgInvariant.endHardShrTarget {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hendTarget : BC.Env.EndLifetimes D (Γ.killSet Alpha)
      (Ω.endHardShrBorrows (Γ.killSet Alpha)).toBC Ω'_r) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r
      (Ω.endHardShrBorrows (Γ.killSet Alpha)) := by
  let Γ' := Γ.killSet Alpha
  have hdead : ∀ α, ¬ BC.LftLive Γ' α → BC.LftDead Γ' (some α) :=
    fun _ hα => .mem hα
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
    exact (Value.endHardShrBorrows_result hinv.wellFormed.declsWf hdead
      (hinv.wellFormed.bindingsWf source hsource)).wellFormed
  have hvalid :
      Env.AllValidLifetimes Γ
        (Ω.endHardShrBorrows (Γ.killSet Alpha)) := by
    intro p hp
    obtain ⟨source, hsource, hb, hv⟩ :=
      hbindingSource p hp
    rw [hv]
    exact (hinv.allValid source hsource).endHardShrBorrows
  /- Ending the hard shared borrows is a pointwise transformation of the
     values that preserves `all_valid_lifetimes` at *any* context, in
     particular at the frozen one; bare binder tags are untouched. -/
  have hfrozenOut :
      Env.OuterFramesFrozen Γ (Ω.endHardShrBorrows (Γ.killSet Alpha)) := by
    intro p hp
    rw [Env.outFrames_bindings_endHardShrBorrows] at hp
    obtain ⟨q, hq, hpq⟩ := List.mem_map.mp hp
    subst hpq
    change Value.AllValidLifetimes _ (Value.eraseHiddenLoanLifetimes _)
    rw [Value.eraseHidden_endHardShrBorrows]
    exact Value.AllValidLifetimes.endHardShrBorrows (hinv.outerFrozen q hq)
  have hendable :
      Endable D Δ (Γ.killSet Alpha)
        (Ω.endHardShrBorrows (Γ.killSet Alpha)) := by
    intro x v hp
    rw [Env.curFrame_bindings_endHardShrBorrows] at hp
    obtain ⟨⟨b₀, v₀⟩, hsource, hpq⟩ := List.mem_map.mp hp
    injection hpq with hbinder hvalue
    subst hbinder
    subst hvalue
    exact (hinv.endable hsource).endHardShrBorrows
      hinv.wellFormed.declsWf hdead
      (hinv.wellFormed.bindingsWf _
        (Env.mem_bindings_of_mem_curFrame hsource))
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
    have hresult :=
      Value.endHardShrBorrows_result hinv.wellFormed.declsWf hdead hsourceWf
    exact transportForgettableBackward hinv.wellFormed.declsWf
      hresult.wellFormed rfl
      (hresult.subtypeBack.forgettable_left hinv.wellFormed.declsWf
        hresult.wellFormed.toBC (hsourceDrop.toBC hsourceWf))
  have hshared :=
    Env.SharedTransform.endHardShrBorrows
      hdead hinv.wellFormed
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
      obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b, ts_b, hb, hp, hf⟩ := hinv.wellFormed.rlToRb hs
      exact ⟨π_b, res_b, α_b, β_b, p_b, f_b, ts_b, hb.endHardShrBorrows, hp, hf⟩
    rbToRl := by
      intro π res_b ℓ α₀ α β₀ β p f ts hr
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
      obtain ⟨π_b, β_b, f_b, p, ts_b, hb, ht, hf⟩ := hinv.wellFormed.crlToCrb hs
      have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf
        (hs.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
      have hresult := Value.endHardShrBorrows_result hinv.wellFormed.declsWf hdead hw
      refine ⟨π_b, β_b, f_b, p, ts_b, hb.endHardShrBorrows, ?_, hf⟩
      rw [hc]
      exact BC.Subtype.trans hresult.subtypeBack ht
    crbToCrl := by
      intro π ℓ A β₀ β f p ts hr
      obtain ⟨source, hs, he⟩ := hr.endHardShrBorrows_inv
      have hv := source.endHardShrBorrows_cyclicResBorrow_inv he.symm
      subst source
      obtain ⟨π_l, vis, β_l, f_l, ts_l, current, hl, ht, hf⟩ := hinv.wellFormed.crbToCrl hs
      have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf
        (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
      have hresult := Value.endHardShrBorrows_result hinv.wellFormed.declsWf hdead hw
      exact ⟨π_l, vis, β_l, f_l, ts_l, current.endHardShrBorrows (Γ.killSet Alpha),
        hl.endHardShrBorrows, BC.Subtype.trans hresult.subtypeBack ht, hf⟩
    mlToMb := by
      intro π_l vis ℓ α_l₀ α_l τ_f τs hloan
      obtain ⟨sourceLoan, hsourceLoan, hvalue⟩ :=
        hloan.endHardShrBorrows_inv
      have hloanInv :=
        sourceLoan.endHardShrBorrows_mutLoan_inv hvalue.symm
      subst sourceLoan
      obtain ⟨π_b, α_b₀, α_b, τ_p, current,
          hborrow, hrelated⟩ :=
        hinv.wellFormed.mlToMb hsourceLoan
      exact ⟨π_b, α_b₀, α_b, τ_p,
        current.endHardShrBorrows (Γ.killSet Alpha),
        hborrow.endHardShrBorrows, hrelated⟩
    mbToMl := by
      intro π_b ℓ α_b₀ α_b τ_p current hborrow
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
      obtain ⟨π_b, β, τ_p, τ_c, v_c, hborrow, htype⟩ :=
        hinv.wellFormed.cmlToCmb hsourceLoan
      refine ⟨π_b, β, τ_p, τ_c, v_c.endHardShrBorrows (Γ.killSet Alpha),
        hborrow.endHardShrBorrows, ?_⟩
      exact endHardShrBorrows_hasType hinv hdead hborrow htype
    cmbToCml := by
      intro π_b ℓ A β τ_p τ_c v_c hborrow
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
    -- TODO(proof): transport the justifying `PlaceEval … (.deref g)` walks across
    -- `Env.endHardShrBorrows` (every read is mapped pointwise, cyclic sets are kept;
    -- a walk-transport lemma for this map is missing). No rule or invariant change.
    cyclicSetJustified := sorry
    -- TODO(proof): the converse transport for `cyclicSetComplete` — a walk of
    -- `Ω.endHardShrBorrows` (where ended shared borrows are entered as dead
    -- borrows) back to a walk of `Ω` ending at the same anchor; the
    -- walk-transport lemma for this map is missing. No rule or invariant change.
    cyclicSetComplete := sorry
  }
  /- Ending the hard shared borrows maps the bindings pointwise, so it neither
     moves the frame boundary nor moves a cyclic loan or borrow to another
     binding: the pair of the source environment sits at the same two paths. -/
  have hpairs : Env.CyclicPairsSameFrame (Ω.endHardShrBorrows (Γ.killSet Alpha)) := by
    have hlen :
        (Ω.endHardShrBorrows (Γ.killSet Alpha)).curFrame.bindings.length =
          Ω.curFrame.bindings.length := by
      rw [Env.curFrame_bindings_endHardShrBorrows, List.length_map]
    constructor
    · intro π_l π_b vis ℓ Α_l Α_b α β τ_f τ_p τ_c τs v_c hloan hborrow
      obtain ⟨sourceLoan, hsourceLoan, hloanValue⟩ := hloan.endHardShrBorrows_inv
      obtain ⟨sourceBorrow, hsourceBorrow, hborrowValue⟩ := hborrow.endHardShrBorrows_inv
      have hloanEq := sourceLoan.endHardShrBorrows_cyclicMutLoan_inv hloanValue.symm
      obtain ⟨sourceCurrent, hborrowEq, _⟩ :=
        sourceBorrow.endHardShrBorrows_cyclicMutBorrow_inv hborrowValue.symm
      subst hloanEq
      subst hborrowEq
      rw [hlen]
      exact hinv.cyclicPairsSameFrame.1 hsourceLoan hsourceBorrow
    · intro π_l π_b vis ℓ Α_l Α_b β₀ β β_b₀ β_b f_l f_b p ts_l ts_b current hl hb
      obtain ⟨sourceLoan, hloan, hle⟩ := hl.endHardShrBorrows_inv
      obtain ⟨sourceBorrow, hborrow, hbe⟩ := hb.endHardShrBorrows_inv
      obtain ⟨c₀, hv, hc⟩ := sourceLoan.endHardShrBorrows_cyclicResLoan_inv hle.symm
      have hv' := sourceBorrow.endHardShrBorrows_cyclicResBorrow_inv hbe.symm
      subst sourceLoan
      subst sourceBorrow
      rw [hlen]
      exact hinv.cyclicPairsSameFrame.2 hloan hborrow
  exact ⟨hinv.group, hendable, hvalid, hfrozenOut,
    ⟨(Ω.endHardShrBorrows (Γ.killSet Alpha)).toBC, rfl, hendTarget⟩,
    hwfTarget, hdrop, hpairs,
    (by
      intro π_l π_b vis ℓ Α_l Α_b β₀ β_l β_b f_l f_b p ts_l ts_b current hl hb
      obtain ⟨sourceLoan, hloan, hle⟩ := hl.endHardShrBorrows_inv
      obtain ⟨sourceBorrow, hborrow, hbe⟩ := hb.endHardShrBorrows_inv
      obtain ⟨c₀, hv, hc⟩ := sourceLoan.endHardShrBorrows_cyclicResLoan_inv hle.symm
      have hv' := sourceBorrow.endHardShrBorrows_cyclicResBorrow_inv hbe.symm
      subst sourceLoan
      subst sourceBorrow
      exact hinv.cyclicResPairsUnderVar hloan hborrow),
    (Env.endHardShrBorrows_reorg (D := D) (Δ := Δ)
      (Ξ := Γ.killSet Alpha) hdead Ω).borrowDepAcyclic hinv.borrowDepAcyclic⟩
end BorrowCheck.LLBCA

end
