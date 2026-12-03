module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsLinks
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBackSharedEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Basic
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsReorg
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph
public import BorrowCheck.BC.Proofs.Basic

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
      vs[i].Endable D Δ (Γ.kill Alpha)) :
    Values.Endable D Δ (Γ.kill Alpha) vs := by
  simp only [Values.Endable]
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact h i hi

private theorem Values.Endable.get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {vs : List Value}
    (h : Values.Endable D Δ (Γ.kill Alpha) vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].Endable D Δ (Γ.kill Alpha) := by
  simp only [Values.Endable] at h
  exact h vs[i] (List.getElem_mem hi)

private theorem Value.endHardShrBorrows_mutLoan_inv
    {Ξ : BC.LftCtx} {v : Value}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : v.endHardShrBorrows Ξ =
      .mutLoan vis ℓ α₀ α τ_f τs) :
    v = .mutLoan vis ℓ α₀ α τ_f τs := by
  cases v with
  | ifThenElse => simp [Value.endHardShrBorrows] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow
  | fnPtr =>
      simp [Value.endHardShrBorrows] at h
  | cyclicMutLoan => simp [Value.endHardShrBorrows] at h
  | cyclicMutBorrow => simp [Value.endHardShrBorrows] at h
  | lit => simp [Value.endHardShrBorrows] at h
  | var => simp [Value.endHardShrBorrows] at h
  | tuple => simp [Value.endHardShrBorrows] at h
  | mutLoan =>
      simpa [Value.endHardShrBorrows] using h
  | mutBorrow => simp [Value.endHardShrBorrows] at h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | virtualMutLoan => simp [Value.endHardShrBorrows] at h
  | fakeMutLoan => simp [Value.endHardShrBorrows] at h
  | shrLoan => simp [Value.endHardShrBorrows] at h
  | shrBorrow ℓ α₀ τ₀ α τ =>
      by_cases! hmem : ¬ BC.LftLive Ξ α₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | box => simp [Value.endHardShrBorrows] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | adt | variants => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_resLoan_inv
    {Ξ : BC.LftCtx} {v current : Value} {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {β α : Option Lifetime} {p f : BC.Ty} {ts : List BC.Ty}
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
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | bot inner t =>
      cases inner with
      | none | some => simp [Value.endHardShrBorrows] at h
  | lit | var | tuple | box | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | adt | variants | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | fnPtr =>
      simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_resBorrow_inv
    {Ξ : BC.LftCtx} {v : Value} {res_b : Bool} {ℓ : LoanId}
    {α₀ α β₀ : Lifetime} {β : Option Lifetime} {p f₀ f : BC.Ty} {ts : List BC.Ty}
    (h : v.endHardShrBorrows Ξ = .resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f) :
    v = .resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f := by
  cases v with
  | ifThenElse => simp [Value.endHardShrBorrows] at h
  | resBorrow => exact h
  | shrBorrow ℓ α₀ τ₀ α τ =>
      by_cases hh : ¬ BC.LftLive Ξ α₀
      · simp [Value.endHardShrBorrows, hh] at h
      · simp [Value.endHardShrBorrows, hh] at h
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | bot inner t =>
      cases inner with
      | none | some => simp [Value.endHardShrBorrows] at h
  | lit | var | tuple | box | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | adt | variants | resLoan | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | fnPtr =>
      simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_cyclicResLoan_inv
    {Ξ : BC.LftCtx} {v current : Value} {vis : Bool} {ℓ : LoanId}
    {β₀ β : Lifetime} {f : BC.Ty} {ts : List BC.Ty}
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
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | bot inner t =>
      cases inner with
      | none | some => simp [Value.endHardShrBorrows] at h
  | lit | var | tuple | box | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | adt | variants | resLoan | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResBorrow | fnPtr =>
      simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_cyclicResBorrow_inv
    {Ξ : BC.LftCtx} {v : Value} {ℓ : LoanId}
    {β₀ : Lifetime} {β : Option Lifetime} {p f₀ f : BC.Ty} {ts : List BC.Ty}
    (h : v.endHardShrBorrows Ξ = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) :
    v = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts := by
  cases v with
  | ifThenElse => simp [Value.endHardShrBorrows] at h
  | cyclicResBorrow => exact h
  | shrBorrow ℓ α₀ τ₀ α τ =>
      by_cases hh : ¬ BC.LftLive Ξ α₀
      · simp [Value.endHardShrBorrows, hh] at h
      · simp [Value.endHardShrBorrows, hh] at h
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | bot inner t =>
      cases inner with
      | none | some => simp [Value.endHardShrBorrows] at h
  | lit | var | tuple | box | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | adt | variants | resLoan | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan | fnPtr =>
      simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_mutBorrow_inv
    {Ξ : BC.LftCtx} {v : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {current : Value}
    (h : v.endHardShrBorrows Ξ =
      .mutBorrow ℓ α₀ α τ_p_0 τ_p current) :
    ∃ sourceCurrent,
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p sourceCurrent ∧
      current = sourceCurrent.endHardShrBorrows Ξ := by
  cases v with
  | ifThenElse => simp [Value.endHardShrBorrows] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow
  | fnPtr =>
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
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | virtualMutLoan => simp [Value.endHardShrBorrows] at h
  | fakeMutLoan => simp [Value.endHardShrBorrows] at h
  | shrLoan => simp [Value.endHardShrBorrows] at h
  | shrBorrow ℓ α₀ τ₀ α τ =>
      by_cases! hmem : ¬ BC.LftLive Ξ α₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | box => simp [Value.endHardShrBorrows] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | adt | variants => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_shrLoan_inv
    {Ξ : BC.LftCtx} {v : Value} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} {inner : Value}
    (h : v.endHardShrBorrows Ξ = .shrLoan vis ℓ α inner) :
    ∃ sourceInner,
      v = .shrLoan vis ℓ α sourceInner ∧
      inner = sourceInner.endHardShrBorrows Ξ := by
  cases v with
  | ifThenElse => simp [Value.endHardShrBorrows] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow
  | fnPtr =>
      simp [Value.endHardShrBorrows] at h
  | cyclicMutLoan => simp [Value.endHardShrBorrows] at h
  | cyclicMutBorrow => simp [Value.endHardShrBorrows] at h
  | lit => simp [Value.endHardShrBorrows] at h
  | var => simp [Value.endHardShrBorrows] at h
  | tuple => simp [Value.endHardShrBorrows] at h
  | mutLoan => simp [Value.endHardShrBorrows] at h
  | mutBorrow => simp [Value.endHardShrBorrows] at h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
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
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | box => simp [Value.endHardShrBorrows] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | adt | variants => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_shrBorrow_inv
    {Ξ : BC.LftCtx} {v : Value}
    {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    (h : v.endHardShrBorrows Ξ =
      .shrBorrow ℓ α₀ τ₀ α τ) :
    v = .shrBorrow ℓ α₀ τ₀ α τ ∧ BC.LftLive Ξ α₀ := by
  cases v with
  | ifThenElse => simp [Value.endHardShrBorrows] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow
  | fnPtr =>
      simp [Value.endHardShrBorrows] at h
  | cyclicMutLoan => simp [Value.endHardShrBorrows] at h
  | cyclicMutBorrow => simp [Value.endHardShrBorrows] at h
  | lit => simp [Value.endHardShrBorrows] at h
  | var => simp [Value.endHardShrBorrows] at h
  | tuple => simp [Value.endHardShrBorrows] at h
  | mutLoan => simp [Value.endHardShrBorrows] at h
  | mutBorrow => simp [Value.endHardShrBorrows] at h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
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
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | box => simp [Value.endHardShrBorrows] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | adt | variants => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_cyclicMutLoan_inv
    {Ξ : BC.LftCtx} {v : Value}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : v.endHardShrBorrows Ξ =
      .cyclicMutLoan vis ℓ Α_c α τ_f τs) :
    v = .cyclicMutLoan vis ℓ Α_c α τ_f τs := by
  cases v with
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | cyclicMutLoan => simpa [Value.endHardShrBorrows] using h
  | _ => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_cyclicMutBorrow_inv
    {Ξ : BC.LftCtx} {v : Value}
    {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value}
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
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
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
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none | some => simp_all [Value.endHardShrBorrows, Value.loanId]
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none | some => simp_all [Value.endHardShrBorrows, Value.loanId]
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
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none | some => simp_all [Value.endHardShrBorrows, Value.mutBorrowId]
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none | some => simp_all [Value.endHardShrBorrows, Value.mutBorrowId]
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
  | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none | .bot none _ | .fnPtr .. => rfl
  | .resLoan _ _ _ _ _ c _ _ _ _ _ | .activatedResLoan _ _ _ _ _ c
  | .activatedResBorrow _ _ _ _ c | .cyclicResLoan _ _ Α_c _ _ _ _ c | .var _ c
  | .mutBorrow _ _ _ _ _ c | .cyclicMutBorrow _ Α_c _ _ _ _ _ c
  | .virtualMutLoan _ _ c _ _ | .fakeMutLoan _ c | .box c
  | .bot (some c) _ | .deadMutBorrow _ _ _ _ _ (some c) | .deadShrBorrow _ _ _ (some c)
  | .ifThenElse _ _ c _ _ => by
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
  | .tuple vs | .adt _ _ _ _ _ vs | .variants _ _ _ vs _ => by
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
  | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none | .bot none _ | .fnPtr .. => rfl
  | .resLoan _ _ _ _ _ c _ _ _ _ _ | .activatedResLoan _ _ _ _ _ c
  | .activatedResBorrow _ _ _ _ c | .cyclicResLoan _ _ Α_c _ _ _ _ c | .var _ c
  | .mutBorrow _ _ _ _ _ c | .cyclicMutBorrow _ Α_c _ _ _ _ _ c
  | .virtualMutLoan _ _ c _ _ | .fakeMutLoan _ c | .box c
  | .bot (some c) _ | .deadMutBorrow _ _ _ _ _ (some c) | .deadShrBorrow _ _ _ (some c)
  | .ifThenElse _ _ c _ _ | .shrLoan _ _ _ c => by
      simp only [Value.endHardShrBorrows, Value.eraseCyclicSets,
        Value.eraseCyclicSets_endHardShrBorrows Ξ c]
  | .tuple vs | .adt _ _ _ _ _ vs | .variants _ _ _ vs _ => by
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

private theorem Value.HardHeadLive.endHardShrBorrows {Γ : BC.LftCtx} {v : Value}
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
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c o =>
      cases o with
      | none => trivial
      | some _ => trivial
  | deadShrBorrow α τ₀ τ o =>
      cases o with
      | none => trivial
      | some _ => trivial
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | variants
  | fnPtr | ifThenElse => exact h

/-- Ending the hard shared borrows keeps a value covered by endable sources: an
    endable source stays one, since the ended value is BC-below the original. -/
private theorem Value.HardCovered.endHardShrBorrows {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) (hdead : ∀ α, ¬ BC.LftLive Γ α → BC.LftDead Γ (some α))
    {v : Value} (hcov : v.HardCovered D Δ Γ) :
    ∀ {Α : BC.LftSet} {allowDead : Bool}, v.WellFormed D Δ Γ Α allowDead →
      ∀ {Γv : BC.LftCtx}, v.AllValidLifetimes Γv →
      (v.endHardShrBorrows Γ).HardCovered D Δ Γ := by
  induction hcov with
  | source hsub hend hvalid =>
      intro Α allowDead hwf Γv hval
      exact .source ((Value.endHardShrBorrows_result hD hdead hwf hval).subtypeBack.trans hsub)
        hend hvalid
  | node hh _ ih =>
      intro Α allowDead hwf Γv hval
      refine .node hh.endHardShrBorrows fun e c' h => ?_
      rw [Value.childAt_endHardShrBorrows] at h
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      have hr : Read _ [e] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
      exact ih e c hc (hwf.read_at hr hD) (hval.read hr)

private theorem Value.Endable.endHardShrBorrows {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Alpha : Finset Lifetime}
    {allowDead : Bool} {v : Value}
    (hD : D.WellFormed)
    (hdead : ∀ α, ¬ BC.LftLive (Γ.kill Alpha) α →
      BC.LftDead (Γ.kill Alpha) (some α))
    (hwf : v.WellFormed D Δ (Γ.kill Alpha) Α allowDead)
    {Γv : BC.LftCtx} (hval : v.AllValidLifetimes Γv)
    (hend : v.Endable D Δ (Γ.kill Alpha)) :
    (v.endHardShrBorrows (Γ.kill Alpha)).Endable D Δ (Γ.kill Alpha) := by
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v Α with
  | h n ih =>
    cases v with
    | ifThenElse s b child τ_i_0 τ =>
        simp only [Value.endHardShrBorrows, Value.Endable] at hend ⊢
        exact ⟨ih (sizeOf child) (by simp at hsize ⊢; omega) hwf.1 hval.1 hend.1 rfl, hend.2⟩
    | resBorrow | cyclicResBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan =>
        simpa only [Value.endHardShrBorrows, Value.Endable] using hend
    | fnPtr => simp only [Value.endHardShrBorrows, Value.Endable]
    | resLoan res ℓ α₀ α p current vis β₀ β f ts =>
        simp only [Value.endHardShrBorrows, Value.Endable] at hend ⊢
        refine ⟨hend.1, ?_⟩
        intro hv
        have hc := (hend.2 hv).1
        have hcurrent := ih (sizeOf current) (by simp at hsize ⊢; omega)
          hwf.2.2.2.1 hval.2.2.2.2.1 hc rfl
        have hresult := Value.endHardShrBorrows_result hD hdead hwf.2.2.2.1 hval.2.2.2.2.1
        refine ⟨hcurrent, ?_⟩
        intro hd
        have hmb : BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅
            (.mutBorrow α p (current.endHardShrBorrows (Γ.kill Alpha)).toBC)
            (.mutBorrow α p current.toBC) :=
          .mutBorrow rfl rfl (.refl) (.refl)
            (hresult.subtypeBack.mono_alpha (Finset.empty_subset _))
        have hwmbF : (BC.Ty.mutBorrow α p current.toBC).WellFormed D Δ.toBC :=
          BC.Ty.WellFormed.mutBorrow_iff.mpr
            ⟨hwf.2.2.2.2.1.symm, hwf.2.2.2.2.2.2.2.2.2.1, (hwf.2.2.2.1.weak hD).toBCWF,
              lftVar_LC_bind α []⟩
        exact hmb.selfBot_of_subtype
          ((hend.2 hv).2 hd)
    | lit =>
        trivial
    | var name inner =>
        obtain ⟨_, _, hwfInner, _, hfrozen, _⟩ := hwf
        have heq :=
          Value.Frozen.endHardShrBorrows_eq hdead hfrozen
        change inner.endHardShrBorrows (Γ.kill Alpha) = inner at heq
        simpa only [Value.endHardShrBorrows, Value.Endable, heq] using hend
    | mutLoan =>
        exact hend
    | shrBorrow ℓ α₀ τ₀ α τ =>
        by_cases! hmem : ¬ BC.LftLive (Γ.kill Alpha) α₀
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
              (Values.AllValidLifetimes.get hval i hiSource)
              (by
                exact Values.Endable.get hend i hiSource)
              rfl)
    | mutBorrow ℓ α₀ α τ_p_0 τ_p current =>
        change (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p
          (current.endHardShrBorrows (Γ.kill Alpha))).Endable
            D Δ (Γ.kill Alpha)
        simp only [Value.Endable] at hend ⊢
        have hresult :=
          Value.endHardShrBorrows_result hD
            hdead hwf.2.2.2.1 hval.2.2.2.2
        have hinner := ih (sizeOf current) (by
            simp at hsize ⊢
            omega) hwf.2.2.2.1 hval.2.2.2.2 hend.2 rfl
        refine ⟨fun hpending => ?_, hinner⟩
        exact BC.Subtype.trans hresult.subtypeBack (hend.1 hpending)
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner =>
        /- Ending the hard shared borrows does not touch `α`, `τ_p` or `τ_c`,
           which is all `Value.Endable` reads here. -/
        cases inner with
        | none => simpa only [Value.endHardShrBorrows, Value.Endable] using hend
        | some _ => simpa only [Value.endHardShrBorrows, Value.Endable] using hend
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
            omega) hwf hval.2 hend rfl
    | shrLoan vis ℓ α inner =>
        simp only [Value.Endable] at hend
        simpa only [Value.endHardShrBorrows,
          Value.Endable] using
          ih (v := inner) (sizeOf inner) (by
            simp at hsize ⊢
            omega) hwf.2 hval.2 hend rfl
    | box inner =>
        simp only [Value.Endable] at hend
        simpa only [Value.endHardShrBorrows,
          Value.Endable] using
          ih (v := inner) (sizeOf inner) (by
            simp at hsize ⊢
            omega) hwf hval hend rfl
    | deadShrBorrow α τ₀ τ inner =>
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
            have hvsA : Values.AllValidLifetimes Γv vs := by
              cases αs with
              | none => exact hval
              | some _ => exact hval.2.2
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
                (Values.AllValidLifetimes.get hvsA i hiSource)
                (hend vs[i] (List.getElem_mem hiSource))
                rfl
    | variants T k τs vs V =>
        rw [Value.endHardShrBorrows, Values.endHardShrBorrows_eq_map]
        simp only [Value.Endable] at hend ⊢
        refine ⟨fun w hw => ?_, hend.2⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        have hiSource : i < vs.length := by simpa using hi
        simpa only [List.getElem_map] using
          ih (sizeOf vs[i]) (by
            have hlt := Values.getElem_sizeOf_lt vs i hiSource
            simp at hsize
            omega)
            (Values.WellFormed.get hwf.2.2 i hiSource)
            (Values.AllValidLifetimes.get hval.1 i hiSource)
            (hend.1 vs[i] (List.getElem_mem hiSource))
            rfl

private theorem Env.SharedTransform.endHardShrBorrows {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ξ : BC.LftCtx} {allowDead : Bool}
    (hdead : ∀ α, ¬ BC.LftLive Ξ α → BC.LftDead Γ (some α))
    {Ω : Env} (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω) :
    Env.SharedTransform D Δ Γ Ω (Ω.endHardShrBorrows Ξ) := {
  cyclicResLoanTarget := by
    intro π vis ℓ A β₀ β f ts current hr
    obtain ⟨Α, hw⟩ := hwf.wellFormed_read
      (hr.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
    exact ⟨π, vis, β, ts, current.endHardShrBorrows Ξ,
      hr.endHardShrBorrows, (Value.endHardShrBorrows_result hwf.declsWf hdead hw
        (hval.read (hr.append (.cyclicResLoan rfl rfl (.base rfl rfl))))).shared⟩
  sharedLoanTarget := by
    intro π vis ℓ α inner hread husable
    have htarget :=
      EnvRead.endHardShrBorrows (Γ := Ξ) hread
    obtain ⟨Α, hinnerWf⟩ :=
      hwf.wellFormed_read
        (hread.append (.shrLoan rfl rfl (.base rfl rfl)))
    have hresult :=
      Value.endHardShrBorrows_result hwf.declsWf hdead hinnerWf
        (hval.read (hread.append (.shrLoan rfl rfl (.base rfl rfl))))
    exact ⟨π, vis, α, inner.endHardShrBorrows Ξ,
      htarget, .refl, hresult.shared⟩
  sharedBorrowOrigin := by
    intro π ℓ α₀ τ₀ β τ hread
    obtain ⟨source, hsource, hvalue⟩ :=
      hread.endHardShrBorrows_inv
    have hinv :=
      source.endHardShrBorrows_shrBorrow_inv hvalue.symm
    rw [hinv.1] at hsource
    exact ⟨π, β, τ, hsource, .refl, .refl⟩
  cyclicMutBorrowTarget := by
    intro π ℓ A α τ_p_0 τ_p τ_c_0 τ_c v_c hread
    have htarget :=
      EnvRead.endHardShrBorrows (Γ := Ξ) hread
    obtain ⟨Α, hinnerWf⟩ :=
      hwf.wellFormed_read
        (hread.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
    have hresult :=
      Value.endHardShrBorrows_result hwf.declsWf hdead hinnerWf
        (hval.read (hread.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))))
    exact ⟨π, α, τ_p_0, τ_p, τ_c_0, τ_c, v_c.endHardShrBorrows Ξ,
      htarget, hresult.shared⟩
}

/-- The retained value of a cyclic mutable borrow keeps its type when hard
    shared borrows are ended: `Value.endHardShrBorrows` only ever moves a value
    *down* the BC subtyping order. -/
private theorem endHardShrBorrows_hasType {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hdead : ∀ α, ¬ BC.LftLive (Γ.kill Alpha) α → BC.LftDead (Γ.kill Alpha) (some α))
    {π_b : Path} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {v_c : Value}
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (htype : HasType D Δ (Γ.kill Alpha) ∅ v_c τ_f) :
    HasType D Δ (Γ.kill Alpha) ∅
      (v_c.endHardShrBorrows (Γ.kill Alpha)) τ_f := by
  obtain ⟨Α, hwf_vc⟩ :=
    hinv.wellFormed.wellFormed_read
      (hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
  have hresult :=
    Value.endHardShrBorrows_result (Ξ := Γ.kill Alpha)
      hinv.wellFormed.declsWf hdead hwf_vc
      (hinv.allValid.read (hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))))
  exact BC.Subtype.trans hresult.subtypeBack htype

private theorem Value.endHardShrBorrows_symbolic_inv
    {Ξ : BC.LftCtx} {v : Value} {s : SymbolicId} {transparent : Bool} {lv : Literal}
    (h : v.endHardShrBorrows Ξ = .lit (some (s, transparent)) lv) :
    v = .lit (some (s, transparent)) lv := by
  cases v with
  | lit => exact h
  | shrBorrow ℓ α₀ initial α current =>
      simp only [Value.endHardShrBorrows] at h
      split at h
      · cases h
      · cases h
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | bot inner τ =>
      cases inner with
      | none | some => simp [Value.endHardShrBorrows] at h
  | ifThenElse | var | tuple | box | mutLoan | mutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | adt | variants | resLoan
  | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | fnPtr =>
      simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_conditional_inv
    {Ξ : BC.LftCtx} {v child : Value} {s : SymbolicId} {b : Bool} {τ_i_0 τ : BC.Ty}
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
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | bot inner τ =>
      cases inner with
      | none | some => simp [Value.endHardShrBorrows] at h
  | lit | var | tuple | box | mutLoan | mutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | adt | variants | resLoan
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
  | deadMutBorrow α' τ'_p_0 τ_p' τ'_c_0 τ_c' ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α' τ'₀ τ' ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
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
  | deadMutBorrow α' τ'_p_0 τ_p' τ'_c_0 τ_c' ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α' τ'₀ τ' ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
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
    {Ξ : BC.LftCtx} {v : Value} {α₀ α : Lifetime} {inner : Value} {τ_f : BC.Ty}
    {τs : List BC.Ty}
    (h : v.endHardShrBorrows Ξ = .virtualMutLoan α₀ α inner τ_f τs) :
    ∃ source, v = .virtualMutLoan α₀ α source τ_f τs ∧ inner = source.endHardShrBorrows Ξ := by
  cases v with
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadMutBorrow α' τ'_p_0 τ_p' τ'_c_0 τ_c' ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α' τ'₀ τ' ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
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
    {Ξ : BC.LftCtx} {v : Value} {α β : Option Lifetime} {p f : BC.Ty} {inner : Value}
    (h : v.endHardShrBorrows Ξ = .activatedResBorrow α p β f inner) :
    ∃ source, v = .activatedResBorrow α p β f source ∧ inner = source.endHardShrBorrows Ξ := by
  cases v with
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadMutBorrow α' τ'_p_0 τ_p' τ'_c_0 τ_c' ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α' τ'₀ τ' ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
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
    {Ξ : BC.LftCtx} {v : Value} {α β : Option Lifetime} {p c f : BC.Ty} {inner : Value}
    (h : v.endHardShrBorrows Ξ = .activatedResLoan α p c β f inner) :
    ∃ source, v = .activatedResLoan α p c β f source ∧ inner = source.endHardShrBorrows Ξ := by
  cases v with
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadMutBorrow α' τ'_p_0 τ_p' τ'_c_0 τ_c' ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α' τ'₀ τ' ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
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
  | deadMutBorrow α' τ'_p_0 τ_p' τ'_c_0 τ_c' ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α' τ'₀ τ' ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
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
    {αs : Option (List (Option Lifetime))} {τs : List BC.Ty} {ws : List Value}
    (h : v.endHardShrBorrows Ξ = .adt T n c αs τs ws) :
    ∃ vs, v = .adt T n c αs τs vs ∧ ws = vs.map (Value.endHardShrBorrows Ξ) := by
  cases v with
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadMutBorrow α' τ'_p_0 τ_p' τ'_c_0 τ_c' ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α' τ'₀ τ' ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | bot inner τ' =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | adt T' n' c' αs' τs' vs =>
      simp only [Value.endHardShrBorrows, Value.adt.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, h⟩ := h
      exact ⟨vs, rfl, h ▸ Values.endHardShrBorrows_eq_map Ξ vs⟩
  | _ => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_variants_inv
    {Ξ : BC.LftCtx} {v : Value} {T : String} {n : Nat} {τs : List BC.Ty}
    {V : List (Option (List BC.Ty))} {ws : List Value}
    (h : v.endHardShrBorrows Ξ = .variants T n τs ws V) :
    ∃ vs, v = .variants T n τs vs V ∧ ws = vs.map (Value.endHardShrBorrows Ξ) := by
  cases v with
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadMutBorrow α' τ'_p_0 τ_p' τ'_c_0 τ_c' ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α' τ'₀ τ' ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | bot inner τ' =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | variants T' n' τs' vs V' =>
      simp only [Value.endHardShrBorrows, Value.variants.injEq] at h
      obtain ⟨rfl, rfl, rfl, h, rfl⟩ := h
      exact ⟨vs, rfl, h ▸ Values.endHardShrBorrows_eq_map Ξ vs⟩
  | _ => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_botSome_inv
    {Ξ : BC.LftCtx} {v : Value} {τ : BC.Ty} {inner : Value}
    (h : v.endHardShrBorrows Ξ = .bot (some inner) τ) :
    ∃ source, v = .bot (some source) τ ∧ inner = source.endHardShrBorrows Ξ := by
  cases v with
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadMutBorrow α' τ'_p_0 τ_p' τ'_c_0 τ_c' ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α' τ'₀ τ' ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | bot inner τ' =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some source =>
          simp only [Value.endHardShrBorrows, Value.bot.injEq,
            Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨source, rfl, rfl⟩
  | _ => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_deadMutBorrowSome_inv
    {Ξ : BC.LftCtx} {v : Value} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    {inner : Value}
    (h : v.endHardShrBorrows Ξ = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some inner)) :
    ∃ source, v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some source) ∧
      inner = source.endHardShrBorrows Ξ := by
  cases v with
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadMutBorrow α' τ'_p_0 τ_p' τ'_c_0 τ_c' ov =>
      cases ov with
      | none => simp [Value.endHardShrBorrows] at h
      | some source =>
          simp only [Value.endHardShrBorrows, Value.deadMutBorrow.injEq,
            Option.some.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
          exact ⟨source, rfl, rfl⟩
  | deadShrBorrow α' τ'₀ τ' ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | bot inner τ' =>
      cases inner with
      | none | some => simp [Value.endHardShrBorrows] at h
  | _ => simp [Value.endHardShrBorrows] at h

private theorem Value.endHardShrBorrows_deadShrBorrowSome_inv
    {Ξ : BC.LftCtx} {v : Value} {α : Option Lifetime} {τ₀ τ : BC.Ty} {inner : Value}
    (h : v.endHardShrBorrows Ξ = .deadShrBorrow α τ₀ τ (some inner)) :
    ∃ source, v = .deadShrBorrow α τ₀ τ (some source) ∧
      inner = source.endHardShrBorrows Ξ := by
  cases v with
  | shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      by_cases! hmem : ¬ BC.LftLive Ξ α'₀
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadMutBorrow α' τ'_p_0 τ_p' τ'_c_0 τ_c' ov =>
      cases ov with
      | none | some => simp [Value.endHardShrBorrows] at h
  | deadShrBorrow α' τ'₀ τ' ov =>
      cases ov with
      | none => simp [Value.endHardShrBorrows] at h
      | some source =>
          simp only [Value.endHardShrBorrows, Value.deadShrBorrow.injEq,
            Option.some.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          exact ⟨source, rfl, rfl⟩
  | bot inner τ' =>
      cases inner with
      | none | some => simp [Value.endHardShrBorrows] at h
  | _ => simp [Value.endHardShrBorrows] at h

/-- Ending the hard shared borrows keeps every walk under a live `deref`
    capability: such a walk only crosses shared borrows of live lifetimes, which
    the map keeps. -/
private theorem PlaceEval.endHardShrBorrows {Ξ : BC.LftCtx} {Ω : Env}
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
  | enterDeadShrBorrow hv _ ih =>
      subst hv
      exact .enterDeadShrBorrow (by rw [Value.endHardShrBorrows]) (ih hk)
  | enterDeadMutBorrow hv _ ih =>
      subst hv
      exact .enterDeadMutBorrow (by rw [Value.endHardShrBorrows]) (ih hk)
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
  | @fieldAdt _ _ _ _ _ _ _ _ _ _ υs _ _ _ _ hv hlookup hP _ ih =>
      subst hv
      exact .fieldAdt (υs := Values.endHardShrBorrows Ξ υs)
        (by rw [Value.endHardShrBorrows])
        (by rw [Values.endHardShrBorrows_eq_map, List.getElem?_map, hlookup]; rfl) hP (ih hk)
  | @fieldVariants _ _ _ _ _ _ _ _ υs _ _ _ _ _ hv hlookup hP _ ih =>
      subst hv
      exact .fieldVariants (υs := Values.endHardShrBorrows Ξ υs)
        (by rw [Value.endHardShrBorrows])
        (by rw [Values.endHardShrBorrows_eq_map, List.getElem?_map, hlookup]; rfl) hP (ih hk)

/-- Converse of `PlaceEval.endHardShrBorrows`: every walk of the mapped
    environment replays in the original one (an ended shared borrow has no
    content to enter). -/
private theorem PlaceEval.endHardShrBorrows_inv {Ξ : BC.LftCtx} {Ω : Env}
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
  | enterDeadMutBorrow hv' _ ih =>
      subst hv'
      obtain ⟨s, rfl, hs⟩ := Value.endHardShrBorrows_deadMutBorrowSome_inv hv.symm
      obtain ⟨w, hw⟩ := ih hs
      exact ⟨w, .enterDeadMutBorrow rfl hw⟩
  | enterDeadShrBorrow hv' _ ih =>
      subst hv'
      obtain ⟨s, rfl, hs⟩ := Value.endHardShrBorrows_deadShrBorrowSome_inv hv.symm
      obtain ⟨w, hw⟩ := ih hs
      exact ⟨w, .enterDeadShrBorrow rfl hw⟩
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
  | fieldVariants hv' hlookup hP _ ih =>
      subst hv'
      obtain ⟨vs, rfl, rfl⟩ := Value.endHardShrBorrows_variants_inv hv.symm
      rw [List.getElem?_map] at hlookup
      obtain ⟨w₀, hget, hw₀⟩ := Option.map_eq_some_iff.mp hlookup
      obtain ⟨w, hw⟩ := ih hw₀.symm
      exact ⟨w, .fieldVariants rfl hget hP hw⟩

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
  | .deadMutBorrow _ _ _ _ _ none, _ => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn]
  | .deadMutBorrow _ _ _ _ _ (some w), h => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn] at h ⊢
      exact Value.NoHardPendingIn.endHardShrBorrows h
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
  | .deadShrBorrow _ _ _ none, _ => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn]
  | .deadShrBorrow _ _ _ (some w), h => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn] at h ⊢
      exact Value.NoHardPendingIn.endHardShrBorrows h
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
  | .adt _ _ _ _ _ ws, h => by
      simp only [Value.endHardShrBorrows, Value.NoHardPendingIn] at h ⊢
      exact Values.NoHardPendingIn.endHardShrBorrows h
  | .variants _ _ _ ws _, h => by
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hendTarget : BC.Env.EndLifetimes D (Γ.kill Alpha)
      (Ω.endHardShrBorrows (Γ.kill Alpha)).toBC Ω'_r) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r
      (Ω.endHardShrBorrows (Γ.kill Alpha)) := by
  have hD : D.WellFormed := hinv.wellFormed.declsWf
  let Γ' := Γ.kill Alpha
  have hdead : ∀ α, ¬ BC.LftLive Γ' α → BC.LftDead Γ' (some α) :=
    fun _ hα => .dead rfl hα
  have hbindingSource : ∀ p' ∈
      (Ω.endHardShrBorrows (Γ.kill Alpha)).bindings,
      ∃ p ∈ Ω.bindings,
        p'.1 = p.1 ∧
        p'.2 = p.2.endHardShrBorrows (Γ.kill Alpha) := by
    intro p' hp'
    rw [Env.bindings_endHardShrBorrows] at hp'
    obtain ⟨p, hp, heq⟩ := List.mem_map.mp hp'
    subst p'
    exact ⟨p, hp, rfl, rfl⟩
  have hbindingsWf :
      ∀ p ∈ (Ω.endHardShrBorrows (Γ.kill Alpha)).bindings,
        p.2.WellFormed D Δ Γ' ∅ true := by
    intro p hp
    obtain ⟨source, hsource, hb, hv⟩ :=
      hbindingSource p hp
    rw [hv]
    exact (Value.endHardShrBorrows_result hinv.wellFormed.declsWf hdead
      (hinv.wellFormed.bindingsWf source hsource) (hinv.allValid source hsource)).wellFormed
  have hvalid :
      Env.AllValidLifetimes Γ
        (Ω.endHardShrBorrows (Γ.kill Alpha)) := by
    intro p hp
    obtain ⟨source, hsource, hb, hv⟩ :=
      hbindingSource p hp
    rw [hv]
    exact (hinv.allValid source hsource).endHardShrBorrows
  /- Ending the hard shared borrows is a pointwise transformation of the
     values that preserves `all_valid_lifetimes` at *any* context, in
     particular at the frozen one; bare binder tags are untouched. -/
  have hfrozenOut :
      Env.OuterFramesFrozen Γ (Ω.endHardShrBorrows (Γ.kill Alpha)) := by
    intro p hp
    rw [Env.outFrames_bindings_endHardShrBorrows] at hp
    obtain ⟨q, hq, hpq⟩ := List.mem_map.mp hp
    subst hpq
    change Value.AllValidLifetimes _ (Value.eraseHiddenLoanLifetimes _).eraseCyclicSets
    rw [Value.eraseHidden_endHardShrBorrows, Value.eraseCyclicSets_endHardShrBorrows]
    exact Value.AllValidLifetimes.endHardShrBorrows (hinv.outerFrozen q hq)
  have hendable :
      Env.EndableOrNoHard D Δ (Γ.kill Alpha)
        (Ω.endHardShrBorrows (Γ.kill Alpha)) := by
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
        (hinv.allValid _ (Env.mem_bindings_of_mem_curFrame hsource)))
    · exact Or.inr (Or.inl hnoHard.endHardShrBorrows)
    · exact Or.inr (Or.inr (hcov.endHardShrBorrows hinv.wellFormed.declsWf hdead
        (hinv.wellFormed.bindingsWf _ (Env.mem_bindings_of_mem_curFrame hsource))
        (hinv.allValid _ (Env.mem_bindings_of_mem_curFrame hsource))))
  have hdrop :
      Env.AnonDroppable D Δ Γ'
        (Ω.endHardShrBorrows (Γ.kill Alpha)) := by
    intro b v hp hb
    obtain ⟨source, hsource, hbinder, hvalue⟩ :=
      hbindingSource (b, v) hp
    obtain ⟨sourceBinder, sourceValue⟩ := source
    change b = sourceBinder at hbinder
    change v = sourceValue.endHardShrBorrows (Γ.kill Alpha) at hvalue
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
      Value.endHardShrBorrows_result hinv.wellFormed.declsWf hdead hsourceWf hsv
    have hrv := Value.AllValidLifetimes.endHardShrBorrows (Ξ := Γ.kill Alpha) hsv
    exact transportForgettableBackward hinv.wellFormed.declsWf
      hresult.wellFormed hrv rfl
      (hresult.subtypeBack.forgettable_leftRecCS
        (hsourceDrop.toBC hsourceWf))
  have hshared :=
    Env.SharedTransform.endHardShrBorrows
      hdead hinv.wellFormed hinv.allValid
  have hshrLive : ∀ {π π' : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Ty}
      {α α' : Option Lifetime} {τ τ' : BC.Ty},
      EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ) →
      EnvRead (Ω.endHardShrBorrows (Γ.kill Alpha)) π'
        (.shrBorrow ℓ α₀ τ₀ α' τ') →
      BC.LftLive Γ' α₀ := by
    intro π π' ℓ α₀ τ₀ α α' τ τ' hsource htarget
    obtain ⟨sourceValue, hsourceValue, hvalue⟩ :=
      htarget.endHardShrBorrows_inv
    have hinvValue :=
      sourceValue.endHardShrBorrows_shrBorrow_inv hvalue.symm
    exact hinvValue.2
  have hwfTarget : Env.WellFormed D Δ Γ'
      (Ω.endHardShrBorrows (Γ.kill Alpha)) true := {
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
      exact ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, current.endHardShrBorrows (Γ.kill Alpha),
        hl.endHardShrBorrows, hp, hf⟩
    crlToCrb := by
      intro π vis ℓ A β₀ β f ts current hr
      obtain ⟨source, hs, he⟩ := hr.endHardShrBorrows_inv
      obtain ⟨c₀, hv, hc⟩ := source.endHardShrBorrows_cyclicResLoan_inv he.symm
      subst source
      obtain ⟨π_b, β_b, f_b₀, f_b, p, ts_b, hb, ht, hf⟩ := hinv.wellFormed.crlToCrb hs
      have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf
        (hs.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
      have hresult := Value.endHardShrBorrows_result hinv.wellFormed.declsWf hdead hw
        (hinv.allValid.read (hs.append (.cyclicResLoan rfl rfl (.base rfl rfl))))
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
      have hresult := Value.endHardShrBorrows_result hinv.wellFormed.declsWf hdead hw
        (hinv.allValid.read (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))))
      exact ⟨π_l, vis, β_l, f_l, ts_l, current.endHardShrBorrows (Γ.kill Alpha),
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
        current.endHardShrBorrows (Γ.kill Alpha),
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
      refine ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c.endHardShrBorrows (Γ.kill Alpha),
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
  /- Ending the hard shared borrows maps the bindings pointwise, so it neither
     moves the frame boundary nor moves a cyclic loan or borrow to another
     binding: the pair of the source environment sits at the same two paths. -/
  have hpairs : Env.CyclicPairsSameFrame (Ω.endHardShrBorrows (Γ.kill Alpha)) := by
    have hlen :
        (Ω.endHardShrBorrows (Γ.kill Alpha)).curFrame.bindings.length =
          Ω.curFrame.bindings.length := by
      rw [Env.curFrame_bindings_endHardShrBorrows, List.length_map]
    constructor
    · intro π_l π_b vis ℓ Α_l Α_b α β τ_f τ_p_0 τ_p τ_c_0 τ_c τs v_c hloan hborrow
      obtain ⟨sourceLoan, hsourceLoan, hloanValue⟩ := hloan.endHardShrBorrows_inv
      obtain ⟨sourceBorrow, hsourceBorrow, hborrowValue⟩ := hborrow.endHardShrBorrows_inv
      have hloanEq := sourceLoan.endHardShrBorrows_cyclicMutLoan_inv hloanValue.symm
      obtain ⟨sourceCurrent, hborrowEq, _⟩ :=
        sourceBorrow.endHardShrBorrows_cyclicMutBorrow_inv hborrowValue.symm
      subst hloanEq
      subst hborrowEq
      rw [hlen]
      exact hinv.cyclicPairsSameFrame.1 hsourceLoan hsourceBorrow
    · intro π_l π_b vis ℓ Α_l Α_b β₀ β β_b₀ β_b f_l f_b₀ f_b p ts_l ts_b current hl hb
      obtain ⟨sourceLoan, hloan, hle⟩ := hl.endHardShrBorrows_inv
      obtain ⟨sourceBorrow, hborrow, hbe⟩ := hb.endHardShrBorrows_inv
      obtain ⟨c₀, hv, hc⟩ := sourceLoan.endHardShrBorrows_cyclicResLoan_inv hle.symm
      have hv' := sourceBorrow.endHardShrBorrows_cyclicResBorrow_inv hbe.symm
      subst sourceLoan
      subst sourceBorrow
      rw [hlen]
      exact hinv.cyclicPairsSameFrame.2 hloan hborrow
  exact ⟨hinv.group, hendable, hvalid, hfrozenOut,
    ⟨(Ω.endHardShrBorrows (Γ.kill Alpha)).toBC, rfl, hendTarget⟩,
    hwfTarget, hdrop, hpairs,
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
      (Ξ := Γ.kill Alpha) hdead Ω).borrowDepAcyclic hinv.borrowDepAcyclic⟩
end BorrowCheck.LLBCA

end
