module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Typing.LoanWrapper
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.TargetSupport
public import BorrowCheck.LLBCA.WellFormed
public import BorrowCheck.LLBCA.WeakWellFormed
public import BorrowCheck.LLBCA.ToLLBC

@[expose] public section

namespace BorrowCheck.LLBCA

open Classical

/-- The existing FML layer used by both reserved-activation rules. -/
def Value.reservedFutureView (vis : Bool) (β : Option Lifetime) (v : Value) : Value :=
  if vis && β.isNone then .fakeMutLoan none v else v

def reservedFuturePath (vis : Bool) (β : Option Lifetime) (P : PathElems) : PathElems :=
  if vis && β.isNone then .loan :: P else P

def Value.activationMutLoan (vis : Bool) (ℓ : LoanId) (β₀ : Lifetime)
    (β : Option Lifetime) (τ_f : BC.Value) (τs : List BC.Value) : Value :=
  (Value.mutLoan (vis && β.isSome) ℓ β₀ (β.getD β₀) τ_f τs).reservedFutureView vis β

def Value.activationCyclicResLoan (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet) (β₀ : Lifetime)
    (β : Option Lifetime) (τ_f : BC.Value) (τs : List BC.Value) (v_c : Value) : Value :=
  (Value.cyclicResLoan (vis && β.isSome) ℓ Α_c β₀ (β.getD β₀) τ_f τs v_c).reservedFutureView vis β

variable {v : Value} {vis : Bool} {β : Option Lifetime}
  {res : Bool} {α : Option Lifetime} {p c f : BC.Value} {β₀ : Lifetime} {β' : Option Lifetime}

theorem reservedFuturePath_cons (e : PathElem) (Q : PathElems) :
    reservedFuturePath vis β (e :: Q) = reservedFuturePath vis β [e] ++ Q := by
  unfold reservedFuturePath
  split
  · rfl
  · rfl

@[simp] theorem Value.reservedFutureView_loans :
    (v.reservedFutureView vis β).loans = v.loans := by
  unfold reservedFutureView
  split
  · rfl
  · rfl

@[simp] theorem Value.reservedFutureView_hardCountIn :
    (v.reservedFutureView vis β).hardCountIn Γ = v.hardCountIn Γ := by
  unfold reservedFutureView
  split
  · rfl
  · rfl

@[simp] theorem Value.reservedFutureView_wellFormed :
    (v.reservedFutureView vis β).WellFormed D Δ Γ Α allowDead ↔
      v.WellFormed D Δ Γ Α allowDead := by
  unfold reservedFutureView
  split
  · rfl
  · rfl

@[simp] theorem Value.reservedFutureView_weakWellFormed :
    (v.reservedFutureView vis β).WeakWellFormed D Δ ↔ v.WeakWellFormed D Δ := by
  unfold reservedFutureView
  split
  · rfl
  · rfl

@[simp] theorem Value.reservedFutureView_allValid :
    (v.reservedFutureView vis β).AllValidLifetimes Γ ↔ v.AllValidLifetimes Γ := by
  unfold reservedFutureView
  split
  · exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  · rfl

@[simp] theorem Value.reservedFutureView_endable :
    (v.reservedFutureView vis β).Endable D Δ Γ ↔ v.Endable D Δ Γ := by
  unfold reservedFutureView
  split
  · simp only [Endable]
  · rfl

theorem Read.reservedFutureView {v w : Value} {P : PathElems}
    (h : Read v P w) :
    Read (v.reservedFutureView vis β) (reservedFuturePath vis β P) w := by
  unfold Value.reservedFutureView reservedFuturePath
  split
  · exact .fakeMutLoan rfl rfl h
  · exact h

theorem Read.reservedFutureView_payload {inner v : Value} {P : PathElems}
    (hr : Read (inner.reservedFutureView vis β) P v)
    (hn : v ≠ .fakeMutLoan none inner) :
    ∃ Q, P = reservedFuturePath vis β Q ∧ Read inner Q v := by
  unfold Value.reservedFutureView at hr
  unfold reservedFuturePath
  split at hr
  · rename_i hwrap
    simp only [if_pos hwrap]
    rcases hr.single_child
        (Value.single_child_of_equations (e := .loan) (inner := inner)
          (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
      ⟨hP, he⟩ | ⟨Q, hP, hi⟩
    · exact (hn he.symm).elim
    · exact ⟨Q, hP, hi⟩
  · rename_i hwrap
    simp only [if_neg hwrap]
    exact ⟨P, rfl, hr⟩

theorem Read.reservedLoanActivation {inner v : Value} {P : PathElems}
    (h : Read inner P v) :
    Read (if res then
      Value.activatedResLoan α p c β f (inner.reservedFutureView vis β) ηs
      else inner.reservedFutureView vis β)
      (if res then .loan :: reservedFuturePath vis β P else reservedFuturePath vis β P) v := by
  cases res with
  | false => exact h.reservedFutureView
  | true => exact .activatedResLoan rfl rfl h.reservedFutureView

theorem Read.reservedLoanGhostActivation {inner v : Value} {P : PathElems}
    (h : Read inner P v) :
    Read (if res then
      Value.activatedResLoan α p c β f (inner.reservedFutureView vis β) ηs
      else .ghost (inner.reservedFutureView vis β) ηs)
      (.loan :: reservedFuturePath vis β P) v := by
  cases res with
  | false => exact .ghost rfl rfl h.reservedFutureView
  | true => exact .activatedResLoan rfl rfl h.reservedFutureView

theorem Read.reservedLoanActivation_payload {inner v : Value} {P : PathElems}
    (hr : Read (if res then
      Value.activatedResLoan α p c β f (inner.reservedFutureView vis β) ηs
      else inner.reservedFutureView vis β) P v)
    (hn : v ≠ .activatedResLoan α p c β f (inner.reservedFutureView vis β) ηs)
    (hf : v ≠ .fakeMutLoan none inner) :
    ∃ Q, P = (if res then .loan :: reservedFuturePath vis β Q
      else reservedFuturePath vis β Q) ∧ Read inner Q v := by
  cases res with
  | false => exact hr.reservedFutureView_payload hf
  | true =>
      rcases hr.single_child
          (Value.single_child_of_equations (e := .loan) (inner := inner.reservedFutureView vis β)
            (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
        ⟨hP, he⟩ | ⟨R, hP, hi⟩
      · exact (hn he.symm).elim
      · obtain ⟨Q, hR, hread⟩ := hi.reservedFutureView_payload hf
        exact ⟨Q, by simpa only [hR, ↓reduceIte] using hP, hread⟩

/-- Payload inversion for the activation of a reserved loan whose non-reserved
    branch is wrapped in a ghost holder (rule `ResBorrowActivate`). -/
theorem Read.reservedLoanGhostActivation_payload {inner v : Value} {P : PathElems}
    (hr : Read (if res then
      Value.activatedResLoan α p c β f (inner.reservedFutureView vis β) ηs
      else .ghost (inner.reservedFutureView vis β) ηs) P v)
    (hn : v ≠ .activatedResLoan α p c β f (inner.reservedFutureView vis β) ηs)
    (hg : v ≠ .ghost (inner.reservedFutureView vis β) ηs)
    (hf : v ≠ .fakeMutLoan none inner) :
    ∃ Q, P = .loan :: reservedFuturePath vis β Q ∧ Read inner Q v := by
  cases res with
  | false =>
      rcases hr.single_child
          (Value.single_child_of_equations (e := .loan) (inner := inner.reservedFutureView vis β)
            (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
        ⟨hP, he⟩ | ⟨R, hP, hi⟩
      · exact (hg he.symm).elim
      · obtain ⟨Q, hR, hread⟩ := hi.reservedFutureView_payload hf
        exact ⟨Q, by rw [hP, hR], hread⟩
  | true =>
      rcases hr.single_child
          (Value.single_child_of_equations (e := .loan) (inner := inner.reservedFutureView vis β)
            (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
        ⟨hP, he⟩ | ⟨R, hP, hi⟩
      · exact (hn he.symm).elim
      · obtain ⟨Q, hR, hread⟩ := hi.reservedFutureView_payload hf
        exact ⟨Q, by rw [hP, hR], hread⟩

theorem ToLLBC.reservedFutureView {v : Value} {w : LLBC.Value}
    (h : ToLLBC D Δ v w) : ToLLBC D Δ (v.reservedFutureView vis β) w := by
  unfold Value.reservedFutureView
  split
  · exact .fakeMutLoan rfl h
  · exact h

@[simp] theorem Value.activationMutLoan_toBC :
    (activationMutLoan vis ℓ β₀ β τ_f τs).toBC =
      if vis then BC.Value.mutLoan β (latestFuture τ_f τs) else latestFuture τ_f τs := by
  cases β with
  | none =>
      cases vis with
      | false => simp [activationMutLoan, reservedFutureView, toBC]
      | true => simp [activationMutLoan, reservedFutureView, toBC]
  | some β =>
      cases vis with
      | false => simp [activationMutLoan, reservedFutureView, toBC]
      | true => simp [activationMutLoan, reservedFutureView, toBC]

@[simp] theorem Value.activationCyclicResLoan_toBC :
    (activationCyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).toBC =
      if vis then BC.Value.mutLoan β (latestFuture τ_f τs) else latestFuture τ_f τs := by
  cases β with
  | none =>
      cases vis with
      | false => simp [activationCyclicResLoan, reservedFutureView, toBC]
      | true => simp [activationCyclicResLoan, reservedFutureView, toBC]
  | some β =>
      cases vis with
      | false => simp [activationCyclicResLoan, reservedFutureView, toBC]
      | true => simp [activationCyclicResLoan, reservedFutureView, toBC]

@[simp] theorem Value.activationMutLoan_loans :
    (activationMutLoan vis ℓ β₀ β τ_f τs).loans = [ℓ] := by
  rw [activationMutLoan, reservedFutureView_loans]
  rfl

@[simp] theorem Value.activationCyclicResLoan_loans :
    (activationCyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).loans = ℓ :: v_c.loans := by
  rw [activationCyclicResLoan, reservedFutureView_loans]
  rfl

theorem Value.activationMutLoan_weakWellFormed
    (h : BC.Value.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ ∧ BC.Compat D τ_f τ) :
    (activationMutLoan vis ℓ β₀ β τ_f τs).WeakWellFormed D Δ := by
  unfold activationMutLoan
  rw [reservedFutureView_weakWellFormed]
  exact h

theorem Value.activationCyclicResLoan_weakWellFormed {v_c : Value}
    (hc : v_c.WeakWellFormed D Δ)
    (h : BC.Value.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ ∧ BC.Compat D τ_f τ) :
    (activationCyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).WeakWellFormed D Δ := by
  unfold activationCyclicResLoan
  rw [reservedFutureView_weakWellFormed]
  exact ⟨hc, h⟩

theorem Value.activationMutLoan_hardCountIn :
    (activationMutLoan vis ℓ β₀ β τ_f τs).hardCountIn Γ =
      (if ¬ BC.LftLive Γ β₀ then 1 else 0) +
        (if ¬ BC.LftLive Γ (β.getD β₀) then 1 else 0) := by
  rw [activationMutLoan, reservedFutureView_hardCountIn, hardCountIn_mutLoan]

theorem Value.activationCyclicResLoan_hardCountIn :
    (activationCyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).hardCountIn Γ =
      (if ¬ BC.LftLive Γ β₀ then 1 else 0) +
        (if ¬ BC.LftLive Γ (β.getD β₀) then 1 else 0) + v_c.hardCountIn Γ := by
  rw [activationCyclicResLoan, reservedFutureView_hardCountIn, hardCountIn_eq]

theorem activationFuture_count_le (Γ : BC.LftCtx) (β₀ : Lifetime) (β : Option Lifetime)
    (hbound : BC.LftLe Γ (some β₀) β) :
    (if ¬ BC.LftLive Γ (β.getD β₀) then 1 else 0) ≤
      (if ¬ BC.LftLive Γ β₀ then 1 else 0) := by
  classical
  cases β with
  | none => exact Nat.le_refl _
  | some β =>
      by_cases hβ : BC.LftLive Γ β
      · simp [hβ]
      · have h₀ := (BC.LftDead.mem hβ).leDead hbound
        simp [hβ, h₀.not_live]

theorem activationFuture_bound (h : BC.LftLe Γ (some β₀) β) :
    BC.LftLe Γ (some β₀) (some (β.getD β₀)) := by
  cases β with
  | none => exact .refl rfl
  | some β => exact h

theorem activationFuture_hidden (h : BC.LftLe Γ (some β₀) β)
    (hv : vis = false → BC.LftDead Γ β)
    (hidden : (vis && β.isSome) = false) :
    BC.LftDead Γ (some (β.getD β₀)) := by
  cases β with
  | none => exact BC.LftDead.empty.leDead h
  | some β => exact hv (by simpa using hidden)

theorem activationFuture_live (h₀ : BC.LftLive Γ β₀) (h : BC.LftLiveOpt Γ β) :
    BC.LftLive Γ (β.getD β₀) := by
  cases β with
  | none => exact h₀
  | some β => exact h

theorem Value.activationMutLoan_wellFormed {Γ : LftCtx}
    (hβ : BC.LftLe Γ (some β₀) β)
    (hvis : vis = false → BC.LftDead Γ β)
    (hs : subtypeSequence D Δ (.ext Γ) Α τ_f τs)
    (hf : BC.Value.WellFormed D Δ.toBC τ_f)
    (hts : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ) :
    (activationMutLoan vis ℓ β₀ β τ_f τs).WellFormed D Δ Γ Α allowDead := by
  unfold activationMutLoan
  rw [reservedFutureView_wellFormed]
  exact ⟨activationFuture_bound hβ, activationFuture_hidden hβ hvis, hs, hf, hts⟩

theorem Value.activationCyclicResLoan_wellFormed {Γ : LftCtx} {v_c : Value}
    (hβ : BC.LftLe Γ (some β₀) β)
    (hvis : vis = false → BC.LftDead Γ β)
    (hs : subtypeSequence D Δ (.ext Γ) Α τ_f τs)
    (hc : v_c.WellFormed D Δ Γ Α_c true)
    (hforget : Forgettable₀ D Δ (.ext Γ) Α_c true v_c)
    (hf : BC.Value.WellFormed D Δ.toBC τ_f)
    (hts : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ) :
    (activationCyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).WellFormed D Δ Γ Α allowDead := by
  unfold activationCyclicResLoan
  rw [reservedFutureView_wellFormed]
  exact ⟨activationFuture_bound hβ, activationFuture_hidden hβ hvis,
    hs, hc, hforget, hf, hts⟩

theorem Value.activationMutLoan_allValid
    (h₀ : BC.LftLive Γ β₀) (h : BC.LftLiveOpt Γ β)
    (hf : BC.Value.AllValidLifetimes Γ τ_f)
    (hts : ∀ τ ∈ τs, BC.Value.AllValidLifetimes Γ τ) :
    (activationMutLoan vis ℓ β₀ β τ_f τs).AllValidLifetimes Γ := by
  unfold activationMutLoan
  rw [reservedFutureView_allValid]
  exact ⟨h₀, activationFuture_live h₀ h, hf, hts⟩

theorem Value.activationCyclicResLoan_allValid {v_c : Value}
    (h₀ : BC.LftLive Γ β₀) (h : BC.LftLiveOpt Γ β)
    (hA : ∀ γ ∈ Α_c, BC.LftLiveOpt Γ γ) (hc : v_c.AllValidLifetimes Γ)
    (hf : BC.Value.AllValidLifetimes Γ τ_f)
    (hts : ∀ τ ∈ τs, BC.Value.AllValidLifetimes Γ τ) :
    (activationCyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).AllValidLifetimes Γ := by
  unfold activationCyclicResLoan
  rw [reservedFutureView_allValid]
  exact ⟨h₀, activationFuture_live h₀ h, hA, hc, hf, hts⟩

theorem SharedSubtypeVT.reservedFutureView {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
    (h : SharedSubtypeVT D Δ Γ m v τ) :
    SharedSubtypeVT D Δ Γ m (v.reservedFutureView vis β) τ := by
  unfold Value.reservedFutureView
  split
  · exact .fakeMutLoanSkip rfl h
  · exact h

theorem Value.activationMutLoan_noHard
    (h₀ : BC.LftLive Γ β₀) (h : BC.LftLiveOpt Γ β) :
    (activationMutLoan vis ℓ β₀ β τ_f τs).NoHardPendingIn Γ := by
  unfold activationMutLoan reservedFutureView
  split
  · exact ⟨h₀, activationFuture_live h₀ h⟩
  · exact ⟨h₀, activationFuture_live h₀ h⟩

theorem SharedSubtypeVT.activationMutLoan {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    (hβ : BC.LftLe Γ (some β₀) β')
    (hm : τ ∈ τ_f :: τs) :
    SharedSubtypeVT D Δ Γ m (Value.activationMutLoan vis ℓ β₀ β τ_f τs) (.mutLoan β' τ) := by
  unfold Value.activationMutLoan
  exact (SharedSubtypeVT.mutLoan rfl hβ hm (BC.ExtSubtype.refl_ext _)).reservedFutureView

theorem SharedSubtypeVT.activationCyclicResLoan {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    (hβ : BC.LftLe Γ (some β₀) β')
    (hm : τ ∈ τ_f :: τs) :
    SharedSubtypeVT D Δ Γ m (Value.activationCyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c)
      (.mutLoan β' τ) := by
  unfold Value.activationCyclicResLoan
  exact (SharedSubtypeVT.cyclicResLoan rfl hβ hm (BC.ExtSubtype.refl_ext _)).reservedFutureView

end BorrowCheck.LLBCA

end
