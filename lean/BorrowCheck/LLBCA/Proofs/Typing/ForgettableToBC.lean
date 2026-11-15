module

public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Erase

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A forgettable BC mutable loan has a forgettable view: the view is below the
    loan by Subtype-MutableLoan-Same. Needed because `toBC`'s hidden-ML case
    erases the loan wrapper, leaving only that view in the BC image. -/
private theorem bcForgettable_mutLoan_inv {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool} {β : Option Lifetime}
    {τ : BC.Value}
    (h : BC.Forgettable D Δ Γ Α inside (.mutLoan β τ)) :
    BC.Forgettable D Δ Γ Α inside τ :=
  .subtype (.mutLoanSame rfl rfl (.refl rfl)) h

/-- No ADT value read in `v` carries a non-empty hidden list (proof-only). -/
def Value.NoHiddenLists (v : Value) : Prop :=
  ∀ (Pi : PathElems) (T : String) (n : Nat) (cons : Bool)
    (αs? : Option (List (Option Lifetime))) (τs : List BC.Value) (υs : List Value)
    (ηs : List Lifetime) (τ_h_0? : Option BC.Value),
    Read v Pi (.adt T n cons αs? τs υs ηs τ_h_0?) → ηs = []

/-- `Value.NoHiddenLists` passes to every value read below. -/
theorem Value.NoHiddenLists.read {v w : Value} {P : PathElems} (h : v.NoHiddenLists)
    (hr : Read v P w) : w.NoHiddenLists :=
  fun Pi T n cons αs? τs υs ηs τ_h_0? hw => h (P ++ Pi) T n cons αs? τs υs ηs τ_h_0? (hr.append hw)

/-- A value without hidden lists has `lists(v) = ∅`. -/
theorem Value.NoHiddenLists.hiddenLists_eq {v : Value} (h : v.NoHiddenLists) :
    v.hiddenLists = ∅ := by
  have hS : {η | ∃ (Pi : PathElems) (T : String) (n : Nat) (cons : Bool)
      (αs? : Option (List (Option Lifetime))) (τs : List BC.Value) (υs : List Value)
      (ηs : List Lifetime) (τ_h_0? : Option BC.Value),
      Read v Pi (.adt T n cons αs? τs υs ηs τ_h_0?) ∧ η ∈ ηs} = ∅ := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨Pi, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr, hη⟩
    rw [h Pi T n cons αs? τs υs ηs τ_h_0? hr] at hη
    exact List.not_mem_nil hη
  unfold Value.hiddenLists
  simp only [hS, Set.finite_empty, ↓reduceDIte, Set.Finite.toFinset_empty]

/-- For a consistent source, annotated forgettability implies BC-image
    forgettability. -/
theorem Forgettable.toBC {Δ : TyVarCtx}
    {Γ Γw : LftCtx} {Α Αwf : BC.LftSet}
    {inside allowDead : Bool} {v : Value}
    (hforget : Forgettable D Δ Γ Α inside v)
    (hwf : v.WellFormed D Δ Γw Αwf allowDead) :
    BC.Forgettable D Δ.toBC Γ Α inside v.toBC := by
  -- TODO(selfref): O6 / design G (#18): false as stated. With hidden lists, Forgettable-MutableBorrow / -ReservedLoan fold forgotten applications (hide-only kill-step) and assume `β^? ≤ η`; under design G their kill-step also reads the content through a ghost view and may bind fresh lifetimes `V`, and Forgettable-DeadMutableBorrow / -CyclicMutableBorrow / -IfThenElse / -ActivatedReservedLoan have no BC premise on their ghost types. The callers must move to an LLBCα-level round trip (report-proof-w3a-o7.md §3, F1; selfref-deadborrow-investigation.md §R3.1.3).
  sorry

/-- An LLBCα lifetime, read as a BC lifetime variable, is locally closed. -/
theorem lftVar_LC_ofOpt (a : Option Lifetime) (A : List Nat) :
    BC.LftVar.ClosedIn A (BC.LftVar.ofOpt a) := by
  cases a with
  | none => trivial
  | some _ => trivial

/-- An LLBCα lifetime, lifted monadically to a BC lifetime variable, is
    locally closed. -/
theorem lftVar_LC_bind (a : Option Lifetime) (A : List Nat) :
    BC.LftVar.ClosedIn A (do let x ← a; pure (BC.LftVar.free x)) := by
  cases a with
  | none => trivial
  | some _ => trivial

/-- A BC mutable loan of a latest future view that is forgettable outside an
    indirection has a dead lifetime and a forgettable view. -/
theorem bcForgettable_mutLoanLatest_inv {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value} (hD : D.WellFormed) (hf : τ_f.WellFormed D Δ)
    (hτs : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (h : BC.Forgettable D Δ Γ Α false
      (.mutLoan (α >>= fun a => pure (BC.LftVar.free a)) (latestFuture τ_f τs))) :
    BC.LftDead Γ α ∧ BC.Forgettable D Δ Γ Α false (latestFuture τ_f τs) := by
  have hh := h.forgetHead hD (BC.Value.WellFormed.mutLoan_iff.mpr
    ⟨latestFuture_bcWellFormed hf hτs, lftVar_LC_bind _ _⟩)
  simp only [BC.ForgetHead, BC.LftVar.toFree?_bind_free, Bool.false_eq_true, false_or] at hh
  exact ⟨hh.1, hh.2.1⟩

/-- `bcForgettable_mutLoanLatest_inv` at any position: the view is forgettable
    (Subtype-MutableLoan-Same) and the lifetime is dead outside an indirection. -/
theorem bcForgettable_mutLoanLatest_inside_inv {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool} {α : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value} (hD : D.WellFormed) (hf : τ_f.WellFormed D Δ)
    (hτs : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (h : BC.Forgettable D Δ Γ Α inside
      (.mutLoan (α >>= fun a => pure (BC.LftVar.free a)) (latestFuture τ_f τs))) :
    BC.Forgettable D Δ Γ Α inside (latestFuture τ_f τs) ∧
      (inside = true ∨ BC.LftDead Γ α) := by
  refine ⟨.subtype (.mutLoanSame rfl rfl (.refl rfl)) h, ?_⟩
  cases inside with
  | true => exact Or.inl rfl
  | false => exact Or.inr (bcForgettable_mutLoanLatest_inv hD hf hτs h).1

theorem Forgettable.of_toBC {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    {Γv : BC.LftCtx} (hval : v.AllValidLifetimes Γv)
    (hfree : v.ListsFree Γ.toLftCtx)
    (hto : v.toBC = τ)
    (hforget : BC.Forgettable D Δ.toBC Γ Α inside τ) :
    Forgettable D Δ Γ Α inside v := by
  exact transportForgettableBackward_of_listsFree hD hwf hval hfree hto hforget

/-- At `inside = true` the forgettability index is inert, so the value may be
    well formed at any index `Α'`. -/
theorem Forgettable.of_toBC_inside {Δ : TyVarCtx}
    {Γ : LftCtx} {Α Α' : BC.LftSet} {allowDead : Bool}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α' allowDead)
    {Γv : BC.LftCtx} (hval : v.AllValidLifetimes Γv)
    (hfree : v.ListsFree Γ.toLftCtx)
    (hto : v.toBC = τ)
    (hforget : BC.Forgettable D Δ.toBC Γ Α true τ) :
    Forgettable D Δ Γ Α true v :=
  (transportForgettableBackward_of_listsFree hD hwf hval hfree hto
    hforget.change_alpha_inside).change_alpha_inside


end BorrowCheck.LLBCA

end
