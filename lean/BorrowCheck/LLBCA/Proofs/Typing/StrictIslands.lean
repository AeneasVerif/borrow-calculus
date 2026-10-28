module

public import BorrowCheck.LLBCA.Proofs.WellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
/-- Technical strictification support: record the permissive WF of a CRL's retained body,
    where strict-mode traversal stops at that retained current. -/
def Value.StrictIslands (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Value → Prop
  | .tuple vs => Values.StrictIslands D Δ Γ vs
  | .mutBorrow _ _ _ _ _ v | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v
  | .shrLoan _ _ _ v | .box v | .bot (some v) _
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .activatedResLoan _ _ _ _ _ v _
  | .activatedResBorrow _ _ _ _ v | .ghost v _ => v.StrictIslands D Δ Γ
  | .cyclicResLoan _ _ Α_c _ _ _ _ v => v.WellFormed D Δ Γ Α_c true
  | .adt _ _ _ _ _ vs _ => Values.StrictIslands D Δ Γ vs
  | .ifThenElse _ _ v _ _ => v.StrictIslands D Δ Γ
  -- the conditions (*) of a function pointer do not depend on its visible type
  | .fnPtr f τs _ _ => ∃ τ' τ'_0, (Value.fnPtr f τs τ' τ'_0).WellFormed D Δ Γ ∅ false
  | _ => True

def Values.StrictIslands (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : List Value → Prop
  | [] => True
  | v :: vs => v.StrictIslands D Δ Γ ∧ Values.StrictIslands D Δ Γ vs
end

theorem Values.StrictIslands.get {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs : List Value} (h : Values.StrictIslands D Δ Γ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].StrictIslands D Δ Γ := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem Values.StrictIslands.of_get {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs : List Value} (h : ∀ i (hi : i < vs.length), vs[i].StrictIslands D Δ Γ) :
    Values.StrictIslands D Δ Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩

theorem Value.WellFormed.strictIslands {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {v : Value} (hw : v.WellFormed D Δ Γ Α false) :
    v.StrictIslands D Δ Γ := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v Α with
  | h n ih =>
      cases v with
      | ifThenElse s b v τ_i_0 τ =>
          exact ih (sizeOf v) (by simp at hsize; omega) (v := v) hw.1 rfl
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow => trivial
      | fnPtr f τs τ_fn τ_fn_0 => exact ⟨τ_fn, τ_fn_0, hw⟩
      | mutBorrow ℓ α₀ α p₀ p c =>
          exact ih (sizeOf c) (by simp at hsize; omega) (v := c) hw.2.2.2.1 rfl
      | virtualMutLoan α₀ α c f ts =>
          exact ih (sizeOf c) (by simp at hsize; omega) (v := c) hw.1 rfl
      | fakeMutLoan α c | box c =>
          exact ih (sizeOf c) (by simp at hsize; omega) (v := c) hw rfl
      | shrLoan vis ℓ α c =>
          exact ih (sizeOf c) (by simp at hsize; omega) (v := c) hw.2 rfl
      | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
          exact ih (sizeOf c) (by simp at hsize; omega) (v := c) hw.2.2.2.1 rfl
      | activatedResLoan α p c β f l =>
          exact ih (sizeOf l) (by simp at hsize; omega) (v := l) hw.2.2.1 rfl
      | ghost l =>
          exact ih (sizeOf l) (by simp at hsize; omega) (v := l) hw rfl
      | activatedResBorrow α p β f b =>
          exact ih (sizeOf b) (by simp at hsize; omega) (v := b) hw.2.1 rfl
      | cyclicResLoan => exact hw.2.2.2.1
      | bot ov τ =>
          cases ov with
          | none => trivial
          | some c => exact ih (sizeOf c) (by simp at hsize; omega) (v := c) hw.2.2.1 rfl
      | tuple vs =>
          apply Values.StrictIslands.of_get
          intro i hi
          have hs := Value.getElem_size_lt vs i hi
          exact ih (sizeOf vs[i]) (by omega) (Values.WellFormed.get hw i hi) rfl
      | adt T tag cons αs ts vs =>
          apply Values.StrictIslands.of_get
          intro i hi
          have hs := Values.getElem_sizeOf_lt vs i hi
          exact ih (sizeOf vs[i]) (by simp at hsize; omega) (Values.WellFormed.get hw.2.1 i hi) rfl

end BorrowCheck.LLBCA

end
