module

public import BorrowCheck.BC.Proofs.StructPathInv

@[expose] public section

namespace BorrowCheck.BC

/-! # Inverting a subtyping along loan-aware structural paths (proof lemma, round m30)

The loan-aware twin of `Ty.StructAt` / `SubtypeTF.structPath_inv`. A loan-aware structural path
(`Ty.StructAtL`) also crosses mutable and shared loans (their contents, step `.loan`). Along a
trans-free subtyping `σ ≤ τ`, a loan step may be present on both sides (Subtype-MutableLoan,
Subtype-SharedLoan), only on the source (…-Dead-Left, Subtype-SharedLoan-Subsumed) or only on the
target (Subtype-MutableLoan-Right / -RightForget, Subtype-SharedLoan-Right), so the two paths are
matched up to their loan steps (`PathElems.eraseLoans`). If both paths end at mutable borrows,
then either the two borrows are related (at some index), or a source node above the source
borrow is forgettable, the borrow being reached along the recursion of `Forgettable`
(`SubtypeTF.StructPathLInv`). No BC rule is changed. -/

/-- A path without its loan steps. -/
def PathElems.eraseLoans : PathElems → PathElems
  | [] => []
  | e :: P => match e with
    | .loan => PathElems.eraseLoans P
    | .deref => .deref :: PathElems.eraseLoans P
    | .field i => .field i :: PathElems.eraseLoans P

/-- `τ` reads `u` at the loan-aware structural path `P`: `Ty.StructAt` plus the contents of
    mutable and shared loans (proof-only). -/
inductive Ty.StructAtL : Ty → PathElems → Ty → Prop
  | nil {τ : Ty} : Ty.StructAtL τ [] τ
  | box {τ u : Ty} {P : PathElems} :
      Ty.StructAtL τ P u → Ty.StructAtL (.box τ) (.deref :: P) u
  | tuple {τs : List Ty} {i : Nat} {τ u : Ty} {P : PathElems} :
      τs[i]? = some τ → Ty.StructAtL τ P u → Ty.StructAtL (.tuple τs) (.field i :: P) u
  | cons {T : String} {n : Nat} {τs υs : List Ty} {k : Nat} {υ u : Ty} {P : PathElems} :
      υs[k]? = some υ → Ty.StructAtL υ P u →
      Ty.StructAtL (.cons T n τs υs) (.field k :: P) u
  | mutBorrow {α : Option LftVar} {τ_p τ_c u : Ty} {P : PathElems} :
      Ty.StructAtL τ_c P u → Ty.StructAtL (.mutBorrow α τ_p τ_c) (.deref :: P) u
  | mutLoan {α : Option LftVar} {τ u : Ty} {P : PathElems} :
      Ty.StructAtL τ P u → Ty.StructAtL (.mutLoan α τ) (.loan :: P) u
  | shrLoan {α : Option LftVar} {τ u : Ty} {P : PathElems} :
      Ty.StructAtL τ P u → Ty.StructAtL (.shrLoan α τ) (.loan :: P) u

/-- A structural path is loan-aware structural. -/
theorem Ty.StructAt.structAtL {u m : Ty} {P : PathElems} (h : Ty.StructAt u P m) :
    Ty.StructAtL u P m := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih => exact .tuple hget ih
  | cons hget _ ih => exact .cons hget ih
  | mutBorrow _ ih => exact .mutBorrow ih

/-- A structural path has no loan step. -/
theorem Ty.StructAt.eraseLoans {u m : Ty} {P : PathElems} (h : Ty.StructAt u P m) :
    P.eraseLoans = P := by
  induction h with
  | nil => rfl
  | box _ ih => simp only [PathElems.eraseLoans, ih]
  | tuple _ _ ih => simp only [PathElems.eraseLoans, ih]
  | cons _ _ ih => simp only [PathElems.eraseLoans, ih]
  | mutBorrow _ ih => simp only [PathElems.eraseLoans, ih]

/-- Well-formedness descends along loan-aware structural paths. -/
theorem Ty.StructAtL.wellFormed {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {u R m}, Ty.StructAtL u R m → u.WellFormed D Δ → m.WellFormed D Δ := by
  intro u R m h
  induction h with
  | nil => exact id
  | box _ ih => exact fun hw => ih (Ty.WellFormed.box_iff.mp hw)
  | tuple hget _ ih =>
      exact fun hw => ih (Ty.WellFormed.tuple_iff.mp hw _ (List.mem_of_getElem? hget))
  | cons hget _ ih =>
      exact fun hw => ih ((Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.mem_of_getElem? hget))
  | mutBorrow _ ih => exact fun hw => ih (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1
  | mutLoan _ ih => exact fun hw => ih (Ty.WellFormed.mutLoan_iff.mp hw).1
  | shrLoan _ ih => exact fun hw => ih (Ty.WellFormed.shrLoan_iff.mp hw).1

/-- A loan-aware structural path follows the recursion of `Forgettable`. -/
theorem Ty.StructAtL.forgetAt {u m : Ty} {P : PathElems} (h : Ty.StructAtL u P m) :
    Ty.ForgetAt u m := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih => exact .tuple (List.mem_of_getElem? hget) ih
  | cons hget _ ih => exact .cons (List.mem_of_getElem? hget) ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | mutLoan _ ih => exact .mutLoan ih
  | shrLoan _ ih => exact .shrLoan ih

/-- The head of a mutable-borrow type. -/
def Ty.MutBorrowHead : Ty → Prop
  | .mutBorrow .. => True
  | _ => False

/-- Two loan-aware structural paths of the same type with equal loan erasure, both ending at
    mutable borrows, read the same node. -/
theorem Ty.StructAtL.det_erase :
    ∀ {σ P u}, Ty.StructAtL σ P u → ∀ {P' t}, Ty.StructAtL σ P' t →
      P.eraseLoans = P'.eraseLoans → u.MutBorrowHead → t.MutBorrowHead → u = t := by
  intro σ P u h
  induction h with
  | nil =>
      intro P' t h' he hu ht
      cases h' with
      | nil => rfl
      | mutBorrow _ => simp [PathElems.eraseLoans] at he
      | box _ => simp [Ty.MutBorrowHead] at hu
      | tuple _ _ => simp [Ty.MutBorrowHead] at hu
      | cons _ _ => simp [Ty.MutBorrowHead] at hu
      | mutLoan _ => simp [Ty.MutBorrowHead] at hu
      | shrLoan _ => simp [Ty.MutBorrowHead] at hu
  | box _ ih =>
      intro P' t h' he hu ht
      cases h' with
      | nil => simp [Ty.MutBorrowHead] at ht
      | box h'' => exact ih h'' (by simpa [PathElems.eraseLoans] using he) hu ht
  | mutBorrow _ ih =>
      intro P' t h' he hu ht
      cases h' with
      | nil => simp [PathElems.eraseLoans] at he
      | mutBorrow h'' => exact ih h'' (by simpa [PathElems.eraseLoans] using he) hu ht
  | mutLoan _ ih =>
      intro P' t h' he hu ht
      cases h' with
      | nil => simp [Ty.MutBorrowHead] at ht
      | mutLoan h'' => exact ih h'' (by simpa [PathElems.eraseLoans] using he) hu ht
  | shrLoan _ ih =>
      intro P' t h' he hu ht
      cases h' with
      | nil => simp [Ty.MutBorrowHead] at ht
      | shrLoan h'' => exact ih h'' (by simpa [PathElems.eraseLoans] using he) hu ht
  | tuple hget _ ih =>
      intro P' t h' he hu ht
      cases h' with
      | nil => simp [Ty.MutBorrowHead] at ht
      | tuple hget' h'' =>
          simp only [PathElems.eraseLoans, List.cons.injEq, PathElem.field.injEq] at he
          obtain ⟨rfl, he⟩ := he
          rw [hget] at hget'
          cases hget'
          exact ih h'' he hu ht
  | cons hget _ ih =>
      intro P' t h' he hu ht
      cases h' with
      | nil => simp [Ty.MutBorrowHead] at ht
      | cons hget' h'' =>
          simp only [PathElems.eraseLoans, List.cons.injEq, PathElem.field.injEq] at he
          obtain ⟨rfl, he⟩ := he
          rw [hget] at hget'
          cases hget'
          exact ih h'' he hu ht

/-- The outcome of `SubtypeTF.structPathL_inv`: the two nodes are related at some index, or the
    source node is reached, along the recursion of `Forgettable`, from a well-formed forgettable
    type. -/
def SubtypeTF.StructPathLInv (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (u t : Ty) : Prop :=
  (∃ Α : LftSet, SubtypeTF D Δ Γ Α u t) ∨
  ∃ (Α : LftSet) (inside : Bool) (σ₁ : Ty),
    Forgettable D Δ Γ Α inside σ₁ ∧ σ₁.WellFormed D Δ ∧ Ty.ForgetAt σ₁ u

set_option maxRecDepth 8000 in
/-- **Inversion along loan-aware structural paths** (m30): if `σ ≤ τ` (trans-free) and loan-aware
    structural paths of `σ` and `τ` with equal loan erasure end at mutable borrows, these are
    related at some index, or the source borrow is covered by a forgettable source node above
    it (Subtype-Bot, Subtype-MutableBorrow-Dead-Right, Subtype-MutableLoan-RightForget). -/
theorem SubtypeTF.structPathL_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (P P' : PathElems) {σ τ : Ty} {Α : LftSet} {a b : Option LftVar} {p c X Y : Ty}
    (hσ : Ty.StructAtL σ P (.mutBorrow a p c)) (hτ : Ty.StructAtL τ P' (.mutBorrow b X Y))
    (he : P.eraseLoans = P'.eraseLoans) (hwf : σ.WellFormed D Δ)
    (h : SubtypeTF D Δ Γ Α σ τ) :
    SubtypeTF.StructPathLInv D Δ Γ (.mutBorrow a p c) (.mutBorrow b X Y) := by
  have h₀ := h
  cases h with
  | refl e =>
      subst e
      exact .inl ⟨Α, by rw [hσ.det_erase hτ he trivial trivial]; exact .refl rfl⟩
  | mutBorrowDeadRight _ _ hf _ _ => exact .inr ⟨Α, false, σ, hf, hwf, hσ.forgetAt⟩
  | bot e0 _ hf _ _ =>
      subst e0
      exact .inr ⟨Α, false, _, hf, hwf, hσ.forgetAt⟩
  | mutLoanRightForget e0 _ _ hf =>
      subst e0
      exact .inr ⟨Α, true, _, hf, hwf, hσ.forgetAt⟩
  | mutLoanRight e0 e1 hc =>
      subst e0 e1
      cases hτ with
      | mutLoan hτ' =>
          exact SubtypeTF.structPathL_inv P _ hσ hτ' (by simpa [PathElems.eraseLoans] using he)
            hwf hc
  | shrLoanRight e0 e1 hc =>
      subst e0 e1
      cases hτ with
      | shrLoan hτ' =>
          exact SubtypeTF.structPathL_inv P _ hσ hτ' (by simpa [PathElems.eraseLoans] using he)
            hwf hc
  | mutLoanDeadLeft e0 e1 _ hc =>
      subst e0 e1
      cases hσ with
      | mutLoan hσ' =>
          exact SubtypeTF.structPathL_inv _ P' hσ' hτ (by simpa [PathElems.eraseLoans] using he)
            (Ty.WellFormed.mutLoan_iff.mp hwf).1 hc
  | shrLoanDeadLeft e0 e1 _ hc =>
      subst e0 e1
      cases hσ with
      | shrLoan hσ' =>
          exact SubtypeTF.structPathL_inv _ P' hσ' hτ (by simpa [PathElems.eraseLoans] using he)
            (Ty.WellFormed.shrLoan_iff.mp hwf).1 hc
  | shrLoanSubsumed e0 e1 _ _ hc =>
      subst e0 e1
      cases hσ with
      | shrLoan hσ' =>
          exact SubtypeTF.structPathL_inv _ P' hσ' hτ (by simpa [PathElems.eraseLoans] using he)
            (Ty.WellFormed.shrLoan_iff.mp hwf).1 hc
  | mutLoan e0 e1 _ hc =>
      subst e0 e1
      cases hσ with
      | mutLoan hσ' =>
          cases hτ with
          | mutLoan hτ' =>
              exact SubtypeTF.structPathL_inv _ _ hσ' hτ'
                (by simpa [PathElems.eraseLoans] using he) (Ty.WellFormed.mutLoan_iff.mp hwf).1 hc
  | shrLoan e0 e1 _ hc =>
      subst e0 e1
      cases hσ with
      | shrLoan hσ' =>
          cases hτ with
          | shrLoan hτ' =>
              exact SubtypeTF.structPathL_inv _ _ hσ' hτ'
                (by simpa [PathElems.eraseLoans] using he) (Ty.WellFormed.shrLoan_iff.mp hwf).1 hc
  | box e0 e1 hc =>
      subst e0 e1
      cases hσ with
      | box hσ' =>
          cases hτ with
          | box hτ' =>
              exact SubtypeTF.structPathL_inv _ _ hσ' hτ'
                (by simpa [PathElems.eraseLoans] using he) (Ty.WellFormed.box_iff.mp hwf) hc
  | mutBorrow e0 e1 _ _ hc _ =>
      subst e0 e1
      cases hσ with
      | nil =>
          cases hτ with
          | nil => exact .inl ⟨Α, h₀⟩
          | mutBorrow _ => simp [PathElems.eraseLoans] at he
      | mutBorrow hσ' =>
          cases hτ with
          | nil => simp [PathElems.eraseLoans] at he
          | mutBorrow hτ' =>
              exact SubtypeTF.structPathL_inv _ _ hσ' hτ'
                (by simpa [PathElems.eraseLoans] using he)
                (Ty.WellFormed.mutBorrow_iff.mp hwf).2.2.1 hc
  | tuple e0 e1 hlen hall =>
      subst e0 e1
      cases hσ with
      | tuple hget hσ' =>
          cases hτ with
          | tuple hget' hτ' =>
              simp only [PathElems.eraseLoans, List.cons.injEq, PathElem.field.injEq] at he
              obtain ⟨rfl, he⟩ := he
              obtain ⟨hi, e₀⟩ := List.getElem?_eq_some_iff.mp hget
              obtain ⟨hi₁, e₁⟩ := List.getElem?_eq_some_iff.mp hget'
              have hc := hall _ hi
              rw [e₀] at hc
              rw [e₁] at hc
              exact SubtypeTF.structPathL_inv _ _ hσ' hτ' he
                (Ty.WellFormed.tuple_iff.mp hwf _ (List.mem_of_getElem? hget)) hc
  | cons e0 e1 _ _ hlen hall _ =>
      subst e0 e1
      cases hσ with
      | cons hget hσ' =>
          cases hτ with
          | cons hget' hτ' =>
              simp only [PathElems.eraseLoans, List.cons.injEq, PathElem.field.injEq] at he
              obtain ⟨rfl, he⟩ := he
              obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
              obtain ⟨hi₁, e₁⟩ := List.getElem?_eq_some_iff.mp hget'
              have hc := hall _ hk
              rw [e₀] at hc
              rw [e₁] at hc
              exact SubtypeTF.structPathL_inv _ _ hσ' hτ' he
                ((Ty.WellFormed.cons_iff.mp hwf).2.2 _ (List.mem_of_getElem? hget)) hc
  | resLoanRight e1 =>
      subst e1
      cases hτ
  | resBorrowRight e1 =>
      subst e1
      cases hτ
  | shrBorrowDeadRight e1 =>
      subst e1
      cases hτ
  | consAdt _ _ e1 =>
      subst e1
      cases hτ
  | consVariants _ e1 | adtVariants _ e1 =>
      subst e1
      cases hτ
  | _ =>
      subst_vars
      cases hσ
termination_by P.length + P'.length

end BorrowCheck.BC

end
