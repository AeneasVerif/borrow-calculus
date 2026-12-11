module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitBase

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # `phi_fold_exists`: structural form and LLBCα subtyping (proof layer)

`reports/bc3-hcs-design-v17.md` R27.8.1 (`phi_fold_exists`: "Subtype-Adt … keep `η⃗` and do not turn
`φ` on"); `reports/bc3-w2-ki-reorg.md`. Proof-only.

`Value.PhiOk` is the structural form of `Value.PhiFoldExists` (every `φ`-fold of the value, at any
depth, hides a lifetime); the two agree (`Value.PhiOk.phiFoldExists`, `Value.PhiFoldExists.phiOk`).
Subtype-Adt keeps `η⃗` and sets `φ' = φ && !cons'`, so LLBCα subtyping keeps the structural form
(`Subtype.phiOk`), hence `phi_fold_exists` across a retargeting. -/

mutual
/-- Every `φ`-fold of the value hides a lifetime (structural form of `Value.PhiFoldExists`). -/
def Value.PhiOk : Value → Prop
  | .lit _ _ => True
  | .var _ v => v.PhiOk
  | .tuple vs => Values.PhiOk vs
  | .mutLoan .. => True
  | .mutBorrow _ _ _ _ _ v => v.PhiOk
  | .pinnedMutBorrow _ _ _ _ _ _ v => v.PhiOk
  | .deadMutBorrow _ _ _ _ _ none => True
  | .deadMutBorrow _ _ _ _ _ (some v) => v.PhiOk
  | .cyclicMutLoan .. => True
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => v.PhiOk
  | .virtualMutLoan _ _ v _ _ => v.PhiOk
  | .fakeMutLoan _ v => v.PhiOk
  | .shrLoan _ _ _ v => v.PhiOk
  | .shrBorrow .. => True
  | .deadShrBorrow _ _ _ none => True
  | .deadShrBorrow _ _ _ (some v) => v.PhiOk
  | .resBorrow .. => True
  | .activatedResBorrow _ _ _ _ v => v.PhiOk
  | .cyclicResBorrow .. => True
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => v.PhiOk
  | .activatedResLoan _ _ _ _ _ v => v.PhiOk
  | .cyclicResLoan _ _ _ _ _ _ _ v => v.PhiOk
  | .box v => v.PhiOk
  | .adt _ _ _ _ _ vs ηs _ φ => (φ = true → ηs ≠ []) ∧ Values.PhiOk vs
  | .variants _ _ _ vs _ => Values.PhiOk vs
  | .bot none _ => True
  | .bot (some v) _ => v.PhiOk
  | .fnPtr .. => True
  | .ifThenElse _ _ v _ _ => v.PhiOk

/-- `Value.PhiOk` of every value of a list. -/
def Values.PhiOk : List Value → Prop
  | [] => True
  | v :: vs => v.PhiOk ∧ Values.PhiOk vs
end

theorem Values.PhiOk.get {vs : List Value} (h : Values.PhiOk vs) :
    ∀ k (hk : k < vs.length), vs[k].PhiOk := by
  induction vs with
  | nil => intro k hk; simp at hk
  | cons v vs ih =>
      intro k hk
      cases k with
      | zero => exact h.1
      | succ k => exact ih h.2 k (by simpa using hk)

theorem Values.PhiOk.of_get :
    ∀ {vs : List Value}, (∀ k (hk : k < vs.length), vs[k].PhiOk) → Values.PhiOk vs
  | [], _ => trivial
  | _ :: _, h => ⟨h 0 (by simp), Values.PhiOk.of_get fun k hk => h (k + 1) (by simpa using hk)⟩

/-- A read keeps the structural form. -/
theorem Read.phiOk {w r : Value} {P : PathElems} (h : Read w P r) : w.PhiOk → r.PhiOk := by
  induction h with
  | base _ hv => subst hv; exact id
  | var hv hp _ ih | derefBox hv hp _ ih | derefMutBorrow hv hp _ ih | pinnedMutBorrow hv hp _ ih
  | cyclicMutBorrow hv hp _ ih | virtualMutLoan hv hp _ ih | fakeMutLoan hv hp _ ih
  | shrLoan hv hp _ ih | activatedResBorrow hv hp _ ih | resLoan hv hp _ ih
  | activatedResLoan hv hp _ ih | cyclicResLoan hv hp _ ih | ifThenElse hv hp _ ih
  | bot hv hp _ ih | deadMutBorrow hv hp _ ih | deadShrBorrow hv hp _ ih =>
      subst hv hp
      exact ih
  | fieldTuple hv hl hp _ ih =>
      subst hv hp
      intro ha
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact ih (hget ▸ Values.PhiOk.get ha _ hi)
  | fieldAdt hv hl hp _ ih =>
      subst hv hp
      rintro ⟨-, ha⟩
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact ih (hget ▸ Values.PhiOk.get ha _ hi)
  | fieldVariants hv hl hp _ ih =>
      subst hv hp
      intro ha
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact ih (hget ▸ Values.PhiOk.get ha _ hi)

/-- The structural form gives `Value.PhiFoldExists`. -/
theorem Value.PhiOk.phiFoldExists {v : Value} (h : v.PhiOk) : v.PhiFoldExists :=
  fun _ _ _ _ _ _ _ _ _ hr => (hr.phiOk h).1 rfl

mutual
/-- `Value.PhiFoldExists` gives the structural form. -/
theorem Value.PhiFoldExists.phiOk : ∀ {v : Value}, v.PhiFoldExists → v.PhiOk
  | .lit _ _, _ => trivial
  | .var _ v, h => Value.PhiFoldExists.phiOk (v := v) (h.read (.var rfl rfl (.base rfl rfl)))
  | .tuple vs, h => Values.PhiFoldExists.phiOk (vs := vs) fun k hk =>
      h.read (.fieldTuple rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))
  | .mutLoan .., _ => trivial
  | .mutBorrow _ _ _ _ _ v, h =>
      Value.PhiFoldExists.phiOk (v := v) (h.read (.derefMutBorrow rfl rfl (.base rfl rfl)))
  | .pinnedMutBorrow _ _ _ _ _ _ v, h =>
      Value.PhiFoldExists.phiOk (v := v) (h.read (.pinnedMutBorrow rfl rfl (.base rfl rfl)))
  | .deadMutBorrow _ _ _ _ _ none, _ => trivial
  | .deadMutBorrow _ _ _ _ _ (some v), h =>
      Value.PhiFoldExists.phiOk (v := v) (h.read (.deadMutBorrow rfl rfl (.base rfl rfl)))
  | .cyclicMutLoan .., _ => trivial
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, h =>
      Value.PhiFoldExists.phiOk (v := v) (h.read (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
  | .virtualMutLoan _ _ v _ _, h =>
      Value.PhiFoldExists.phiOk (v := v) (h.read (.virtualMutLoan rfl rfl (.base rfl rfl)))
  | .fakeMutLoan _ v, h =>
      Value.PhiFoldExists.phiOk (v := v) (h.read (.fakeMutLoan rfl rfl (.base rfl rfl)))
  | .shrLoan _ _ _ v, h =>
      Value.PhiFoldExists.phiOk (v := v) (h.read (.shrLoan rfl rfl (.base rfl rfl)))
  | .shrBorrow .., _ => trivial
  | .deadShrBorrow _ _ _ none, _ => trivial
  | .deadShrBorrow _ _ _ (some v), h =>
      Value.PhiFoldExists.phiOk (v := v) (h.read (.deadShrBorrow rfl rfl (.base rfl rfl)))
  | .resBorrow .., _ => trivial
  | .activatedResBorrow _ _ _ _ v, h =>
      Value.PhiFoldExists.phiOk (v := v) (h.read (.activatedResBorrow rfl rfl (.base rfl rfl)))
  | .cyclicResBorrow .., _ => trivial
  | .resLoan _ _ _ _ _ v _ _ _ _ _, h =>
      Value.PhiFoldExists.phiOk (v := v) (h.read (.resLoan rfl rfl (.base rfl rfl)))
  | .activatedResLoan _ _ _ _ _ v, h =>
      Value.PhiFoldExists.phiOk (v := v) (h.read (.activatedResLoan rfl rfl (.base rfl rfl)))
  | .cyclicResLoan _ _ _ _ _ _ _ v, h =>
      Value.PhiFoldExists.phiOk (v := v) (h.read (.cyclicResLoan rfl rfl (.base rfl rfl)))
  | .box v, h => Value.PhiFoldExists.phiOk (v := v) (h.read (.derefBox rfl rfl (.base rfl rfl)))
  | .adt _ _ _ _ _ vs _ _ φ, h =>
      ⟨fun hφ => by
        subst hφ
        exact h [] _ _ _ _ _ _ _ _ (.base rfl rfl),
        Values.PhiFoldExists.phiOk (vs := vs) fun k hk =>
          h.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))⟩
  | .bot none _, _ => trivial
  | .bot (some v) _, h => Value.PhiFoldExists.phiOk (v := v) (h.read (.bot rfl rfl (.base rfl rfl)))
  | .fnPtr .., _ => trivial
  | .ifThenElse _ _ v _ _, h =>
      Value.PhiFoldExists.phiOk (v := v) (h.read (.ifThenElse rfl rfl (.base rfl rfl)))
  | .variants _ _ _ vs _, h => Values.PhiFoldExists.phiOk (vs := vs) fun k hk =>
      h.read (.fieldVariants rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))

/-- `Values.PhiOk` from `Value.PhiFoldExists` of every element. -/
theorem Values.PhiFoldExists.phiOk :
    ∀ {vs : List Value}, (∀ k (hk : k < vs.length), vs[k].PhiFoldExists) → Values.PhiOk vs
  | [], _ => trivial
  | v :: vs, h =>
      ⟨Value.PhiFoldExists.phiOk (v := v) (h 0 (by simp)),
        Values.PhiFoldExists.phiOk (vs := vs) fun k hk => h (k + 1) (by simpa using hk)⟩
end

/-- **LLBCα subtyping keeps the structural form**: Subtype-Adt keeps `η⃗` and sets
    `φ' = φ && !cons'`; the other rules keep or drop subvalues. -/
theorem Subtype.phiOk {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {v v' : Value} (hs : Subtype D Δ Γ Α Λ v v') :
    v.PhiOk → v'.PhiOk := by
  apply Subtype.rec (t := hs)
    (motive := fun _ _ v v' _ => v.PhiOk → v'.PhiOk)
  case refl => intros; subst_vars; assumption
  case transRule =>
    intro _ _ _ _ _ _ _ ih₀ ih₁ h
    exact ih₁ (ih₀ h)
  case literalValue | mutLoan | cyclicMutLoan | shrBorrow
  | resBorrow | cyclicResBorrow | fnPtr | botBotEmpty | symbolicElim | symbolicSubtype =>
    intros
    subst_vars
    trivial
  case deadMutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ov hs ht _ _ _ h
    subst hs ht
    cases ov with
    | none => trivial
    | some w => exact h
  case deadShrBorrow =>
    intro _ _ _ _ _ _ _ _ _ ov hs ht _ _ h
    subst hs ht
    cases ov with
    | none => trivial
    | some w => exact h
  case bot | botBotValue | deadMutBorrowValue | deadShrBorrowValue | mutBorrowDeadRight
  | shrBorrowDeadRight =>
    intros
    subst_vars
    rename_i ih h
    exact ih h
  case cyclicMutBorrow | pinnedMutBorrow | cyclicResLoan | activatedResBorrowRight
  | activatedResLoanRight =>
    intros
    subst_vars
    assumption
  case virtualMutLoanRight | virtualMutLoan | mutBorrow | resLoan | fakeMutLoan | shrLoan
  | activatedResBorrow | activatedResLoan | box | ifThenElse | fakeMutLoanDeadLeft
  | shrLoanDeadLeft | activatedResBorrowLeft | activatedResLoanLeft | fakeMutLoanRight =>
    intros
    subst_vars
    rename_i ih h
    exact ih h
  case shrLoanRight =>
    intro _ _ v v' _ _ _ _ _ hv hv' _ _ _ _ ih h
    subst hv hv'
    exact ih h
  case virtualMutLoanDeadLeft =>
    intro _ _ v v' v_inner _ _ τ_f τ_s vl hv _ hlen h0 hlast _ _ ih h
    subst hv
    have hall : ∀ i (hi : i < vl.length), v_inner.PhiOk → vl[i].PhiOk := by
      intro i hi
      induction i with
      | zero => exact h0 ▸ id
      | succ i ihi => exact fun h => (ih i (by simp at hlen ⊢; omega)) (ihi (by omega) h)
    have hl := hall (τ_f :: τ_s).length (by simp at hlen ⊢; omega)
    rw [hlast] at hl
    exact hl h
  case tuple =>
    intro _ _ v v' vs vs' hv hv' hlen _ ih h
    subst hv hv'
    exact Values.PhiOk.of_get fun k hk =>
      (ih k (by omega)) (Values.PhiOk.get h k (by omega))
  case variants =>
    intro _ _ v v' _ _ _ _ _ vs vs' _ _ _ hv hv' _ _ _ _ _ _ _ _ _ _ _ _ _ hlen _ ih h
    subst hv hv'
    exact Values.PhiOk.of_get fun k hk => (ih k (by omega)) (Values.PhiOk.get h k (by omega))
  case consVariants =>
    intro _ _ v v' _ _ _ _ vs vs' _ hv hv' _ _ _ _ hlen _ ih h
    subst hv hv'
    exact Values.PhiOk.of_get fun k hk => (ih k (by omega)) (Values.PhiOk.get h.2 k (by omega))
  case variantsCons =>
    intro _ _ v v' _ _ _ _ vs vs' _ hv hv' _ _ _ hlen _ ih h
    subst hv hv'
    exact ⟨fun hφ => absurd hφ (by simp), Values.PhiOk.of_get fun k hk =>
      (ih k (by omega)) (Values.PhiOk.get h k (by omega))⟩
  case variantsAdt =>
    intro _ _ v v' _ _ _ _ _ _ _ vs vs' _ hv hv' _ _ hlen _ _ _ _ _ _ _ ih h
    subst hv hv'
    exact ⟨fun hφ => absurd hφ (by simp), Values.PhiOk.of_get fun k hk =>
      (ih k (by omega)) (Values.PhiOk.get h k (by omega))⟩
  case adt =>
    intro _ _ v v' _ _ _ cons' _ _ _ _ vs vs' _ _ _ _ _ hv hv' _ _ _ _ _ _ hφ _ _ hlen _ _ ih h
    subst hv hv'
    refine ⟨fun hφ' => ?_, Values.PhiOk.of_get fun k hk =>
      (ih k (by omega)) (Values.PhiOk.get h.2 k (by omega))⟩
    rw [hφ] at hφ'
    simp only [Bool.and_eq_true] at hφ'
    exact h.1 hφ'.1

end BorrowCheck.LLBCA

end
