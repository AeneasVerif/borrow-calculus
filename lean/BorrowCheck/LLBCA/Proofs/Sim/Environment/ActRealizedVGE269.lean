module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGE123
public import BorrowCheck.LLBCA.Proofs.Typing.ActRealizedDefs269

/-!
# `act_realized` across the value-level guided erasure (round m269A)

`reports/bc3-wA-m269.md`. The rewrite of a folded field by the unfold-erase realization
(`Env.FoldFieldRewrite` produced in `HidingShapesUE126Step.lean`) writes a value related to the
old one by `Value.VGE_m123D`. That relation moves stored types only by a snapshot erasure
(`BC.SnapErasure`), which drops shared-loan layers and keeps every mutable-loan layer: the walks of
the erased type are the walks of the original one, with the same kills. Hence the guided erasure
keeps `act_realized` (`Value.VGE_m123D.actRealized0_m269A`), the clause of the step relation.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- **A snapshot erasure keeps the walks and their kills.** -/
theorem _root_.BorrowCheck.BC.SnapErasure.rwalk_m269A {D : BC.DeclCtx} {Γ : BC.LftCtx} {F : BC.LftSet}
    {τ τ' : BC.Ty} (h : BC.SnapErasure D Γ F τ τ') :
    ∀ π K, RWalk_m257I τ π K → RWalk_m257I τ' π K := by
  induction h with
  | refl => exact fun _ _ hw => hw
  | @tuple F xs xs' hlen _ ih =>
      intro π K hw
      cases hw with
      | nil => exact .nil
      | @tuple _ k τ _ _ hk hw =>
          obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hk
          exact .tuple (List.getElem?_eq_getElem (by omega)) (ih k hk' _ _ hw)
  | mutBorrow _ ih =>
      intro π K hw
      cases hw with
      | nil => exact .nil
      | mutBorrow hw => exact .mutBorrow (ih _ _ hw)
  | mutLoan _ ih =>
      intro π K hw
      cases hw with
      | nil => exact .nil
      | mutLoan he hw => exact .mutLoan he (ih _ _ hw)
  | shrLoanKeep _ ih =>
      intro π K hw
      cases hw with
      | nil => exact .nil
      | shrLoan hw => exact .shrLoan (ih _ _ hw)
  | shrLoanDrop _ _ ih =>
      intro π K hw
      cases hw with
      | nil => exact .nil
      | shrLoan hw => exact ih _ _ hw
  | resBorrow _ ih =>
      intro π K hw
      cases hw with
      | nil => exact .nil
      | resBorrow hw => exact .resBorrow (ih _ _ hw)
  | resLoan _ _ ihc ihf =>
      intro π K hw
      cases hw with
      | nil => exact .nil
      | resFut he hw => exact .resFut he (ihf _ _ hw)
      | resCur hw => exact .resCur (ihc _ _ hw)
  | box _ ih =>
      intro π K hw
      cases hw with
      | nil => exact .nil
      | box hw => exact .box (ih _ _ hw)
  | unfold =>
      intro π K hw
      cases hw with
      | nil => exact .nil
  | @cons F T n τs υs υs' hlen _ ih =>
      intro π K hw
      cases hw with
      | nil => exact .nil
      | @cons _ _ _ _ k υ _ _ hk hw =>
          obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hk
          exact .cons (List.getElem?_eq_getElem (by omega)) (ih k hk' _ _ hw)
  | ifThenElse _ _ ih₀ ih₁ =>
      intro π K hw
      cases hw with
      | nil => exact .nil
      | @ite _ b _ _ _ _ hw =>
          cases b with
          | true => exact .ite (ih₀ _ _ hw)
          | false => exact .ite (ih₁ _ _ hw)

/-- A type erasure keeps the kills. -/
theorem TyErase_m123D.tyRef0_m269A {D : BC.DeclCtx} {Γ : BC.LftCtx} {τ τ' : BC.Ty}
    (h : TyErase_m123D D Γ τ τ') : TyRef0_m257I τ τ' :=
  let ⟨_, hs⟩ := h
  TyRef0_m257I.of_walks_m269A hs.rwalk_m269A

/-- The children of a node: a child map from the old node's children. -/
private theorem childMap_m269A {v v' : Value} (h : v.ActRealized0_m257I)
    (hc : ∀ e c', v'.childAt e = some c' →
      ∃ c, v.childAt e = some c ∧ (c.ActRealized0_m257I → c'.ActRealized0_m257I)) :
    ∀ e c', v'.childAt e = some c' → c'.ActRealized0_m257I := fun e c' h' =>
  let ⟨c, hc₀, hf⟩ := hc e c' h'
  hf (h.of_read_m269A (Read.cons_iff.mpr ⟨c, hc₀, .base rfl rfl⟩))

/-- **The guided erasure keeps `act_realized`.** -/
theorem Value.VGE_m123D.actRealized0_m269A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {A : BC.LftSet} {v v' : Value} (hv : Value.VGE_m123D D Δ Γ A v v') :
    v.ActRealized0_m257I → v'.ActRealized0_m257I := by
  induction hv with
  | refl => exact id
  | hide _ _ ih =>
      intro h
      refine .intro_m269A (childMap_m269A h fun e c' hc => ?_) (fun _ _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h)
      cases e with
      | loan => exact ⟨_, rfl, (Option.some.inj hc) ▸ ih⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | shrLoan _ _ ih =>
      intro h
      refine .intro_m269A (childMap_m269A h fun e c' hc => ?_) (fun _ _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h)
      cases e with
      | loan => exact ⟨_, rfl, (Option.some.inj hc) ▸ ih⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | box _ ih =>
      intro h
      refine .intro_m269A (childMap_m269A h fun e c' hc => ?_) (fun _ _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h)
      cases e with
      | deref => exact ⟨_, rfl, (Option.some.inj hc) ▸ ih⟩
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | fakeMutLoan _ ih =>
      intro h
      refine .intro_m269A (childMap_m269A h fun e c' hc => ?_) (fun _ _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h)
      cases e with
      | loan => exact ⟨_, rfl, (Option.some.inj hc) ▸ ih⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @tuple _ vs vs' hlen _ ih =>
      intro h
      refine .intro_m269A (childMap_m269A h fun e c' hc => ?_) (fun _ _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h)
      cases e with
      | field i =>
          simp only [Value.childAt] at hc ⊢
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact ⟨vs[i], List.getElem?_eq_getElem (by omega), ih i (by omega)⟩
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | mutBorrow _ ih =>
      intro h
      refine .intro_m269A (childMap_m269A h fun e c' hc => ?_) (fun _ _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h)
      cases e with
      | deref => exact ⟨_, rfl, (Option.some.inj hc) ▸ ih⟩
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | mutLoan | cyclicMutLoan | virtualMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | resBorrow | cyclicResBorrow | cyclicResLoan =>
      intro h
      exact h.of_sameChildren_m269A
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
  | @deadMutBorrow _ _ _ _ _ _ _ v? _ _ =>
      intro h
      cases v? with
      | none =>
          exact h.of_sameChildren_m269A
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
      | some x =>
          exact Value.ActRealized0_m257I.deadMutBorrow_m269A _ _ _ _ _
            (h.of_read_m269A (P := [.bot]) (Read.cons_iff.mpr ⟨x, rfl, .base rfl rfl⟩))
  | activatedResBorrow hτ _ _ =>
      intro h
      refine .intro_m269A (childMap_m269A h fun e c' hc => ?_) (fun _ _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ h => ?_)
      · cases e with
        | loan => exact ⟨_, rfl, (Option.some.inj hc) ▸ id⟩
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      · injection h with h₁ h₂ h₃ h₄ h₅
        subst h₂ h₃ h₄ h₅
        exact h.arbOk_m269A.retarget_m269A hτ.tyRef0_m269A
  | resLoan _ _ _ _ _ _ _ ih =>
      intro h
      refine .intro_m269A (childMap_m269A h fun e c' hc => ?_) (fun _ _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h)
      cases e with
      | loan => exact ⟨_, rfl, (Option.some.inj hc) ▸ ih⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResLoan _ hτf _ _ _ =>
      intro h
      refine .intro_m269A (childMap_m269A h fun e c' hc => ?_) (fun _ _ _ _ _ _ h => ?_)
        (fun _ _ _ _ _ h => by cases h)
      · cases e with
        | loan => exact ⟨_, rfl, (Option.some.inj hc) ▸ id⟩
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      · injection h with h₁ h₂ h₃ h₄ h₅ h₆
        subst h₄ h₅ h₆
        exact h.arlOk_m269A.retarget_m269A hτf.tyRef0_m269A
  | ifThenElse _ _ _ ih =>
      intro h
      refine .intro_m269A (childMap_m269A h fun e c' hc => ?_) (fun _ _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h)
      cases e with
      | ifThenElse => exact ⟨_, rfl, (Option.some.inj hc) ▸ ih⟩
      | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc
  | @cons _ _ _ _ vs vs' _ _ hlen _ ih =>
      intro h
      refine .intro_m269A (childMap_m269A h fun e c' hc => ?_) (fun _ _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h)
      cases e with
      | field i =>
          simp only [Value.childAt] at hc ⊢
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact ⟨vs[i], List.getElem?_eq_getElem (by omega), ih i (by omega)⟩
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | @unfold _ _ _ _ _ vs vs' _ _ hlen _ _ _ ih =>
      intro h
      refine .intro_m269A (childMap_m269A h fun e c' hc => ?_) (fun _ _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h)
      cases e with
      | field i =>
          simp only [Value.childAt] at hc ⊢
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact ⟨vs[i], List.getElem?_eq_getElem (by omega), ih i (by omega)⟩
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

end BorrowCheck.LLBCA

end
