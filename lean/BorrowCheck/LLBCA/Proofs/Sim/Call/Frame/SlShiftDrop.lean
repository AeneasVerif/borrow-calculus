module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDSame
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DropHidden

@[expose] public section

/-! # The dead-hidden cleanup as a sequence of shared-loan removals (proof layer)

Round 38 (`reports/bc3-w1-r38.md`). `Value.dropDeadHidden` removes shared loan nodes, one at a
time: `v` reaches `v.dropDeadHidden` by removals of single shared loan nodes
(`Value.SlRemoveTuD`, the converse of an insertion of `SlShiftKit.lean`),
`Value.dropDeadHidden_chain_tuD`. -/

namespace BorrowCheck.LLBCA

/-- Proof-only: `small` is `big` with one shared loan node removed (put back: `big` is `small`
    with the node inserted at `W` above the node `m` there). -/
def Value.SlRemoveTuD (big small : Value) : Prop :=
  ∃ (W : PathElems) (m : Value) (vis : Bool) (ℓ : LoanId) (α : Option Lifetime),
    Read small W m ∧ Write small W (.shrLoan vis ℓ α m) big

/-- Replacing a child twice is replacing it once. -/
theorem Value.setChildTuD_setChildTuD_tuD {v c a b : Value} {e : PathElem}
    (hc : v.childAt e = some c) : (v.setChildTuD e a).setChildTuD e b = v.setChildTuD e b := by
  cases v with
  | tuple vs =>
      cases e with
      | field i => simp [Value.setChildTuD, List.set_set]
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | adt T n cn hd τs vs ηs ζ φ =>
      cases e with
      | field i => simp [Value.setChildTuD, List.set_set]
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | variants T n τs vs V =>
      cases e with
      | field i => simp [Value.setChildTuD, List.set_set]
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | bot o τ =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | some u =>
          cases e with
          | bot => rfl
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | some u =>
          cases e with
          | bot => rfl
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow
  | cyclicResBorrow | fnPtr =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | var | box | mutBorrow | pinnedMutBorrow | cyclicMutBorrow | virtualMutLoan | fakeMutLoan
  | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan | shrLoan | ifThenElse =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp_all [Value.setChildTuD, Value.childAt]

/-- Replacing a child by itself keeps the node. -/
theorem Value.setChildTuD_self_tuD {v c : Value} {e : PathElem} (hc : v.childAt e = some c) :
    v.setChildTuD e c = v :=
  (Value.setChildTuD_setChildTuD_tuD (a := c) hc).symm.trans
    (Value.setChildTuD_setChildTuD_self hc)

/-- **A removal in a child is a removal in the node.** -/
theorem Value.SlRemoveTuD.lift_tuD {v c c' : Value} {e : PathElem}
    (h : Value.SlRemoveTuD c c') (hc : v.childAt e = some c) :
    Value.SlRemoveTuD v (v.setChildTuD e c') := by
  obtain ⟨W, m, vis, ℓ, α, hr, hw⟩ := h
  have hc' : (v.setChildTuD e c').childAt e = some c' := Value.childAt_setChildTuD_self hc
  refine ⟨e :: W, m, vis, ℓ, α, Read.cons_iff.mpr ⟨c', hc', hr⟩, ?_⟩
  have hw' := Write.of_cons_tuD hc' hw
  rwa [Value.setChildTuD_setChildTuD_self hc] at hw'

/-- **Removals in a child are removals in the node.** -/
theorem Value.SlRemoveTuD.lift_rtg_tuD {c c' : Value} {e : PathElem}
    (h : Relation.ReflTransGen Value.SlRemoveTuD c c') :
    ∀ {v : Value}, v.childAt e = some c →
      Relation.ReflTransGen Value.SlRemoveTuD v (v.setChildTuD e c') := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro v hc
      rw [Value.setChildTuD_self_tuD hc]
  | @head a b hab _ ih =>
      intro v hc
      have h₁ := ih (Value.childAt_setChildTuD_self (c' := b) hc)
      rw [Value.setChildTuD_setChildTuD_tuD hc] at h₁
      exact .head (hab.lift_tuD hc) h₁

/-- One removal: a shared loan node at the root. -/
theorem Value.SlRemoveTuD.root_tuD (vis : Bool) (ℓ : LoanId) (α : Option Lifetime) (w : Value) :
    Value.SlRemoveTuD (.shrLoan vis ℓ α w) w :=
  ⟨[], w, vis, ℓ, α, .base rfl rfl, .base rfl rfl⟩

mutual
/-- **The dead-hidden cleanup is a sequence of shared-loan removals.** -/
theorem Value.dropDeadHidden_chain_tuD :
    ∀ v : Value, Relation.ReflTransGen Value.SlRemoveTuD v v.dropDeadHidden
  | .lit .. => .refl
  | .fnPtr .. => .refl
  | .resLoan _ _ _ _ _ c _ _ _ _ _ =>
      Value.SlRemoveTuD.lift_rtg_tuD (e := .loan) (Value.dropDeadHidden_chain_tuD c) rfl
  | .resBorrow .. => .refl
  | .activatedResLoan _ _ _ _ _ c =>
      Value.SlRemoveTuD.lift_rtg_tuD (e := .loan) (Value.dropDeadHidden_chain_tuD c) rfl
  | .activatedResBorrow _ _ _ _ c =>
      Value.SlRemoveTuD.lift_rtg_tuD (e := .loan) (Value.dropDeadHidden_chain_tuD c) rfl
  | .cyclicResLoan .. => .refl
  | .cyclicResBorrow .. => .refl
  | .var .. => .refl
  | .tuple vs => by
      have h := Values.dropDeadHidden_chain_tuD vs Value.tuple
        (fun l i c h => by simpa [Value.childAt] using h) (fun _ _ _ => rfl) []
      simpa [Value.dropDeadHidden] using h
  | .mutLoan .. => .refl
  | .mutBorrow _ _ _ _ _ c =>
      Value.SlRemoveTuD.lift_rtg_tuD (e := .deref) (Value.dropDeadHidden_chain_tuD c) rfl
  | .pinnedMutBorrow .. => .refl
  | .deadMutBorrow _ _ _ _ _ none => .refl
  | .deadMutBorrow _ _ _ _ _ (some w) =>
      Value.SlRemoveTuD.lift_rtg_tuD (e := .bot) (Value.dropDeadHidden_chain_tuD w) rfl
  | .cyclicMutLoan .. => .refl
  | .cyclicMutBorrow .. => .refl
  | .virtualMutLoan _ _ w _ _ =>
      Value.SlRemoveTuD.lift_rtg_tuD (e := .loan) (Value.dropDeadHidden_chain_tuD w) rfl
  | .fakeMutLoan _ w =>
      Value.SlRemoveTuD.lift_rtg_tuD (e := .loan) (Value.dropDeadHidden_chain_tuD w) rfl
  | .shrLoan false ℓ none w =>
      .head (Value.SlRemoveTuD.root_tuD false ℓ none w) (Value.dropDeadHidden_chain_tuD w)
  | .shrLoan false _ (some _) w =>
      Value.SlRemoveTuD.lift_rtg_tuD (e := .loan) (Value.dropDeadHidden_chain_tuD w) rfl
  | .shrLoan true _ _ w =>
      Value.SlRemoveTuD.lift_rtg_tuD (e := .loan) (Value.dropDeadHidden_chain_tuD w) rfl
  | .shrBorrow .. => .refl
  | .deadShrBorrow _ _ _ none => .refl
  | .deadShrBorrow _ _ _ (some w) =>
      Value.SlRemoveTuD.lift_rtg_tuD (e := .bot) (Value.dropDeadHidden_chain_tuD w) rfl
  | .box w => Value.SlRemoveTuD.lift_rtg_tuD (e := .deref) (Value.dropDeadHidden_chain_tuD w) rfl
  | .adt T n cn hd τs vs ηs ζ φ => by
      have h := Values.dropDeadHidden_chain_tuD vs (fun l => .adt T n cn hd τs l ηs ζ φ)
        (fun l i c h => by simpa [Value.childAt] using h) (fun _ _ _ => rfl) []
      simpa [Value.dropDeadHidden] using h
  | .variants T n τs vs V => by
      have h := Values.dropDeadHidden_chain_tuD vs (fun l => .variants T n τs l V)
        (fun l i c h => by simpa [Value.childAt] using h) (fun _ _ _ => rfl) []
      simpa [Value.dropDeadHidden] using h
  | .bot none _ => .refl
  | .bot (some w) _ =>
      Value.SlRemoveTuD.lift_rtg_tuD (e := .bot) (Value.dropDeadHidden_chain_tuD w) rfl
  | .ifThenElse _ _ w _ _ =>
      Value.SlRemoveTuD.lift_rtg_tuD (e := .ifThenElse) (Value.dropDeadHidden_chain_tuD w) rfl

/-- The cleanup of the fields of a node holding a list of fields (a tuple, an ADT value), after a
    cleaned prefix `pre`. -/
theorem Values.dropDeadHidden_chain_tuD : ∀ (vs : List Value) (F : List Value → Value)
    (_ : ∀ l i c, l[i]? = some c → (F l).childAt (.field i) = some c)
    (_ : ∀ l i c, (F l).setChildTuD (.field i) c = F (l.set i c)) (pre : List Value),
    Relation.ReflTransGen Value.SlRemoveTuD (F (pre ++ vs))
      (F (pre ++ Values.dropDeadHidden vs))
  | [], _, _, _, _ => by simp only [Values.dropDeadHidden]; exact .refl
  | v :: vs, F, hc, hs, pre => by
      have h₁ := Value.SlRemoveTuD.lift_rtg_tuD (Value.dropDeadHidden_chain_tuD v)
        (hc (pre ++ v :: vs) pre.length v (by simp))
      rw [hs] at h₁
      have h₂ := Values.dropDeadHidden_chain_tuD vs F hc hs (pre ++ [v.dropDeadHidden])
      simp only [List.append_assoc, List.singleton_append] at h₂
      simp only [Values.dropDeadHidden]
      refine .trans ?_ h₂
      simpa using h₁
end

end BorrowCheck.LLBCA

end
