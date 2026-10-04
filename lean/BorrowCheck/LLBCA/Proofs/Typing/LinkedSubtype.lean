module

public import BorrowCheck.LLBCA.Proofs.Retarget
public import BorrowCheck.LLBCA.Proofs.Typing.ReadProperty

@[expose] public section

namespace BorrowCheck.LLBCA

private def rootLinked (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (S : SymbolFacts)
    (Ω : Env) :
    Value → Prop
  | .mutBorrow ℓ α₀ _ p _ =>
      ∃ π vis α_l₀ α_l f ts, EnvRead Ω π (.mutLoan vis ℓ α_l₀ α_l f ts) ∧
        relatedMutb D Δ Γ α_l₀ α₀ f p
  | .shrBorrow ℓ P α₀ τ₀ _ _ =>
      ∃ π_l π' vis β vl v', EnvRead Ω π_l (.shrLoan vis ℓ β vl) ∧
        BC.LftLe Γ (some α₀) β ∧
        PlaceEval Γ Ω (π_l ++ [PathElem.loan]) vl P (.deref α₀) v' π' ∧
        SharedSubtypeVT D Δ Γ S v' τ₀
  | _ => True

private theorem linked_iff {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts}
    {Ω : Env} {v : Value} :
    v.ReadProperty (rootLinked D Δ Γ S Ω) ↔
      v.MutBorrowLinked D Δ Γ Ω ∧ v.SharedBorrowLinked D Δ Γ S Ω := by
  constructor
  · intro h
    rw [Value.ReadProperty] at h
    exact ⟨fun hr => h hr, fun hr => h hr⟩
  · intro h
    rw [Value.ReadProperty]
    intro Q w hr
    cases w with
    | mutBorrow => exact h.1 hr
    | shrBorrow => exact h.2 hr
    | lit | var | tuple | box | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | deadShrBorrow | resLoan | resBorrow
    | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | adt | bot
    | ifThenElse => trivial

private theorem child_unary {P : Value → Prop} {v c : Value} {e : PathElem}
    (hv : P v) (hchild : ∀ e', v.childAt e' = if e' = e then some c else none)
    (hc : c.ReadProperty P) : v.ReadProperty P := by
  apply Value.ReadProperty.of_children hv
  intro e' c' he
  rw [hchild] at he
  split at he
  · have hh := Option.some.inj he
    subst c'
    exact hc
  · cases he

private theorem child_leaf {P : Value → Prop} {v : Value}
    (hv : P v) (hc : ∀ e, v.childAt e = none) : v.ReadProperty P := by
  apply Value.ReadProperty.of_children hv
  intro e c he
  rw [hc] at he
  cases he

/-- Local value subtyping preserves the ordinary mutable/shared borrow
    linkage required by the existing retargeting interface. -/
theorem Subtype.linked {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts}
    {Α : BC.LftSet} {Λ : Finset LoanId} {Ω : Env} {v v' : Value}
    (hs : Subtype D Δ Γ Α Λ S v v')
    (hm : v.MutBorrowLinked D Δ Γ Ω) (hsh : v.SharedBorrowLinked D Δ Γ S Ω) :
    v'.MutBorrowLinked D Δ Γ Ω ∧ v'.SharedBorrowLinked D Δ Γ S Ω := by
  apply linked_iff.mp
  have h : v.ReadProperty (rootLinked D Δ Γ S Ω) := linked_iff.mpr ⟨hm, hsh⟩
  revert h
  apply Subtype.rec (t := hs)
    (motive_1 := fun _ _ _ v v' _ =>
      v.ReadProperty (rootLinked D Δ Γ S Ω) → v'.ReadProperty (rootLinked D Δ Γ S Ω))
    (motive_2 := fun _ _ _ _ => True)
  case refl => intros; subst_vars; assumption
  case transRule =>
    intro Α Λ S₀ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ h
    exact ih₁ (ih₀ h)
  case ifThenElse =>
    intros
    subst_vars
    rename_i ih h
    apply child_unary (e := .ifThenElse) trivial
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · exact ih (h.child (e := .ifThenElse) rfl)
  case ifThenElseElim =>
    intros
    subst_vars
    rename_i ih h
    exact ih (h.child (e := .ifThenElse) rfl)
  case ifThenElseKnownElim =>
    intros
    subst_vars
    rename_i ih h
    exact ih (h.child (e := .ifThenElse) rfl)
  case ifThenElseKnownIntro =>
    intros
    subst_vars
    rename_i ih h
    apply child_unary (e := .ifThenElse) trivial
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · exact ih h
  case mutBorrow =>
    intro Α Λ S₀ v v' ℓ α₀ α β p p' c c' hv hv' ha hp hi ih h
    subst v; subst v'
    have hc : c'.ReadProperty (rootLinked D Δ Γ S Ω) := ih (h.child (e := .deref) rfl)
    have hroot : rootLinked D Δ Γ S Ω (.mutBorrow ℓ α₀ α p c) := h.root
    obtain ⟨π, vis, α_l₀, α_l, f, ts, hl, hab, hpf⟩ := hroot
    apply child_unary (e := .deref)
    · exact ⟨π, vis, α_l₀, α_l, f, ts, hl, hab, .transRule hp hpf⟩
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · exact hc
  case shrBorrow =>
    intro Α Λ S₀ v v' ℓ P α₀ τ₀ α β τ τ' hv hv' ha hc h
    subst v; subst v'
    apply child_leaf
    · exact h.root
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
  case deadMutBorrow =>
    intro Α Λ S₀ v v' α β p p' c c' inner hv hv' ha hp hc h
    subst v; subst v'
    apply h.map_children
    · trivial
    · intro e
      cases inner with
      | none => cases e with
          | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
      | some inner => cases e with
          | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
  case deadShrBorrow =>
    intro Α Λ S₀ v v' α β τ τ' inner hv hv' ha hc h
    subst v; subst v'
    apply h.map_children
    · trivial
    · intro e
      cases inner with
      | none => cases e with
          | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
      | some inner => cases e with
          | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
  case cyclicMutBorrow | cyclicResLoan =>
    intros
    subst_vars
    rename_i h
    apply h.map_children
    · trivial
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
  case mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow | botBotEmpty
  | literalValue | symbolicElim | symbolicSubtype =>
    intros
    subst_vars
    apply child_leaf trivial
    intro e
    cases e with
    | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
  case resLoan =>
    intros
    subst_vars
    rename_i ih ihf h
    apply child_unary (e := .loan) trivial
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · exact ih (h.child (e := .loan) rfl)
  case activatedResLoan | activatedResBorrow | fakeMutLoan | shrLoan =>
    intros
    subst_vars
    rename_i ih h
    apply child_unary (e := .loan) trivial
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · exact ih (h.child (e := .loan) rfl)
  case virtualMutLoan =>
    intros
    subst_vars
    rename_i ih ihf h
    apply child_unary (e := .loan) trivial
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · exact ih (h.child (e := .loan) rfl)
  case activatedResLoanLeft | activatedResBorrowLeft | fakeMutLoanDeadLeft | shrLoanDeadLeft =>
    intros
    subst_vars
    rename_i ih h
    exact ih (h.child (e := .loan) rfl)
  case activatedResLoanRight | activatedResBorrowRight =>
    intros
    subst_vars
    rename_i h
    apply child_unary (e := .loan) trivial
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · exact h
  case virtualMutLoanDeadLeft =>
    intro Α Λ S₀ source target inner α₀ α f ts vs hv hd hlen hfirst hlast hs ht ih h
    subst source
    have hc : inner.ReadProperty (rootLinked D Δ Γ S Ω) := h.child (e := .loan) rfl
    have hchain : ∀ i (hi : i < vs.length), vs[i].ReadProperty (rootLinked D Δ Γ S Ω) := by
      intro i
      induction i with
      | zero => intro hi; rw [hfirst]; exact hc
      | succ i ihi => intro hi; exact ih i (by omega) (ihi (by omega))
    have ht : (vs[(f :: ts).length]'(by omega)).ReadProperty (rootLinked D Δ Γ S Ω) :=
      hchain (f :: ts).length (by omega)
    rwa [hlast] at ht
  case box =>
    intros
    subst_vars
    rename_i ih h
    apply child_unary (e := .deref) trivial
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · exact ih (h.child (e := .deref) rfl)
  case tuple =>
    intro Α Λ S₀ v v' vs vs' hv hv' hlen hs ih h
    subst v; subst v'
    apply Value.ReadProperty.of_children trivial
    intro e c he
    cases e with
    | field i =>
        obtain ⟨hi, hc⟩ := List.getElem?_eq_some_iff.mp he
        subst c
        exact ih i (by omega) (h.child (e := .field i) (List.getElem?_eq_getElem (by omega)))
    | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at he
  case adt =>
    intro Α Λ S₀ v v' T n cons cons' αs αs' ts ts' vs vs'
      hv hv' hshape hshape' hlenT hc ht hlen hs hf ih h
    subst v; subst v'
    apply Value.ReadProperty.of_children trivial
    intro e c he
    cases e with
    | field i =>
        obtain ⟨hi, hc⟩ := List.getElem?_eq_some_iff.mp he
        subst c
        exact ih i (by omega) (h.child (e := .field i) (List.getElem?_eq_getElem (by omega)))
    | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at he
  case bot =>
    intros
    subst_vars
    rename_i ih ihf h
    apply child_unary (e := .bot) trivial
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · exact ih h
  case botBotValue =>
    intros
    subst_vars
    rename_i ih ihf h
    apply child_unary (e := .bot) trivial
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · exact ih (h.child (e := .bot) rfl)
  case mutBorrowDeadRight | shrBorrowDeadRight =>
    intros
    subst_vars
    rename_i ihf h
    apply child_unary (e := .bot) trivial
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · exact h
  case virtualMutLoanRight =>
    intros
    subst_vars
    rename_i ih ihf h
    apply child_unary (e := .loan) trivial
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · exact ih h
  case fakeMutLoanRight =>
    intros
    subst_vars
    rename_i ih h
    apply child_unary (e := .loan) trivial
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · exact ih h
  case shrLoanRight =>
    intro Α Λ S₀ v v' inner inner' vis ℓ α hv hv' hfresh hfreshv hh hi ih h
    subst v; subst v'
    apply child_unary (e := .loan) trivial
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · exact ih h
  case var | lit | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | mutLoan | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | box | adt | bot | ifThenElse => intros; trivial

end BorrowCheck.LLBCA

end
