module

public import BorrowCheck.LLBCA.Proofs.Retarget
public import BorrowCheck.LLBCA.Proofs.Typing.ReadProperty

@[expose] public section

namespace BorrowCheck.LLBCA

private def rootLinked (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) :
    Value → Prop
  | .mutBorrow ℓ α₀ _ _ p _ =>
      ∃ π vis α_l₀ α_l f ts, EnvRead Ω π (.mutLoan vis ℓ α_l₀ α_l f ts) ∧
        relatedMutb D Δ Γ α_l₀ α₀ f p
  | .shrBorrow ℓ α₀ τ₀ _ _ =>
      ∃ π_l vis β vl, EnvRead Ω π_l (.shrLoan vis ℓ β vl) ∧
        BC.LftLe Γ (some α₀) β ∧
        SharedSubtypeVT D Δ Γ vl τ₀
  | _ => True

private theorem rootLinked_toSeal {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (w : Value) (h : rootLinked D Δ Γ Ω w) : rootLinked D Δ Γ.seal Ω w := by
  cases w with
  | mutBorrow => exact h
  | shrBorrow =>
      obtain ⟨π_l, vis, β, vl, hr, hle, hs⟩ := h
      exact ⟨π_l, vis, β, vl, hr, hle, SharedSubtypeVT.mono (Γ := Γ) (Γ' := Γ.seal) (BC.Ctx.Le.refl _) hs⟩
  | lit | var | tuple | box | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | deadShrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | adt | bot
  | fnPtr | ifThenElse => trivial

private theorem rootLinked_ofSeal {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (w : Value) (h : rootLinked D Δ Γ.seal Ω w) : rootLinked D Δ Γ Ω w := by
  cases w with
  | mutBorrow => exact h
  | shrBorrow =>
      obtain ⟨π_l, vis, β, vl, hr, hle, hs⟩ := h
      exact ⟨π_l, vis, β, vl, hr, hle, SharedSubtypeVT.mono (Γ := Γ.seal) (Γ' := Γ) (BC.Ctx.Le.refl _) hs⟩
  | lit | var | tuple | box | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | deadShrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | adt | bot
  | fnPtr | ifThenElse => trivial

private theorem linked_iff {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {v : Value} :
    v.ReadProperty (rootLinked D Δ Γ Ω) ↔
      v.MutBorrowLinked D Δ Γ Ω ∧ v.SharedBorrowLinked D Δ Γ Ω := by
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
    | ifThenElse | fnPtr => trivial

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
theorem Subtype.linked {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {Ω : Env} {v v' : Value}
    (hs : Subtype D Δ Γ Α Λ v v')
    (hm : v.MutBorrowLinked D Δ Γ Ω) (hsh : v.SharedBorrowLinked D Δ Γ Ω) :
    v'.MutBorrowLinked D Δ Γ Ω ∧ v'.SharedBorrowLinked D Δ Γ Ω := by
  apply linked_iff.mp
  have h : v.ReadProperty (rootLinked D Δ Γ Ω) := linked_iff.mpr ⟨hm, hsh⟩
  revert h
  apply Subtype.rec (t := hs)
    (motive_1 := fun Γ _ _ v v' _ =>
      v.ReadProperty (rootLinked D Δ Γ Ω) → v'.ReadProperty (rootLinked D Δ Γ Ω))
    (motive_2 := fun Γ _ _ _ _ => True)
  case ghost =>
    intro Γ Α Λ v v' _ hstep h
    cases hstep
    case deadMutBorrow hv hv' _ _ _ =>
      subst hv hv'
      apply h.map_children
      · trivial
      · intro e
        cases e with
        | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    case cyclicMutBorrow hv hv' _ _ _ =>
      subst hv hv'
      apply h.map_children
      · trivial
      · intro e
        cases e with
        | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    case activatedResLoan hv hv' _ _ _ =>
      subst hv hv'
      apply h.map_children
      · trivial
      · intro e
        cases e with
        | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    case ifThenElse hv hv' _ _ _ =>
      subst hv hv'
      apply h.map_children
      · trivial
      · intro e
        cases e with
        | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
  case refl => intros; subst_vars; assumption
  case transRule =>
    intro Γ Α Λ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ h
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
  case mutBorrow =>
    intro Γ Α Λ v v' ℓ α₀ α β p₀ p p' c c' hv hv' ha hp hi ih h
    subst v; subst v'
    have hc : c'.ReadProperty (rootLinked D Δ Γ Ω) := ih (h.child (e := .deref) rfl)
    have hroot : rootLinked D Δ Γ Ω (.mutBorrow ℓ α₀ α p₀ p c) := h.root
    obtain ⟨π, vis, α_l₀, α_l, f, ts, hl, hab, hpf⟩ := hroot
    apply child_unary (e := .deref)
    · exact ⟨π, vis, α_l₀, α_l, f, ts, hl, hab, .transRule hp hpf⟩
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · exact hc
  case shrBorrow =>
    intro Γ Α Λ v v' ℓ α₀ τ₀ α β τ τ' hv hv' ha hc h
    subst v; subst v'
    apply child_leaf
    · exact h.root
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
  case deadMutBorrow | deadShrBorrow | cyclicMutBorrow | cyclicResLoan =>
    intros
    subst_vars
    rename_i h
    apply h.map_children
    · trivial
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
  case mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow | botBotEmpty
  | literalValue | symbolicElim | symbolicSubtype | fnPtr =>
    intros
    subst_vars
    apply child_leaf trivial
    intro e
    cases e with
    | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
  case fnPtr => intros; trivial
  case resLoan =>
    intros
    subst_vars
    rename_i ih ihf h
    apply child_unary (e := .loan) trivial
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · exact ih (h.child (e := .loan) rfl)
  case activatedResLoan | activatedResBorrow | fakeMutLoan =>
    intros
    subst_vars
    rename_i ih h
    apply child_unary (e := .loan) trivial
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · exact ih (h.child (e := .loan) rfl)
  case shrLoan =>
    intros
    subst_vars
    rename_i ih h
    apply child_unary (e := .loan) trivial
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · exact (ih ((h.child (e := .loan) rfl).imp rootLinked_toSeal)).imp rootLinked_ofSeal
  case virtualMutLoan =>
    intros
    subst_vars
    rename_i ih ihf h
    apply child_unary (e := .loan) trivial
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · exact ih (h.child (e := .loan) rfl)
  case activatedResLoanLeft | activatedResBorrowLeft | fakeMutLoanDeadLeft =>
    intros
    subst_vars
    rename_i ih h
    exact ih (h.child (e := .loan) rfl)
  case shrLoanDeadLeft =>
    intros
    subst_vars
    rename_i ih h
    exact (ih ((h.child (e := .loan) rfl).imp rootLinked_toSeal)).imp rootLinked_ofSeal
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
    intro Γ Α Λ source target inner α₀ α f ts vs hv hd hlen hfirst hlast hs ht ih h
    subst source
    have hc : inner.ReadProperty (rootLinked D Δ Γ Ω) := h.child (e := .loan) rfl
    have hchain : ∀ i (hi : i < vs.length), vs[i].ReadProperty (rootLinked D Δ Γ Ω) := by
      intro i
      induction i with
      | zero => intro hi; rw [hfirst]; exact hc
      | succ i ihi =>
          intro hi
          exact (ih i (by omega) ((ihi (by omega)).imp rootLinked_toSeal)).imp rootLinked_ofSeal
    have ht : (vs[(f :: ts).length]'(by omega)).ReadProperty (rootLinked D Δ Γ Ω) :=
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
    intro Γ Α Λ v v' vs vs' hv hv' hlen hs ih h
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
    intro Γ Α Λ v v' T n cons cons' αs αs' ts ts' vs vs' ηs ηs' τ_h_0? τ'_h_0?
      hv hv' hshape hshape' hhid hlenη hlenT hc ht hpinCons hpin hlen hs hf ih h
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
    intro Γ Α Λ v v' inner inner' vis ℓ α hv hv' hfresh hfreshv hh hi ih h
    subst v; subst v'
    apply child_unary (e := .loan) trivial
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · exact (ih (h.imp rootLinked_toSeal)).imp rootLinked_ofSeal
  case var | lit | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | mutLoan | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | box | adt | bot | ifThenElse => intros; trivial

end BorrowCheck.LLBCA

end
