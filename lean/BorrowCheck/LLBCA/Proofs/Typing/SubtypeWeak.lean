module

public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.LLBCA

@[simp] theorem Value.resBorrow_toBC_shape (res : Bool) (ℓ : LoanId)
    (α₀ α : Lifetime) (τ_p : BC.Value) (τs : List BC.Value)
    (β₀ : Lifetime) (β : Option Lifetime) (τ_f_0 τ_f : BC.Value) :
    (Value.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f).toBC.shape =
      .mutBorrow τ_f.shape (latestFuture τ_p τs).shape := by
  cases res with
  | false => simp only [Value.toBC, BC.Value.shape]
  | true => simp only [Value.toBC, BC.Value.shape]

private theorem sequence_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed) (h : subtypeSequence D Δ Γ Α τ ts)
    (hw : τ.WellFormedL D Δ.toBC) :
    ∀ t ∈ ts, t.WellFormedL D Δ.toBC ∧ BC.Compat D τ t := by
  induction ts generalizing τ with
  | nil => simp
  | cons t ts ih =>
      have ht := (h.1.wellFormedL_iff hD).mp hw
      have hc := h.1.toCompatRec hD hw
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨ht, hc⟩
      · obtain ⟨hwu, hcu⟩ := ih h.2 ht u hu
        exact ⟨hwu, hc.trans hcu⟩





private theorem shrLoan_shape {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value} :
    (Value.shrLoan vis ℓ α v).toBC.shape = v.toBC.shape := by
  cases vis with
  | false => simp only [Value.toBC]
  | true => simp only [Value.toBC, BC.Value.shape]

private theorem bot_compat {D : BC.DeclCtx} {τ τ' : BC.Value}
    (h : BC.Compat D τ τ') : BC.Compat D (.bot τ) (.bot τ') :=
  (BC.Compat.bot rfl h).trans (BC.Compat.bot rfl (.refl rfl)).symm

private theorem latest_get (f : BC.Value) (ts : List BC.Value) :
    (f :: ts)[ts.length] = latestFuture f ts := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih => simpa only [latestFuture, List.length_cons, List.getElem_cons_succ] using ih t

private theorem adt_shape {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {ts : List BC.Value} {vs : List Value} :
    (Value.adt T n cons αs ts vs).toBC.shape = .adt T (ts.map BC.Value.shape) := by
  cases cons with
  | true => simp only [Value.toBC, BC.Value.shape]
  | false =>
      cases αs with
      | none => simp only [Value.toBC, BC.Value.shape]
      | some as => simp only [Value.toBC, BC.Value.shape]

/- NOTE (RULE-CHANGE REQUEST R-B2, reports/par-B-journal.md): `Subtype.weak_compat` is false
   as stated under the current weak invariant (LLBCα `Subtype-Bot*` and the copy/layout rules
   choose annotations up to `Compat`; see
   `LLBCA/Proofs/Typing/SubtypeClosednessCounterexample.lean`), so its cases stay unproved;
   the pre-redesign proof restores under R-B2. -/

/-- Source annotation consistency is propagated together with compatibility,
    so a transitive derivation never applies shape reflection to an unchecked
    intermediate reserved view. -/
theorem Subtype.weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v') (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) :
    v'.WeakWellFormed D Δ ∧ BC.Compat D v.toBC v'.toBC := by
  revert hw
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ _ v v' _ =>
      v.WeakWellFormed D Δ → v'.WeakWellFormed D Δ ∧ BC.Compat D v.toBC v'.toBC)
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intro Α Λ v v' he hw
    subst v'
    exact ⟨hw, .refl rfl⟩
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hw
    obtain ⟨hm, hc₀⟩ := ih₀ hw
    obtain ⟨hf, hc₁⟩ := ih₁ hm
    exact ⟨hf, hc₀.trans hc₁⟩
  case literalValue =>
    intros
    subst_vars
    simp only [Value.toBC, Literal.toBC]
    exact ⟨trivial, .literalValue rfl rfl⟩
  case fnPtr =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case fnPtr => intros; trivial
  case symbolicElim =>
    intros
    subst_vars
    simp only [Value.toBC]
    exact ⟨trivial, .symbolic rfl (.refl rfl)⟩
  case symbolicSubtype =>
    intro Α Λ source target s vis l l' he he' h ih hw
    subst source; subst target
    have hc := (ih trivial).2
    simp only [Value.toBC] at hc
    cases vis with
    | false =>
        simp only [Value.toBC]
        exact ⟨trivial, hc⟩
    | true =>
        simp only [Value.toBC]
        exact ⟨trivial, (BC.Compat.symbolic rfl hc).trans
          (BC.Compat.symbolic rfl (.refl rfl)).symm⟩
  case ifThenElse =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case mutBorrow =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case cyclicMutBorrow =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case deadMutBorrow =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case shrBorrow =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case deadShrBorrow =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case mutLoan =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case cyclicMutLoan =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case resLoan =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case resBorrow =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case cyclicResLoan =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case cyclicResBorrow =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case activatedResLoan =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case activatedResBorrow =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case activatedResLoanLeft =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case activatedResBorrowLeft =>
    intro Α Λ v v' b α β p f hv hd hi ht ih hw
    subst v
    obtain ⟨hn, hc⟩ := ih hw.2.1
    exact ⟨hn, by simpa only [Value.toBC] using BC.Compat.resBorrow rfl (.refl ht.symm)⟩
  case activatedResLoanRight =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case activatedResBorrowRight =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case virtualMutLoan =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case fakeMutLoan =>
    intro Α Λ v v' inner inner' α β hv hv' ha hi ih hw
    subst v; subst v'
    obtain ⟨hn, hc⟩ := ih hw
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC
      (Value.WeakWellFormed.toBC (v := .fakeMutLoan β inner') hn) hw.toBC_closed
      (Value.WeakWellFormed.toBC_closed (v := .fakeMutLoan β inner') hn) ?_⟩
    simpa only [Value.toBC, BC.Value.shape] using hc.toShape
  case virtualMutLoanDeadLeft =>
    intro Α Λ v v' inner α₀ α f ts vs hv hd hlen hfirst hlast hs ht ih hw
    subst v
    have hchain : ∀ i (hi : i < vs.length), vs[i].WeakWellFormed D Δ := by
      intro i
      induction i with
      | zero => intro hi; rw [hfirst]; exact hw.1
      | succ i ihi => intro hi; exact (ih i (by omega) (ihi (by omega))).1
    have hn := hchain (f :: ts).length (by omega)
    rw [hlast] at hn
    have he : v'.toBC = latestFuture f ts := by
      have hlastView := ht ts.length (by simp)
      have hend : vs[ts.length + 1]'(by simp at hlen; omega) = v' := by simpa using hlast
      rw [hend] at hlastView
      exact hlastView.trans (latest_get f ts)
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed ?_⟩
    simp only [Value.toBC, BC.Value.shape, he]
  case fakeMutLoanDeadLeft =>
    intro Α Λ v v' inner α hv hd hi ih hw
    subst v
    obtain ⟨hn, hc⟩ := ih hw
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed ?_⟩
    simpa only [Value.toBC, BC.Value.shape] using hc.toShape
  case shrLoan =>
    intro Α Λ v v' inner inner' vis vis' ℓ α β hv hv' ha hh hi ih hw
    subst v; subst v'
    obtain ⟨hn, hc⟩ := ih hw
    exact ⟨hn, BC.Compat.ofShapeRec hw.toBC
      (Value.WeakWellFormed.toBC (v := .shrLoan vis' ℓ β inner') hn) hw.toBC_closed
      (Value.WeakWellFormed.toBC_closed (v := .shrLoan vis' ℓ β inner') hn)
      (shrLoan_shape.trans (hc.toShape.trans shrLoan_shape.symm))⟩
  case shrLoanDeadLeft =>
    intro Α Λ v v' inner vis ℓ α hv hd hi ih hw
    subst v
    obtain ⟨hn, hc⟩ := ih hw
    exact ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed
      (shrLoan_shape.trans hc.toShape)⟩
  case box =>
    intro Α Λ v v' inner inner' hv hv' hi ih hw
    subst v; subst v'
    obtain ⟨hn, hc⟩ := ih hw
    exact ⟨hn, by simpa only [Value.toBC] using BC.Compat.box rfl rfl hc⟩
  case tuple =>
    intro Α Λ v v' vs vs' hv hv' hlen hs ih hw
    subst v; subst v'
    have hn : Values.WeakWellFormed D Δ vs' := by
      apply Values.WeakWellFormed.of_mem
      intro w hw'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw'
      exact (ih i (by omega) (hw.get (List.getElem?_eq_getElem (by omega)))).1
    refine ⟨hn, ?_⟩
    simp only [Value.toBC]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using (ih i hi (hw.get (List.getElem?_eq_getElem hi))).2
  case adt =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case bot =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case botBotEmpty =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case botBotValue =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case virtualMutLoanRight =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case fakeMutLoanRight =>
    intro Α Λ v v' inner inner' α hv hv' hi ih hw
    subst v; subst v'
    obtain ⟨hn, hc⟩ := ih hw
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC
      (Value.WeakWellFormed.toBC (v := .fakeMutLoan α inner') hn) hw.toBC_closed
      (Value.WeakWellFormed.toBC_closed (v := .fakeMutLoan α inner') hn) ?_⟩
    simpa only [Value.toBC, BC.Value.shape] using hc.toShape
  case shrLoanRight =>
    intro Α Λ v v' inner inner' vis ℓ α hv hv' hfresh hfreshv hh hi ih hw
    subst v; subst v'
    obtain ⟨hn, hc⟩ := ih hw
    exact ⟨hn, BC.Compat.ofShapeRec hw.toBC
      (Value.WeakWellFormed.toBC (v := .shrLoan vis ℓ α inner') hn) hw.toBC_closed
      (Value.WeakWellFormed.toBC_closed (v := .shrLoan vis ℓ α inner') hn)
      (hc.toShape.trans shrLoan_shape.symm)⟩
  case lit => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case activatedResLoan => intros; trivial
  case activatedResBorrow => intros; trivial
  case cyclicResLoan => intros; trivial
  case cyclicResBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case adt => intros; trivial
  case ifThenElse => intros; trivial

end BorrowCheck.LLBCA

end
