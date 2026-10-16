/-
  BorrowCheck.BC.Proofs.HR.Desanitize — forgettability of a value closed
  outside its layout annotations follows from the forgettability of its
  sanitized form.

  Sanitizing (`HR/Closing.lean`) replaces every dangling bound lifetime by `∅`.
  On a value closed outside its layout annotations (`Value.LCv`), it only
  changes the layout annotations (the contents of bottoms and the type arguments
  of constructor applications), which forgettability does not inspect, except
  through the subtyping premise of `Forgettable-MutableBorrow`. That premise is
  transported along the layout equivalence between a value and its sanitized
  form. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.HR.Closing
public import BorrowCheck.BC.Proofs.HR.LCvSubst

@[expose] public section

namespace BorrowCheck.BC

private theorem map_sanitize_of_LC {αs : List (Option LftVar)}
    (h : ∀ α ∈ αs, LftVar.ClosedIn [] α) : αs.map (LftVar.sanitize []) = αs := by
  conv_rhs => rw [← List.map_id αs]
  exact List.map_congr_left (fun α hα => LftVar.sanitize_of_LC (h α hα))

/-- The layout subtypings between a value closed outside its layout annotations
    and its sanitized form. -/
theorem Value.sanitize_subtypes {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v : Value} (hlc : v.LCv []) (hw : v.WellFormedL D Δ) :
    Subtype D Δ Γ Α v (v.sanitize []) ∧ Subtype D Δ Γ Α (v.sanitize []) v :=
  (Value.layoutEquivalent_sanitize hD v [] hlc hw).subtypeRecV hD Δ Γ Α hlc hw
    (Value.WellFormedL.sanitize hD v [] hw)

/-- Layout equivalence preserves local closure outside the layout annotations. -/
theorem Value.LayoutEquivalent.lcv {D : DeclCtx} {v w : Value}
    (h : Value.LayoutEquivalent D v w) : ∀ {A : List Nat}, v.LCv A → w.LCv A := by
  induction h with
  | refl he => intro A hv; subst he; exact hv
  | tuple hv hw hlen _ ih =>
      intro A hlc
      subst hv; subst hw
      simp only [Value.LCv, Values.LCv_iff] at hlc ⊢
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ih i (by omega) (hlc _ (List.getElem_mem (by omega)))
  | mutBorrow hv hw _ _ ihp ihc =>
      intro A hlc
      subst hv; subst hw
      simp only [Value.LCv] at hlc ⊢
      exact ⟨hlc.1, ihp hlc.2.1, ihc hlc.2.2⟩
  | shrBorrow hv hw _ ih | mutLoan hv hw _ ih | shrLoan hv hw _ ih =>
      intro A hlc
      subst hv; subst hw
      simp only [Value.LCv] at hlc ⊢
      exact ⟨hlc.1, ih hlc.2⟩
  | resBorrow hv hw _ _ ihp ihf =>
      intro A hlc
      subst hv; subst hw
      simp only [Value.LCv] at hlc ⊢
      exact ⟨hlc.1, ihp hlc.2.1, hlc.2.2.1, ihf hlc.2.2.2⟩
  | resLoan hv hw _ _ _ ihp ihc ihf =>
      intro A hlc
      subst hv; subst hw
      simp only [Value.LCv] at hlc ⊢
      exact ⟨hlc.1, ihp hlc.2.1, ihc hlc.2.2.1, hlc.2.2.2.1, ihf hlc.2.2.2.2⟩
  | box hv hw _ ih =>
      intro A hlc
      subst hv; subst hw
      simp only [Value.LCv] at hlc ⊢
      exact ih hlc
  | adt hv hw _ hlen _ ih =>
      intro A hlc
      subst hv; subst hw
      simp only [Value.LCv, Values.LCv_iff] at hlc ⊢
      refine ⟨hlc.1, fun x hx => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ih i (by omega) (hlc.2 _ (List.getElem_mem (by omega)))
  | cons hv hw _ _ hlen _ ih =>
      intro A hlc
      subst hv; subst hw
      simp only [Value.LCv, Values.LCv_iff] at hlc ⊢
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ih i (by omega) (hlc _ (List.getElem_mem (by omega)))
  | bot hv hw _ =>
      intro A _
      subst hv; subst hw
      simp only [Value.LCv]
  | fnPtr hv hw hlen _ _ ihs ih =>
      intro A hlc
      subst hv; subst hw
      simp only [Value.LCv, Values.LCv_iff] at hlc ⊢
      refine ⟨hlc.1, fun x hx => ?_, ih hlc.2.2⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ihs i (by omega) (hlc.2.1 _ (List.getElem_mem (by omega)))
  | ifThenElse hv hw _ _ ih₀ ih₁ =>
      intro A hlc
      subst hv; subst hw
      simp only [Value.LCv] at hlc ⊢
      exact ⟨ih₀ hlc.1, ih₁ hlc.2⟩

/-- **Desanitizing forgettability.** -/
theorem Forgettable.of_sanitize {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value}
    (hlc : v.LCv []) (hw : v.WellFormedL D Δ)
    (h : Forgettable D Δ Γ Α inside (v.sanitize [])) :
    Forgettable D Δ Γ Α inside v := by
  refine Forgettable.recSub
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ Α inside w _ => ∀ v, w = v.sanitize [] → v.LCv [] →
      v.WellFormedL D Δ → Forgettable D Δ Γ Α inside v)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse h v rfl hlc hw
  case refl | transRule | literalValue | mutBorrow | shrBorrow | mutLoan | shrLoan
    | resBorrow | resBorrowActivate | resBorrowRight | resLoan | resLoanActivate
    | resLoanDeadRight | shrLoanSubsumed | box | tuple | bot | mutLoanDeadLeft
    | shrLoanDeadLeft | mutLoanRight | mutLoanSame | shrLoanRight | adt | cons
    | consAdt | adtStruct | fnPtr | symbolicElim | symbolicSubtype | ifThenElse
    | covariant | contravariant | invariant =>
      intros; trivial
  case fVar =>
    intro Γ Α ins w name hv hc v he _ _
    subst hv
    cases v with
    | var a =>
        simp only [Value.sanitize, Value.var.injEq] at he
        subst he
        exact .var rfl hc
    | _ => simp [Value.sanitize] at he
  case fBox =>
    intro Γ Α ins w τ hv _ ih v he hlc hw
    subst hv
    cases v with
    | box τ₀ =>
        simp only [Value.sanitize, Value.box.injEq] at he
        exact .box rfl (ih τ₀ he hlc (Value.WellFormedL.box_iff.mp hw))
    | _ => simp [Value.sanitize] at he
  case fTuple =>
    intro Γ Α ins w τs hv _ ih v he hlc hw
    subst hv
    cases v with
    | tuple τs₀ =>
        simp only [Value.sanitize, Value.tuple.injEq] at he
        subst he
        simp only [Value.LCv, Values.LCv_iff] at hlc
        have hwi := Value.WellFormedL.tuple_iff.mp hw
        refine .tuple rfl (fun i hi => ?_)
        have hi' : i < (τs₀.map (Value.sanitize [])).length := by simpa using hi
        exact ih i hi' τs₀[i] (by simp) (hlc _ (List.getElem_mem hi))
          (hwi _ (List.getElem_mem hi))
    | _ => simp [Value.sanitize] at he
  case fLit =>
    intro Γ Α ins w τ hv v he _ _
    subst hv
    cases v with
    | lit τ₀ =>
        simp only [Value.sanitize, Value.lit.injEq] at he
        subst he
        exact .lit rfl
    | _ => simp [Value.sanitize] at he
  case fMutBorrow =>
    intro Γ Α ins w β τ_p τ_c hv hs _ _ ih v he hlc hw
    subst hv
    cases v with
    | mutBorrow β₀ p₀ c₀ =>
        simp only [Value.sanitize, Value.mutBorrow.injEq] at he
        obtain ⟨hβ, rfl, rfl⟩ := he
        simp only [Value.LCv] at hlc
        obtain ⟨hlα, hlp, hlc'⟩ := hlc
        rw [LftVar.sanitize_of_LC hlα] at hβ
        subst hβ
        have hwi := Value.WellFormedL.mutBorrow_iff.mp hw
        exact .mutBorrow rfl
          (.transRule (.transRule (Value.sanitize_subtypes hD hlc' hwi.2.2).1 hs)
            (Value.sanitize_subtypes hD hlp hwi.2.1).2)
          (ih c₀ rfl hlc' hwi.2.2)
    | _ => simp [Value.sanitize] at he
  case fShrBorrow =>
    intro Γ Α ins w β τ hv v he hlc _
    subst hv
    cases v with
    | shrBorrow β₀ τ₀ =>
        simp only [Value.sanitize, Value.shrBorrow.injEq] at he
        simp only [Value.LCv] at hlc
        rw [LftVar.sanitize_of_LC hlc.1] at he
        rw [← he.1]
        exact .shrBorrow rfl
    | _ => simp [Value.sanitize] at he
  case fMutLoan =>
    intro Γ Α ins w β τ hv _ hallow ih v he hlc hw
    subst hv
    cases v with
    | mutLoan β₀ τ₀ =>
        simp only [Value.sanitize, Value.mutLoan.injEq] at he
        obtain ⟨hβ, rfl⟩ := he
        simp only [Value.LCv] at hlc
        rw [LftVar.sanitize_of_LC hlc.1] at hβ
        subst hβ
        exact .mutLoan rfl (ih τ₀ rfl hlc.2 (Value.WellFormedL.mutLoan_iff.mp hw)) hallow
    | _ => simp [Value.sanitize] at he
  case fShrLoan =>
    intro Γ Α ins w β τ hv _ hallow ih v he hlc hw
    subst hv
    cases v with
    | shrLoan β₀ τ₀ =>
        simp only [Value.sanitize, Value.shrLoan.injEq] at he
        obtain ⟨hβ, rfl⟩ := he
        simp only [Value.LCv] at hlc
        rw [LftVar.sanitize_of_LC hlc.1] at hβ
        subst hβ
        exact .shrLoan rfl (ih τ₀ rfl hlc.2 (Value.WellFormedL.shrLoan_iff.mp hw)) hallow
    | _ => simp [Value.sanitize] at he
  case fResBorrow =>
    intro Γ Α ins w α β τ_p τ_f hv _ ih v he hlc hw
    subst hv
    cases v with
    | resBorrow α₀ p₀ β₀ f₀ =>
        simp only [Value.sanitize, Value.resBorrow.injEq] at he
        obtain ⟨hα, rfl, hβ, rfl⟩ := he
        simp only [Value.LCv] at hlc
        obtain ⟨hlα, hlp, hlβ, hlf⟩ := hlc
        rw [LftVar.sanitize_of_LC hlα] at hα
        rw [LftVar.sanitize_of_LC hlβ] at hβ
        subst hα hβ
        have hwi := Value.WellFormedL.resBorrow_iff.mp hw
        exact .resBorrow rfl (ih (.mutBorrow β f₀ p₀) (by simp [Value.sanitize])
          (by simp only [Value.LCv]; exact ⟨hlβ, hlf, hlp⟩)
          (Value.WellFormedL.mutBorrow_iff.mpr ⟨hwi.1.symm, hwi.2.2, hwi.2.1⟩))
    | _ => simp [Value.sanitize] at he
  case fResLoan =>
    intro Γ Α ins w α β τ_p τ_c τ_f hv _ _ ihb ihl v he hlc hw
    subst hv
    cases v with
    | resLoan α₀ p₀ c₀ β₀ f₀ =>
        simp only [Value.sanitize, Value.resLoan.injEq] at he
        obtain ⟨hα, rfl, rfl, hβ, rfl⟩ := he
        simp only [Value.LCv] at hlc
        obtain ⟨hlα, hlp, hlc', hlβ, hlf⟩ := hlc
        rw [LftVar.sanitize_of_LC hlα] at hα
        rw [LftVar.sanitize_of_LC hlβ] at hβ
        subst hα hβ
        have hwi := Value.WellFormedL.resLoan_iff.mp hw
        exact .resLoan rfl
          (ihb (.mutBorrow α p₀ c₀) (by simp [Value.sanitize])
            (by simp only [Value.LCv]; exact ⟨hlα, hlp, hlc'⟩)
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hwi.1, hwi.2.2.1, hwi.2.2.2.1⟩))
          (ihl (.mutLoan β f₀) (by simp [Value.sanitize])
            (by simp only [Value.LCv]; exact ⟨hlβ, hlf⟩)
            (Value.WellFormedL.mutLoan_iff.mpr hwi.2.2.2.2))
    | _ => simp [Value.sanitize] at he
  case fAdt =>
    intro Γ Α ins w T T_d αs τs hv hd hlenα hlenτ hlft _ ih v he hlc hw
    subst hv
    cases v with
    | adt T₀ αs₀ τs₀ =>
        simp only [Value.sanitize, Value.adt.injEq] at he
        obtain ⟨rfl, hαs, rfl⟩ := he
        simp only [Value.LCv, Values.LCv_iff] at hlc
        rw [map_sanitize_of_LC hlc.1] at hαs
        subst hαs
        have hwi := (Value.WellFormedL.adt_iff.mp hw).2
        refine .adt rfl hd hlenα (by simpa using hlenτ) hlft (fun j hj hvj => ?_)
        have hj' : j < (τs₀.map (Value.sanitize [])).length := by simpa using hj
        exact ih j hj' hvj τs₀[j] (by simp) (hlc.2 _ (List.getElem_mem hj))
          (hwi _ (List.getElem_mem hj))
    | _ => simp [Value.sanitize] at he
  case fCons =>
    intro Γ Α ins w T T_d n τs υs hv hd hlenτ hn hlenυ _ ih v he hlc hw
    subst hv
    cases v with
    | cons T₀ n₀ τs₀ υs₀ =>
        simp only [Value.sanitize, Value.cons.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        simp only [Value.LCv, Values.LCv_iff] at hlc
        have hwi := (Value.WellFormedL.cons_iff.mp hw).2.2
        refine .cons rfl hd (by simpa using hlenτ) hn (by simpa using hlenυ) (fun k hk => ?_)
        have hk' : k < (υs₀.map (Value.sanitize [])).length := by simpa using hk
        exact ih k hk' υs₀[k] (by simp) (hlc _ (List.getElem_mem hk))
          (hwi _ (List.getElem_mem hk))
    | _ => simp [Value.sanitize] at he
  case fStruct =>
    intro Γ Α ins w T T_d αs τs τf hv hd hlenα hlenτ hone hτf _ ih v he hlc hw
    subst hv
    cases v with
    | adt T₀ αs₀ τs₀ =>
        simp only [Value.sanitize, Value.adt.injEq] at he
        obtain ⟨rfl, hαs, rfl⟩ := he
        simp only [Value.LCv] at hlc
        rw [map_sanitize_of_LC hlc.1] at hαs
        subst hαs
        have hτf' : τf = (T_d.fieldTypes 0 αs τs₀).map (Value.sanitize []) := by
          rw [← hτf, TypeDecl.sanitize_fieldTypes hD hd]
        subst hτf'
        refine .struct rfl hd hlenα (by simpa using hlenτ) hone rfl (fun k hk => ?_)
        have hk' : k < ((T_d.fieldTypes 0 αs τs₀).map (Value.sanitize [])).length := by
          simpa using hk
        exact ih k hk' _ (by simp)
          (TypeDecl.fieldTypes_LCv hD hd hlc.2 k hk)
          (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk)
    | _ => simp [Value.sanitize] at he
  case fBot =>
    intro Γ Α ins w τ hv v he _ _
    subst hv
    cases v with
    | bot τ₀ => exact .bot rfl
    | _ => simp [Value.sanitize] at he
  case fFnPtr =>
    intro Γ Α ins w n C τs τ hv v he _ _
    subst hv
    cases v with
    | fnPtr n₀ C₀ τs₀ τ₀ => exact .fnPtr rfl
    | _ => simp [Value.sanitize] at he
  case fSymbolic =>
    intro Γ Α ins w s τ hv v he _ _
    subst hv
    cases v with
    | symbolic s₀ τ₀ =>
        simp only [Value.sanitize, Value.symbolic.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact .symbolic rfl
    | _ => simp [Value.sanitize] at he
  case fIfThenElse =>
    intro Γ Α ins w τ₀ τ₁ s hv _ _ ih₀ ih₁ v he hlc hw
    subst hv
    cases v with
    | ifThenElse s' a b =>
        simp only [Value.sanitize, Value.ifThenElse.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        simp only [Value.LCv] at hlc
        have hwi := Value.WellFormedL.ifThenElse_iff.mp hw
        exact .ifThenElse rfl (ih₀ a rfl hlc.1 hwi.2.1) (ih₁ b rfl hlc.2 hwi.2.2)
    | _ => simp [Value.sanitize] at he

/-- `TypeDecl.fieldTypes_forgettableLC` for type arguments closed outside their
    layout annotations: the sanitized arguments are closed, and the result is
    desanitized. -/
theorem TypeDecl.fieldTypes_forgettableV {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hlenα : T_d.lifetimes.length = αs.length)
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ v ∈ τs, v.WellFormedL D Δ)
    (hτlc : Values.LCv [] τs)
    (hlft : AdtLftForgettable D Γ T αs)
    (hvars : ∀ j (hj : j < τs.length),
      T_d.forget[j]? = some true → Forgettable D Δ Γ ∅ false τs[j])
    (n : Nat) {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs) :
    Forgettable D Δ Γ ∅ false τ := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
  have hwadt : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ :=
    Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, by simpa using hlenα, hlen.symm⟩, hargs⟩
  have hwk := TypeDecl.fieldTypes_wellFormedL (n := n) hD hd hwadt k hk
  have hlck := TypeDecl.fieldTypes_LCv (n := n) hD hd hτlc k hk
  have hsan := TypeDecl.sanitize_fieldTypes hD hd n αs τs
  have hks : k < (T_d.fieldTypes n αs (τs.map (Value.sanitize []))).length := by
    rw [← hsan, List.length_map]; exact hk
  have hmem : (T_d.fieldTypes n αs τs)[k].sanitize [] ∈
      T_d.fieldTypes n αs (τs.map (Value.sanitize [])) := by
    have he : (T_d.fieldTypes n αs (τs.map (Value.sanitize [])))[k] =
        (T_d.fieldTypes n αs τs)[k].sanitize [] := by
      simp only [← hsan, List.getElem_map]
    rw [← he]
    exact List.getElem_mem hks
  have hfs := TypeDecl.fieldTypes_forgettableLC hD hd (by rw [List.length_map]; exact hlen)
    (fun v hv => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact Value.WellFormedL.sanitize hD w [] (hargs w hw))
    (fun v hv => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
      exact Value.closedIn_sanitize w [])
    hlft
    (fun j hj hf => by
      have hj' : j < τs.length := by simpa only [List.length_map] using hj
      have hs := (subtypeBlock_sanitize hD).2.2 (hvars j hj' hf)
        (hargs _ (List.getElem_mem hj'))
      simpa only [List.getElem_map] using hs)
    n hmem
  exact Forgettable.of_sanitize hD hlck hwk hfs

end BorrowCheck.BC

end
