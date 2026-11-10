module

public import BorrowCheck.BC.Proofs.ForgetInversion

@[expose] public section

namespace BorrowCheck.BC

/-! # Endable sources and their structural children (proof lemmas)

`reports/bc3-hcs-design-v17.md` Revision 4, §R4.4. `EndSrc τ`: `τ` is below a type that is
endable or forgettable inside an indirection, at some enclosing shared-loan index `Α`. This is the
first disjunct of LLBCα's `endable_source`, which is independent of `Α` (`EndSrc.wrap`): the index
can always be emptied by wrapping the target in target-side shared loans
(`Subtype-SharedLoan-Right`), which endability and inside-forgettability ignore.

`EndSrc` descends into box contents, tuple components, mutable-borrow currents and loan contents
(`EndSrc.box_content`, …). The proof inverts the trans-free subtyping towards the endable or
forgettable target (`SubtypeTF.endSrcChildren`). No BC rule is changed. -/

/-- `τ` is below a type that is endable, or forgettable inside an indirection. -/
def EndSrc (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ : Value) : Prop :=
  ∃ (Α : LftSet) (τ' : Value), Subtype D Δ Γ Α τ τ' ∧
    (τ'.Endable D Δ Γ ∨ Forgettable D Δ Γ Α true τ')

/-- The structural children of `τ` that `EndSrc` descends into. -/
def EndSrcChildren (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Value → Prop
  | .box τ => EndSrc D Δ Γ τ
  | .tuple τs => ∀ τ ∈ τs, EndSrc D Δ Γ τ
  | .mutBorrow _ _ c => EndSrc D Δ Γ c
  | _ => True

theorem EndSrc.of_endable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ : Value}
    (h : τ.Endable D Δ Γ) : EndSrc D Δ Γ τ :=
  ⟨∅, τ, .refl rfl, .inl h⟩

theorem EndSrc.of_forgettable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {inside : Bool} {τ : Value} (h : Forgettable D Δ Γ Α inside τ) : EndSrc D Δ Γ τ :=
  ⟨Α, τ, .refl rfl, .inr (h.mono_inside fun _ => rfl)⟩

/-- `EndSrc` is closed downward under subtyping. -/
theorem EndSrc.of_subtype {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {σ τ : Value} (hsub : Subtype D Δ Γ Α σ τ) (h : EndSrc D Δ Γ τ) : EndSrc D Δ Γ σ := by
  obtain ⟨Α', τ', h', hτ'⟩ := h
  refine ⟨Α ∪ Α', τ', (hsub.mono_alpha Finset.subset_union_left).trans
    (h'.mono_alpha Finset.subset_union_right), ?_⟩
  rcases hτ' with hend | hf
  · exact .inl hend
  · exact .inr hf.change_alpha_inside

/-- **The index of an endable source can be emptied**, member by member, by wrapping the target in
    target-side shared loans. -/
theorem EndSrc.wrap {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (Α : LftSet) :
    ∀ (S : LftSet) {τ T : Value} {Α' : LftSet}, Subtype D Δ Γ (S ∪ Α) τ T →
      (T.Endable D Δ Γ ∨ Forgettable D Δ Γ Α' true T) →
      ∃ T', Subtype D Δ Γ Α τ T' ∧ (T'.Endable D Δ Γ ∨ Forgettable D Δ Γ Α true T') := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro τ T Α' hsub hT
      rw [Finset.empty_union] at hsub
      rcases hT with hend | hf
      · exact ⟨T, hsub, .inl hend⟩
      · exact ⟨T, hsub, .inr hf.change_alpha_inside⟩
  | insert a S _ ih =>
      intro τ T Α' hsub hT
      rw [Finset.insert_union] at hsub
      refine ih (Α' := S ∪ Α) (.shrLoanRight rfl rfl hsub) ?_
      rcases hT with hend | hf
      · exact .inl (.shrLoan rfl hend)
      · exact .inr (.shrLoan rfl hf.change_alpha_inside (.inl rfl))

/-- `EndSrc` at a given index. -/
theorem EndSrc.at {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ : Value} (h : EndSrc D Δ Γ τ)
    (Α : LftSet) :
    ∃ T, Subtype D Δ Γ Α τ T ∧ (T.Endable D Δ Γ ∨ Forgettable D Δ Γ Α true T) := by
  obtain ⟨Α₀, T, hsub, hT⟩ := h
  exact EndSrc.wrap Α Α₀ (hsub.mono_alpha Finset.subset_union_left) hT

/-- A loan's content is below the loan. -/
theorem EndSrc.mutLoan_content {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {γ : Option Lifetime} {τ : Value} (h : EndSrc D Δ Γ (.mutLoan γ τ)) : EndSrc D Δ Γ τ :=
  h.of_subtype (Α := ∅) (.mutLoanRight rfl rfl (.refl rfl))

theorem EndSrc.shrLoan_content {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {γ : Option Lifetime} {τ : Value} (h : EndSrc D Δ Γ (.shrLoan γ τ)) : EndSrc D Δ Γ τ :=
  h.of_subtype (Α := ∅) (.shrLoanRight rfl rfl (.refl rfl))

private theorem Value.Endable.endSrcChildren {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ : Value} (h : τ.Endable D Δ Γ) : EndSrcChildren D Δ Γ τ := by
  cases h with
  | box e h => subst e; exact .of_endable h
  | tuple e h =>
      subst e
      intro τ hτ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact .of_endable (h i hi)
  | mutBorrow e _ h => subst e; exact .of_endable h
  | lit e | var e | shrBorrow e | mutLoan e _ | shrLoan e _ | resBorrow e _ _ | resLoan e _ _ _
  | bot e | fnPtr e | adtPending e _ _ _ | adt e _ _ _ | cons e _ | symbolic e
  | ifThenElse e _ _ => subst e; trivial

private theorem Forgettable.endSrcChildren {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside : Bool} {τ : Value} (hD : D.WellFormed) (hw : τ.WellFormed D Δ)
    (h : Forgettable D Δ Γ Α inside τ) : EndSrcChildren D Δ Γ τ := by
  have hh := h.forgetHead hD hw
  cases τ with
  | box τ => exact .of_forgettable (Α := Α) (by simpa only [ForgetHead] using hh)
  | tuple τs =>
      simp only [ForgetHead] at hh
      exact fun τ hτ => .of_forgettable (hh τ hτ)
  | mutBorrow β p c =>
      simp only [ForgetHead] at hh
      exact .of_forgettable hh.2
  | lit | var | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | bot | fnPtr | adt | cons
  | symbolic | ifThenElse => trivial

private theorem Value.Endable.mutLoan_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Option LftVar} {τ : Value} (h : (Value.mutLoan α τ).Endable D Δ Γ) :
    τ.Endable D Δ Γ := by
  cases h with
  | mutLoan e h => cases e; exact h
  | _ => simp only [reduceCtorEq] at *

private theorem Value.Endable.shrLoan_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Option LftVar} {τ : Value} (h : (Value.shrLoan α τ).Endable D Δ Γ) :
    τ.Endable D Δ Γ := by
  cases h with
  | shrLoan e h => cases e; exact h
  | _ => simp only [reduceCtorEq] at *

/-- **The children of a source below an endable or inside-forgettable target have endable
    sources.** -/
theorem SubtypeTF.endSrcChildren {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Α : LftSet} {a T : Value} (h : SubtypeTF D Δ Γ Α a T) :
    a.WellFormed D Δ → (T.Endable D Δ Γ ∨ Forgettable D Δ Γ Α true T) →
      EndSrcChildren D Δ Γ a := by
  refine SubtypeTF.rec
    (motive_1 := fun Γ Α a T _ => a.WellFormed D Δ →
      (T.Endable D Δ Γ ∨ Forgettable D Δ Γ Α true T) → EndSrcChildren D Δ Γ a)
    (motive_2 := fun _ _ _ _ _ => True)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?covariant ?contravariant ?invariant h
  case refl =>
    intro Γ Α a T e hw hT
    subst e
    rcases hT with hend | hf
    · exact hend.endSrcChildren
    · exact hf.endSrcChildren hD hw
  case box =>
    intro Γ Α a T τ τ' e₀ e₁ hc _ hw hT
    subst e₀ e₁
    have hwT := (SubtypeTF.box (D := D) (Δ := Δ) (Γ := Γ) (Α := Α) rfl rfl hc).toSubtype.wf_fwd
      hD hw
    have hch : EndSrcChildren D Δ Γ (.box τ') := by
      rcases hT with hend | hf
      · exact hend.endSrcChildren
      · exact hf.endSrcChildren hD hwT
    exact EndSrc.of_subtype hc.toSubtype hch
  case tuple =>
    intro Γ Α a T τs τs' e₀ e₁ hlen hc _ hw hT
    subst e₀ e₁
    have hwT := (SubtypeTF.tuple (D := D) (Δ := Δ) (Γ := Γ) (Α := Α) rfl rfl hlen hc).toSubtype.wf_fwd
      hD hw
    have hch : EndSrcChildren D Δ Γ (.tuple τs') := by
      rcases hT with hend | hf
      · exact hend.endSrcChildren
      · exact hf.endSrcChildren hD hwT
    intro τ hτ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
    exact EndSrc.of_subtype (hc i hi).toSubtype (hch _ (List.getElem_mem (hlen ▸ hi)))
  case mutBorrow =>
    intro Γ Α a T α β τ_p τ'_p τ_c τ'_c e₀ e₁ hge hp hc hwp _ _ hw hT
    subst e₀ e₁
    have hwT := (SubtypeTF.mutBorrow (D := D) (Δ := Δ) (Γ := Γ) (Α := Α) rfl rfl hge hp hc
      hwp).toSubtype.wf_fwd hD hw
    have hch : EndSrcChildren D Δ Γ (.mutBorrow β τ'_p τ'_c) := by
      rcases hT with hend | hf
      · exact hend.endSrcChildren
      · exact hf.endSrcChildren hD hwT
    exact EndSrc.of_subtype hc.toSubtype hch
  case bot =>
    intro Γ Α a T τ τ_b e₀ _ hf _ _ hw _
    subst e₀
    exact hf.endSrcChildren hD hw
  case mutLoanRightForget =>
    intro Γ Α a T α τ τ' e₀ _ _ hf _ hw _
    subst e₀
    exact hf.endSrcChildren hD hw
  case mutLoanRight =>
    intro Γ Α a T α τ τ' e₀ e₁ hc ih hw hT
    subst e₀ e₁
    refine ih hw ?_
    rcases hT with hend | hf
    · exact .inl hend.mutLoan_inv
    · have hwT := (SubtypeTF.mutLoanRight (D := D) (Δ := Δ) (Γ := Γ) (Α := Α) (α := α) rfl rfl
        hc).toSubtype.wf_fwd hD hw
      have hh := hf.forgetHead hD hwT
      simp only [ForgetHead] at hh
      exact .inr hh.2.1
  case shrLoanRight =>
    intro Γ Α a T α τ τ' e₀ e₁ hc ih hw hT
    subst e₀ e₁
    refine ih hw ?_
    rcases hT with hend | hf
    · exact .inl hend.shrLoan_inv
    · have hwT := (SubtypeTF.shrLoanRight (D := D) (Δ := Δ) (Γ := Γ) (Α := Α) (α := α) rfl rfl
        hc).toSubtype.wf_fwd hD hw
      have hh := hf.forgetHead hD hwT
      simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
      exact .inr hh.2.1
  case resLoanRight =>
    intro Γ Α a T α β τ_p τ_c τ_f e₁ hd hc₀ hc₁ hc hwp hwc ih hw hT
    subst e₁
    refine ih hw ?_
    rcases hT with hend | hf
    · cases hend with
      | resLoan e _ hf' _ =>
          simp only [Value.resLoan.injEq, LftVar.monadLift_inj] at e
          obtain ⟨-, -, -, -, rfl⟩ := e
          exact .inl (.mutLoan rfl hf')
      | _ => simp only [reduceCtorEq] at *
    · have hwT := (SubtypeTF.resLoanRight (D := D) (Δ := Δ) (Γ := Γ) (Α := Α) rfl hd hc₀ hc₁ hc
        hwp hwc).toSubtype.wf_fwd hD hw
      have hh := hf.forgetHead hD hwT
      simp only [ForgetHead] at hh
      exact .inr (.mutLoan rfl hh.2.2.1 (.inl rfl))
  case resBorrowRight =>
    intro Γ Α a T α β τ_p τ_f e₁ hc hwf ih hw hT
    subst e₁
    refine ih hw ?_
    rcases hT with hend | hf
    · cases hend with
      | resBorrow e hp hd =>
          simp only [Value.resBorrow.injEq, LftVar.monadLift_inj] at e
          obtain ⟨-, rfl, rfl, rfl⟩ := e
          exact .inl (.mutBorrow rfl hd hp)
      | _ => simp only [reduceCtorEq] at *
    · have hwT := (SubtypeTF.resBorrowRight (D := D) (Δ := Δ) (Γ := Γ) (Α := Α) (α := α) rfl hc
        hwf).toSubtype.wf_fwd hD hw
      have hh := hf.forgetHead hD hwT
      simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
      exact .inr (.mutBorrow rfl hh.1 hh.2)
  case literalValue | symbolicElim | symbolicSubtype | ifThenElse | symbolicLeft | shrBorrow
    | mutLoan | shrLoan | resLoan | resBorrow | resLoanLeft | resBorrowLeft | shrLoanSubsumed
    | mutLoanDeadLeft | shrLoanDeadLeft | adt | cons | consAdt | adtStruct | adtStructAdt
    | fnPtr =>
    intros
    subst_vars
    trivial
  case covariant | contravariant | invariant => intros; trivial

/-- An endable source of a well-formed type gives endable sources of its structural children. -/
theorem EndSrc.children {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ : Value} (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) (h : EndSrc D Δ Γ τ) : EndSrcChildren D Δ Γ τ := by
  obtain ⟨Α, T, hsub, hT⟩ := h
  exact (hsub.toTransFree hD hw).endSrcChildren hD hw hT

/-- One step of the descent of `EndSrc`: a box content, a tuple component, a mutable-borrow
    current or a loan content. -/
inductive Value.SrcChild : Value → Value → Prop
  | box {τ : Value} : Value.SrcChild (.box τ) τ
  | tuple {τs : List Value} {τ : Value} : τ ∈ τs → Value.SrcChild (.tuple τs) τ
  | mutBorrow {α : Option LftVar} {p c : Value} : Value.SrcChild (.mutBorrow α p c) c
  | mutLoan {α : Option Lifetime} {τ : Value} : Value.SrcChild (.mutLoan α τ) τ
  | shrLoan {α : Option Lifetime} {τ : Value} : Value.SrcChild (.shrLoan α τ) τ

theorem Value.SrcChild.wellFormed {D : DeclCtx} {Δ : TyVarCtx} {τ τ₀ : Value}
    (h : Value.SrcChild τ τ₀) (hw : τ.WellFormed D Δ) : τ₀.WellFormed D Δ := by
  cases h with
  | box => exact Value.WellFormed.box_iff.mp hw
  | tuple hm => exact Value.WellFormed.tuple_iff.mp hw _ hm
  | mutBorrow => exact (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1
  | mutLoan => exact (Value.WellFormed.mutLoan_iff.mp hw).1
  | shrLoan => exact (Value.WellFormed.shrLoan_iff.mp hw).1

theorem EndSrc.child {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ₀ : Value}
    (hD : D.WellFormed) (hc : Value.SrcChild τ τ₀) (hw : τ.WellFormed D Δ)
    (h : EndSrc D Δ Γ τ) : EndSrc D Δ Γ τ₀ := by
  cases hc with
  | box => exact h.children hD hw
  | tuple hm => exact h.children hD hw _ hm
  | mutBorrow => exact h.children hD hw
  | mutLoan => exact h.mutLoan_content
  | shrLoan => exact h.shrLoan_content

/-- **`EndSrc.descend`** (v17.4 §R4.4): an endable source descends along box contents, tuple
    components, mutable-borrow currents and loan contents. -/
theorem EndSrc.descend {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ₀ : Value}
    (hD : D.WellFormed) (hp : Relation.ReflTransGen Value.SrcChild τ τ₀)
    (hw : τ.WellFormed D Δ) (h : EndSrc D Δ Γ τ) : EndSrc D Δ Γ τ₀ := by
  induction hp with
  | refl => exact h
  | tail hp hc ih =>
      exact EndSrc.child hD hc (Relation.ReflTransGen.rec (motive := fun x _ => x.WellFormed D Δ)
        hw (fun _ hc' hwx => hc'.wellFormed hwx) hp) ih

end BorrowCheck.BC

end
