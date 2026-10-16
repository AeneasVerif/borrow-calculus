/-
  BorrowCheck.BC.Proofs.EndableSubst — sources for instantiated field types.

  Forget constraints select the arguments required by non-pending ADT
  endability. A field may need to unfold a Forgettable-Struct to obtain an
  endable source; literal field endability is not preserved by folding.
-/
module

public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.Substitution

@[expose] public section

namespace BorrowCheck.BC

/-- Read a positional forget-clause premise at a named type variable. -/
theorem TyVarForget.tyArg {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {T_d : TypeDecl} {τs : List Value}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    (hlenτ : T_d.typeVars.length = τs.length)
    (h : ∀ j (hj : j < τs.length),
        T_d.forget[j]? = some true → Forgettable D Δ Γ Α false τs[j])
    {a : String} (hb : TyVarForget T_d.tyVarCtx a) :
    Forgettable D Δ Γ Α false ((T_d.tyArg τs a).getD (.var a)) := by
  simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at hb
  rcases hb with ⟨i, hi, C, _, hmove⟩ | ⟨i, hi, hvar, heq⟩
  · exact absurd hmove.2 (by simp)
  · simp only [TyVarConstraint.mk.injEq, and_true] at heq
    have hname := heq
    subst hname
    rw [TypeDecl.tyArg_getElem hnd hi,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact h i (by omega) hvar

/-- The Forget-selected endability premise, read at a named type variable. -/
theorem Values.EndableSel.tyArg {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {τs : List Value}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    (hlenτ : T_d.typeVars.length = τs.length)
    (h : Values.EndableSel D Δ Γ τs T_d.forget) {a : String}
    (ha : TyVarForget T_d.tyVarCtx a) :
    Value.Endable D Δ Γ ((T_d.tyArg τs a).getD (.var a)) := by
  simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at ha
  rcases ha with ⟨i, hi, C, _, hmove⟩ | ⟨i, hi, hvar, heq⟩
  · exact absurd hmove.2 (by simp)
  · simp only [TyVarConstraint.mk.injEq, and_true] at heq
    subst a
    rw [TypeDecl.tyArg_getElem hnd hi,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact h.get i (by omega) hvar

/-! ### Liveness of instantiated field types -/



/-- `Value.AllValidLifetimes` implies liveness of every lifetime the value mentions. -/
theorem Value.lifetimes_allLive {Γ : LftCtx} :
    ∀ {τ : Value}, Value.AllValidLifetimes Γ τ →
      ∀ α ∈ τ.lifetimes, LftLive Γ α := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

/-- A locally closed value whose free lifetimes are all live has valid lifetimes. -/
theorem Value.allLive_of_lifetimes {Γ : LftCtx} :
    ∀ (τ : Value), τ.Closed → (∀ α ∈ τ.lifetimes, LftLive Γ α) →
      Value.AllValidLifetimes Γ τ := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem Value.AllValidLifetimes.of_lifetimes_subset {Γ : LftCtx} {τ : Value}
    (hlc : τ.Closed) (h : τ.lifetimes ⊆ Γ.live) : Value.AllValidLifetimes Γ τ :=
  Value.allLive_of_lifetimes τ hlc (fun _ ha => h ha)

/-! ### Shifting bound lifetimes -/

/-- The arities `A'` are `A` with one binder inserted at depth `c`. -/
def ShiftArities (c : Nat) (A A' : List Nat) : Prop :=
  ∀ d, A[d]? = A'[if c ≤ d then d + 1 else d]?

theorem ShiftArities.cons {c n : Nat} {A A' : List Nat}
    (hA : ShiftArities c A A') : ShiftArities (c + 1) (n :: A) (n :: A') := by
  intro d
  match d with
  | 0 => simp
  | d + 1 =>
      have hd := hA d
      by_cases hc : c ≤ d
      · simp only [hc, if_true] at hd
        simp only [Nat.add_le_add_iff_right, hc, if_true, List.getElem?_cons_succ, hd]
      · simp only [hc, if_false] at hd
        simp only [Nat.add_le_add_iff_right, hc, if_false, List.getElem?_cons_succ, hd]

theorem ShiftArities.zero (m : Nat) (A : List Nat) :
    ShiftArities 0 A (m :: A) := by
  intro d
  simp

theorem ShiftArities.nil (c : Nat) : ShiftArities c [] [] := by
  intro d
  simp


/-! ### Validity of instantiated declared types -/

private theorem TypeDecl.substLftVar_LC {Γ : LftCtx} {T_d : TypeDecl} {αs : List (Option LftVar)}
    (hαs : ∀ α ∈ αs, LftLiveOpt Γ α)
    {a : Option LftVar} (ha : LftVar.Closed a) :
    LftVar.Closed (T_d.substLftVar αs a) := by
  rcases a with _ | ⟨α⟩ | b
  · trivial
  · simp only [TypeDecl.substLftVar]
    rcases TypeDecl.lftArg_eq_none_or_mem (T_d := T_d) (αs := αs) (α := α) with h | h
    · rw [h]; trivial
    · have hv := hαs _ h
      match hm : T_d.lftArg αs α with
      | none => trivial
      | some (.free _) => trivial
      | some (.bound _) => rw [hm] at hv; exact hv
  · exact ha

/-- **Instantiation keeps lifetimes valid.** The bound lifetimes of the
    declared type are valid in some context `Γ'` (the free lifetimes of a
    declared type are its own binders, which are replaced), and the arguments
    are valid in `Γ`. -/
theorem Value.substDecl_allValid {Γ Γ' : LftCtx} {T_d : TypeDecl} :
    ∀ (f : Value) {αs : List (Option LftVar)} {τs : List Value},
      f.AllValidLifetimes Γ' → (∀ α ∈ αs, LftLiveOpt Γ α) →
        Values.AllValidLifetimes Γ τs →
          (f.substDecl T_d αs τs).AllValidLifetimes Γ := by
  intro f
  induction f using Value.induct with
  | lit | symbolic | bot =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | var a =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | tuple vs ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | mutBorrow α τ_p τ_c ihp ihc =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resBorrow α τ_p β τ_f ihp ihf =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | box τ ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | adt U βs υs ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cons U n υs ws ihυ ihw =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | fnPtr n C υs τ ihs ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry

/-- The fields of a well-formed declaration are locally closed. -/
theorem TypeDecl.ctor_fields_LC {D : DeclCtx} (hD : D.WellFormed)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) (n : Nat)
    {f : Value} (hf : f ∈ (T_d.ctor n).fields) : f.ClosedIn [] := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  exact ((hD.1 T T_d hd).2.1 _ hctor i hi).closed

/-- A locally closed declared type has valid lifetimes in the context whose live
    lifetimes are its own. -/
theorem Value.allValid_own {f : Value} (hf : f.ClosedIn []) :
    f.AllValidLifetimes
      { live := f.lifetimes, frozen := ∅, constraints := ∅,
        frozenLive := by simp, liveValid := by simp } :=
  Value.allLive_of_lifetimes f hf (fun _ ha => ha)

/-- **Every instantiated field type of a live folded ADT is live.**

    A declared field type mentions only the declaration's own binders, so after
    substitution it can only mention lifetimes coming from the ADT's lifetime
    arguments or from its type arguments -- all of which are live. -/
theorem TypeDecl.fieldTypes_allLive {D : DeclCtx} (hD : D.WellFormed)
    {T : String} {Γ : LftCtx} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d)
    {αs : List (Option LftVar)} {τs : List Value}
    (hαs : ∀ α ∈ αs, LftLiveOpt Γ α) (hτs : Values.AllValidLifetimes Γ τs)
    (n : Nat) {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs) :
    Value.AllValidLifetimes Γ τ := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hτ
  exact Value.substDecl_allValid f (Value.allValid_own (TypeDecl.ctor_fields_LC hD hd n hf))
    hαs hτs

private theorem Value.substDecl_allLive {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs : List (Option LftVar)} {τs : List Value}
    (hαs : ∀ α ∈ αs, LftLiveOpt Γ α) (hτs : Values.AllValidLifetimes Γ τs)
    (f : Value) (hf : f.AllValidLifetimes Γ') : (f.substDecl T_d αs τs).AllValidLifetimes Γ :=
  Value.substDecl_allValid f hf hαs hτs



private theorem Forgettable.substDecl_endable_equiv
    {D : DeclCtx} {Δ Δ_d : TyVarCtx} {Γ Γ₀ : LftCtx}
    {T_d : TypeDecl} {αs : List (Option LftVar)} {τs : List Value}
    (hD : D.WellFormed)
    (hαs : ∀ α ∈ αs, LftLiveOpt Γ₀ α)
    (hτs : Values.AllValidLifetimes Γ₀ τs)
    (hvars : ∀ a, TyVarForget Δ_d a →
      ((T_d.tyArg τs a).getD (.var a)).Endable D Δ Γ)
    {Γ_d : LftCtx} {Α : LftSet} {inside : Bool} {f : Value}
    (hf : Forgettable D Δ_d Γ_d Α inside f) :
    (∀ a ∈ Γ_d.live, ¬ LftDead Γ (T_d.lftArg αs a)) →
    f.AllValidLifetimes Γ_d → f.noEmptyLifetime →
    ∃ f', EquivType D Δ Γ (f.substDecl T_d αs τs) f' ∧
      f'.Endable D Δ Γ ∧ f'.AllValidLifetimes Γ₀ := by
  let P : Value → Prop := fun f =>
    ∀ Γ_v : LftCtx, (∀ a ∈ Γ_v.live, ¬ LftDead Γ (T_d.lftArg αs a)) →
      f.AllValidLifetimes Γ_v → f.noEmptyLifetime →
      ∃ f', EquivType D Δ Γ (f.substDecl T_d αs τs) f' ∧
        f'.Endable D Δ Γ ∧ f'.AllValidLifetimes Γ₀
  let Q : Value → Prop := fun f =>
    match f with
    | .mutLoan _ τ => P τ
    | .mutBorrow _ _ τ_c => P τ_c
    | _ => True
  suffices h : P f ∧ Q f from h.1 Γ_d
  refine Forgettable.recSub (t := hf)
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ f _ => P f ∧ Q f)
    ?refl ?transRule ?literalValue ?subMutBorrow ?shrBorrow ?subMutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight
    ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?forgetVar ?forgetBox ?forgetTuple ?forgetLit ?forgetMutBorrow ?forgetShrBorrow
    ?forgetMutLoan ?forgetShrLoan ?forgetResBorrow ?forgetResLoan
    ?forgetAdt ?forgetCons ?forgetStruct ?forgetBot ?forgetFnPtr
    ?forgetSymbolic ?forgetIfThenElse
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fnPtr => intros; trivial
  case forgetFnPtr =>
      intro Γ_d Α inside f n C τs τ ht
      subst_vars
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      exact ⟨_, ⟨.refl rfl, .refl rfl⟩,
        by simp only [Value.substDecl, Value.Endable],
        Value.substDecl_allLive hαs hτs _ hl⟩
  case forgetSymbolic =>
      intros; rename_i he
      subst_vars
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      exact ⟨_, ⟨.refl rfl, .refl rfl⟩,
        by simp only [Value.substDecl, Value.Endable],
        Value.substDecl_allLive hαs hτs _ hl⟩
  case forgetIfThenElse =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case resLoanActivate => intros; trivial
  case resBorrowActivate => intros; trivial
  case resLoanDeadRight => intros; trivial
  case resBorrowRight => intros; trivial
  case forgetResLoan =>
      intro Γ_d Α inside f α β τ_p τ_c τ_f ht hcurrent hfuture ihc ihf
      subst f
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      obtain ⟨τ'_c, hc, hec, hlc⟩ := ihc.2 Γ_v htarget hl.2.2.2.1 hn.2.2.2.1
      obtain ⟨τ'_f, hf, hef, hlf⟩ := ihf.2 Γ_v htarget hl.2.2.2.2 hn.2.2.2.2
      have hnot : ¬ LftDead Γ (T_d.substLftVar αs α) := by
        rcases α with _ | (α | b)
        · exact (hn.1 rfl).elim
        · exact htarget α hl.1
        · intro hd; cases hd
      refine ⟨.resLoan (T_d.substLftVar αs α) (τ_p.substDecl T_d αs τs)
        τ'_c (T_d.substLftVar αs β) τ'_f, ?_, ?_, ?_⟩
      · exact ⟨.resLoan (by simp only [Value.substDecl]) rfl
            (.refl rfl) (.refl rfl) (.refl rfl) hc.1.of_empty_alpha hf.1,
          .resLoan rfl (by simp only [Value.substDecl])
            (.refl rfl) (.refl rfl) (.refl rfl) hc.2.of_empty_alpha hf.2⟩
      · exact ⟨hec, hef, fun hd => (hnot hd).elim⟩
      · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  case forgetResBorrow =>
      intro Γ_d Α inside f α β τ_p τ_f ht hcurrent ih
      subst f
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      obtain ⟨τ'_p, hp, hep, hlp⟩ := ih.2 Γ_v htarget hl.2.2.1 hn.2.2.1
      have hnot : ¬ LftDead Γ (T_d.substLftVar αs β) := by
        rcases β with _ | (β | b)
        · exact (hn.2.1 rfl).elim
        · exact htarget β hl.2.1
        · intro hd; cases hd
      refine ⟨.resBorrow (T_d.substLftVar αs α) τ'_p
        (T_d.substLftVar αs β) (τ_f.substDecl T_d αs τs), ?_, ?_, ?_⟩
      · exact ⟨.resBorrow (by simp only [Value.substDecl]) rfl
            (.refl rfl) (.refl rfl) hp.1.of_empty_alpha (.refl rfl),
          .resBorrow rfl (by simp only [Value.substDecl])
            (.refl rfl) (.refl rfl) hp.2.of_empty_alpha (.refl rfl)⟩
      · exact ⟨hep, fun hd => (hnot hd).elim⟩
      · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  case refl => intros; trivial
  case transRule => intros; trivial
  case subMutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case subMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanSubsumed => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
  case mutLoanDeadLeft => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case mutLoanRight => intros; trivial
  case mutLoanSame => intros; trivial
  case shrLoanRight => intros; trivial
  case adt => intros; trivial
  case cons => intros; trivial
  case consAdt => intros; trivial
  case adtStruct => intros; trivial
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case forgetVar =>
      intro Γ_d Α inside f a ht hv
      subst_vars
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      exact ⟨_, ⟨.refl rfl, .refl rfl⟩,
        by simpa only [Value.substDecl] using hvars _ hv,
        Value.substDecl_allLive hαs hτs _ hl⟩
  case forgetBox =>
      intro Γ_d Α inside f τ ht hforget ih
      subst f
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      obtain ⟨τ', heq, hend, hl'⟩ := ih.1 Γ_v htarget hl hn
      refine ⟨.box τ', ?_, ?_, ?_⟩
      · exact ⟨.box (by simp only [Value.substDecl]) rfl heq.1,
          .box rfl (by simp only [Value.substDecl]) heq.2⟩
      · simpa only [Value.Endable] using hend
      · simpa only [Value.AllValidLifetimes] using hl'
  case forgetTuple =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case forgetLit =>
      intro Γ_d Α inside f l ht
      subst_vars
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      exact ⟨_, ⟨.refl rfl, .refl rfl⟩,
        by simp only [Value.substDecl, Value.Endable],
        Value.substDecl_allLive hαs hτs _ hl⟩
  case forgetMutBorrow =>
      intro Γ_d Α inside f β p c ht hsub hforget ihsub ih
      subst f
      refine ⟨?_, ih.1⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      obtain ⟨c', heq, hend, hl'⟩ := ih.1 Γ_v htarget hl.2.2 hn.2.2
      have hnot : ¬ LftDead Γ (T_d.substLftVar αs β) := by
        rcases β with _ | (β | b)
        · exact (hn.1 rfl).elim
        · exact htarget β hl.1
        · intro hd; cases hd
      refine ⟨.mutBorrow (T_d.substLftVar αs β) (p.substDecl T_d αs τs) c',
        ?_, ?_, ?_⟩
      · exact ⟨.mutBorrow (by simp only [Value.substDecl]) rfl
            (.refl rfl) (.refl rfl) heq.1.of_empty_alpha,
          .mutBorrow rfl (by simp only [Value.substDecl])
            (.refl rfl) (.refl rfl) heq.2.of_empty_alpha⟩
      · exact ⟨fun hd => (hnot hd).elim, hend⟩
      · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  case forgetShrBorrow =>
      intro Γ_d Α inside f β τ ht
      subst_vars
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      exact ⟨_, ⟨.refl rfl, .refl rfl⟩,
        by simp only [Value.substDecl, Value.Endable],
        Value.substDecl_allLive hαs hτs _ hl⟩
  case forgetMutLoan =>
      intro Γ_d Α inside f β τ ht hforget hallow ih
      subst f
      refine ⟨?_, ih.1⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      obtain ⟨τ', heq, hend, hl'⟩ := ih.1 Γ_v htarget hl.2 hn.2
      refine ⟨.mutLoan (T_d.substLftVar αs β) τ', ?_, ?_, ?_⟩
      · exact ⟨.mutLoan (by simp only [Value.substDecl]) rfl (.refl rfl) heq.1,
          .mutLoan rfl (by simp only [Value.substDecl]) (.refl rfl) heq.2⟩
      · simpa only [Value.Endable] using hend
      · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  case forgetShrLoan =>
      intro Γ_d Α inside f β τ ht hforget hallow ih
      subst f
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      obtain ⟨τ', heq, hend, hl'⟩ := ih.1 Γ_v htarget hl.2 hn.2
      refine ⟨.shrLoan (T_d.substLftVar αs β) τ', ?_, ?_, ?_⟩
      · exact ⟨.shrLoan (by simp only [Value.substDecl]) rfl (.refl rfl)
            (heq.1.mono_alpha (Finset.empty_subset _)),
          .shrLoan rfl (by simp only [Value.substDecl]) (.refl rfl)
            (heq.2.mono_alpha (Finset.empty_subset _))⟩
      · simpa only [Value.Endable] using hend
      · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  case forgetAdt =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case forgetCons =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case forgetStruct =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case forgetBot =>
      intro Γ_d Α inside f τ ht
      subst_vars
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      exact ⟨_, ⟨.refl rfl, .refl rfl⟩,
        by simp only [Value.substDecl, Value.Endable],
        Value.substDecl_allLive hαs hτs _ hl⟩

private theorem Value.lifetimes_subset_allLifetimes (f : Value) :
    f.lifetimes ⊆ f.allLifetimes := by
  induction f using Value.induct with
  | symbolic => simp only [Value.lifetimes, Finset.empty_subset]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.lifetimes, Value.allLifetimes]
      exact Finset.union_subset_union ih₀ ih₁
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      simp only [Value.lifetimes, Value.allLifetimes]
      exact Finset.union_subset_union
        (Finset.union_subset_union
          (Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) ihp) ihc)
          (Finset.Subset.refl _)) ihf
  | resBorrow _ _ _ _ ihp ihf =>
      simp only [Value.lifetimes, Value.allLifetimes]
      exact Finset.union_subset_union
        (Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) ihp)
          (Finset.Subset.refl _)) ihf
  | lit => simp only [Value.lifetimes, Finset.empty_subset]
  | var => simp only [Value.lifetimes, Finset.empty_subset]
  | tuple fs ih =>
      simp only [Value.lifetimes, Value.allLifetimes]
      intro a ha
      rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨g, hg, hag⟩
      · simp at ha
      · exact Values.mem_foldl_allLifetimes hg (ih g hg hag)
  | mutBorrow β p c ihp ihc =>
      simp only [Value.lifetimes, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) ihp) ihc
  | shrBorrow β τ ih =>
      simp only [Value.lifetimes, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.Subset.refl _) ih
  | mutLoan β τ ih =>
      simp only [Value.lifetimes, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.Subset.refl _) ih
  | shrLoan β τ ih =>
      simp only [Value.lifetimes, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.Subset.refl _) ih
  | box τ ih => simpa only [Value.lifetimes, Value.allLifetimes] using ih
  | adt U βs fs ih =>
      simp only [Value.lifetimes, Value.allLifetimes]
      apply Finset.union_subset_union (Finset.Subset.refl _)
      intro a ha
      rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨g, hg, hag⟩
      · simp at ha
      · exact Values.mem_foldl_allLifetimes hg (ih g hg hag)
  | cons U n us fs ihu ihf =>
      simp only [Value.lifetimes, Value.allLifetimes]
      intro a ha
      apply Finset.mem_union_right
      rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨g, hg, hag⟩
      · simp at ha
      · exact Values.mem_foldl_allLifetimes hg (ihf g hg hag)
  | bot τ ih => simp only [Value.lifetimes, Finset.empty_subset]
  | fnPtr n C fs f ihs ih =>
      simp only [Value.lifetimes, Value.allLifetimes]
      refine Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) ?_) ih
      intro a ha
      rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨g, hg, hag⟩
      · simp at ha
      · exact Values.mem_foldl_allLifetimes hg (ihs g hg hag)

/-- A field of a non-pending endable ADT has an equivalent endable,
source-live witness. Struct unfolding may be needed; literal field
endability is not required. -/
theorem TypeDecl.fieldTypes_endable_equiv {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ₀ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option LftVar)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hlenα : T_d.lifetimes.length = αs.length)
    (hlenτ : T_d.typeVars.length = τs.length)
    (hnot : ¬ AdtLftPending Γ αs)
    (hsel : Values.EndableSel D Δ Γ τs T_d.forget)
    (hαs : ∀ α ∈ αs, LftLiveOpt Γ₀ α)
    (hτs : Values.AllValidLifetimes Γ₀ τs)
    (n : Nat) {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs) :
    ∃ τ', EquivType D Δ Γ τ τ' ∧
      τ'.Endable D Δ Γ ∧ τ'.AllValidLifetimes Γ₀ := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hτ
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  have hcon := (hD.1 T T_d hd).1
  apply Forgettable.substDecl_endable_equiv hD hαs hτs
    (fun a ha => Values.EndableSel.tyArg hcon.2.2.2.2.1 hlenτ hsel ha)
    ((hD.1 T T_d hd).2.2.2.2.2.1 _ hctor f hf)
  · intro a ha hdead
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp
      (TypeDecl.lftArg_mem ha hlenα)
    exact hnot ⟨i, hi, heq ▸ hdead⟩
  · refine Value.allLive_of_lifetimes f (TypeDecl.ctor_fields_LC hD hd n hf) (fun a ha => ?_)
    exact (hcon.1 _ hctor f hf).1 (f.lifetimes_subset_allLifetimes ha)
  · exact hcon.2.1 _ hctor f hf

end BorrowCheck.BC

end
