/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedSnapErase — BC's shared-loan erasure pullback
  (`BC/Proofs/SnapErase.lean`) along the mixed subtyping `⊢_G`.

  The erasure judgement `SnapErasure` is BC's, read in the underlying BC context of `Γ`
  (its lifetime premises are those of `⊢_G`). The pullback `SubtypeMixed.erasure_pullbackRec`
  lifts an erasure of the target of a mixed subtyping derivation to an erasure of its
  source; its corollary `SubtypeMixed.guidedEraseRec` is the guided erasure (GL) consumed by
  the reserved-loan case of the backward transport.
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedTransFree
public import BorrowCheck.Tactics.PolarityCirc
public import BorrowCheck.BC.Proofs.SnapErase

@[expose] public section

namespace BorrowCheck.BC

open BorrowCheck.LLBCA (SubtypeMixed SubtypeMixedV SharedSubtypeMixed SharedSubtypeMixedV
  ForgettableMixed)

/-- `SubtypeMixed-Trans`, as BC's `Subtype.trans`. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixed.trans {D : DeclCtx} {Δ : LLBCA.TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {Α : LftSet} {a b c : Value}
    (h₀ : SubtypeMixed D Δ Γ G .circ Α a b) (h₁ : SubtypeMixed D Δ Γ G .circ Α b c) :
    SubtypeMixed D Δ Γ G .circ Α a c :=
  .transRule h₀ h₁

theorem _root_.BorrowCheck.LLBCA.ForgettableMixed.snapErasure {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Gh : Finset Lifetime} {Γ : LLBCA.LftCtx} {A : LftSet}
    {ins : Bool} {x : Value} (h : ForgettableMixed D Δ Γ Gh .circ A ins x) {F G : LftSet}
    (hc : LftCovers Γ A F G) :
    ∃ x', SnapErasure D Γ F x x' ∧ ForgettableMixed D Δ Γ Gh .circ G ins x' := by
  refine @ForgettableMixed.rec D Δ
    (motive_1 := fun _ _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    (motive_3 := fun Γ Gh ε A ins x _ => ε = .circ → ∀ F G : LftSet, LftCovers Γ A F G →
      ∃ x', SnapErasure D Γ F x x' ∧ ForgettableMixed D Δ Γ Gh .circ G ins x')
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse
    _ _ _ _ _ _ h rfl F G hc
  case refl => pn_circ_intros; trivial
  case transRule => pn_circ_intros; trivial
  case literalValue => pn_circ_intros; trivial
  case mutBorrow => pn_circ_intros; trivial
  case shrBorrow => pn_circ_intros; trivial
  case mutLoan => pn_circ_intros; trivial
  case shrLoan => pn_circ_intros; trivial
  case resBorrow => pn_circ_intros; trivial
  case resBorrowActivate => pn_circ_intros; trivial
  case resBorrowRight => pn_circ_intros; trivial
  case resLoan => pn_circ_intros; trivial
  case resLoanActivate => pn_circ_intros; trivial
  case resLoanDeadRight => pn_circ_intros; trivial
  case shrLoanSubsumed => pn_circ_intros; trivial
  case box => pn_circ_intros; trivial
  case tuple => pn_circ_intros; trivial
  case bot => pn_circ_intros; trivial
  case mutLoanDeadLeft => pn_circ_intros; trivial
  case shrLoanDeadLeft => pn_circ_intros; trivial
  case mutLoanRight => pn_circ_intros; trivial
  case mutLoanSame => pn_circ_intros; trivial
  case shrLoanRight => pn_circ_intros; trivial
  case adt => pn_circ_intros; trivial
  case cons => pn_circ_intros; trivial
  case consAdt => pn_circ_intros; trivial
  case adtStruct => pn_circ_intros; trivial
  case fnPtrPos => pn_circ_absurd
  case fnPtrLink => pn_circ_absurd
  case fnPtrNegKill => pn_circ_absurd
  case fnPtrNegLocal => pn_circ_absurd
  case symbolicElim => pn_circ_intros; trivial
  case symbolicSubtype => pn_circ_intros; trivial
  case ifThenElse => pn_circ_intros; trivial
  case covariant => pn_circ_intros; trivial
  case contravariant => pn_circ_intros; trivial
  case invariant => pn_circ_intros; trivial
  case fVar =>
      pn_circ_intros; rename_i hv hcon F G _
      exact ⟨_, .refl, .var hv hcon⟩
  case fBox =>
      pn_circ_intros; rename_i hv hf _ F G _
      exact ⟨_, .refl, .box hv hf.change_alpha_inside⟩
  case fTuple =>
      pn_circ_intros; rename_i τs hv _ ih F G hc
      subst hv
      obtain ⟨ys, hys, hP⟩ := SnapErasure.exists_list (n := τs.length)
        (P := fun i y => ∀ hi : i < τs.length, SnapErasure D _ F τs[i] y ∧
          ForgettableMixed D Δ _ _ .circ G _ y)
        (fun i hi => by
          obtain ⟨y, hy, hf⟩ := ih i hi F G hc
          exact ⟨y, fun _ => ⟨hy, hf⟩⟩)
      exact ⟨.tuple ys, .tuple hys.symm (fun i hi => (hP i (by omega) hi).1),
        .tuple rfl (fun i hi => (hP i hi (by omega)).2)⟩
  case fLit =>
      pn_circ_intros; rename_i hv F G _
      exact ⟨_, .refl, .lit hv⟩
  case fMutBorrow =>
      pn_circ_intros; rename_i hv hsub hinner _ _ F G _
      exact ⟨_, .refl, .mutBorrow hv hsub hinner⟩
  case fShrBorrow =>
      pn_circ_intros; rename_i hv F G _
      exact ⟨_, .refl, .shrBorrow hv⟩
  case fMutLoan =>
      pn_circ_intros; rename_i hv _ hallow ih F G hc
      subst hv
      obtain ⟨τ', hτ, hf⟩ := ih F G hc
      exact ⟨_, .mutLoan hτ, .mutLoan rfl hf hallow⟩
  case fShrLoan =>
      pn_circ_intros; rename_i hv _ hallow ih F G hc
      subst hv
      obtain ⟨τ', hτ, hf⟩ := ih F G hc
      rcases hallow with hins | hdead | ⟨γ, hγ, hle⟩
      · exact ⟨_, .shrLoanKeep hτ, .shrLoan rfl hf (Or.inl hins)⟩
      · exact ⟨_, .shrLoanKeep hτ, .shrLoan rfl hf (Or.inr (Or.inl hdead))⟩
      · rcases hc γ hγ with ⟨c, hc', hγc⟩ | ⟨c, hc', hγc⟩
        · exact ⟨τ', .shrLoanDrop ⟨c, hc', .trans hle hγc⟩ hτ, hf⟩
        · exact ⟨_, .shrLoanKeep hτ,
            .shrLoan rfl hf (Or.inr (Or.inr ⟨c, hc', .trans hle hγc⟩))⟩
  case fResBorrow =>
      pn_circ_intros; rename_i hv _ ih F G hc
      subst hv
      obtain ⟨m, hm, hf⟩ := ih F G hc
      obtain ⟨p', rfl, hp⟩ := hm.inv_mutBorrow
      exact ⟨_, .resBorrow hp, .resBorrow rfl hf⟩
  case fResLoan =>
      pn_circ_intros; rename_i hv _ _ ihc ihf F G hc
      subst hv
      obtain ⟨m, hm, hfm⟩ := ihc F G hc
      obtain ⟨c', rfl, hc'⟩ := hm.inv_mutBorrow
      obtain ⟨l, hl, hfl⟩ := ihf F G hc
      obtain ⟨f', rfl, hf'⟩ := hl.inv_mutLoan
      exact ⟨_, .resLoan hc' hf', .resLoan rfl hfm hfl⟩
  case fAdt =>
      pn_circ_intros; rename_i hv hd hlenα hlenτ hlft hfields hbc _ F G _
      exact ⟨_, .refl, .adt hv hd hlenα hlenτ hlft hfields hbc⟩
  case fCons =>
      pn_circ_intros; rename_i T T_d n τs υs hv hd hlenτ hn hlenυ _ ih F G hc
      subst hv
      obtain ⟨ys, hys, hP⟩ := SnapErasure.exists_list (n := υs.length)
        (P := fun k y => ∀ hk : k < υs.length, SnapErasure D _ F υs[k] y ∧
          ForgettableMixed D Δ _ _ .circ G _ y)
        (fun k hk => by
          obtain ⟨y, hy, hf⟩ := ih k hk F G hc
          exact ⟨y, fun _ => ⟨hy, hf⟩⟩)
      exact ⟨.cons T n τs ys, .cons hys.symm (fun k hk => (hP k (by omega) hk).1),
        .cons rfl hd hlenτ hn (by omega) (fun k hk => (hP k hk (by omega)).2)⟩
  case fStruct =>
      pn_circ_intros; rename_i T T_d αs τs τf hv hd hlenα hlenτ hone hτf _ ih F G hc
      subst hv hτf
      obtain ⟨ys, hys, hP⟩ := SnapErasure.exists_list
        (n := (T_d.fieldTypes 0 αs τs).length)
        (P := fun k y => ∀ hk : k < (T_d.fieldTypes 0 αs τs).length,
          SnapErasure D _ F (T_d.fieldTypes 0 αs τs)[k] y ∧ ForgettableMixed D Δ _ _ .circ G _ y)
        (fun k hk => by
          obtain ⟨y, hy, hf⟩ := ih k hk F G hc
          exact ⟨y, fun _ => ⟨hy, hf⟩⟩)
      have hlf : (T_d.fieldTypes 0 αs τs).length = (T_d.ctor 0).fields.length := by
        simp [TypeDecl.fieldTypes]
      exact ⟨.cons T 0 τs ys,
        .unfold hd hone hlenα.symm hys.symm (fun k hk => (hP k (by omega) hk).1),
        .cons rfl hd hlenτ (by omega) (by omega) (fun k hk => (hP k hk (by omega)).2)⟩
  case fBot =>
      pn_circ_intros; rename_i hv F G _
      exact ⟨_, .refl, .bot hv⟩
  case fSymbolic =>
      pn_circ_intros; rename_i hv F G _
      exact ⟨_, .refl, .symbolic hv⟩
  case fnPtr => pn_circ_intros; trivial
  case fFnPtr =>
      pn_circ_intros; rename_i hv F G _
      exact ⟨_, .refl, .fnPtr hv⟩
  case fIfThenElse =>
      pn_circ_intros; rename_i hv _ _ ih₀ ih₁ F G hc
      subst hv
      obtain ⟨τ₀, h₀, hf₀⟩ := ih₀ F G hc
      obtain ⟨τ₁, h₁, hf₁⟩ := ih₁ F G hc
      exact ⟨_, .ifThenElse h₀ h₁, .ifThenElse rfl hf₀ hf₁⟩

/-! ### Erasure inside a declared field type

The `Subtype-Adt` case of the pullback compares two instantiations of the same
declared field types. An erasure of the target instantiation follows the shape
of the declared type (erasure never enters a contravariant position), except at
a type variable, where it is an erasure of the corresponding target argument,
and at a nested single-constructor ADT, where it unfolds into the nested
declaration. The induction is therefore on the erasure, not on the type. -/

theorem SnapErasure.pullback_varM {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Gh : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hargs : ∀ j (hj : j < T_d.typeVars.length), .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ (F G : LftSet) (b' : Value), SnapErasure D Γ F (tyD T_d τs' j hj) b' →
      ∃ a', SnapErasure D Γ F (tyD T_d τs j hj) a' ∧ SubtypeMixed D Δ Γ Gh .circ G a' b')
    {F₁ : LftSet} {t t' : Value} (E : SnapErasure D Γ F₁ t t')
    {i : Nat} (hi : i < T_d.typeVars.length) (hle : .covariant ≤ (T_d.typeVars[i]).variance)
    (hf : (Value.var (T_d.typeVars[i]).name).substDecl T_d (αs'.map LftVar.ofOpt) τs' = t)
    {F₂ : LftSet} (hF : ∀ a ∈ F₁, LftSubsumed Γ F₂ a) (G : LftSet) :
    ∃ e, SnapErasure D Γ F₂
        ((Value.var (T_d.typeVars[i]).name).substDecl T_d (αs.map LftVar.ofOpt) τs) e ∧
      SubtypeMixed D Δ Γ Gh .circ G e t' := by
  subst hf
  simp only [tyD] at hargs
  simp only [Value.substDecl] at E ⊢
  obtain ⟨a', ha, hs⟩ := hargs i hi hle F₁ G t' E
  exact ⟨a', ha.mono hF, hs⟩

/-- No declared type is a conditional. -/
private theorem WfVariance.not_ifThenElse {D : DeclCtx} {shared : Bool} {p : Variance}
    {T_d : TypeDecl} {s : SymbolId} {a b : Value} :
    ¬ WfVariance D shared p T_d (.ifThenElse s a b) := by
  intro h
  cases h with
  | var _ heq => cases heq
  | lit heq => cases heq
  | tuple heq => cases heq
  | mutBorrow heq => cases heq
  | shrBorrow heq => cases heq
  | mutLoan heq => cases heq
  | resBorrow heq => cases heq
  | resLoan heq => cases heq
  | shrLoanRegular heq => cases heq
  | shrLoanShared heq => cases heq
  | box heq => cases heq
  | adt heq => cases heq
  | cons heq => cases heq
  | fnPtr heq => cases heq
  | bot heq => cases heq

/-- An instantiated declared binder, read in the lifted form of a borrow. -/
private theorem substLftVar_name (T_d : TypeDecl) (αs : List (Option Lifetime)) (a : Lifetime) :
    T_d.substLftVar (αs.map LftVar.ofOpt) (some (LftVar.free a)) =
      (T_d.lftArg αs a >>= fun β => pure (LftVar.free β)) := by
  exact TypeDecl.substLftVar_bind T_d αs (some a)

private theorem substLftVar_name_eq {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {a : Lifetime} {αt : Option Lifetime}
    (h : T_d.substLftVar (αs.map LftVar.ofOpt) (some (LftVar.free a)) =
      (αt >>= fun β => pure (LftVar.free β))) :
    αt = T_d.lftArg αs a := by
  rw [substLftVar_name, LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt] at h
  exact (LftVar.ofOpt_inj.mp h).symm

/-- The type-variable case of `SnapErasure.pullback_substDeclM`, read off the
    well-formedness bundle of the declared type. -/
private theorem SnapErasure.pullback_var_wfM {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Gh : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hargs : ∀ j (hj : j < T_d.typeVars.length), .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ (F G : LftSet) (b' : Value), SnapErasure D Γ F (tyD T_d τs' j hj) b' →
      ∃ a', SnapErasure D Γ F (tyD T_d τs j hj) a' ∧ SubtypeMixed D Δ Γ Gh .circ G a' b')
    {F₁ : LftSet} {t t' : Value} (E : SnapErasure D Γ F₁ t t') {a : String}
    (hv : WfDeclTy D false .covariant T_d (.var a))
    (hf : (Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' = t)
    {F₂ : LftSet} (hF : ∀ x ∈ F₁, LftSubsumed Γ F₂ x) (G : LftSet) :
    ∃ e, SnapErasure D Γ F₂ ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs) e ∧
      SubtypeMixed D Δ Γ Gh .circ G e t' := by
  cases hv.variance with
  | var hi heq hname hle =>
      cases heq
      subst hname
      exact SnapErasure.pullback_varM hargs E hi hle hf hF G
  | lit heq => cases heq
  | tuple heq => cases heq
  | mutBorrow heq => cases heq
  | shrBorrow heq => cases heq
  | mutLoan heq => cases heq
  | resBorrow heq => cases heq
  | resLoan heq => cases heq
  | shrLoanRegular heq => cases heq
  | box heq => cases heq
  | adt heq => cases heq
  | cons heq => cases heq
  | fnPtr heq => cases heq
  | bot heq => cases heq

/-- **Erasure pullback inside a declared type (SP).** Given the header comparison
    of two instantiations `(αs, τs)` and `(αs', τs')` of `T_d` and a pullback for
    the covariantly used type arguments, an erasure of the target instantiation
    of a declared type `f` lifts to an erasure of its source instantiation.
    `SnapErasure` has no function-pointer rule: a function pointer is only
    reached by `refl`. -/
theorem SnapErasure.pullback_substDeclM {D : DeclCtx} (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx} {Gh : Finset Lifetime}
    {Γ : LLBCA.LftCtx} {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ.toBC τs τs')
    (hlft : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name) (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hsub : ∀ {p : Variance} {f : Value}, WfDeclTy D false p T_d f →
      SubtypeMixedV D Δ Γ Gh .circ p (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
        (f.substDecl T_d (αs'.map LftVar.ofOpt) τs'))
    (hargs : ∀ j (hj : j < T_d.typeVars.length), .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ (F G : LftSet) (b' : Value), SnapErasure D Γ F (tyD T_d τs' j hj) b' →
      ∃ a', SnapErasure D Γ F (tyD T_d τs j hj) a' ∧ SubtypeMixed D Δ Γ Gh .circ G a' b')
    {F₁ : LftSet} {t t' : Value} (E : SnapErasure D Γ F₁ t t') :
    ∀ {f : Value}, f.substDecl T_d (αs'.map LftVar.ofOpt) τs' = t →
      WfDeclTy D false .covariant T_d f →
      ∀ {F₂ : LftSet}, (∀ a ∈ F₁, LftSubsumed Γ F₂ a) → ∀ (G : LftSet),
      ∃ e, SnapErasure D Γ F₂ (f.substDecl T_d (αs.map LftVar.ofOpt) τs) e ∧
        SubtypeMixed D Δ Γ Gh .circ G e t' := by
  induction E with
  | refl =>
      intro f hf hv F₂ _ G
      subst hf
      exact ⟨_, .refl, (hsub hv).out_cov.of_empty_alpha⟩
  | @tuple F₁ xs xs' hlen h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfM hargs (.tuple hlen h) hv hf hF G
      | tuple fs =>
          simp only [Value.substDecl, Value.tuple.injEq] at hf
          subst hf
          have hfs := hv.tuple_inv
          obtain ⟨es, hes, hP⟩ := SnapErasure.exists_list (n := fs.length)
            (P := fun k e => ∀ hk : k < fs.length,
              SnapErasure D Γ F₂ (fs[k].substDecl T_d (αs.map LftVar.ofOpt) τs) e ∧
              SubtypeMixed D Δ Γ Gh .circ G e (xs'[k]'(by simp at hlen; omega)))
            (fun k hk => by
              obtain ⟨e, he, hs⟩ := ih k (by simpa using hk) (List.getElem_map ..).symm
                (hfs k hk) hF G
              exact ⟨e, fun _ => ⟨he, hs⟩⟩)
          simp only [Value.substDecl]
          refine ⟨.tuple es, .tuple (by simpa using hes.symm) (fun k hk => ?_),
            .tuple rfl rfl (by simp at hlen; omega) (fun k hk => ?_)⟩
          · simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (hP k (by omega) hk).1
          · exact (hP k (by omega) (by omega)).2
      | lit _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @mutBorrow F₁ αt pt ct ct' hc ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfM hargs (.mutBorrow hc) hv hf hF G
      | mutBorrow α fp fc =>
          obtain ⟨i, hi, hα, hle, hgc⟩ := hv.mutBorrow_inv
          have hgp := hv.mutBorrow_inv_promise
          subst hα
          simp only [Value.substDecl, Value.mutBorrow.injEq] at hf
          obtain ⟨hαt, rfl, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          have hle' : LftLe Γ (T_d.lftArg αs' (T_d.lifetimes[i]).name)
              (T_d.lftArg αs (T_d.lifetimes[i]).name) := LftComp.of_le hle (hlft i hi)
          obtain ⟨e, he, hs⟩ := ih rfl hgc (SnapErasure.filterLe_subsumed hle' hF)
            (LftSet.filterLe Γ (T_d.lftArg αs (T_d.lifetimes[i]).name) G)
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some]
          exact ⟨_, .mutBorrow he, .mutBorrow rfl rfl hle' (hsub hgp).out_contra hs⟩
      | lit _ | tuple _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @mutLoan F₁ αt τt τt' h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfM hargs (.mutLoan h) hv hf hF G
      | mutLoan α f₀ =>
          obtain ⟨i, hi, hα, hle, hg⟩ := hv.mutLoan_inv
          subst hα
          simp only [Value.substDecl, Value.mutLoan.injEq] at hf
          obtain ⟨hαt, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          obtain ⟨e, he, hs⟩ := ih rfl hg hF G
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some]
          exact ⟨_, .mutLoan he, .mutLoan rfl rfl (LftComp.of_le hle (hlft i hi)) hs⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @shrLoanKeep F₁ δt τt τt' h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfM hargs (.shrLoanKeep h) hv hf hF G
      | shrLoan α f₀ =>
          obtain ⟨i, hi, hα, hle, hg⟩ := hv.shrLoanRegular_inv
          subst hα
          simp only [Value.substDecl, Value.shrLoan.injEq] at hf
          obtain ⟨hαt, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          obtain ⟨e, he, hs⟩ := ih rfl hg hF (insert (T_d.lftArg αs' (T_d.lifetimes[i]).name) G)
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some]
          exact ⟨_, .shrLoanKeep he, .shrLoan rfl rfl (LftComp.of_le hle (hlft i hi)) hs⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @shrLoanDrop F₁ δt τt τt' hδ h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfM hargs (.shrLoanDrop hδ h) hv hf hF G
      | shrLoan α f₀ =>
          obtain ⟨i, hi, hα, hle, hg⟩ := hv.shrLoanRegular_inv
          subst hα
          simp only [Value.substDecl, Value.shrLoan.injEq] at hf
          obtain ⟨hαt, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          obtain ⟨e, he, hs⟩ := ih rfl hg hF G
          obtain ⟨γ, hγ, hδγ⟩ := hδ
          obtain ⟨γ', hγ', hγγ'⟩ := hF γ hγ
          have hle' : LftLe Γ (T_d.lftArg αs (T_d.lifetimes[i]).name)
              (T_d.lftArg αs' (T_d.lifetimes[i]).name) := LftComp.of_le hle (hlft i hi)
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some]
          exact ⟨e, .shrLoanDrop ⟨γ', hγ', (hle'.trans hδγ).trans hγγ'⟩ he, hs⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @resBorrow F₁ αt βt pt pt' ft hp ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfM hargs (.resBorrow hp) hv hf hF G
      | resBorrow α fp β ff =>
          obtain ⟨i, hi, j, hj, hα, hβ, hαle, hβle, hfp, hff⟩ := hv.resBorrow_invTF
          subst hα hβ
          simp only [Value.substDecl, Value.resBorrow.injEq] at hf
          obtain ⟨hαt, rfl, hβt, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          obtain rfl := substLftVar_name_eq hβt
          have hβ' : LftLe Γ (T_d.lftArg αs' (T_d.lifetimes[j]).name)
              (T_d.lftArg αs (T_d.lifetimes[j]).name) := LftComp.of_le hβle (hlft j hj)
          obtain ⟨e, he, hs⟩ := ih rfl hfp (SnapErasure.filterLe_subsumed hβ' hF)
            (LftSet.filterLe Γ (T_d.lftArg αs (T_d.lifetimes[j]).name) G)
          simp only [Value.substDecl, substLftVar_name]
          exact ⟨_, .resBorrow he, .resBorrow rfl rfl (LftComp.of_le hαle (hlft i hi)) hβ' hs
            (hsub hff).out_contra⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @resLoan F₁ αt βt pt ct ct' ft ft' hc hf' ihc ihf =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfM hargs (.resLoan hc hf') hv hf hF G
      | resLoan α fp fc β ff =>
          obtain ⟨i, hi, j, hj, hα, hβ, hαle, hβle, hfp, hfc, hff⟩ := hv.resLoan_invTF
          subst hα hβ
          simp only [Value.substDecl, Value.resLoan.injEq] at hf
          obtain ⟨hαt, rfl, rfl, hβt, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          obtain rfl := substLftVar_name_eq hβt
          have hα' : LftLe Γ (T_d.lftArg αs' (T_d.lifetimes[i]).name)
              (T_d.lftArg αs (T_d.lifetimes[i]).name) := LftComp.of_le hαle (hlft i hi)
          obtain ⟨ec, hec, hsc⟩ := ihc rfl hfc (SnapErasure.filterLe_subsumed hα' hF)
            (LftSet.filterLe Γ (T_d.lftArg αs (T_d.lifetimes[i]).name) G)
          obtain ⟨ef, hef, hsf⟩ := ihf rfl hff hF G
          simp only [Value.substDecl, substLftVar_name]
          exact ⟨_, .resLoan hec hef, .resLoan rfl rfl hα' (LftComp.of_le hβle (hlft j hj))
            (hsub hfp).out_contra hsc hsf⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @box F₁ τt τt' h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfM hargs (.box h) hv hf hF G
      | box f₀ =>
          simp only [Value.substDecl, Value.box.injEq] at hf
          subst hf
          obtain ⟨e, he, hs⟩ := ih rfl hv.box_inv hF G
          simp only [Value.substDecl]
          exact ⟨_, .box he, .box rfl rfl hs⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @unfold F₁ U U_d βt υt ws hd hone hlenα hlen h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfM hargs (.unfold hd hone hlenα hlen h) hv hf hF G
      | adt U₀ cs₀ υs₀ =>
          have hvv := hv.variance
          cases hvv with
          | @adt _ _ _ _ U₁ U_d₀ βs₀ υs₁ heq hd₀ hlenα₀ hlenτ₀ _ _ =>
              injection heq with hU hcs hυs
              subst hU hcs hυs
              simp only [Value.substDecl, Value.adt.injEq, TypeDecl.map_substLftVar_ofOpt] at hf
              obtain ⟨rfl, hβ, rfl⟩ := hf
              have hβ' := List.map_injective_iff.mpr (fun _ _ h => LftVar.ofOpt_inj.mp h) hβ
              subst hβ'
              obtain rfl := hd.unique hd₀
              have hυ : U_d.typeVars.length ≤ υs₀.length := by omega
              have hlf : ∀ (βs : List (Option Lifetime)) (υs : List Value),
                  (U_d.fieldTypes 0 βs υs).length = (U_d.ctor 0).fields.length := by
                simp [TypeDecl.fieldTypes]
              obtain ⟨es, hes, hP⟩ := SnapErasure.exists_list
                (n := (U_d.fieldTypes 0 βs₀ υs₀).length)
                (P := fun k e => ∀ hk : k < (U_d.fieldTypes 0 βs₀ υs₀).length,
                  SnapErasure D Γ F₂
                    ((U_d.fieldTypes 0 βs₀ υs₀)[k].substDecl T_d (αs.map LftVar.ofOpt) τs) e ∧
                  SubtypeMixed D Δ Γ Gh .circ G e (ws[k]'(by rw [← hlen, hlf]; rw [hlf] at hk; exact hk)))
                (fun k hk => by
                  obtain ⟨e, he, hs⟩ := ih k (by rw [hlf]; rw [hlf] at hk; exact hk)
                    (TypeDecl.fieldTypes_substDecl_getElem hD hd hυ hk)
                    (WfDeclTy.fieldType_false hD hd hv hk) hF G
                  exact ⟨e, fun _ => ⟨he, hs⟩⟩)
              have hwα := Value.WellFormed.adt_iff.mp hv.wf
              simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
              refine ⟨.cons U₀ 0 (υs₀.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)) es,
                .unfold hd hone (by simp only [List.length_map]; exact hlenα₀.symm)
                  (by simp only [hes, hlf]) (fun k hk => ?_),
                .cons rfl rfl (by simp) (fun j hj => ?_) (by simp only [hes, hlf, ← hlen])
                  (fun k hk => (hP k (by omega) (by omega)).2)⟩
              · have hk' : k < (U_d.fieldTypes 0 βs₀ υs₀).length := by
                  rw [hlf]; rw [hlf] at hk; exact hk
                rw [← TypeDecl.fieldTypes_substDecl_getElem hD hd hυ hk']
                exact (hP k (by omega) hk').1
              · simp only [List.length_map] at hj
                simp only [List.getElem_map]
                exact Value.compat_substDecl hok (hwα.2.1 _ (List.getElem_mem hj))
          | lit heq => cases heq
          | var _ heq => cases heq
          | tuple heq => cases heq
          | mutBorrow heq => cases heq
          | shrBorrow heq => cases heq
          | mutLoan heq => cases heq
          | resBorrow heq => cases heq
          | resLoan heq => cases heq
          | shrLoanRegular heq => cases heq
          | box heq => cases heq
          | cons heq => cases heq
          | fnPtr heq => cases heq
          | bot heq => cases heq
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @cons F₁ U n υt ws ws' hlen h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfM hargs (.cons hlen h) hv hf hF G
      | cons U₀ n₀ us fs =>
          simp only [Value.substDecl, Value.cons.injEq] at hf
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
          obtain ⟨hargsW, hfs⟩ := hv.cons_inv
          obtain ⟨es, hes, hP⟩ := SnapErasure.exists_list (n := fs.length)
            (P := fun k e => ∀ hk : k < fs.length,
              SnapErasure D Γ F₂ (fs[k].substDecl T_d (αs.map LftVar.ofOpt) τs) e ∧
              SubtypeMixed D Δ Γ Gh .circ G e (ws'[k]'(by simp at hlen; omega)))
            (fun k hk => by
              obtain ⟨e, he, hs⟩ := ih k (by simpa using hk) (List.getElem_map ..).symm
                (hfs k hk) hF G
              exact ⟨e, fun _ => ⟨he, hs⟩⟩)
          simp only [Value.substDecl]
          refine ⟨.cons U₀ n₀ (us.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)) es,
            .cons (by simpa using hes.symm) (fun k hk => ?_),
            .cons rfl rfl (by simp) (fun j hj => ?_) (by simp at hlen; omega)
              (fun k hk => (hP k (by omega) (by omega)).2)⟩
          · simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (hP k (by omega) hk).1
          · simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Value.compat_substDecl hok (hargsW _ (List.getElem_mem hj))
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @ifThenElse F₁ s τ₀ τ₁ τ₀' τ₁' h₀ h₁ _ _ =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wfM hargs (.ifThenElse h₀ h₁) hv hf hF G
      | ifThenElse _ _ _ => exact absurd hv.variance WfVariance.not_ifThenElse
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ => simp [Value.substDecl] at hf

/-- Inversion of `Forgettable-MutableBorrow`. -/
theorem _root_.BorrowCheck.LLBCA.ForgettableMixed.mutBorrow_inv' {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Gh : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {Α : LftSet} {inside : Bool} {β : Option Lifetime} {p c : Value}
    (h : ForgettableMixed D Δ Γ Gh .circ Α inside (.mutBorrow β p c)) :
    SubtypeMixed D Δ (Γ.kill β) Gh .circ ∅ c p ∧ ForgettableMixed D Δ Γ Gh .circ ∅ true c := by
  cases h with
  | mutBorrow he hs hf =>
    injection he
    subst_free
    exact ⟨hs, hf⟩
  | var he | box he | tuple he | lit he | shrBorrow he | mutLoan he | shrLoan he
  | resBorrow he | resLoan he | adt he | cons he | struct he | bot he | fnPtr he
  | symbolic he | ifThenElse he => cases he

/-- Erasing a value closed outside its layout annotations keeps it
    forgettable: a dropped shared loan only removes an obligation, and the
    fields of an unfolded ADT are forgettable whenever the ADT is (this is where
    closedness is needed, for `TypeDecl.fieldTypes_forgettableV`). -/
theorem SnapErasure.forgettableM {D : DeclCtx} (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx} {Gh : Finset Lifetime}
    {Γe Γ : LLBCA.LftCtx} {F : LftSet} {x x' : Value} (h : SnapErasure D Γe F x x') :
    ∀ {A : LftSet} {ins : Bool}, x.WellFormedL D Δ.toBC → x.Closed →
      ForgettableMixed D Δ Γ Gh .circ A ins x → ForgettableMixed D Δ Γ Gh .circ A ins x' := by
  induction h with
  | refl => exact fun _ _ hf => hf
  | tuple hlen _ ih =>
      intro A ins hw hl hf
      have hw' := Value.WellFormedL.tuple_iff.mp hw
      cases hf with
      | tuple he hall =>
          cases he
          refine .tuple rfl fun i hi => ?_
          exact ih i (by omega) (hw' _ (List.getElem_mem _))
            (by lcv_close) (hall i (by omega))
      | var he | box he | lit he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he
      | resBorrow he | resLoan he | adt he | cons he | struct he | bot he | fnPtr he
      | symbolic he | ifThenElse he => cases he
  | mutBorrow hce ih =>
      intro A ins hw hl hf
      obtain ⟨-, -, hwc⟩ := Value.WellFormedL.mutBorrow_iff.mp hw
      obtain ⟨hs, hfc⟩ := hf.mutBorrow_inv'
      exact .mutBorrow rfl ((SubtypeMixed.of_bc (hce.le (Δ := Δ.toBC) _ _)).trans hs) (ih hwc (by lcv_close) hfc)
  | mutLoan _ ih =>
      intro A ins hw hl hf
      cases hf with
      | mutLoan he hfτ hd =>
          injection he
          subst_free
          exact .mutLoan rfl (ih (Value.WellFormedL.mutLoan_iff.mp hw) (by lcv_close) hfτ) hd
      | var he | box he | tuple he | lit he | mutBorrow he | shrBorrow he | shrLoan he
      | resBorrow he | resLoan he | adt he | cons he | struct he | bot he | fnPtr he
      | symbolic he | ifThenElse he => cases he
  | shrLoanKeep _ ih =>
      intro A ins hw hl hf
      cases hf with
      | shrLoan he hfτ hd =>
          injection he
          subst_free
          exact .shrLoan rfl (ih (Value.WellFormedL.shrLoan_iff.mp hw) (by lcv_close) hfτ) hd
      | var he | box he | tuple he | lit he | mutBorrow he | shrBorrow he | mutLoan he
      | resBorrow he | resLoan he | adt he | cons he | struct he | bot he | fnPtr he
      | symbolic he | ifThenElse he => cases he
  | shrLoanDrop _ _ ih =>
      intro A ins hw hl hf
      cases hf with
      | shrLoan he hfτ _ =>
          injection he
          subst_free
          exact ih (Value.WellFormedL.shrLoan_iff.mp hw) (by lcv_close) hfτ
      | var he | box he | tuple he | lit he | mutBorrow he | shrBorrow he | mutLoan he
      | resBorrow he | resLoan he | adt he | cons he | struct he | bot he | fnPtr he
      | symbolic he | ifThenElse he => cases he
  | resBorrow hpe ih =>
      intro A ins hw hl hf
      have hwp := (Value.WellFormedL.resBorrow_iff.mp hw).2.1
      cases hf with
      | resBorrow he hfm =>
          injection he
          subst_free
          obtain ⟨hs, hfp⟩ := hfm.mutBorrow_inv'
          exact .resBorrow rfl
            (.mutBorrow rfl ((SubtypeMixed.of_bc (hpe.le (Δ := Δ.toBC) _ _)).trans hs) (ih hwp (by lcv_close) hfp))
      | var he | box he | tuple he | lit he | mutBorrow he | shrBorrow he | mutLoan he
      | shrLoan he | resLoan he | adt he | cons he | struct he | bot he | fnPtr he
      | symbolic he | ifThenElse he => cases he
  | resLoan hce hfe ihc ihf =>
      intro A ins hw hl hf
      have hw' := Value.WellFormedL.resLoan_iff.mp hw
      cases hf with
      | resLoan he hfm hfl =>
          injection he
          subst_free
          obtain ⟨hs, hfc⟩ := hfm.mutBorrow_inv'
          refine .resLoan rfl
            (.mutBorrow rfl ((SubtypeMixed.of_bc (hce.le (Δ := Δ.toBC) _ _)).trans hs) (ihc hw'.2.2.2.1 (by lcv_close) hfc)) ?_
          cases hfl with
          | mutLoan he' hfτ hd =>
              injection he'
              subst_free
              exact .mutLoan rfl (ihf hw'.2.2.2.2 (by lcv_close) hfτ) hd
          | var he' | box he' | tuple he' | lit he' | mutBorrow he' | shrBorrow he' | shrLoan he'
          | resBorrow he' | resLoan he' | adt he' | cons he' | struct he' | bot he' | fnPtr he'
          | symbolic he' | ifThenElse he' => cases he'
      | var he | box he | tuple he | lit he | mutBorrow he | shrBorrow he | mutLoan he
      | shrLoan he | resBorrow he | adt he | cons he | struct he | bot he | fnPtr he
      | symbolic he | ifThenElse he => cases he
  | box _ ih =>
      intro A ins hw hl hf
      cases hf with
      | box he hfτ =>
          cases he
          exact .box rfl (ih (Value.WellFormedL.box_iff.mp hw) (by lcv_close) hfτ)
      | var he | tuple he | lit he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he
      | resBorrow he | resLoan he | adt he | cons he | struct he | bot he | fnPtr he
      | symbolic he | ifThenElse he => cases he
  | @unfold F T T_d αs τs υs hd hone hlenα hlen _ ih =>
      intro A ins hw hl hf
      have hwa := Value.WellFormedL.adt_iff.mp hw
      have hfields : ∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
          ForgettableMixed D Δ Γ Gh .circ A ins (T_d.fieldTypes 0 αs τs)[k] := by
        cases hf with
        | adt he hd' hlenα' hlenτ' hlft hfg =>
            injection he
            subst_free
            obtain rfl := hd.unique hd'
            intro k hk
            exact (TypeDecl.fieldTypes_forgettableMixed hD hd hlenτ'.symm hwa.2
              (Values.LC_iff.mp (by lcv_close)) hlft
              hfg 0 (List.getElem_mem hk)).change_indices.of_empty_alpha
        | struct he hd' _ _ _ hτf hall =>
            injection he
            subst_free
            obtain rfl := hd.unique hd'
            exact hall
        | var he | box he | tuple he | lit he | mutBorrow he | shrBorrow he | mutLoan he
        | shrLoan he | resBorrow he | resLoan he | cons he | bot he | fnPtr he | symbolic he
        | ifThenElse he => cases he
      obtain ⟨T_d₁, hd₁, _, hlenτd⟩ := hwa.1
      obtain rfl := hd.unique hd₁
      refine .cons rfl hd hlenτd (by omega) (by rw [← hlen]; simp [TypeDecl.fieldTypes])
        fun k hk => ?_
      exact ih k (by omega) (TypeDecl.fieldTypes_wellFormedL hD hd hw k (by omega))
        (by lcv_close) (hfields k (by omega))
  | cons hlen _ ih =>
      intro A ins hw hl hf
      have hwc := (Value.WellFormedL.cons_iff.mp hw).2.2
      cases hf with
      | cons he hd hlenτ hn hlenυ hall =>
          cases he
          exact .cons rfl hd hlenτ hn (by omega) fun k hk =>
            ih k (by omega) (hwc _ (List.getElem_mem _)) (by lcv_close)
              (hall k (by omega))
      | var he | box he | tuple he | lit he | mutBorrow he | shrBorrow he | mutLoan he
      | shrLoan he | resBorrow he | resLoan he | adt he | struct he | bot he | fnPtr he
      | symbolic he | ifThenElse he => cases he
  | ifThenElse _ _ ih₀ ih₁ =>
      intro A ins hw hl hf
      have hr := Value.WellFormedL.ifThenElse_iff.mp hw
      cases hf with
      | ifThenElse he h₀ h₁ =>
          cases he
          exact .ifThenElse rfl (ih₀ hr.2.1 (by lcv_close) h₀) (ih₁ hr.2.2 (by lcv_close) h₁)
      | var he | box he | tuple he | lit he | mutBorrow he | shrBorrow he | mutLoan he
      | shrLoan he | resBorrow he | resLoan he | adt he | cons he | struct he | bot he
      | fnPtr he | symbolic he => cases he

/-! ### The pullback -/

/-- The erasure pullback at a context and an index: an erasure of the target at
    `F` lifts to an erasure of the source at `F`, the two being related at `G`,
    whenever the index is covered by `F ∪ G`. Proof-only. -/
private abbrev PullAt (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Gh : Finset Lifetime) (Γ : LLBCA.LftCtx) (A : LftSet)
    (x y : Value) : Prop :=
  ∀ (F G : LftSet) (y' : Value), LftCovers Γ A F G → SnapErasure D Γ F y y' →
    ∃ x', SnapErasure D Γ F x x' ∧ SubtypeMixed D Δ Γ Gh .circ G x' y'

/-- `PullAt` at every weaker context and at every index containing `A` up to
    lifetimes dead there: the monotone form `subtypeBlock_closedRec` needs.
    Proof-only. -/
private abbrev PullUp (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Gh : Finset Lifetime) (Γ : LLBCA.LftCtx) (A : LftSet)
    (x y : Value) : Prop :=
  ∀ (Γ₂ : LLBCA.LftCtx) (A₂ : LftSet), MLe Gh Γ Γ₂ → (∀ a ∈ A, a ∈ A₂ ∨ LftDead Γ₂ a) →
    PullAt D Δ Gh Γ₂ A₂ x y

/-- The variance-indexed form of `PullUp` (at the empty index). Proof-only. -/
private abbrev PullUpV (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Gh : Finset Lifetime) (Γ : LLBCA.LftCtx) (p : Variance)
    (x y : Value) : Prop :=
  p ≠ .contravariant → ∀ (Γ₂ : LLBCA.LftCtx), MLe Gh Γ Γ₂ → ∀ (F G : LftSet) (b' : Value),
    SnapErasure D Γ₂ F y b' → ∃ a', SnapErasure D Γ₂ F x a' ∧ SubtypeMixed D Δ Γ₂ Gh .circ G a' b'

private theorem pullUp_filterLe {Γ Γ₂ : LLBCA.LftCtx} {μ : Option Lifetime} {A A₂ : LftSet}
    (hΓ : MLe Gh Γ Γ₂) (hA : ∀ a ∈ A, a ∈ A₂ ∨ LftDead Γ₂ a) :
    ∀ a ∈ LftSet.filterLe Γ μ A, a ∈ LftSet.filterLe Γ₂ μ A₂ ∨ LftDead Γ₂ a := by
  intro a ha
  rcases LftSet.filterLe_ctxLe hΓ.1 a ha with ha₂ | hd
  · obtain ⟨hv, hle, γ, hγ, haγ⟩ := LftSet.mem_filterLe.mp ha₂
    rcases hA γ hγ with hγ₂ | hdγ
    · exact Or.inl (LftSet.mem_filterLe.mpr ⟨hv, hle, γ, hγ₂, haγ⟩)
    · exact Or.inr (hdγ.leDead haγ)
  · exact Or.inr hd

private theorem pullUp_insert {Γ₂ : LLBCA.LftCtx} {β : Option Lifetime} {A A₂ : LftSet}
    (hA : ∀ a ∈ A, a ∈ A₂ ∨ LftDead Γ₂ a) :
    ∀ a ∈ insert β A, a ∈ insert β A₂ ∨ LftDead Γ₂ a := by
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact Or.inl (Finset.mem_insert_self _ _)
  · exact (hA a ha).imp Finset.mem_insert_of_mem id

private theorem pullUp_kill {Γ₂ : LLBCA.LftCtx} (α : Option Lifetime) {A A₂ : LftSet}
    (hA : ∀ a ∈ A, a ∈ A₂ ∨ LftDead Γ₂ a) :
    ∀ a ∈ A, a ∈ A₂ ∨ LftDead (Γ₂.kill α) a :=
  fun a ha => (hA a ha).imp id (Ctx.Le.kill_self Γ₂.toLftCtx α).lftDead

private theorem pullUp_alpha {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Gh : Finset Lifetime} {Γ₂ : LLBCA.LftCtx} {A A₂ : LftSet}
    {ins : Bool} {v : Value} (hA : ∀ a ∈ A, a ∈ A₂ ∨ LftDead Γ₂ a)
    (h : ForgettableMixed D Δ Γ₂ Gh .circ A ins v) : ForgettableMixed D Δ Γ₂ Gh .circ A₂ ins v :=
  h.change_alpha fun β hβ => (hA β hβ).elim
    (fun h' => Or.inr (Or.inr ⟨β, h', .refl rfl⟩)) (fun hd => Or.inr (Or.inl hd))

set_option maxHeartbeats 1000000 in
/-- The erasure pullback along `⊢_G`, by induction on the mixed derivation; the motive
    carries both endpoints' well-formedness and closedness. Every rule is handled as in
    BC's `Subtype.erasure_pullbackSanitized`, at a weaker context and a larger index;
    `SubtypeMixed-Trans` composes the two pullbacks. -/
private theorem erasure_pullbackBlock {D : DeclCtx} (hD : D.WellFormed)
    {Δ : LLBCA.TyVarCtx} {Gh : Finset Lifetime} {Γ : LLBCA.LftCtx} {A : LftSet} {x y : Value}
    (h : SubtypeMixed D Δ Γ Gh .circ A x y)
    (hw : x.WellFormedL D Δ.toBC) (hw' : y.WellFormedL D Δ.toBC) (hc : x.Closed)
    (hc' : y.Closed) : PullUp D Δ Gh Γ A x y := by
  refine @SubtypeMixed.rec D Δ
    (motive_1 := fun Γ Gh ε A a b _ => ε = .circ →
      a.WellFormedL D Δ.toBC → b.WellFormedL D Δ.toBC → a.Closed → b.Closed →
      PullUp D Δ Gh Γ A a b)
    (motive_2 := fun Γ Gh ε p a b _ => ε = .circ →
      a.WellFormedL D Δ.toBC → b.WellFormedL D Δ.toBC → a.Closed → b.Closed →
      PullUpV D Δ Gh Γ p a b)
    (motive_3 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse
    _ _ _ _ _ _ h rfl hw hw' hc hc'
  case fVar | fBox | fLit | fShrBorrow | fBot | fFnPtr | fTuple | fMutLoan | fShrLoan
    | fMutBorrow | fResBorrow | fResLoan | fAdt | fCons | fStruct | fSymbolic | fIfThenElse =>
      intros; trivial
  case transRule =>
      pn_circ_intros; rename_i _ _ _ τ₀ τ₁ τ₂ h₀₁ _ ih₀ ih₁ hw₀ hw₂ hc₀ hc₂
      have hc₁ : τ₁.Closed := (h₀₁.closed_iff hD).mp hc₀
      have hw₁ := (h₀₁.wellFormedL_iff hD hc₀).mp hw₀
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨m', hm, hs₂⟩ := ih₁ hw₁ hw₂ hc₁ hc₂ Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨x', hx, hs₁⟩ := ih₀ hw₀ hw₁ hc₀ hc₁ Γ₂ A₂ hΓ hA F G m' hcov hm
      exact ⟨x', hx, .transRule hs₁ hs₂⟩
  case refl =>
      pn_circ_intros; rename_i he₀ _ _ _ _
      subst he₀
      intro Γ₂ A₂ _ _ F G y' _ hE
      exact ⟨y', hE, .refl rfl⟩
  case literalValue =>
      pn_circ_intros; rename_i he₀ he₁ _ _ _ _
      subst he₁
      intro Γ₂ A₂ _ _ F G y' _ hE
      rw [hE.inv_lit]
      exact ⟨_, .refl, .literalValue he₀ rfl⟩
  case fnPtrPos => pn_circ_absurd
  case fnPtrLink => pn_circ_absurd
  case fnPtrNegKill => pn_circ_absurd
  case fnPtrNegLocal => pn_circ_absurd
  case symbolicElim =>
      pn_circ_intros; rename_i he₀ he₁ _ _ _ _
      subst he₁
      intro Γ₂ A₂ _ _ F G y' _ hE
      rw [hE.inv_lit]
      exact ⟨_, .refl, .symbolicElim he₀ rfl⟩
  case symbolicSubtype =>
      pn_circ_intros; rename_i he₀ he₁ _ ih _ _ _ _
      subst he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      rw [hE.inv_symbolic]
      obtain ⟨l, hl, hs⟩ := ih (by simp) (by simp) (by simp [Value.Closed, Value.ClosedIn]) (by simp [Value.Closed, Value.ClosedIn])
        Γ₂ A₂ hΓ hA F G _ hcov .refl
      rw [hl.inv_lit] at hs
      exact ⟨_, .refl, .symbolicSubtype he₀ rfl hs⟩
  case ifThenElse =>
      pn_circ_intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      rw [Value.WellFormedL.ifThenElse_iff] at hw hw'
      obtain ⟨τ₀, τ₁, rfl, h₀, h₁⟩ := hE.inv_ifThenElse
      obtain ⟨x₀, hx₀, hs₀⟩ := ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1 Γ₂ A₂ hΓ hA F G _ hcov h₀
      obtain ⟨x₁, hx₁, hs₁⟩ := ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2 Γ₂ A₂ hΓ hA F G _ hcov h₁
      exact ⟨_, .ifThenElse hx₀ hx₁, .ifThenElse rfl rfl hs₀ hs₁⟩
  case mutBorrow =>
      pn_circ_intros; rename_i he₀ he₁ hle hp _ _ ihc hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨-, -, hwc⟩ := Value.WellFormedL.mutBorrow_iff.mp hw
      obtain ⟨-, -, hwc'⟩ := Value.WellFormedL.mutBorrow_iff.mp hw'
      obtain ⟨c'', rfl, hc''⟩ := hE.inv_mutBorrow
      have hle₂ := hΓ.lftLe hle
      obtain ⟨cx, hcx, hs⟩ := ihc hwc hwc' hc.2.2 hc'.2.2 Γ₂ _ hΓ (pullUp_filterLe hΓ hA)
        _ _ c'' (hcov.filterLe _) (hc''.lift hle₂)
      exact ⟨_, .mutBorrow hcx, .mutBorrow rfl rfl hle₂ (hp.monoM hΓ) hs⟩
  case shrBorrow =>
      pn_circ_intros; rename_i he₀ he₁ hle hss _ _ _ _
      subst he₁
      intro Γ₂ A₂ hΓ _ F G y' _ hE
      rw [hE.inv_shrBorrow]
      exact ⟨_, .refl, .shrBorrow he₀ rfl (hΓ.lftLe hle) (hss.monoM hΓ)⟩
  case mutLoan =>
      pn_circ_intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨τ'', rfl, he⟩ := hE.inv_mutLoan
      obtain ⟨x', hx, hs⟩ := ih (Value.WellFormedL.mutLoan_iff.mp hw)
        (Value.WellFormedL.mutLoan_iff.mp hw') hc.2 hc'.2 Γ₂ A₂ hΓ hA F G τ'' hcov he
      exact ⟨_, .mutLoan hx, .mutLoan rfl rfl (hΓ.lftLe hle) hs⟩
  case shrLoan =>
      pn_circ_intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      have hwτ := Value.WellFormedL.shrLoan_iff.mp hw
      have hwτ' := Value.WellFormedL.shrLoan_iff.mp hw'
      have hle₂ := hΓ.lftLe hle
      rcases hE.inv_shrLoan with ⟨τ'', rfl, he⟩ | ⟨hsub, he⟩
      · obtain ⟨x', hx, hs⟩ := ih hwτ hwτ' hc.2 hc'.2 Γ₂ _ hΓ (pullUp_insert hA) F _ τ''
          (hcov.insert_keep _) he
        exact ⟨_, .shrLoanKeep hx, .shrLoan rfl rfl hle₂ hs⟩
      · obtain ⟨x', hx, hs⟩ := ih hwτ hwτ' hc.2 hc'.2 Γ₂ _ hΓ (pullUp_insert hA) F G y'
          (hcov.insert_drop hsub) he
        obtain ⟨γ, hγ, hβγ⟩ := hsub
        exact ⟨x', .shrLoanDrop ⟨γ, hγ, .trans hle₂ hβγ⟩ hx, hs⟩
  case resBorrow =>
      pn_circ_intros; rename_i he₀ he₁ hα hβ _ hf ihp _ hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨p'', rfl, hp''⟩ := hE.inv_resBorrow
      have hβ₂ := hΓ.lftLe hβ
      obtain ⟨px, hpx, hs⟩ := ihp (Value.WellFormedL.resBorrow_iff.mp hw).2.1
        (Value.WellFormedL.resBorrow_iff.mp hw').2.1 hc.2.1 hc'.2.1 Γ₂ _ hΓ
        (pullUp_filterLe hΓ hA) _ _ p'' (hcov.filterLe _) (hp''.lift hβ₂)
      exact ⟨_, .resBorrow hpx, .resBorrow rfl rfl (hΓ.lftLe hα) hβ₂ hs (hf.monoM hΓ)⟩
  case resBorrowActivate =>
      pn_circ_intros; rename_i he₀ he₁ hd _ _ _ _
      subst he₀ he₁
      intro Γ₂ A₂ hΓ _ F G y' _ hE
      obtain ⟨p'', rfl, hp''⟩ := hE.inv_mutBorrow
      exact ⟨_, .resBorrow hp'', .resBorrowActivate rfl rfl (hΓ.lftDead hd)⟩
  case resBorrowRight =>
      pn_circ_intros; rename_i he₀ he₁ _ _ _ _
      subst he₀ he₁
      intro Γ₂ A₂ _ _ F G y' _ hE
      obtain ⟨p'', rfl, hp''⟩ := hE.inv_resBorrow
      exact ⟨_, .mutBorrow hp'', .resBorrowRight rfl rfl⟩
  case resLoan =>
      pn_circ_intros; rename_i he₀ he₁ hα hβ hp _ _ _ ihc ihf hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      have hr' := Value.WellFormedL.resLoan_iff.mp hw'
      obtain ⟨c'', f'', rfl, hc'', hf''⟩ := hE.inv_resLoan
      have hα₂ := hΓ.lftLe hα
      obtain ⟨cx, hcx, hsc⟩ := ihc hr.2.2.2.1 hr'.2.2.2.1 hc.2.2.1 hc'.2.2.1 Γ₂ _ hΓ
        (pullUp_filterLe hΓ hA) _ _ c'' (hcov.filterLe _) (hc''.lift hα₂)
      obtain ⟨fx, hfx, hsf⟩ := ihf hr.2.2.2.2 hr'.2.2.2.2 hc.2.2.2.2 hc'.2.2.2.2 Γ₂ A₂ hΓ hA
        F G f'' hcov hf''
      exact ⟨_, .resLoan hcx hfx,
        .resLoan rfl rfl hα₂ (hΓ.lftLe hβ) (hp.monoM hΓ) hsc hsf⟩
  case resLoanActivate =>
      pn_circ_intros; rename_i he₀ he₁ hd hcf hfg _ hw _ _ _
      subst he₀ he₁
      intro Γ₂ A₂ hΓ _ F G y' _ hE
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      obtain ⟨f'', rfl, hf''⟩ := hE.inv_mutLoan
      exact ⟨_, .resLoan .refl hf'', .resLoanActivate rfl rfl (hΓ.lftDead hd)
        (hcf.trans (hf''.compatRec hD hr.2.2.2.2)) (hfg.monoM hΓ)⟩
  case resLoanDeadRight =>
      pn_circ_intros; rename_i he₀ he₁ hd hpc hcf _ hw' _ _
      subst he₀ he₁
      intro Γ₂ A₂ hΓ _ F G y' _ hE
      have hr' := Value.WellFormedL.resLoan_iff.mp hw'
      obtain ⟨c'', f'', rfl, hc'', hf''⟩ := hE.inv_resLoan
      have hcc := hc''.compatRec hD hr'.2.2.2.1
      exact ⟨_, .mutLoan hf'', .resLoanDeadRight rfl rfl (hΓ.lftDead hd) (hpc.trans hcc)
        (hcc.symm.trans (hcf.trans (hf''.compatRec hD hr'.2.2.2.2)))⟩
  case shrLoanSubsumed =>
      pn_circ_intros; rename_i he₀ he₁ hβ hle _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      have hle₂ := hΓ.lftLe hle
      obtain ⟨x', hx, hs⟩ := ih (Value.WellFormedL.shrLoan_iff.mp hw) hw' hc.2 hc'
        Γ₂ A₂ hΓ hA F G y' hcov hE
      rcases hA _ hβ with hβ₂ | hd
      · rcases hcov _ hβ₂ with ⟨γ, hγ, hβγ⟩ | ⟨γ, hγ, hβγ⟩
        · exact ⟨x', .shrLoanDrop ⟨γ, hγ, .trans hle₂ hβγ⟩ hx, hs⟩
        · exact ⟨_, .shrLoanKeep hx, .shrLoanSubsumed rfl rfl hγ (.trans hle₂ hβγ) hs⟩
      · exact ⟨_, .shrLoanKeep hx, .shrLoanDeadLeft rfl rfl (hd.leDead hle₂) hs⟩
  case box =>
      pn_circ_intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨τ'', rfl, he⟩ := hE.inv_box
      obtain ⟨x', hx, hs⟩ := ih (Value.WellFormedL.box_iff.mp hw)
        (Value.WellFormedL.box_iff.mp hw') hc hc' Γ₂ A₂ hΓ hA F G τ'' hcov he
      exact ⟨_, .box hx, .box rfl rfl hs⟩
  case tuple =>
      pn_circ_intros; rename_i τs τs' he₀ he₁ hlen _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨ys, rfl, hlen', he⟩ := hE.inv_tuple
      have hwτ := Value.WellFormedL.tuple_iff.mp hw
      have hwτ' := Value.WellFormedL.tuple_iff.mp hw'
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc hc'
      obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := τs.length)
        (P := fun i x => ∀ hi : i < τs.length, SnapErasure D Γ₂ F τs[i] x ∧
          SubtypeMixed D Δ Γ₂ _ .circ G x (ys[i]'(by omega)))
        (fun i hi => by
          obtain ⟨x, hx, hs⟩ := ih i hi (hwτ _ (List.getElem_mem hi))
            (hwτ' _ (List.getElem_mem (by omega))) (hc _ (List.getElem_mem hi))
            (hc' _ (List.getElem_mem (by omega))) Γ₂ A₂ hΓ hA F G _ hcov (he i (by omega))
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.tuple xs, .tuple hxs.symm (fun i hi => (hP i (by omega) hi).1),
        .tuple rfl rfl (by omega) (fun i hi => (hP i hi (by omega)).2)⟩
  case bot =>
      pn_circ_intros; rename_i he₀ he₁ hfg hcomp _ hw _ _ _
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      rw [hE.inv_bot]
      obtain ⟨x', hx, hfx⟩ := (pullUp_alpha hA (hfg.monoM hΓ)).snapErasure hcov
      exact ⟨x', hx, .bot rfl rfl hfx (hcomp.trans (hx.compatRec hD hw))⟩
  case mutLoanDeadLeft =>
      pn_circ_intros; rename_i he₀ he₁ hdead _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨x', hx, hs⟩ := ih (Value.WellFormedL.mutLoan_iff.mp hw) hw' hc.2 hc'
        Γ₂ A₂ hΓ hA F G y' hcov hE
      exact ⟨_, .mutLoan hx, .mutLoanDeadLeft rfl rfl (hΓ.lftDead hdead) hs⟩
  case shrLoanDeadLeft =>
      pn_circ_intros; rename_i he₀ he₁ hdead _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨x', hx, hs⟩ := ih (Value.WellFormedL.shrLoan_iff.mp hw) hw' hc.2 hc'
        Γ₂ A₂ hΓ hA F G y' hcov hE
      exact ⟨_, .shrLoanKeep hx, .shrLoanDeadLeft rfl rfl (hΓ.lftDead hdead) hs⟩
  case mutLoanRight =>
    /- The source is closed, so its erasure stays forgettable. -/
    pn_circ_intros; rename_i Γ' _ A' _ _ α τ τ' he₀ he₁ _ hfg ih _ hw hw' hc hc'
    subst he₀ he₁
    intro Γ₂ A₂ hΓ hA F G y' hcov hE
    obtain ⟨τ'', rfl, he⟩ := hE.inv_mutLoan
    obtain ⟨τ₁, he₁, hs₁⟩ := he.transfer_kill (Δ := Δ.toBC) α
    obtain ⟨x₁, hx₁, hs⟩ := ih hw (Value.WellFormedL.mutLoan_iff.mp hw') hc hc'.2
      (Γ₂.kill α) A₂ (hΓ.kill α) (pullUp_kill α hA) F G τ₁ (hcov.kill α) he₁
    obtain ⟨x', hx', hs'⟩ := hx₁.transfer_unkill (Δ := Δ.toBC) α
    have hfx : ForgettableMixed D Δ Γ₂ _ .circ G true x' :=
      hx'.forgettableM hD hw hc (hfg.monoM hΓ).change_alpha_inside
    exact ⟨x', hx', .mutLoanRight rfl rfl
      ((SubtypeMixed.of_bc (hs' G)).transRule (hs.transRule (SubtypeMixed.of_bc (hs₁ G)))) hfx⟩
  case mutLoanSame =>
      pn_circ_intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨τ'', rfl, he⟩ := hE.inv_mutLoan
      obtain ⟨x', hx, hs⟩ := ih hw (Value.WellFormedL.mutLoan_iff.mp hw') hc hc'.2
        Γ₂ A₂ hΓ hA F G τ'' hcov he
      exact ⟨x', hx, .mutLoanSame rfl rfl hs⟩
  case shrLoanRight =>
      pn_circ_intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      have hwτ' := Value.WellFormedL.shrLoan_iff.mp hw'
      rcases hE.inv_shrLoan with ⟨τ'', rfl, he⟩ | ⟨hsub, he⟩
      · obtain ⟨x', hx, hs⟩ := ih hw hwτ' hc hc'.2 Γ₂ _ hΓ (pullUp_insert hA) F _ τ''
          (hcov.insert_keep _) he
        exact ⟨x', hx, .shrLoanRight rfl rfl hs⟩
      · exact ih hw hwτ' hc hc'.2 Γ₂ _ hΓ (pullUp_insert hA) F G y'
          (hcov.insert_drop hsub) he
  case adt =>
      pn_circ_intros
      rename_i Γ Gc _ _ _ T T_d αs αs' τs τs' he0 he1 hd hlenα hlenτ hlft hargs _ ihargs
        hw hw' hc hc'
      subst he0 he1
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      have hlft₂ : ∀ i (hi : i < αs.length), LftComp Γ₂ (T_d.lftVariance i) αs[i] αs'[i] :=
        fun i hi => (hlft i hi).mono hΓ.1
      have hargs₂ : ∀ j (hj : j < τs.length),
          SubtypeMixedV D Δ Γ₂ _ .circ (T_d.tyVarVariance j) τs[j] τs'[j] :=
        fun j hj => (hargs j hj).mono hΓ.1 hΓ.2
      rcases hE.inv_adt with rfl | ⟨T_d', υs, hd', hone, hlenα', rfl, hlen, he⟩
      · exact ⟨_, .refl, .adt rfl rfl hd hlenα hlenτ hlft₂ hargs₂ (fun _ _ h => absurd rfl h)⟩
      · obtain rfl := hd.unique hd'
        have hwa := Value.WellFormedL.adt_iff.mp hw
        have hwa' := Value.WellFormedL.adt_iff.mp hw'
        simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc hc'
        obtain ⟨T_d₁, hd₁, _, hlenτd⟩ := hwa.1
        obtain rfl := hd.unique hd₁
        have hcons := hD.consistent hd
        have hshape : τs.map Value.shape = τs'.map Value.shape := by
          refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
          simp only [List.getElem_map]
          exact (hargs j (by simpa using hj)).toShape
        have hok : SubstWfOk D T_d Δ.toBC τs τs' :=
          ⟨hD, hlenτd, by omega, hwa.2, hwa'.2, hshape, hc.2, hc'.2⟩
        have hlftB := TypeDecl.lftArg_bridge hcons.2.2.2.1 hlenα hlft₂
        have hsub : ∀ {p : Variance} {f : Value}, WfDeclTy D false p T_d f →
            SubtypeMixedV D Δ Γ₂ _ .circ p (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
              (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
          fun hv => (hv.variance.substDeclMixed rfl) hshape hlftB
            (TypeDecl.tyArg_bridgeMixed hcons.2.2.2.2.1 hlenτ hargs₂)
            (TypeDecl.tyArg_bridgeSharedMixed hcons.2.2.2.2.1 hlenτ (fun j hj =>
              (hargs₂ j hj).toSharedV hok.decls (hok.args _ (List.getElem_mem hj))
                (hok.args' _ (List.getElem_mem (by omega))) (hok.closed _ (List.getElem_mem hj))
                (hok.closed' _ (List.getElem_mem (by omega)))))
            hok hv.wf hv.arity hv.noEmpty
        have hargsD : ∀ j (hj : j < T_d.typeVars.length),
            .covariant ≤ (T_d.typeVars[j]).variance →
            ∀ (F G : LftSet) (b' : Value), SnapErasure D Γ₂ F (tyD T_d τs' j hj) b' →
            ∃ a', SnapErasure D Γ₂ F (tyD T_d τs j hj) a' ∧ SubtypeMixed D Δ Γ₂ Gc .circ G a' b' := by
          intro j hj hle F G b' hE
          simp only [tyD, TypeDecl.tyArg_getElem hcons.2.2.2.2.1 hj,
            List.getElem?_eq_getElem (show j < τs.length by omega),
            List.getElem?_eq_getElem (show j < τs'.length by omega), Option.getD_some] at hE ⊢
          refine ihargs j (by omega) (hwa.2 _ (List.getElem_mem _))
            (hwa'.2 _ (List.getElem_mem _)) (hc.2 _ (List.getElem_mem _))
            (hc'.2 _ (List.getElem_mem _)) (fun hq => ?_) Γ₂ hΓ F G b' hE
          rw [TypeDecl.tyVarVariance_getElem hj] at hq
          rw [hq] at hle
          exact (Variance.le_elim hle).elim (fun h => nomatch h) (fun h => nomatch h)
        have hn : 0 < T_d.constructors.length := by omega
        have hlf : ∀ (βs : List (Option Lifetime)) (υs : List Value),
            (T_d.fieldTypes 0 βs υs).length = (T_d.ctor 0).fields.length := by
          simp [TypeDecl.fieldTypes]
        obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := (T_d.ctor 0).fields.length)
          (P := fun k x => ∀ hk : k < (T_d.ctor 0).fields.length,
            SnapErasure D Γ₂ F
              (((T_d.ctor 0).fields[k]).substDecl T_d (αs.map LftVar.ofOpt) τs) x ∧
            SubtypeMixed D Δ Γ₂ _ .circ G x (υs[k]'(by rw [← hlen, hlf]; exact hk)))
          (fun k hk => by
            have hv : WfDeclTy D false .covariant T_d ((T_d.ctor 0).fields[k]) :=
              ⟨hD.wfVarianceCond hd _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk),
                hD.ctor_wellFormed hd 0 (List.getElem_mem hk),
                hD.ctor_noEmptyLifetime hd 0 (List.getElem_mem hk),
                hD.ctor_lftScoped hd 0 (List.getElem_mem hk)⟩
            obtain ⟨x, hx, hs⟩ := SnapErasure.pullback_substDeclM hD hok hlftB hsub hargsD
              (he k (by rw [hlf]; exact hk)) (by simp [TypeDecl.fieldTypes]) hv
              SnapErasure.subsumed_self G
            exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
        refine ⟨.cons T 0 τs xs, .unfold hd hone (by omega) (by rw [hxs, hlf])
          (fun k hk => ?_), .cons rfl rfl hlenτ (fun j hj => ?_)
            (by rw [hxs, ← hlen, hlf]) (fun k hk => (hP k hk (by omega)).2)⟩
        · rw [hlf] at hk
          simp only [TypeDecl.fieldTypes, List.getElem_map]
          exact (hP k (by omega) hk).1
        · exact Compat.ofShapeRec (hwa.2 _ (List.getElem_mem hj))
            (hwa'.2 _ (List.getElem_mem _)) (hc.2 _ (List.getElem_mem hj))
            (hc'.2 _ (List.getElem_mem _)) (hargs j hj).toShape
  case cons =>
      pn_circ_intros
      rename_i T n τs τs' υs υs' he0 he1 hlenτ hargs hlenυ _ ihυ hw hw' hc hc'
      subst he0 he1
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨ys, rfl, hlen', he⟩ := hE.inv_cons
      have hwυ := (Value.WellFormedL.cons_iff.mp hw).2.2
      have hwυ' := (Value.WellFormedL.cons_iff.mp hw').2.2
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc hc'
      obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := υs.length)
        (P := fun k x => ∀ hk : k < υs.length, SnapErasure D Γ₂ F υs[k] x ∧
          SubtypeMixed D Δ Γ₂ _ .circ G x (ys[k]'(by omega)))
        (fun k hk => by
          obtain ⟨x, hx, hs⟩ := ihυ k hk (hwυ _ (List.getElem_mem hk))
            (hwυ' _ (List.getElem_mem (by omega))) (hc.2 _ (List.getElem_mem hk))
            (hc'.2 _ (List.getElem_mem (by omega))) Γ₂ A₂ hΓ hA F G _ hcov (he k (by omega))
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.cons T n τs xs, .cons hxs.symm (fun k hk => (hP k (by omega) hk).1),
        .cons rfl rfl hlenτ hargs (by omega) (fun k hk => (hP k hk (by omega)).2)⟩
  case consAdt =>
    pn_circ_intros
    rename_i T T_d n αs' τs τs' υs τf he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ihυ
      hw hw' hc hc'
    subst he0 he1 hfields
    intro Γ₂ A₂ hΓ hA F G y' hcov hE
    have hwυ := (Value.WellFormedL.cons_iff.mp hw).2.2
    have hwadt := hw'.toWF hc'
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc hc'
    have hfw : ∀ k (hk : k < (T_d.fieldTypes n αs' τs').length),
        ((T_d.fieldTypes n αs' τs')[k]).WellFormedL D Δ.toBC ∧
          ((T_d.fieldTypes n αs' τs')[k]).ClosedIn [] := fun k hk =>
      ⟨TypeDecl.fieldTypes_wellFormedL hD hd hw' k hk,
        (TypeDecl.fieldTypes_wellFormed hD hd hwadt k hk).closed⟩
    rcases hE.inv_adt with rfl | ⟨T_d', ys, hd', hone, hlenα', rfl, hlen, he⟩
    · obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := υs.length)
        (P := fun k x => ∀ hk : k < υs.length, SnapErasure D Γ₂ F υs[k] x ∧
          SubtypeMixed D Δ Γ₂ _ .circ G x ((T_d.fieldTypes n αs' τs')[k]'(by omega)))
        (fun k hk => by
          obtain ⟨x, hx, hs⟩ := ihυ k hk (hwυ _ (List.getElem_mem hk))
            (hfw k (by omega)).1 (hc.2 _ (List.getElem_mem hk)) (hfw k (by omega)).2
            Γ₂ A₂ hΓ hA F G _ hcov .refl
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.cons T n τs xs, .cons hxs.symm (fun k hk => (hP k (by omega) hk).1),
        .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl (by omega)
          (fun k hk => (hP k hk (by omega)).2)⟩
    · obtain rfl := hd.unique hd'
      obtain rfl : n = 0 := by omega
      obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := υs.length)
        (P := fun k x => ∀ hk : k < υs.length, SnapErasure D Γ₂ F υs[k] x ∧
          SubtypeMixed D Δ Γ₂ _ .circ G x (ys[k]'(by omega)))
        (fun k hk => by
          obtain ⟨x, hx, hs⟩ := ihυ k hk (hwυ _ (List.getElem_mem hk))
            (hfw k (by omega)).1 (hc.2 _ (List.getElem_mem hk)) (hfw k (by omega)).2
            Γ₂ A₂ hΓ hA F G _ hcov (he k (by omega))
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.cons T 0 τs xs, .cons hxs.symm (fun k hk => (hP k (by omega) hk).1),
        .cons rfl rfl hlenτ hargs (by omega) (fun k hk => (hP k hk (by omega)).2)⟩
  case adtStruct =>
      pn_circ_intros
      rename_i T T_d αs τs τs' υs τf he0 he1 hd hlenα hone hlenτ hargs hf hlenυ _ ihυ
        hw hw' hc hc'
      subst he0 he1 hf
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨ys, rfl, hlen', he⟩ := hE.inv_cons
      have hwυ' := (Value.WellFormedL.cons_iff.mp hw').2.2
      have hwadt := hw.toWF hc
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc hc'
      obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list
        (n := (T_d.fieldTypes 0 αs τs).length)
        (P := fun k x => ∀ hk : k < (T_d.fieldTypes 0 αs τs).length,
          SnapErasure D Γ₂ F (T_d.fieldTypes 0 αs τs)[k] x ∧
          SubtypeMixed D Δ Γ₂ _ .circ G x (ys[k]'(by omega)))
        (fun k hk => by
          obtain ⟨x, hx, hs⟩ := ihυ k hk (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk)
            (hwυ' _ (List.getElem_mem (by omega)))
            (TypeDecl.fieldTypes_wellFormed hD hd hwadt k hk).closed
            (hc'.2 _ (List.getElem_mem (by omega))) Γ₂ A₂ hΓ hA F G _ hcov (he k (by omega))
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.cons T 0 τs xs,
        .unfold hd hone hlenα hxs.symm (fun k hk => (hP k (by omega) hk).1),
        .cons rfl rfl hlenτ hargs (by omega) (fun k hk => (hP k hk (by omega)).2)⟩
  case fnPtr =>
      pn_circ_intros
      rename_i he₀ he₁ h _ _ _ _
      subst he₀ he₁
      intro Γ₂ A₂ hΓ _ F G y' _ hE
      rw [hE.inv_fnPtr]
      exact ⟨_, .refl, .fnPtr rfl rfl rfl ((h.fnPtr_reindex (Α' := G)).mono hΓ.2)⟩
  case covariant =>
      pn_circ_intros; rename_i ih hw hw' hc hc'
      intro _ Γ₂ hΓ F G b' hE
      exact ih hw hw' hc hc' Γ₂ ∅ hΓ (by simp) F G b' LftCovers.empty hE
  case contravariant =>
      pn_circ_intros
      intro hq
      exact absurd rfl hq
  case invariant =>
      pn_circ_intros; rename_i ih _ hw hw' hc hc'
      intro _ Γ₂ hΓ F G b' hE
      exact ih hw hw' hc hc' Γ₂ ∅ hΓ (by simp) F G b' LftCovers.empty hE

/-- **The erasure pullback along `⊢_G`** (BC's `Subtype.erasure_pullbackRec`): an erasure
    of the target of a mixed subtyping derivation lifts to an erasure of its source, the
    two being related at the residual index. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixed.erasure_pullbackRec {D : DeclCtx}
    (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx} {Gh : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {A : LftSet} {x y : Value} (h : SubtypeMixed D Δ Γ Gh .circ A x y)
    (hw : x.WellFormedL D Δ.toBC) (hl₀ : x.Closed) {F G : LftSet} {y' : Value}
    (hc : LftCovers Γ A F G) (hE : SnapErasure D Γ F y y') :
    ∃ x', SnapErasure D Γ F x x' ∧ SubtypeMixed D Δ Γ Gh .circ G x' y' :=
  erasure_pullbackBlock hD h hw ((h.wellFormedL_iff hD hl₀).mp hw) hl₀
    ((h.closed_iff hD).mp hl₀) Γ A (MLe.refl _) (fun _ hβ => Or.inl hβ) F G _ hc hE

/-- **Guided erasure (GL) along `⊢_G`** (BC's `Subtype.guidedEraseRec`): a content
    relaxation `τ ≤_F σ` factors through an erasure `e` of `τ` with `e ≤_∅ σ`, and `e`
    mentions no lifetime `τ` does not. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixed.guidedEraseRec {D : DeclCtx}
    {Δ : LLBCA.TyVarCtx} {Gh : Finset Lifetime} {Γ : LLBCA.LftCtx} {F : LftSet}
    {τ σ : Value} (hD : D.WellFormed) (hw : τ.WellFormedL D Δ.toBC) (hl₀ : τ.Closed)
    (h : SubtypeMixed D Δ Γ Gh .circ F τ σ) :
    ∃ e, SubtypeMixed D Δ Γ Gh .circ F τ e ∧ SubtypeMixed D Δ Γ Gh .circ ∅ e σ ∧
      ∀ Γ' : LftCtx, τ.AllValidLifetimes Γ' → e.AllValidLifetimes Γ' := by
  obtain ⟨e, he, hs⟩ := h.erasure_pullbackRec hD hw hl₀
    (fun a ha => Or.inl (SnapErasure.subsumed_self a ha)) .refl
  exact ⟨e, SubtypeMixed.of_bc (he.sound (Δ := Δ.toBC)), hs, he.allValidLifetimes hD⟩

/-- `SubtypeMixed.guidedEraseRec` for a relaxation at any polarity, the erasure step read
    as a `±` link (PMTF-5): the erasure is a BC subtyping in `Γ` (P-mono at `±`,
    `SubtypeMixed.of_bc_le_pm`); the residual step is at `∘` (P-kill). -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixed.guidedEraseRecPm {D : DeclCtx}
    {Δ : LLBCA.TyVarCtx} {Gh : Finset Lifetime} {Γ : LLBCA.LftCtx} {ε : LLBCA.Polarity}
    {Γ_b : LLBCA.LftCtx} {F : LftSet}
    {τ σ : Value} (hD : D.WellFormed) (hw : τ.WellFormedL D Δ.toBC) (hl₀ : τ.Closed)
    (h : SubtypeMixed D Δ Γ Gh ε F τ σ) :
    ∃ e, SubtypeMixed D Δ Γ Gh (.pm Γ_b) F τ e ∧ SubtypeMixed D Δ Γ Gh .circ ∅ e σ ∧
      ∀ Γ' : LftCtx, τ.AllValidLifetimes Γ' → e.AllValidLifetimes Γ' := by
  obtain ⟨e, he, hs⟩ := h.pkill.erasure_pullbackRec hD hw hl₀
    (fun a ha => Or.inl (SnapErasure.subsumed_self a ha)) .refl
  exact ⟨e, SubtypeMixed.of_bc_le_pm (he.sound (Δ := Δ.toBC)) (BC.Ctx.Le.refl _), hs,
    he.allValidLifetimes hD⟩

/-- **Guided erasure at the source's own index along `⊢_G`** (BC's
    `Subtype.guidedErasure_selfRec`): a relaxation `x ≤_F y` factors through an erasure of
    `x` at `F` below `y` at the empty index. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixed.guidedErasure_selfRec {D : DeclCtx}
    (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {Gh : Finset Lifetime}
    {F : LftSet} {x y : Value} (h : SubtypeMixed D Δ Γ Gh .circ F x y)
    (hw : x.WellFormedL D Δ.toBC) (hl₀ : x.Closed) :
    ∃ e, SnapErasure D Γ F x e ∧ SubtypeMixed D Δ Γ Gh .circ ∅ e y :=
  h.erasure_pullbackRec hD hw hl₀ (fun a ha => Or.inl (SnapErasure.subsumed_self a ha)) .refl

/-- **Erasure oracle along `⊢_G`** (BC's `SnapErasure.exists_oracle`): one function choosing,
    for every content relaxation `x ≤_F y` of a well-formed closed source, an erasure of `x`
    at `F` below `y` at the empty index. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixed.exists_snapErasure_oracle {D : DeclCtx}
    (hD : D.WellFormed) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx) (Gh : Finset Lifetime) :
    ∃ E : LftSet → Value → Value → Value,
      (∀ F x y, SnapErasure D Γ F x (E F x y)) ∧
      ∀ F x y, SubtypeMixed D Δ Γ Gh .circ F x y → x.WellFormedL D Δ.toBC → x.Closed →
        SubtypeMixed D Δ Γ Gh .circ ∅ (E F x y) y := by
  classical
  have h : ∀ (F : LftSet) (x y : Value), ∃ e, SnapErasure D Γ F x e ∧
      (SubtypeMixed D Δ Γ Gh .circ F x y → x.WellFormedL D Δ.toBC → x.Closed →
        SubtypeMixed D Δ Γ Gh .circ ∅ e y) := by
    intro F x y
    by_cases hs : SubtypeMixed D Δ Γ Gh .circ F x y ∧ x.WellFormedL D Δ.toBC ∧ x.Closed
    · obtain ⟨e, he, hle⟩ := hs.1.guidedErasure_selfRec hD hs.2.1 hs.2.2
      exact ⟨e, he, fun _ _ _ => hle⟩
    · exact ⟨x, .refl, fun h₁ h₂ h₃ => (hs ⟨h₁, h₂, h₃⟩).elim⟩
  choose E hE using h
  exact ⟨E, fun F x y => (hE F x y).1, fun F x y => (hE F x y).2⟩

end BorrowCheck.BC

end
