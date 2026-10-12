/-
  BorrowCheck.BC.Proofs.SubtypeToShared — every subtyping derivation from a
  well-formed source is also a shared-subtyping derivation.

  `Subtype-Trans` maps to `SharedSubtype-Trans`, so the bridge does not depend
  on the transitivity theory and can be used by the variance soundness lemmas
  (`BC.Proofs.Variance`).
-/
module

public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.BC

/-- Every subtyping derivation from a well-formed source is also a
    shared-subtyping derivation. The source supplies the additional
    promise/current compatibility required by shared reserved activation. The rules
    that have no exact shared counterpart are still covered:
    `Subtype-SharedLoan-Dead-Left` and `Subtype-SharedLoan-Subsumed` both map to
    `SharedSubtype-SharedLoan-Left`, which drops the source loan without any
    deadness or subsumption premise, and `Subtype-MutableLoan-Same` maps to
    `SharedSubtype-MutableLoan-Right` after weakening the context with
    `SharedSubtype.kill_mono`. The shared judgement has no index `Α`, so the
    bridge holds at every `Α`. -/
theorem Subtype.toShared {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₀ : v₀.WellFormed D Δ) :
    SharedSubtype D Δ Γ v₀ v₁ := by
  have h₁ : v₁.WellFormed D Δ := (h.wellFormed_iff hD).mp h₀
  refine Subtype.recSub
    (motive_1 := fun Γ _ v₀ v₁ _ =>
      v₀.WellFormed D Δ → v₁.WellFormed D Δ → SharedSubtype D Δ Γ v₀ v₁)
    (motive_2 := fun Γ p τ τ' _ =>
      τ.WellFormed D Δ → τ'.WellFormed D Δ → SharedSubtypeV D Δ Γ p τ τ')
    (motive_3 := fun _ _ _ _ _ => True)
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
    ?fSymbolic ?fIfThenElse h h₀ h₁
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ h ih hw₀ hw₁
      exact .symbolicSubtype he₀ he₁ (ih (by simp) (by simp))
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ hw₀ hw₁
      subst he₀; subst he₁
      rw [Value.WellFormed.ifThenElse_iff] at hw₀ hw₁
      exact .ifThenElse rfl rfl (ih₀ hw₀.2.1 hw₁.2.1) (ih₁ hw₀.2.2 hw₁.2.2)
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ hp _ _ _ ihc ihf hw₀ hw₁
      subst he₀; subst he₁
      rw [Value.WellFormed.resLoan_iff] at hw₀ hw₁
      exact .resLoan rfl rfl hα hβ (hp.toCompat hD hw₁.2.2.1).symm
        (ihc hw₀.2.2.2.1 hw₁.2.2.2.1) (ihf hw₀.2.2.2.2 hw₁.2.2.2.2)
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf hw₀ hw₁
      subst he₀; subst he₁
      rw [Value.WellFormed.resBorrow_iff] at hw₀ hw₁
      exact .resBorrow rfl rfl hα hβ (ihp hw₀.2.1 hw₁.2.1)
        (ihf hw₁.2.2 hw₀.2.2)
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf _ _ hw _
      subst he₀
      exact .resLoanActivate rfl he₁ hd (Value.WellFormed.resLoan_iff.mp hw).1 hcf
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hd _ _
      exact .resBorrowActivate he₀ he₁ hd
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf _ _
      exact .resLoanDeadRight he₀ he₁ hd hpc hcf
  case resBorrowRight =>
      intros; rename_i he₀ he₁ _ _
      exact .resBorrowRight he₀ he₁
  case fResLoan => intros; trivial
  case fResBorrow => intros; trivial
  case refl =>
      intros; rename_i he₀ _ _; subst he₀
      exact .refl rfl
  case transRule =>
      /- The intermediate value is well formed by `Subtype.wellFormed_iff`, so
         both halves become shared derivations, composed by `SharedSubtype-Trans`. -/
      intro _ _ _ _ _ hs₀ _ ih₀ ih₁ hw₀ hw₂
      have hwm := (hs₀.wellFormed_iff hD).mp hw₀
      exact .transRule (ih₀ hw₀ hwm) (ih₁ hwm hw₂)
  case mutBorrow =>
      intros; rename_i he0 he1 hle _ _ ihp ihc hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.mutBorrow_iff] at hw₀ hw₁
      exact .mutBorrow rfl rfl hle
        (ihp hw₁.2.1 hw₀.2.1) (ihc hw₀.2.2 hw₁.2.2)
  case shrBorrow =>
      intros; rename_i he0 he1 hle hss _ _
      exact .shrBorrow he0 he1 hle hss
  case mutLoan =>
      intros; rename_i he0 he1 hle _ ih hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.mutLoan_iff] at hw₀ hw₁
      exact .mutLoan rfl rfl hle (ih hw₀ hw₁)
  case shrLoan =>
      intros; rename_i he0 he1 _ _ ih hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.shrLoan_iff] at hw₀ hw₁
      exact .shrLoan rfl rfl (ih hw₀ hw₁)
  case shrLoanSubsumed =>
      /- The target is the inner type itself, so — exactly as in
         `Subtype-SharedLoan-Dead-Left` — the source's shared loan is simply
         dropped by `SharedSubtype-SharedLoan-Left`, which needs neither the
         subsumption premise nor `Α`. -/
      intros; rename_i he0 he1 _ _ _ ih hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.shrLoan_iff] at hw₀
      exact .shrLoanLeft rfl rfl (ih hw₀ hw₁)
  case box =>
      intros; rename_i he0 he1 _ ih hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.box_iff] at hw₀ hw₁
      exact .box rfl rfl (ih hw₀ hw₁)
  case tuple =>
      intros; rename_i he0 he1 hlen _ ih hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.tuple_iff] at hw₀ hw₁
      exact .tuple rfl rfl hlen (fun i hi =>
        ih i hi (hw₀ _ (List.getElem_mem hi))
          (hw₁ _ (List.getElem_mem (by omega))))
  case bot =>
      intros; rename_i he0 he1 _ hcompat _ _ _
      exact .bot he0 he1 hcompat.symm
  case mutLoanDeadLeft =>
      intros; rename_i he0 he1 hdead _ ih hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.mutLoan_iff] at hw₀
      exact .mutLoanDeadLeft rfl rfl hdead (ih hw₀ hw₁)
  case shrLoanDeadLeft =>
      intros; rename_i he0 he1 _ _ ih hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.shrLoan_iff] at hw₀
      exact .shrLoanLeft rfl rfl (ih hw₀ hw₁)
  case mutLoanRight =>
      intros; rename_i he0 he1 _ _ ih _ hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.mutLoan_iff] at hw₁
      exact .mutLoanRight rfl rfl (ih hw₀ hw₁)
  case mutLoanSame =>
      intros; rename_i he0 he1 _ ih hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.mutLoan_iff] at hw₁
      exact .mutLoanRight rfl rfl (SharedSubtype.kill_mono _ (ih hw₀ hw₁))
  case shrLoanRight =>
      intros; rename_i he0 he1 _ ih hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.shrLoan_iff] at hw₁
      exact .shrLoanRight rfl rfl (ih hw₀ hw₁)
  case adt =>
      intros
      rename_i he0 he1 hd hlenα hlft hlenτ _ ih hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.adt_iff] at hw₀ hw₁
      exact .adt rfl rfl hd hlenα hlft hlenτ
        (fun j hj => ih j hj (hw₀.2 _ (List.getElem_mem hj))
          (hw₁.2 _ (List.getElem_mem (by omega))))
  case cons =>
      intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.cons_iff] at hw₀ hw₁
      exact .cons rfl rfl hlenτ hargs hlenυ
        (fun k hk => ihυ k hk (hw₀.2.2 _ (List.getElem_mem hk))
          (hw₁.2.2 _ (List.getElem_mem (by omega))))
  case consAdt =>
      intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ihυ hw₀ hw₁
      subst he0; subst he1; subst hfields
      rw [Value.WellFormed.cons_iff] at hw₀
      exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ
        (fun k hk => ihυ k hk (hw₀.2.2 _ (List.getElem_mem hk))
          (TypeDecl.fieldTypes_wellFormed hD hd hw₁ k (by omega)))
  case adtStruct =>
      intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hf hlenυ _ ihυ hw₀ hw₁
      subst he0; subst he1; subst hf
      rw [Value.WellFormed.cons_iff] at hw₁
      exact .adtStruct rfl rfl hd hlenα hone hlenτ hargs rfl hlenυ
        (fun k hk => ihυ k hk (TypeDecl.fieldTypes_wellFormed hD hd hw₀ k hk)
          (hw₁.2.2 _ (List.getElem_mem (by omega))))
  case covariant => intros; rename_i _ ih hw₀ hw₁; exact .covariant (ih hw₀ hw₁)
  case contravariant =>
      intros; rename_i _ ih hw₀ hw₁; exact .contravariant (ih hw₁ hw₀)
  case invariant =>
      intros; rename_i _ _ ih ih' hw₀ hw₁
      exact .invariant (ih hw₀ hw₁) (ih' hw₁ hw₀)
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial
  case fFnPtr => intros; trivial
  case fnPtr =>
      intros; rename_i he₀ he₁ hlen _ _ ihs ih hw₀ hw₁
      subst he₀; subst he₁
      rw [Value.WellFormed.fnPtr_iff] at hw₀ hw₁
      exact .fnPtr rfl rfl hlen
        (fun k hk => ihs k hk (hw₁.1 _ (List.getElem_mem (by omega)))
          (hw₀.1 _ (List.getElem_mem hk)))
        (ih hw₀.2 hw₁.2)

theorem SubtypeV.toShared {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Value}
    (h : SubtypeV D Δ Γ p τ τ') (h₀ : τ.WellFormed D Δ) :
    SharedSubtypeV D Δ Γ p τ τ' := by
  have h₁ : τ'.WellFormed D Δ := (h.wellFormed_iff hD).mp h₀
  cases h with
  | covariant h => exact .covariant (h.toShared hD h₀)
  | contravariant h => exact .contravariant (h.toShared hD h₁)
  | invariant h h' =>
      exact .invariant (h.toShared hD h₀) (h'.toShared hD h₁)

end BorrowCheck.BC

end
