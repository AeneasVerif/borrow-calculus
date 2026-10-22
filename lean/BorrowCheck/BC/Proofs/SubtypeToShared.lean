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

/-- Every subtyping derivation from a source satisfying the recursive part of
    well-formedness is also a shared-subtyping derivation. The source supplies the additional
    promise/current compatibility required by shared reserved activation. The rules
    that have no exact shared counterpart are still covered:
    `Subtype-SharedLoan-Dead-Left` and `Subtype-SharedLoan-Subsumed` both map to
    `SharedSubtype-SharedLoan-Left`, which drops the source loan without any
    deadness or subsumption premise, and `Subtype-MutableLoan-Same` maps to
    `SharedSubtype-MutableLoan-Right` after weakening the context with
    `SharedSubtype.kill_mono`. The shared judgement has no index `Α`, so the
    bridge holds at every `Α`. -/
theorem Subtype.toSharedRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₀ : v₀.WellFormedL D Δ)
    (hc : v₀.Closed := by lcv_close) :
    SharedSubtype D Δ Γ v₀ v₁ := by
  have h₁ : v₁.WellFormedL D Δ := (h.wellFormedL_iff hD hc).mp h₀
  have hc₁ : v₁.Closed := (h.closed_iff hD).mp hc
  refine Subtype.recSub
    (motive_1 := fun Γ _ v₀ v₁ _ => v₀.Closed → v₁.Closed →
      v₀.WellFormedL D Δ → v₁.WellFormedL D Δ → SharedSubtype D Δ Γ v₀ v₁)
    (motive_2 := fun Γ p τ τ' _ => τ.Closed → τ'.Closed →
      τ.WellFormedL D Δ → τ'.WellFormedL D Δ → SharedSubtypeV D Δ Γ p τ τ')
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
    ?fSymbolic ?fIfThenElse h hc hc₁ h₀ h₁
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ h ih _ _ hw₀ hw₁
      exact .symbolicSubtype he₀ he₁ (ih (by lcv_close) (by lcv_close) (by simp) (by simp))
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ _ _ hw₀ hw₁
      subst he₀; subst he₁
      rw [Value.WellFormedL.ifThenElse_iff] at hw₀ hw₁
      exact .ifThenElse rfl rfl (ih₀ (by lcv_close) (by lcv_close) hw₀.2.1 hw₁.2.1) (ih₁ (by lcv_close) (by lcv_close) hw₀.2.2 hw₁.2.2)
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ hp hwp _ _ _ ihc ihf _ _ hw₀ hw₁
      subst he₀; subst he₁
      rw [Value.WellFormedL.resLoan_iff] at hw₀ hw₁
      exact .resLoan rfl rfl hα hβ (hp.toCompatRec hD hw₁.2.2.1).symm hwp
        (ihc (by lcv_close) (by lcv_close) hw₀.2.2.2.1 hw₁.2.2.2.1) (ihf (by lcv_close) (by lcv_close) hw₀.2.2.2.2 hw₁.2.2.2.2)
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ hwf ihp ihf _ _ hw₀ hw₁
      subst he₀; subst he₁
      rw [Value.WellFormedL.resBorrow_iff] at hw₀ hw₁
      exact .resBorrow rfl rfl hα hβ (ihp (by lcv_close) (by lcv_close) hw₀.2.1 hw₁.2.1)
        (ihf (by lcv_close) (by lcv_close) hw₁.2.2 hw₀.2.2) hwf
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf _ _ _ _ hw _
      subst he₀
      exact .resLoanActivate rfl he₁ hd (Value.WellFormedL.resLoan_iff.mp hw).1 hcf
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hd _ _ _ _
      exact .resBorrowActivate he₀ he₁ hd
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf hwp hwc _ _ _ _
      exact .resLoanDeadRight he₀ he₁ hd hpc hcf hwp hwc
  case resBorrowRight =>
      intros; rename_i he₀ he₁ _ _ _ _
      exact .resBorrowRight he₀ he₁
  case fResLoan => intros; trivial
  case fResBorrow => intros; trivial
  case refl =>
      intros; rename_i he₀ _ _ _ _; subst he₀
      exact .refl rfl
  case transRule =>
      /- The intermediate value is well formed by `Subtype.wellFormed_iff`, so
         both halves become shared derivations, composed by `SharedSubtype-Trans`. -/
      intro _ _ _ _ _ hs₀ _ ih₀ ih₁ hc₀ hc₂ hw₀ hw₂
      have hwm := (hs₀.wellFormedL_iff hD hc₀).mp hw₀
      have hcm := (hs₀.closed_iff hD).mp hc₀
      exact .transRule (ih₀ (by lcv_close) (by lcv_close) hw₀ hwm) (ih₁ (by lcv_close) (by lcv_close) hwm hw₂)
  case mutBorrow =>
      intros; rename_i he0 he1 hle _ hwf _ ihp ihc _ _ hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormedL.mutBorrow_iff] at hw₀ hw₁
      exact .mutBorrow rfl rfl hle
        (ihp (by lcv_close) (by lcv_close) hw₁.2.1 hw₀.2.1) hwf (ihc (by lcv_close) (by lcv_close) hw₀.2.2 hw₁.2.2)
  case shrBorrow =>
      intros; rename_i he0 he1 hle hss _ _ _ _
      exact .shrBorrow he0 he1 hle hss
  case mutLoan =>
      intros; rename_i he0 he1 hle _ ih _ _ hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormedL.mutLoan_iff] at hw₀ hw₁
      exact .mutLoan rfl rfl hle (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case shrLoan =>
      intros; rename_i he0 he1 _ _ ih _ _ hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormedL.shrLoan_iff] at hw₀ hw₁
      exact .shrLoan rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case shrLoanSubsumed =>
      /- The target is the inner type itself, so — exactly as in
         `Subtype-SharedLoan-Dead-Left` — the source's shared loan is simply
         dropped by `SharedSubtype-SharedLoan-Left`, which needs neither the
         subsumption premise nor `Α`. -/
      intros; rename_i he0 he1 _ _ _ ih _ _ hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormedL.shrLoan_iff] at hw₀
      exact .shrLoanLeft rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case box =>
      intros; rename_i he0 he1 _ ih _ _ hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormedL.box_iff] at hw₀ hw₁
      exact .box rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case tuple =>
      intros; rename_i he0 he1 hlen _ ih _ _ hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormedL.tuple_iff] at hw₀ hw₁
      exact .tuple rfl rfl hlen (fun i hi =>
        ih i hi (by lcv_close) (by lcv_close) (hw₀ _ (List.getElem_mem hi))
          (hw₁ _ (List.getElem_mem (by omega))))
  case bot =>
      intros; rename_i he0 he1 _ hcompat hwf _ _ _ _ _
      exact .bot he0 he1 hcompat.symm hwf
  case mutLoanDeadLeft =>
      intros; rename_i he0 he1 hdead _ ih _ _ hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormedL.mutLoan_iff] at hw₀
      exact .mutLoanDeadLeft rfl rfl hdead (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case shrLoanDeadLeft =>
      intros; rename_i he0 he1 _ _ ih _ _ hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormedL.shrLoan_iff] at hw₀
      exact .shrLoanLeft rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case mutLoanRight =>
      intros; rename_i he0 he1 _ _ ih _ _ _ hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormedL.mutLoan_iff] at hw₁
      exact .mutLoanRight rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case mutLoanSame =>
      intros; rename_i he0 he1 _ ih _ _ hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormedL.mutLoan_iff] at hw₁
      exact .mutLoanRight rfl rfl (SharedSubtype.kill_mono _ (ih (by lcv_close) (by lcv_close) hw₀ hw₁))
  case shrLoanRight =>
      intros; rename_i he0 he1 _ ih _ _ hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormedL.shrLoan_iff] at hw₁
      exact .shrLoanRight rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case adt =>
      intros
      rename_i he0 he1 hd hlenα hlft hlenτ _ hcontra hcall ih _ _ hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormedL.adt_iff] at hw₀ hw₁
      exact .adt rfl rfl hd hlenα hlft hlenτ
        (fun j hj => ih j hj (by lcv_close) (by lcv_close) (hw₀.2 _ (List.getElem_mem hj))
          (hw₁.2 _ (List.getElem_mem (by omega)))) hcontra hcall
  case cons =>
      intros; rename_i he0 he1 hlenτ hargs hwf hlenυ _ ihυ _ _ hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormedL.cons_iff] at hw₀ hw₁
      exact .cons rfl rfl hlenτ hargs hwf hlenυ
        (fun k hk => ihυ k hk (by lcv_close) (by lcv_close) (hw₀.2.2 _ (List.getElem_mem hk))
          (hw₁.2.2 _ (List.getElem_mem (by omega))))
  case consAdt =>
      intros; rename_i he0 he1 hd hlenα hlenτ hargs hcs hwf' hn hfields hlenυ _ ihυ _ _ hw₀ hw₁
      subst he0; subst he1; subst hfields
      rw [Value.WellFormedL.cons_iff] at hw₀
      exact .consAdt rfl rfl hd hlenα hlenτ hargs (fun j hj hcj => (hcs j hj hcj)) hwf' hn rfl hlenυ
        (fun k hk => ihυ k hk (by lcv_close) (by lcv_close) (hw₀.2.2 _ (List.getElem_mem hk))
          (TypeDecl.fieldTypes_wellFormedL hD hd hw₁ k (by omega)))
  case adtStruct =>
      intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hcall hwf hwf' hf hlenυ _ ihυ _ _ hw₀ hw₁
      subst he0; subst he1; subst hf
      rw [Value.WellFormedL.cons_iff] at hw₁
      exact .adtStruct rfl rfl hd hlenα hone hlenτ hargs hcall hwf hwf' rfl hlenυ
        (fun k hk => ihυ k hk (by lcv_close) (by lcv_close) (TypeDecl.fieldTypes_wellFormedL hD hd hw₀ k hk)
          (hw₁.2.2 _ (List.getElem_mem (by omega))))
  case covariant => intros; rename_i _ ih _ _ hw₀ hw₁; exact .covariant (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case contravariant =>
      intros; rename_i _ ih _ _ hw₀ hw₁; exact .contravariant (ih (by lcv_close) (by lcv_close) hw₁ hw₀)
  case invariant =>
      intros; rename_i _ _ ih ih' _ _ hw₀ hw₁
      exact .invariant (ih (by lcv_close) (by lcv_close) hw₀ hw₁) (ih' (by lcv_close) (by lcv_close) hw₁ hw₀)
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
      intro Γ Γ_fb _ _ _ τ_fn τ'_fn γ _ n n' _ _ _ _ _ _ βs ιs hcs hcs' hwf' hγ hΓ_fb he₀ he₁ hlen
        hfresh hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat _ _ ihs ih hc₀ hc₁ hw₀ hw₁
      subst hΓ_fb
      unfold Value.replaceDead at he₀ he₁
      have hw₀m := (Value.WellFormedL.mapOptLifetimes_iff hD τ_fn (Γ.substDead γ) hc₀).mpr hw₀
      have hw₁m := (Value.WellFormedL.mapOptLifetimes_iff hD τ'_fn (Γ.substDead γ) hc₁).mpr hw₁
      have hc₀m := Value.LC_mapOptLifetimes (Γ.substDead γ) τ_fn hc₀
      have hc₁m := Value.LC_mapOptLifetimes (Γ.substDead γ) τ'_fn hc₁
      rw [he₀] at hw₀m hc₀m
      rw [he₁] at hw₁m hc₁m
      have hβ : (βs.map some).length = n' := by
        simp only [List.length_map]; exact hfresh.1
      have hι : (ιs.map some).length = n := by
        simp only [List.length_map]; exact hιlen
      obtain ⟨-, hτs₀, hτ₀⟩ := hw₀m.fnPtr_open hD hc₀m _ hι
      obtain ⟨-, hτs₁, hτ₁⟩ := hw₁m.fnPtr_open hD hc₁m _ hβ
      have hc₀' := hc₀m
      have hc₁' := hc₁m
      simp only [Value.ClosedIn, Values.LC_iff] at hc₀' hc₁'
      exact .fnPtr hcs hcs' hwf' hγ rfl he₀ he₁ hlen hfresh hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat
        (fun k hk => ihs k hk
          (Value.LC_openLft hβ _ [] (hc₁'.2.1 _ (List.getElem_mem (by omega))))
          (Value.LC_openLft hι _ [] (hc₀'.2.1 _ (List.getElem_mem hk))) (hτs₁ _ (List.getElem_mem (by omega)))
          (hτs₀ _ (List.getElem_mem hk)))
        (ih (Value.LC_openLft hι _ [] hc₀'.2.2) (Value.LC_openLft hβ _ [] hc₁'.2.2) hτ₀ hτ₁)


/-- `Subtype.toSharedRec` from a well-formed source. Only the recursive part
    of well-formedness is used: closedness of the lifetimes plays no role. -/
theorem Subtype.toShared {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₀ : v₀.WellFormed D Δ) :
    SharedSubtype D Δ Γ v₀ v₁ :=
  h.toSharedRec hD h₀.toL (h₀.closed v₀)

/-- A variance-indexed subtyping is a shared one, from a recursively well-formed
    source. -/
theorem SubtypeV.toSharedRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Value}
    (h : SubtypeV D Δ Γ p τ τ') (h₀ : τ.WellFormedL D Δ)
    (hc : τ.Closed := by lcv_close) :
    SharedSubtypeV D Δ Γ p τ τ' := by
  have h₁ : τ'.WellFormedL D Δ := (h.wellFormedL_iff hD hc).mp h₀
  cases h with
  | covariant h => exact .covariant (h.toSharedRec hD h₀ hc)
  | contravariant h =>
      exact .contravariant (h.toSharedRec hD h₁ ((h.closed_iff hD).mpr hc))
  | invariant h h' =>
      exact .invariant (h.toSharedRec hD h₀ hc) (h'.toSharedRec hD h₁ ((h.closed_iff hD).mp hc))

/-- `SubtypeV.toSharedRec` from a well-formed source. -/
theorem SubtypeV.toShared {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Value}
    (h : SubtypeV D Δ Γ p τ τ') (h₀ : τ.WellFormed D Δ) :
    SharedSubtypeV D Δ Γ p τ τ' :=
  h.toSharedRec hD h₀.toL (h₀.closed τ)

end BorrowCheck.BC

end
