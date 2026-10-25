/-
  BorrowCheck.BC.Proofs.Transitivity — transitivity of subtyping, and
  backward preservation of forgettability.

  `Subtype-Trans` is a rule of the judgement, so `Subtype.trans` is that rule.
  What still needs proving is the *backward* direction of forgettability:
  `Forgettable.of_subtype`.

  These live in their own module because their ADT cases need
  `SharedSubtype.substDeclTrans` from `BC.Proofs.VarianceTransport`, which in
  turn needs `WfVariance.substDeclShared` from `BC.Proofs.Variance` — and
  `Variance.lean` imports `BC.Proofs.Subtyping`, where the rest of the subtyping
  theory lives. Splitting them out is what breaks that cycle.

  Transitivity of *shared* subtyping is proved upstream, in
  `BC.Proofs.SharedTransitivity`.

  `Forgettable.of_subtype` recurses structurally on the subtyping derivation,
  through `Subtype.recSub` — plain structural recursion, with no measure on the
  compared values. That matters because `Subtype-Adt-Struct` unfolds a
  structure into `𝒟`'s declared field types,
  which a declaration such as `struct T⟨X⟩ { (X, X, X) }` makes strictly larger
  than the ADT value they came from; recursing on the derivation instead
  sidesteps that entirely. Notably `Subtype-Adt-Struct` costs nothing here:
  it unfolds the source at the source's *own* arguments `ᾱ`/`τ̄`, and the
  `Forgettable-Struct` rule we conclude with unfolds the value at its own
  arguments too, so both sit at the same instantiation and no
  substitution-transport across the ADT header (no `Forgettable.substDeclTrans`)
  is needed — unlike the `Subtype-Adt`/`Subtype-Cons-Adt` cases, where the two
  unfoldings live at different instantiations. Two things make the structural
  recursion go through:

  * the motive is generalized over a weakening `Ctx.Le Γ Γ'`, which is what lets
    `Subtype-MutableLoan-Right` — whose premise lives at `Γ.kill α` — re-enter at
    the ambient context without an unusable `Forgettable.mono` step; and
  * the variance-indexed premises of `Subtype-Adt` carry `SubtypeV.ForgetComp`,
    the two one-sided transports guarded by their polarity, which is the shape
    `SubstHdrT.ofPositional` consumes.
-/
module

public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.BC.Proofs.HR.ClosedRec
public import BorrowCheck.BC.Proofs.HR.Desanitize
public import BorrowCheck.BC.Proofs.CompatClosed
public import BorrowCheck.Tactics.SubstFree

@[expose] public section

namespace BorrowCheck.BC

/-- **Subtyping is transitive.**

`Subtype-Trans` is a rule of the judgement, so there is nothing to prove. -/
theorem Subtype.trans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ v₂ : Value}
    (h₀ : Subtype D Δ Γ Α v₀ v₁) (h₁ : Subtype D Δ Γ Α v₁ v₂) : Subtype D Δ Γ Α v₀ v₂ :=
  .transRule h₀ h₁

/-- The backward-forgettability package carried at a *variance-indexed* premise
by the second motive of `Forgettable.of_subtype`.

Unlike a plain `SubtypeV`, it records the two one-sided transports separately,
each guarded by the polarity that makes it available. That is exactly the shape
of `SubstHdrT`, which is what lets the `Subtype-Adt` case feed
`Forgettable.substDeclTrans` from the induction hypotheses at the rule's own
type-argument premises. -/
def SubtypeV.ForgetComp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (q : Variance)
    (a b : Value) : Prop :=
  (Variance.covariant ≤ q → a.WellFormedL D Δ →
      ∀ {Γ' : LftCtx} {Α : LftSet} {ins : Bool}, Ctx.Le Γ Γ' →
        Forgettable D Δ Γ' Α ins b → Forgettable D Δ Γ' Α ins a) ∧
  (Variance.contravariant ≤ q → b.WellFormedL D Δ →
      ∀ {Γ' : LftCtx} {Α : LftSet} {ins : Bool}, Ctx.Le Γ Γ' →
        Forgettable D Δ Γ' Α ins a → Forgettable D Δ Γ' Α ins b)

private theorem Forgettable.ifThenElse_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside : Bool} {s : SymbolId} {τ₀ τ₁ : Value}
    (h : Forgettable D Δ Γ Α inside (.ifThenElse s τ₀ τ₁)) :
    Forgettable D Δ Γ Α inside τ₀ ∧ Forgettable D Δ Γ Α inside τ₁ := by
  cases h with
  | ifThenElse he h₀ h₁ => cases he; exact ⟨h₀, h₁⟩
  | var he => cases he
  | box he => cases he
  | tuple he => cases he
  | lit he => cases he
  | mutBorrow he => cases he
  | shrBorrow he => cases he
  | mutLoan he => cases he
  | shrLoan he => cases he
  | resBorrow he => cases he
  | resLoan he => cases he
  | adt he => cases he
  | cons he => cases he
  | struct he => cases he
  | bot he => cases he
  | fnPtr he => cases he
  | symbolic he => cases he

set_option maxHeartbeats 2000000 in
/-- The induction of `Forgettable.of_subtypeRecCS`, on derivations between
    locally closed values (`subtypeBlock_closedRec`): the `Subtype-Cons-Adt`
    case reads the declared forgettability of the target ADT at its
    arguments, which needs them closed. -/
private theorem forgettable_backward_closedRec {D : DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) :
    (∀ {Γ : LftCtx} {v w : Value}, SharedSubtype D Δ Γ v w →
      v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed → True) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {a b : Value}, Subtype D Δ Γ Α a b →
      a.WellFormedL D Δ → b.WellFormedL D Δ → a.Closed → b.Closed →
      ∀ {Γ' : LftCtx} {Α' : LftSet} {ins : Bool}, Ctx.Le Γ Γ' →
        (∀ β ∈ Α, ins = true ∨ LftDead Γ' β ∨
          ∃ γ ∈ Α', LftLe Γ' β γ) →
        Forgettable D Δ Γ' Α' ins (b.sanitize []) →
        Forgettable D Δ Γ' Α' ins (a.sanitize [])) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {a b : Value}, SubtypeM D Δ Γ Α .fnptr a b →
      a.WellFormedL D Δ → b.WellFormedL D Δ → a.Closed → b.Closed →
      ∀ {Γ' : LftCtx} {Α' : LftSet} {ins : Bool}, Ctx.Le Γ Γ' →
        (∀ β ∈ Α, ins = true ∨ LftDead Γ' β ∨
          ∃ γ ∈ Α', LftLe Γ' β γ) →
        Forgettable D Δ Γ' Α' ins (b.sanitize []) →
        Forgettable D Δ Γ' Α' ins (a.sanitize [])) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value},
      Forgettable D Δ Γ Α inside v → v.WellFormedL D Δ → v.Closed → True) := by
  have hempty : ∀ {Γ' : LftCtx} {Α' : LftSet} {ins : Bool} (β : Option Lifetime),
      β ∈ (∅ : LftSet) →
        ins = true ∨ LftDead Γ' β ∨ ∃ γ ∈ Α', LftLe Γ' β γ := by simp
  refine subtypeBlock_closedRecD (Δ := Δ) hD
      (fun _ _ _ => True) (fun _ _ _ _ => True)
      (fun Γ Α a b =>
        ∀ {Γ' : LftCtx} {Α' : LftSet} {ins : Bool}, Ctx.Le Γ Γ' →
        (∀ β ∈ Α, ins = true ∨ LftDead Γ' β ∨ ∃ γ ∈ Α', LftLe Γ' β γ) →
        Forgettable D Δ Γ' Α' ins b → Forgettable D Δ Γ' Α' ins a)
      (fun Γ q a b => SubtypeV.ForgetComp D Δ Γ q a b)
      (fun Γ Α a b =>
        ∀ {Γ' : LftCtx} {Α' : LftSet} {ins : Bool}, Ctx.Le Γ Γ' →
        (∀ β ∈ Α, ins = true ∨ LftDead Γ' β ∨ ∃ γ ∈ Α', LftLe Γ' β γ) →
        Forgettable D Δ Γ' Α' ins b → Forgettable D Δ Γ' Α' ins a)
      (fun Γ q a b => SubtypeV.ForgetComp D Δ Γ q a b)
      (fun _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ h₀ h₁ _ _ _ hΓ hΑ hc => h₀ hΓ hΑ (h₁ hΓ hΑ hc))
      (fun _ _ _ _ _ _ _ h₀ h₁ _ _ _ hΓ hΑ hc => h₀ hΓ hΑ (h₁ hΓ hΑ hc))
      ?sRefl ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan ?sResBorrow
      ?sResBorrowActivate ?sResBorrowRight ?sResLoanDeadRight ?sBox ?sTuple ?sMutLoanDeadLeft
      ?sMutLoanSame ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr ?sSymbolicElim
      ?sSymbolicSubtype ?sIfThenElse ?sSharedShrLoanLeft ?sSharedBot ?sSharedMutLoanRight
      ?sSharedResLoan ?sSharedResLoanActivate ?sCovariant ?sContravariant ?sInvariant ?refl
      ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow ?resBorrowActivate
      ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple
      ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt
      ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant
      ?fnRefl ?fnLiteralValue ?fnMutBorrow ?fnShrBorrow ?fnMutLoan ?fnShrLoan ?fnResBorrow
      ?fnResBorrowRight ?fnResLoan ?fnBox ?fnTuple ?fnBot ?fnMutLoanSame ?fnShrLoanRight ?fnAdt
      ?fnCons ?fnConsAdt ?fnAdtStruct ?fnFnPtr ?fnIfThenElse ?fnCovariant ?fnContravariant
      ?fnInvariant
      ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow ?fMutLoan
      ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr ?fSymbolic
      ?fIfThenElse
  case sRefl | sLiteralValue | sMutBorrow | sShrBorrow | sMutLoan | sShrLoan
    | sResBorrow | sResBorrowActivate | sResBorrowRight | sSharedResLoan | sSharedResLoanActivate
    | sResLoanDeadRight | sBox | sTuple | sSharedBot | sMutLoanDeadLeft | sSharedShrLoanLeft
    | sSharedMutLoanRight | sMutLoanSame | sShrLoanRight | sAdt | sCons | sConsAdt | sAdtStruct | sFnPtr
    | sSymbolicElim | sSymbolicSubtype | sIfThenElse | sCovariant | sContravariant
    | sInvariant =>
      intros; intros; trivial
  case literalValue => intros; intros; subst_vars; exact .lit rfl
  case symbolicElim => intros; intros; subst_vars; exact .symbolic rfl
  case symbolicSubtype => intros; intros; subst_vars; exact .symbolic rfl
  case ifThenElse =>
      intros; intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ hw hw' hc hc' Γ' Α' ins hΓ hΑ hb
      subst he₀; subst he₁
      rw [Value.WellFormedL.ifThenElse_iff] at hw hw'
      simp only [Value.ClosedIn] at hc hc'
      have hparts := hb.ifThenElse_inv
      exact .ifThenElse rfl (ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1 hΓ hΑ hparts.1)
        (ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2 hΓ hΑ hparts.2)
  case fSymbolic => intros; intros; trivial
  case fIfThenElse => intros; intros; trivial
  case fFnPtr => intros; intros; trivial
  case fnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₀
      intros; intros
      obtain ⟨_, _, _, h⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
      exact .fnPtr h
  case resLoan =>
      intro Γ₀ Α a b α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f
        ha hb' hα hβ hp hc hf ihp ihc ihf hwa hwb hca hcb Γ' Α' ins hΓ hΑ hb
      subst ha; subst hb'
      have hw := Value.WellFormedL.resLoan_iff.mp hwa
      have hw' := Value.WellFormedL.resLoan_iff.mp hwb
      simp only [Value.ClosedIn] at hca hcb
      cases hb with
      | resLoan he hcurrent hfuture =>
          injection he
          subst_free
          refine .resLoan rfl ?current ?future
          case future =>
            cases hfuture with
            | mutLoan he hfg hallow =>
                injection he
                subst_free
                exact .mutLoan rfl
                  (ihf hw.2.2.2.2 hw'.2.2.2.2 hca.2.2.2.2 hcb.2.2.2.2 hΓ hΑ hfg)
                  (hallow.imp_right fun hd => LftDead.leDead hd (hΓ.lftLe hβ))
            | _ => simp only [reduceCtorEq] at *
          case current =>
            cases hcurrent with
            | mutBorrow he hpc hfg =>
                injection he
                subst_free
                exact .mutBorrow rfl
                  (.transRule
                    (.transRule
                      (((hc.mono hΓ).mono (Ctx.Le.kill_self Γ' α)).kill_filterLe hΓ.lftLe)
                      (hpc.mono (Ctx.Le.kill_le (hΓ.lftLe hα))))
                    ((hp.mono hΓ).mono (Ctx.Le.kill_self Γ' α)))
                  (ihc hw.2.2.2.1 hw'.2.2.2.1 hca.2.2.1 hcb.2.2.1 hΓ
                    (fun _ _ => Or.inl rfl) hfg.change_alpha_inside)
            | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  case resBorrow =>
      intro Γ₀ Α a b α α' β β' τ_p τ'_p τ_f τ'_f
        ha hb' hα hβ hp hf ihp ihf hwa hwb hca hcb Γ' Α' ins hΓ hΑ hb
      subst ha; subst hb'
      have hw := Value.WellFormedL.resBorrow_iff.mp hwa
      have hw' := Value.WellFormedL.resBorrow_iff.mp hwb
      simp only [Value.ClosedIn] at hca hcb
      cases hb with
      | resBorrow he hcurrent =>
          injection he
          subst_free
          apply Forgettable.resBorrow rfl
          cases hcurrent with
          | mutBorrow he hpc hfg =>
              injection he
              subst_free
              exact .mutBorrow rfl
                (.transRule
                  (.transRule
                    (((hp.mono hΓ).mono (Ctx.Le.kill_self Γ' β)).kill_filterLe
                      hΓ.lftLe)
                    (hpc.mono (Ctx.Le.kill_le (hΓ.lftLe hβ))))
                  ((hf.mono hΓ).mono (Ctx.Le.kill_self Γ' β)))
                (ihp hw.2.1 hw'.2.1 hca.2.1 hcb.2.1 hΓ (fun _ _ => Or.inl rfl) hfg.change_alpha_inside)
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  case resLoanActivate =>
      intros; intros; rename_i ha hb' _ _ hguard _ _ _ _ _ Γ' Α' ins hΓ hΑ hb
      subst ha; subst hb'
      exact .resLoan rfl (hguard.mono hΓ).change_indices.of_empty_alpha hb
  case resBorrowActivate =>
      intros; intros; rename_i ha hb' _ _ _ _ _ _ _ _ _ _ hb
      subst ha; subst hb'
      exact .resBorrow rfl hb
  case resLoanDeadRight =>
      intros; intros; rename_i ha hb' hd _ _ _ _ _ _ _ _ _ hΓ _ hb
      subst ha; subst hb'
      cases hb with
      | resLoan he _ hfuture =>
          injection he
          subst_free
          exact hfuture
      | _ => simp only [reduceCtorEq] at *
  case resBorrowRight =>
      intros; intros; rename_i ha hb' _ _ _ _ _ _ _ _ _ hb
      subst ha; subst hb'
      cases hb with
      | resBorrow he hcurrent =>
          injection he
          subst_free
          exact hcurrent
      | _ => simp only [reduceCtorEq] at *
  case fResLoan => intros; intros; trivial
  case fResBorrow => intros; intros; trivial
  case refl =>
      intro _ _ _ _ he₀ _ _ _ _ _ _ _ _ _ hb
      subst he₀
      exact hb
  case mutBorrow =>
      intro Γ₀ _ _ _ α _ τ_p _ τ_c _ ha hb' hle hp hc _ ihc hwa hwb hca hcb Γ' _ _ hΓ _ hb
      subst ha; subst hb'
      obtain ⟨_, _, hwc⟩ := Value.WellFormedL.mutBorrow_iff.mp hwa
      obtain ⟨_, _, hwc'⟩ := Value.WellFormedL.mutBorrow_iff.mp hwb
      simp only [Value.ClosedIn] at hca hcb
      cases hb with
      | mutBorrow hb' hpc hcurrent =>
          injection hb'
          subst_free
          exact .mutBorrow rfl
            (.transRule
              (.transRule (((hc.mono hΓ).mono (Ctx.Le.kill_self Γ' α)).kill_filterLe hΓ.lftLe)
                (hpc.mono (Ctx.Le.kill_le (hΓ.lftLe hle))))
              ((hp.mono hΓ).mono (Ctx.Le.kill_self Γ' α)))
            (ihc hwc hwc' hca.2.2 hcb.2.2 hΓ (fun _ _ => Or.inl rfl) hcurrent.change_alpha_inside)
      | _ => simp only [reduceCtorEq] at *
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ ha hb' _ _ _ _ _ _ _ _ _ _ _ _ hb
      subst ha; subst hb'
      cases hb with
      | shrBorrow hb' =>
          injection hb'
          exact .shrBorrow rfl
      | _ => simp only [reduceCtorEq] at *
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ ha hb' hle _ ih hwa hwb hca hcb _ _ _ hΓ hΑ hb
      subst ha; subst hb'
      have hwi := Value.WellFormedL.mutLoan_iff.mp hwa
      have hwi' := Value.WellFormedL.mutLoan_iff.mp hwb
      simp only [Value.ClosedIn] at hca hcb
      cases hb with
      | mutLoan hb' hforget hallow =>
          injection hb'
          subst_free
          exact .mutLoan rfl (ih hwi hwi' hca.2 hcb.2 hΓ hΑ hforget)
            (hallow.imp_right fun hdead => LftDead.leDead hdead (hΓ.lftLe hle))
      | _ => simp only [reduceCtorEq] at *
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ ha hb' hle _ ih hwa hwb hca hcb _ _ _ hΓ hΑ hb
      subst ha; subst hb'
      have hwi := Value.WellFormedL.shrLoan_iff.mp hwa
      have hwi' := Value.WellFormedL.shrLoan_iff.mp hwb
      simp only [Value.ClosedIn] at hca hcb
      cases hb with
      | shrLoan hb' hforget hallow =>
          injection hb'
          subst_free
          refine .shrLoan rfl
            ((ih hwi hwi' hca.2 hcb.2 hΓ ?_ hforget).change_alpha_insert
              (LftSet.allowed_insert hallow) (Finset.subset_insert _ _)) ?_
          · /- The index of the target's premise contains the target loan itself. -/
            intro γ hγ
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, LftLe.refl rfl⟩)
            · exact LftSet.allowed_insert (hΑ γ hγ)
          · /- The source loan is shorter than the target's, so the target's
               justification carries over to it. -/
            exact hallow.imp_right fun hj =>
              hj.imp (fun hdead => LftDead.leDead hdead (hΓ.lftLe hle))
                (fun ⟨γ, hγ, hγle⟩ => ⟨γ, hγ, LftLe.trans (hΓ.lftLe hle) hγle⟩)
      | _ => simp only [reduceCtorEq] at *
  case shrLoanSubsumed =>
      intro _ _ _ _ _ β _ _ ha hb' hmem hle _ ih hwa hwb hca hcb _ _ _ hΓ hΑ hb
      subst ha; subst hb'
      have hwi := Value.WellFormedL.shrLoan_iff.mp hwa
      /- The subsuming loan of `Α` justifies the source loan: it is at least as
         long, so whichever justification the index carries for it — deadness or
         a further subsuming loan of `Α'` — carries over to the source. -/
      simp only [Value.ClosedIn] at hca
      exact .shrLoan rfl ((ih hwi hwb hca.2 hcb hΓ hΑ hb).mono_alpha (Finset.subset_insert _ _))
        ((hΑ β hmem).imp_right fun hj =>
          hj.imp (fun hdead => LftDead.leDead hdead (hΓ.lftLe hle))
            (fun ⟨γ, hγ, hγle⟩ => ⟨γ, hγ, LftLe.trans (hΓ.lftLe hle) hγle⟩))
  case box =>
      intro _ _ _ _ _ _ ha hb' _ ih hwa hwb hca hcb _ _ _ hΓ _ hb
      subst ha; subst hb'
      have hwi := Value.WellFormedL.box_iff.mp hwa
      have hwi' := Value.WellFormedL.box_iff.mp hwb
      simp only [Value.ClosedIn] at hca hcb
      cases hb with
      | box hb' hforget =>
          injection hb'
          subst_free
          exact .box rfl (ih hwi hwi' hca hcb hΓ (fun _ _ => Or.inl rfl) hforget)
      | _ => simp only [reduceCtorEq] at *
  case tuple =>
      intro _ _ _ _ as bs ha hb' hlen _ ih hwa hwb hca hcb _ _ _ hΓ hΑ hb
      subst ha; subst hb'
      have hwi := Value.WellFormedL.tuple_iff.mp hwa
      have hwi' := Value.WellFormedL.tuple_iff.mp hwb
      simp only [Value.ClosedIn, Values.LC_iff] at hca hcb
      cases hb with
      | tuple hb' hforget =>
          injection hb' with hlist
          subst hlist
          exact .tuple rfl (fun i hi =>
            ih i hi (hwi as[i] (List.getElem_mem hi)) (hwi' bs[i] (List.getElem_mem (by omega)))
              (hca _ (List.getElem_mem hi)) (hcb _ (List.getElem_mem (by omega)))
              hΓ hΑ (hforget i (by grind)))
      | _ => simp only [reduceCtorEq] at *
  case bot =>
      intro _ _ _ _ _ _ ha _ hforget _ _ _ _ _ _ _ _ _ hΓ hΑ _
      subst ha
      exact ((hforget.mono hΓ).change_indices).change_alpha hΑ
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ ha hb' hdead _ ih hwa hwb hca hcb _ _ ins hΓ hΑ hb
      subst ha; subst hb'
      have hwi := Value.WellFormedL.mutLoan_iff.mp hwa
      simp only [Value.ClosedIn] at hca
      exact .mutLoan rfl (ih hwi hwb hca.2 hcb hΓ hΑ hb)
        (loanAllowed_of_dead ins (hΓ.lftDead hdead))
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ ha hb' hdead _ ih hwa hwb hca hcb _ _ ins hΓ hΑ hb
      subst ha; subst hb'
      have hwi := Value.WellFormedL.shrLoan_iff.mp hwa
      simp only [Value.ClosedIn] at hca
      exact .shrLoan rfl ((ih hwi hwb hca.2 hcb hΓ hΑ hb).mono_alpha (Finset.subset_insert _ _))
        ((loanAllowed_of_dead ins (hΓ.lftDead hdead)).imp_right Or.inl)
  case mutLoanRight =>
      intro Γ₀ _ _ _ α _ _ ha hb' _ hsource ih _ hwa hwb hca hcb Γ' _ _ hΓ hΑ hb
      subst ha; subst hb'
      cases hb with
      | mutLoan hb' hforget hallow =>
          injection hb'
          subst_free
          rcases hallow with rfl | hdead
          · /- Inside a mutable borrow the forgettability index is inert. -/
            exact (hsource.mono hΓ).change_alpha_inside
          · /- `α` is dead in `Γ'`, so the premise's context `Γ₀.kill α` is
               itself a weakening of `Γ'`. -/
            simp only [Value.ClosedIn] at hcb
            exact ih hwa (Value.WellFormedL.mutLoan_iff.mp hwb) hca hcb.2
              ((hΓ.kill _).trans (Ctx.Le.kill_dead hdead)) hΑ hforget
      | _ => simp only [reduceCtorEq] at *
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ ha hb' _ ih hwa hwb hca hcb _ _ _ hΓ hΑ hb
      subst ha; subst hb'
      cases hb with
      | mutLoan hb' hforget _ =>
          injection hb'
          subst_free
          simp only [Value.ClosedIn] at hcb
          exact ih hwa (Value.WellFormedL.mutLoan_iff.mp hwb) hca hcb.2 hΓ hΑ hforget
      | _ => simp only [reduceCtorEq] at *
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ ha hb' _ ih hwa hwb hca hcb _ _ _ hΓ hΑ hb
      subst ha; subst hb'
      cases hb with
      | shrLoan hb' hforget hallow =>
          injection hb'
          subst_free
          simp only [Value.ClosedIn] at hcb
          refine (ih hwa (Value.WellFormedL.shrLoan_iff.mp hwb) hca hcb.2 hΓ ?_
            hforget).change_alpha_insert hallow (Finset.Subset.refl _)
          /- The index of the target's premise contains the target loan itself. -/
          intro γ hγ
          rcases Finset.mem_insert.mp hγ with rfl | hγ
          · exact Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, LftLe.refl rfl⟩)
          · exact LftSet.allowed_insert (hΑ γ hγ)
      | _ => simp only [reduceCtorEq] at *
  case adt =>
      intro Γ₀ _ _ _ T T_d αs αs' τs τs' ha hb' hd hlenα hα hlenτ hτ ihτ hwa hwb₀ hca hcb
        Γ' _ ins hΓ _ hb
      subst ha; subst hb'
      have hwb :=
        ((SubtypeM.adt (D := D) (Δ := Δ) (Α := ∅) rfl rfl hd hlenα hα hlenτ
            hτ).wellFormedL_iff hD).mp hwa
      obtain ⟨hndl, hndt⟩ := hD.lookup_nodup hd
      obtain ⟨⟨T_dw, hdw, hlenαd, hlenτd⟩, hwτs⟩ := Value.WellFormedL.adt_iff.mp hwa
      rw [hdw.unique hd] at hlenαd hlenτd
      obtain ⟨⟨T_dw', hdw', _, hlenτd'⟩, hwτs'⟩ := Value.WellFormedL.adt_iff.mp hwb
      rw [hdw'.unique hd] at hlenτd'
      simp only [Value.ClosedIn, Values.LC_iff] at hca hcb
      have hIH : ∀ j (hj : j < τs.length), SubtypeV.ForgetComp D Δ Γ₀ (T_d.tyVarVariance j)
          τs[j] (τs'[j]'(by omega)) := fun j hj =>
        SubtypeMode.casesOn_imp_ne_shared
          (Q := fun a => SubtypeMV D Δ Γ₀ a (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega)))
          (ihτ j hj) (TypeDecl.adtMode_ne_shared T_d j (by decide))
          (fun _ h => h (hwτs _ (List.getElem_mem hj)) (hwτs' _ (List.getElem_mem (by omega)))
            (hca.2 _ (List.getElem_mem hj)) (hcb.2 _ (List.getElem_mem (by omega))))
          (fun _ h => h (hwτs _ (List.getElem_mem hj)) (hwτs' _ (List.getElem_mem (by omega)))
            (hca.2 _ (List.getElem_mem hj)) (hcb.2 _ (List.getElem_mem (by omega))))
      cases hb with
      | adt hb2 hdb _ _ hent hfg =>
          injection hb2 with hT hα2 hτ2
          rw [LftVar.map_ofOpt_inj] at hα2
          subst hT; subst hα2; subst hτ2
          rw [hdb.unique hd] at hfg
          refine .adt rfl hd (by simpa using hlenαd) hlenτd
            (AdtLftForgettable.ofComp hd hlenα
              (fun i hi => LftComp.mono hΓ (hα i hi)) hent) ?_
          intro j hj hvj
          /- `TypeDecl.WfForgettable` forbids contravariant forget-selected
             parameters, so the header premise at `j` can be read covariantly. -/
          have hcov : Variance.covariant ≤ T_d.tyVarVariance j := by
            have hne := hD.forget_var_ne_contravariant hd (by omega) hvj
            cases hv : T_d.tyVarVariance j with
            | covariant => exact Variance.le_refl
            | contravariant => exact absurd hv hne
            | invariant => exact Variance.le_invariant
          exact (hIH j hj).1 hcov (hwτs _ (List.getElem_mem hj))
            hΓ (hfg j (by omega) hvj)
      | struct hb2 hdb _ _ hone hex hτf2 hfg =>
          injection hb2 with hT hα2 hτ2
          rw [LftVar.map_ofOpt_inj] at hα2
          subst hT; subst hα2; subst hτ2
          rw [hdb.unique hd] at hone hex hτf2
          subst hτf2
          /- The target is forgettable through its *unfolded* fields, so the
             source's own unfolding has to be compared against it. Both come
             from the same declared field types, at the two instantiations the
             `Subtype-Adt` header relates: `Forgettable.substDeclTrans` moves
             forgettability across that header. -/
          have hsubwf : SubstWfOk D T_d Δ τs τs' :=
            ⟨hD, hlenτd, hlenτd', hwτs, hwτs',
              List.ext_getElem (by simp [hlenτ]) (fun i h₀ h₁ => by
                simp only [List.length_map] at h₀ h₁
                simp only [List.getElem_map]
                exact (hτ i h₀).toShape), hca.2, hcb.2⟩
          have hdr : SubstHdrT D Δ Γ₀ T_d αs αs' τs τs' :=
            SubstHdrT.ofPositional hndl hndt hsubwf hlenα hα hlenτ hτ
              (fun j hj hp _ _ _ hΓ' hs =>
                .transRule hs ((SubtypeV.of_le hp (hτ j hj).of_adtMode).out_cov.mono
                    hΓ').of_empty_alpha)
              (fun j hj hp _ _ _ hΓ' hs =>
                .transRule hs ((SubtypeV.of_le hp (hτ j hj).of_adtMode).out_contra.mono
                    hΓ').of_empty_alpha)
              (fun j hj hp _ _ _ hΓ' hs =>
                .transRule ((SubtypeV.of_le hp (hτ j hj).of_adtMode).out_cov.mono
                    hΓ').of_empty_alpha hs)
              (fun j hj hp _ _ _ hΓ' hs =>
                .transRule ((SubtypeV.of_le hp (hτ j hj).of_adtMode).out_contra.mono
                    hΓ').of_empty_alpha hs)
              (fun j hj hp _ _ _ hΓ' hf =>
                (hIH j hj).1 hp (hwτs _ (List.getElem_mem hj))
                  hΓ' hf)
              (fun j hj hp _ _ _ hΓ' hf =>
                (hIH j hj).2 hp (hwτs' _ (List.getElem_mem (by omega))) hΓ' hf)
              (fun v hv => Value.WellFormed.iff_closed_L.mpr ⟨hca.2 v hv, hwτs v hv⟩)
              (fun v hv => Value.WellFormed.iff_closed_L.mpr ⟨hcb.2 v hv, hwτs' v hv⟩)
          refine .struct rfl hd (by simpa using hlenαd) hlenτd hone hex rfl ?_
          intro k hk
          have hk' : k < (T_d.ctor 0).fields.length := by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk
          have hf : WfDeclTy D .covariant T_d (T_d.ctor 0).fields[k] :=
            hD.ctor_wfDeclTy hd 0 hex (List.getElem_mem hk')
          have hd := hfg k (by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk')
          simp only [TypeDecl.fieldTypes_of_ctorExists_nil hex] at hd ⊢
          simp only [List.getElem_map] at hd ⊢
          refine (Forgettable.substDeclTrans hD hdr hd hΓ hf).1
            Variance.le_refl rfl
      | _ => simp only [reduceCtorEq] at *
  case cons =>
      intro _ _ _ _ _ _ _ _ _ _ ha hb' hlenArgs hcompat hlenυ _ ihfields hwa hwb hca hcb
        _ _ _ hΓ hΑ hb
      subst ha; subst hb'
      obtain ⟨_, ⟨T_d, hd, hlenτ, -⟩, hwυ⟩ := Value.WellFormedL.cons_iff.mp hwa
      obtain ⟨_, _, hwυ'⟩ := Value.WellFormedL.cons_iff.mp hwb
      simp only [Value.ClosedIn, Values.LC_iff] at hca hcb
      cases hb with
      | cons hb2 hdb _ hn hlenυ' hfg =>
          injection hb2 with hT hn2 _ hυ
          subst hT; subst hn2; subst hυ
          rw [hdb.unique hd] at hn hlenυ'
          exact .cons rfl hd hlenτ hn (by omega) (fun k hk =>
            ihfields k hk (hwυ _ (List.getElem_mem hk)) (hwυ' _ (List.getElem_mem (by omega)))
              (hca.2 _ (List.getElem_mem hk)) (hcb.2 _ (List.getElem_mem (by omega)))
              hΓ hΑ (hfg k (by omega)))
      | _ => simp only [reduceCtorEq] at *
  case consAdt =>
      intro _ _ _ _ T T_d n αs' τs τs' υs _ ha hb' hd hlenα hlenArgs hcompat hn hex hτf hlenυ
        hfields ihfields hwa hwb₀ hca hcb Γ' Α' ins hΓ hΑ hb
      subst ha; subst hb'; subst hτf
      obtain ⟨_, ⟨T_dc, hdc, hlenτ, _, hlenf, _⟩, hwυ⟩ :=
        Value.WellFormedL.cons_iff.mp hwa
      rw [hdc.unique hd] at hlenf hlenτ
      have hwb := ((SubtypeM.consAdt rfl rfl hd hlenα hlenArgs hcompat hn hex rfl
        hlenυ hfields).wellFormedL_iff hD).mp hwa
      obtain ⟨⟨T_dw', hdw', _, hlenτ'⟩, hwτs'⟩ := Value.WellFormedL.adt_iff.mp hwb
      rw [hdw'.unique hd] at hlenτ'
      have hcb₀ := hcb
      simp only [Value.ClosedIn, Values.LC_iff] at hca hcb
      /- The target's forgettability hands down to the *declared* field types
         instantiated at the target's arguments; the source's fields are below
         those by `Subtype-Cons-Adt`'s premise. -/
      have hff : ∀ τ ∈ T_d.fieldTypes n αs' τs' [],
          Forgettable D Δ Γ' Α' ins τ := by
        cases hb with
        | adt hb2 hdb _ _ hent hfg =>
            injection hb2 with hT hα hτ
            rw [LftVar.map_ofOpt_inj] at hα
            subst hT; subst hα; subst hτ
            rw [hdb.unique hd] at hfg
            /- The induction is on derivations between locally closed values,
               so the target's arguments are closed, as
               `TypeDecl.fieldTypes_forgettableLC` needs. -/
            intro τ hτmem
            exact (TypeDecl.fieldTypes_forgettableLC hD hd hlenτ'.symm
              hwτs' hcb.2 hent hfg n hex hτmem).change_indices.of_empty_alpha
        | struct hb2 hdb _ _ hone _ hτf2 hfg =>
            injection hb2 with hT hα hτ
            rw [LftVar.map_ofOpt_inj] at hα
            subst hT; subst hα; subst hτ
            rw [hdb.unique hd] at hone hτf2
            subst hτf2
            have hn0 : n = 0 := by omega
            subst hn0
            intro τ hτmem
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτmem
            exact hfg k hk
        | _ => simp only [reduceCtorEq] at *
      refine .cons rfl hd hlenτ hn
        (by simp only [TypeDecl.fieldTypes, List.length_map] at hlenf; omega) ?_
      intro k hk
      have hk' : k < (T_d.fieldTypes n αs' τs' []).length := by
        simp only [TypeDecl.fieldTypes, List.length_map] at hlenf ⊢
        omega
      have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hwb.toLayout hcb₀)
        k hk'
      exact ihfields k hk (hwυ _ (List.getElem_mem hk)) hfield.toL
        (hca.2 _ (List.getElem_mem hk)) (hfield.closed _) hΓ hΑ
        (hff _ (List.getElem_mem (by omega)))
  case adtStruct =>
      intro _ _ _ _ T T_d αs τs τs' υs τf he₀ he₁ hd hlenSource hone hex hlenArgs hcompat hτf hlenυ _
        ihfields hwa hwb hca hcb Γ' _ ins hΓ hΑ hb
      subst he₀; subst he₁; subst hτf
      obtain ⟨T_dw, hdw, hlenα, hlenτ⟩ := (Value.WellFormedL.adt_iff.mp hwa).1
      rw [hdw.unique hd] at hlenα hlenτ
      obtain ⟨_, _, hwυ'⟩ := Value.WellFormedL.cons_iff.mp hwb
      simp only [Value.ClosedIn, Values.LC_iff] at hcb
      /- The target `Cons(T, 0, τ̄', ῡ)` can only be forgettable through
         `Forgettable-Cons`, giving forgettability of every field slot `ῡ_k`.
         `Subtype-Adt-Struct` unfolds the source at its *own* arguments, so the
         `hfields` induction hypothesis transports that backwards onto
         `(𝒟[T].fieldTypes 0 ᾱ τ̄)[k]`, and `Forgettable-Struct` reassembles
         `T⟨ᾱ⟩⟨τ̄⟩` from those same field types — no header transport needed. -/
      cases hb with
      | cons hb2 _ _ _ _ hfg =>
          injection hb2 with hT hn2 _ hυ
          subst hT; subst hn2; subst hυ
          refine .struct rfl hd (by simpa using hlenα) hlenτ hone hex rfl ?_
          intro k hk
          have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hwa.toLayout hca) k hk
          exact ihfields k hk hfield.toL (hwυ' _ (List.getElem_mem (by omega)))
            (hfield.closed _) (hcb.2 _ (List.getElem_mem (by omega))) hΓ hΑ (hfg k (by omega))
      | _ => simp only [reduceCtorEq] at *
  case covariant =>
      intro _ _ _ _ ih hw hw' hc hc'
      exact ⟨fun _ _ _ _ _ hΓ hf => ih hw hw' hc hc' hΓ hempty hf,
        fun hp => absurd hp Variance.contravariant_not_le_covariant⟩
  case contravariant =>
      intro _ _ _ _ ih hw hw' hc hc'
      exact ⟨fun hp => absurd hp Variance.covariant_not_le_contravariant,
        fun _ _ _ _ _ hΓ hf => ih hw' hw hc' hc hΓ hempty hf⟩
  case invariant =>
      intro _ _ _ _ _ ih ih' hw hw' hc hc'
      exact ⟨fun _ _ _ _ _ hΓ hf => ih hw hw' hc hc' hΓ hempty hf,
        fun _ _ _ _ _ hΓ hf => ih' hw' hw hc' hc hΓ hempty hf⟩
  case fnRefl =>
      intro _ _ _ _ he₀ _ _ _ _ _ _ _ _ _ hb
      subst he₀
      exact hb
  case fnLiteralValue => intros; intros; subst_vars; exact .lit rfl
  case fnMutBorrow =>
      intro Γ₀ _ _ _ α _ τ_p _ τ_c _ ha hb' hle hp hc _ ihc hwa hwb hca hcb Γ' _ _ hΓ _ hb
      subst ha; subst hb'
      obtain ⟨_, _, hwc⟩ := Value.WellFormedL.mutBorrow_iff.mp hwa
      obtain ⟨_, _, hwc'⟩ := Value.WellFormedL.mutBorrow_iff.mp hwb
      simp only [Value.ClosedIn] at hca hcb
      cases hb with
      | mutBorrow hb' hpc hcurrent =>
          injection hb'
          subst_free
          exact .mutBorrow rfl
            (.transRule
              (.transRule (((hc.fnptr_toRegular.mono hΓ).mono (Ctx.Le.kill_self Γ' α)).kill_filterLe
                  hΓ.lftLe)
                (hpc.mono (Ctx.Le.kill_le (hΓ.lftLe hle))))
              ((hp.fnptr_toRegular.mono hΓ).mono (Ctx.Le.kill_self Γ' α)))
            (ihc hwc hwc' hca.2.2 hcb.2.2 hΓ (fun _ _ => Or.inl rfl) hcurrent.change_alpha_inside)
      | _ => simp only [reduceCtorEq] at *
  case fnShrBorrow =>
      intro _ _ _ _ _ _ _ _ ha hb' _ _ _ _ _ _ _ _ _ _ _ _ hb
      subst ha; subst hb'
      cases hb with
      | shrBorrow hb' =>
          injection hb'
          exact .shrBorrow rfl
      | _ => simp only [reduceCtorEq] at *
  case fnMutLoan =>
      intro _ _ _ _ _ _ _ _ ha hb' hle _ ih hwa hwb hca hcb _ _ _ hΓ hΑ hb
      subst ha; subst hb'
      have hwi := Value.WellFormedL.mutLoan_iff.mp hwa
      have hwi' := Value.WellFormedL.mutLoan_iff.mp hwb
      simp only [Value.ClosedIn] at hca hcb
      cases hb with
      | mutLoan hb' hforget hallow =>
          injection hb'
          subst_free
          exact .mutLoan rfl (ih hwi hwi' hca.2 hcb.2 hΓ hΑ hforget)
            (hallow.imp_right fun hdead => LftDead.leDead hdead (hΓ.lftLe hle))
      | _ => simp only [reduceCtorEq] at *
  case fnShrLoan =>
      intro _ _ _ _ _ _ _ _ ha hb' hle _ ih hwa hwb hca hcb _ _ _ hΓ hΑ hb
      subst ha; subst hb'
      have hwi := Value.WellFormedL.shrLoan_iff.mp hwa
      have hwi' := Value.WellFormedL.shrLoan_iff.mp hwb
      simp only [Value.ClosedIn] at hca hcb
      cases hb with
      | shrLoan hb' hforget hallow =>
          injection hb'
          subst_free
          refine .shrLoan rfl
            ((ih hwi hwi' hca.2 hcb.2 hΓ ?_ hforget).change_alpha_insert
              (LftSet.allowed_insert hallow) (Finset.subset_insert _ _)) ?_
          · /- The index of the target's premise contains the target loan itself. -/
            intro γ hγ
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, LftLe.refl rfl⟩)
            · exact LftSet.allowed_insert (hΑ γ hγ)
          · /- The source loan is shorter than the target's, so the target's
               justification carries over to it. -/
            exact hallow.imp_right fun hj =>
              hj.imp (fun hdead => LftDead.leDead hdead (hΓ.lftLe hle))
                (fun ⟨γ, hγ, hγle⟩ => ⟨γ, hγ, LftLe.trans (hΓ.lftLe hle) hγle⟩)
      | _ => simp only [reduceCtorEq] at *
  case fnResBorrow =>
      intro Γ₀ Α a b α α' β β' τ_p τ'_p τ_f τ'_f
        ha hb' hα hβ hp hf ihp ihf hwa hwb hca hcb Γ' Α' ins hΓ hΑ hb
      subst ha; subst hb'
      have hw := Value.WellFormedL.resBorrow_iff.mp hwa
      have hw' := Value.WellFormedL.resBorrow_iff.mp hwb
      simp only [Value.ClosedIn] at hca hcb
      cases hb with
      | resBorrow he hcurrent =>
          injection he
          subst_free
          apply Forgettable.resBorrow rfl
          cases hcurrent with
          | mutBorrow he hpc hfg =>
              injection he
              subst_free
              exact .mutBorrow rfl
                (.transRule
                  (.transRule
                    (((hp.fnptr_toRegular.mono hΓ).mono (Ctx.Le.kill_self Γ' β)).kill_filterLe
                      hΓ.lftLe)
                    (hpc.mono (Ctx.Le.kill_le (hΓ.lftLe hβ))))
                  ((hf.fnptr_toRegular.mono hΓ).mono (Ctx.Le.kill_self Γ' β)))
                (ihp hw.2.1 hw'.2.1 hca.2.1 hcb.2.1 hΓ (fun _ _ => Or.inl rfl) hfg.change_alpha_inside)
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  case fnResBorrowRight =>
      intros; intros; rename_i ha hb' _ _ _ _ _ _ _ _ _ hb
      subst ha; subst hb'
      cases hb with
      | resBorrow he hcurrent =>
          injection he
          subst_free
          exact hcurrent
      | _ => simp only [reduceCtorEq] at *
  case fnResLoan =>
      intro Γ₀ Α a b α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f
        ha hb' hα hβ hp hc hf ihp ihc ihf hwa hwb hca hcb Γ' Α' ins hΓ hΑ hb
      subst ha; subst hb'
      have hw := Value.WellFormedL.resLoan_iff.mp hwa
      have hw' := Value.WellFormedL.resLoan_iff.mp hwb
      simp only [Value.ClosedIn] at hca hcb
      cases hb with
      | resLoan he hcurrent hfuture =>
          injection he
          subst_free
          refine .resLoan rfl ?current ?future
          case future =>
            cases hfuture with
            | mutLoan he hfg hallow =>
                injection he
                subst_free
                exact .mutLoan rfl
                  (ihf hw.2.2.2.2 hw'.2.2.2.2 hca.2.2.2.2 hcb.2.2.2.2 hΓ hΑ hfg)
                  (hallow.imp_right fun hd => LftDead.leDead hd (hΓ.lftLe hβ))
            | _ => simp only [reduceCtorEq] at *
          case current =>
            cases hcurrent with
            | mutBorrow he hpc hfg =>
                injection he
                subst_free
                exact .mutBorrow rfl
                  (.transRule
                    (.transRule
                      (((hc.fnptr_toRegular.mono hΓ).mono (Ctx.Le.kill_self Γ' α)).kill_filterLe
                          hΓ.lftLe)
                      (hpc.mono (Ctx.Le.kill_le (hΓ.lftLe hα))))
                    ((hp.fnptr_toRegular.mono hΓ).mono (Ctx.Le.kill_self Γ' α)))
                  (ihc hw.2.2.2.1 hw'.2.2.2.1 hca.2.2.1 hcb.2.2.1 hΓ
                    (fun _ _ => Or.inl rfl) hfg.change_alpha_inside)
            | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  case fnBox =>
      intro _ _ _ _ _ _ ha hb' _ ih hwa hwb hca hcb _ _ _ hΓ _ hb
      subst ha; subst hb'
      have hwi := Value.WellFormedL.box_iff.mp hwa
      have hwi' := Value.WellFormedL.box_iff.mp hwb
      simp only [Value.ClosedIn] at hca hcb
      cases hb with
      | box hb' hforget =>
          injection hb'
          subst_free
          exact .box rfl (ih hwi hwi' hca hcb hΓ (fun _ _ => Or.inl rfl) hforget)
      | _ => simp only [reduceCtorEq] at *
  case fnTuple =>
      intro _ _ _ _ as bs ha hb' hlen _ ih hwa hwb hca hcb _ _ _ hΓ hΑ hb
      subst ha; subst hb'
      have hwi := Value.WellFormedL.tuple_iff.mp hwa
      have hwi' := Value.WellFormedL.tuple_iff.mp hwb
      simp only [Value.ClosedIn, Values.LC_iff] at hca hcb
      cases hb with
      | tuple hb' hforget =>
          injection hb' with hlist
          subst hlist
          exact .tuple rfl (fun i hi =>
            ih i hi (hwi as[i] (List.getElem_mem hi)) (hwi' bs[i] (List.getElem_mem (by omega)))
              (hca _ (List.getElem_mem hi)) (hcb _ (List.getElem_mem (by omega)))
              hΓ hΑ (hforget i (by grind)))
      | _ => simp only [reduceCtorEq] at *
  case fnBot =>
      intro _ _ _ _ _ _ ha _ hforget _ _ _ _ _ _ _ _ _ _ hΓ hΑ _
      subst ha
      exact ((hforget.mono hΓ).change_indices).change_alpha hΑ
  case fnMutLoanSame =>
      intro _ _ _ _ _ _ _ ha hb' _ ih hwa hwb hca hcb _ _ _ hΓ hΑ hb
      subst ha; subst hb'
      cases hb with
      | mutLoan hb' hforget _ =>
          injection hb'
          subst_free
          simp only [Value.ClosedIn] at hcb
          exact ih hwa (Value.WellFormedL.mutLoan_iff.mp hwb) hca hcb.2 hΓ hΑ hforget
      | _ => simp only [reduceCtorEq] at *
  case fnShrLoanRight =>
      intro _ _ _ _ _ _ _ ha hb' _ ih hwa hwb hca hcb _ _ _ hΓ hΑ hb
      subst ha; subst hb'
      cases hb with
      | shrLoan hb' hforget hallow =>
          injection hb'
          subst_free
          simp only [Value.ClosedIn] at hcb
          refine (ih hwa (Value.WellFormedL.shrLoan_iff.mp hwb) hca hcb.2 hΓ ?_
            hforget).change_alpha_insert hallow (Finset.Subset.refl _)
          /- The index of the target's premise contains the target loan itself. -/
          intro γ hγ
          rcases Finset.mem_insert.mp hγ with rfl | hγ
          · exact Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, LftLe.refl rfl⟩)
          · exact LftSet.allowed_insert (hΑ γ hγ)
      | _ => simp only [reduceCtorEq] at *
  case fnAdt =>
      intro Γ₀ _ _ _ T T_d αs αs' τs τs' ha hb' hd hlenα hα hlenτ hτ ihτ hwa hwb₀ hca hcb
        Γ' _ ins hΓ _ hb
      subst ha; subst hb'
      have hwb :=
        ((SubtypeM.adt (D := D) (Δ := Δ) (Α := ∅) rfl rfl hd hlenα hα hlenτ
            hτ).wellFormedL_iff hD).mp hwa
      obtain ⟨hndl, hndt⟩ := hD.lookup_nodup hd
      obtain ⟨⟨T_dw, hdw, hlenαd, hlenτd⟩, hwτs⟩ := Value.WellFormedL.adt_iff.mp hwa
      rw [hdw.unique hd] at hlenαd hlenτd
      obtain ⟨⟨T_dw', hdw', _, hlenτd'⟩, hwτs'⟩ := Value.WellFormedL.adt_iff.mp hwb
      rw [hdw'.unique hd] at hlenτd'
      simp only [Value.ClosedIn, Values.LC_iff] at hca hcb
      have hIH : ∀ j (hj : j < τs.length), SubtypeV.ForgetComp D Δ Γ₀ (T_d.tyVarVariance j)
          τs[j] (τs'[j]'(by omega)) := fun j hj =>
        SubtypeMode.casesOn_imp_ne_shared
          (Q := fun a => SubtypeMV D Δ Γ₀ a (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega)))
          (ihτ j hj) (TypeDecl.adtMode_ne_shared T_d j (by decide))
          (fun _ h => h (hwτs _ (List.getElem_mem hj)) (hwτs' _ (List.getElem_mem (by omega)))
            (hca.2 _ (List.getElem_mem hj)) (hcb.2 _ (List.getElem_mem (by omega))))
          (fun _ h => h (hwτs _ (List.getElem_mem hj)) (hwτs' _ (List.getElem_mem (by omega)))
            (hca.2 _ (List.getElem_mem hj)) (hcb.2 _ (List.getElem_mem (by omega))))
      cases hb with
      | adt hb2 hdb _ _ hent hfg =>
          injection hb2 with hT hα2 hτ2
          rw [LftVar.map_ofOpt_inj] at hα2
          subst hT; subst hα2; subst hτ2
          rw [hdb.unique hd] at hfg
          refine .adt rfl hd (by simpa using hlenαd) hlenτd
            (AdtLftForgettable.ofComp hd hlenα
              (fun i hi => LftComp.mono hΓ (hα i hi)) hent) ?_
          intro j hj hvj
          /- `TypeDecl.WfForgettable` forbids contravariant forget-selected
             parameters, so the header premise at `j` can be read covariantly. -/
          have hcov : Variance.covariant ≤ T_d.tyVarVariance j := by
            have hne := hD.forget_var_ne_contravariant hd (by omega) hvj
            cases hv : T_d.tyVarVariance j with
            | covariant => exact Variance.le_refl
            | contravariant => exact absurd hv hne
            | invariant => exact Variance.le_invariant
          exact (hIH j hj).1 hcov (hwτs _ (List.getElem_mem hj))
            hΓ (hfg j (by omega) hvj)
      | struct hb2 hdb _ _ hone hex hτf2 hfg =>
          injection hb2 with hT hα2 hτ2
          rw [LftVar.map_ofOpt_inj] at hα2
          subst hT; subst hα2; subst hτ2
          rw [hdb.unique hd] at hone hex hτf2
          subst hτf2
          /- The target is forgettable through its *unfolded* fields, so the
             source's own unfolding has to be compared against it. Both come
             from the same declared field types, at the two instantiations the
             `Subtype-Adt` header relates: `Forgettable.substDeclTrans` moves
             forgettability across that header. -/
          have hsubwf : SubstWfOk D T_d Δ τs τs' :=
            ⟨hD, hlenτd, hlenτd', hwτs, hwτs',
              List.ext_getElem (by simp [hlenτ]) (fun i h₀ h₁ => by
                simp only [List.length_map] at h₀ h₁
                simp only [List.getElem_map]
                exact (hτ i h₀).toShape), hca.2, hcb.2⟩
          have hdr : SubstHdrT D Δ Γ₀ T_d αs αs' τs τs' :=
            SubstHdrT.ofPositional hndl hndt hsubwf hlenα hα hlenτ
              (fun j hj => (hτ j hj).mode_mono (SubtypeMode.Le.adtMode T_d j trivial))
              (fun j hj hp _ _ _ hΓ' hs =>
                .transRule hs ((SubtypeV.of_le hp ((hτ j hj).of_adtMode.mode_mono
                    trivial)).out_cov.mono hΓ').of_empty_alpha)
              (fun j hj hp _ _ _ hΓ' hs =>
                .transRule hs ((SubtypeV.of_le hp ((hτ j hj).of_adtMode.mode_mono
                    trivial)).out_contra.mono hΓ').of_empty_alpha)
              (fun j hj hp _ _ _ hΓ' hs =>
                .transRule ((SubtypeV.of_le hp ((hτ j hj).of_adtMode.mode_mono
                    trivial)).out_cov.mono hΓ').of_empty_alpha hs)
              (fun j hj hp _ _ _ hΓ' hs =>
                .transRule ((SubtypeV.of_le hp ((hτ j hj).of_adtMode.mode_mono
                    trivial)).out_contra.mono hΓ').of_empty_alpha hs)
              (fun j hj hp _ _ _ hΓ' hf =>
                (hIH j hj).1 hp (hwτs _ (List.getElem_mem hj))
                  hΓ' hf)
              (fun j hj hp _ _ _ hΓ' hf =>
                (hIH j hj).2 hp (hwτs' _ (List.getElem_mem (by omega))) hΓ' hf)
              (fun v hv => Value.WellFormed.iff_closed_L.mpr ⟨hca.2 v hv, hwτs v hv⟩)
              (fun v hv => Value.WellFormed.iff_closed_L.mpr ⟨hcb.2 v hv, hwτs' v hv⟩)
          refine .struct rfl hd (by simpa using hlenαd) hlenτd hone hex rfl ?_
          intro k hk
          have hk' : k < (T_d.ctor 0).fields.length := by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk
          have hf : WfDeclTy D .covariant T_d (T_d.ctor 0).fields[k] :=
            hD.ctor_wfDeclTy hd 0 hex (List.getElem_mem hk')
          have hd := hfg k (by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk')
          simp only [TypeDecl.fieldTypes_of_ctorExists_nil hex] at hd ⊢
          simp only [List.getElem_map] at hd ⊢
          refine (Forgettable.substDeclTrans hD hdr hd hΓ hf).1
            Variance.le_refl rfl
      | _ => simp only [reduceCtorEq] at *
  case fnCons =>
      intro _ _ _ _ _ _ _ _ _ _ ha hb' hlenArgs hcompat hlenυ _ ihfields hwa hwb hca hcb
        _ _ _ hΓ hΑ hb
      subst ha; subst hb'
      obtain ⟨_, ⟨T_d, hd, hlenτ, -⟩, hwυ⟩ := Value.WellFormedL.cons_iff.mp hwa
      obtain ⟨_, _, hwυ'⟩ := Value.WellFormedL.cons_iff.mp hwb
      simp only [Value.ClosedIn, Values.LC_iff] at hca hcb
      cases hb with
      | cons hb2 hdb _ hn hlenυ' hfg =>
          injection hb2 with hT hn2 _ hυ
          subst hT; subst hn2; subst hυ
          rw [hdb.unique hd] at hn hlenυ'
          exact .cons rfl hd hlenτ hn (by omega) (fun k hk =>
            ihfields k hk (hwυ _ (List.getElem_mem hk)) (hwυ' _ (List.getElem_mem (by omega)))
              (hca.2 _ (List.getElem_mem hk)) (hcb.2 _ (List.getElem_mem (by omega)))
              hΓ hΑ (hfg k (by omega)))
      | _ => simp only [reduceCtorEq] at *
  case fnConsAdt =>
      intro _ _ _ _ T T_d n αs' τs τs' υs _ ha hb' hd hlenα hlenArgs hcompat hn hex hτf hlenυ
        hfields ihfields hwa hwb₀ hca hcb Γ' Α' ins hΓ hΑ hb
      subst ha; subst hb'; subst hτf
      obtain ⟨_, ⟨T_dc, hdc, hlenτ, _, hlenf, _⟩, hwυ⟩ :=
        Value.WellFormedL.cons_iff.mp hwa
      rw [hdc.unique hd] at hlenf hlenτ
      have hwb := ((SubtypeM.consAdt rfl rfl hd hlenα hlenArgs hcompat hn hex rfl
        hlenυ hfields).wellFormedL_iff hD).mp hwa
      obtain ⟨⟨T_dw', hdw', _, hlenτ'⟩, hwτs'⟩ := Value.WellFormedL.adt_iff.mp hwb
      rw [hdw'.unique hd] at hlenτ'
      have hcb₀ := hcb
      simp only [Value.ClosedIn, Values.LC_iff] at hca hcb
      /- The target's forgettability hands down to the *declared* field types
         instantiated at the target's arguments; the source's fields are below
         those by `Subtype-Cons-Adt`'s premise. -/
      have hff : ∀ τ ∈ T_d.fieldTypes n αs' τs' [],
          Forgettable D Δ Γ' Α' ins τ := by
        cases hb with
        | adt hb2 hdb _ _ hent hfg =>
            injection hb2 with hT hα hτ
            rw [LftVar.map_ofOpt_inj] at hα
            subst hT; subst hα; subst hτ
            rw [hdb.unique hd] at hfg
            /- The induction is on derivations between locally closed values,
               so the target's arguments are closed, as
               `TypeDecl.fieldTypes_forgettableLC` needs. -/
            intro τ hτmem
            exact (TypeDecl.fieldTypes_forgettableLC hD hd hlenτ'.symm
              hwτs' hcb.2 hent hfg n hex hτmem).change_indices.of_empty_alpha
        | struct hb2 hdb _ _ hone _ hτf2 hfg =>
            injection hb2 with hT hα hτ
            rw [LftVar.map_ofOpt_inj] at hα
            subst hT; subst hα; subst hτ
            rw [hdb.unique hd] at hone hτf2
            subst hτf2
            have hn0 : n = 0 := by omega
            subst hn0
            intro τ hτmem
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτmem
            exact hfg k hk
        | _ => simp only [reduceCtorEq] at *
      refine .cons rfl hd hlenτ hn
        (by simp only [TypeDecl.fieldTypes, List.length_map] at hlenf; omega) ?_
      intro k hk
      have hk' : k < (T_d.fieldTypes n αs' τs' []).length := by
        simp only [TypeDecl.fieldTypes, List.length_map] at hlenf ⊢
        omega
      have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hwb.toLayout hcb₀)
        k hk'
      exact ihfields k hk (hwυ _ (List.getElem_mem hk)) hfield.toL
        (hca.2 _ (List.getElem_mem hk)) (hfield.closed _) hΓ hΑ
        (hff _ (List.getElem_mem (by omega)))
  case fnAdtStruct =>
      intro _ _ _ _ T T_d αs τs τs' υs τf he₀ he₁ hd hlenSource hone hex hlenArgs hcompat hτf hlenυ _
        ihfields hwa hwb hca hcb Γ' _ ins hΓ hΑ hb
      subst he₀; subst he₁; subst hτf
      obtain ⟨T_dw, hdw, hlenα, hlenτ⟩ := (Value.WellFormedL.adt_iff.mp hwa).1
      rw [hdw.unique hd] at hlenα hlenτ
      obtain ⟨_, _, hwυ'⟩ := Value.WellFormedL.cons_iff.mp hwb
      simp only [Value.ClosedIn, Values.LC_iff] at hcb
      /- The target `Cons(T, 0, τ̄', ῡ)` can only be forgettable through
         `Forgettable-Cons`, giving forgettability of every field slot `ῡ_k`.
         `Subtype-Adt-Struct` unfolds the source at its *own* arguments, so the
         `hfields` induction hypothesis transports that backwards onto
         `(𝒟[T].fieldTypes 0 ᾱ τ̄)[k]`, and `Forgettable-Struct` reassembles
         `T⟨ᾱ⟩⟨τ̄⟩` from those same field types — no header transport needed. -/
      cases hb with
      | cons hb2 _ _ _ _ hfg =>
          injection hb2 with hT hn2 _ hυ
          subst hT; subst hn2; subst hυ
          refine .struct rfl hd (by simpa using hlenα) hlenτ hone hex rfl ?_
          intro k hk
          have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hwa.toLayout hca) k hk
          exact ihfields k hk hfield.toL (hwυ' _ (List.getElem_mem (by omega)))
            (hfield.closed _) (hcb.2 _ (List.getElem_mem (by omega))) hΓ hΑ (hfg k (by omega))
      | _ => simp only [reduceCtorEq] at *
  case fnFnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₀
      intros; intros
      obtain ⟨_, _, _, h⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
      exact .fnPtr h
  case fnIfThenElse =>
      intros; intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ hw hw' hc hc' Γ' Α' ins hΓ hΑ hb
      subst he₀; subst he₁
      rw [Value.WellFormedL.ifThenElse_iff] at hw hw'
      simp only [Value.ClosedIn] at hc hc'
      have hparts := hb.ifThenElse_inv
      exact .ifThenElse rfl (ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1 hΓ hΑ hparts.1)
        (ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2 hΓ hΑ hparts.2)
  case fnCovariant =>
      intro _ _ _ _ ih hw hw' hc hc'
      exact ⟨fun _ _ _ _ _ hΓ hf => ih hw hw' hc hc' hΓ hempty hf,
        fun hp => absurd hp Variance.contravariant_not_le_covariant⟩
  case fnContravariant =>
      intro _ _ _ _ ih hw hw' hc hc'
      exact ⟨fun hp => absurd hp Variance.covariant_not_le_contravariant,
        fun _ _ _ _ _ hΓ hf => ih hw' hw hc' hc hΓ hempty hf⟩
  case fnInvariant =>
      intro _ _ _ _ _ ih ih' hw hw' hc hc'
      exact ⟨fun _ _ _ _ _ hΓ hf => ih hw hw' hc hc' hΓ hempty hf,
        fun _ _ _ _ _ hΓ hf => ih' hw' hw hc' hc hΓ hempty hf⟩
  case fVar | fBox | fTuple | fLit | fMutBorrow
    | fShrBorrow | fMutLoan | fShrLoan | fAdt | fCons | fStruct | fBot =>
      intros; intros; trivial

set_option maxHeartbeats 2000000 in
/-- **Forgettability is preserved backwards along subtyping.**

`Subtype-Bot`, `Subtype-MutableBorrow-Dead-Right`,
`Subtype-SharedBorrow-Dead-Right` and `Subtype-MutableLoan-Right` each carry a
`Forgettable` premise on their *source*, and `Forgettable-MutableBorrow`
carries a subtyping premise between the borrow's current
and promise types. `Subtype-Trans` discharges the latter directly, so this
statement is not mutually recursive with transitivity.

The statement is `Α`-general: the subtyping index and the forgettability index
are the *same* `Α`, which is exactly what the second increment made possible.
`Subtype-SharedLoan-Subsumed` drops a live source shared loan whose lifetime is
below one of `Α`'s, and `Forgettable-SharedLoan`'s third disjunct —
`∃ γ ∈ Α, Γ ⊢ β ≤ γ` — is the justification that puts it back.

The internal motive is more general still: it lets the forgettability index
`Α'` differ from the subtyping index `Α`, under the side condition
`∀ β ∈ Α, ins = true ∨ LftDead Γ' β ∨ ∃ γ ∈ Α', LftLe Γ' β γ`, which is exactly
`Forgettable.change_alpha`'s. It is vacuous at `Α = ∅`, so a `Subtype`
derivation at `∅` — as the `SubtypeV` premises of `Subtype-Adt` always are —
transports forgettability at an *arbitrary* index, which is what `SubstHdrT`'s
`forget` field demands. And it is what the target's own
`Forgettable-SharedLoan` premise supplies when `Subtype-SharedLoan` and
`Subtype-SharedLoan-Right` push a new lifetime into the subtyping index.

The arguments of `Subtype-Adt` at `Callable` parameters are compared in the `fnptr` mode,
so the induction also covers `fnptr` derivations, with the same motive. -/
theorem Forgettable.of_subtypeRecCS {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside : Bool} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormedL D Δ) (hlc : a.ClosedIn [])
    (h : Subtype D Δ Γ Α a b)
    (hb : Forgettable D Δ Γ Α inside b) :
    Forgettable D Δ Γ Α inside a := by
  have hwb := (h.wellFormedL_iff hD hlc).mp hwa
  have hbs := (subtypeBlock_sanitize hD).2.2 hb
  have has := (forgettable_backward_closedRec hD).2.1 h hwa hwb hlc ((h.closed_iff hD).mp hlc)
    (Ctx.Le.refl Γ)
    (fun β hβ => Or.inr (Or.inr ⟨β, hβ, LftLe.refl rfl⟩)) hbs
  rw [Value.sanitize_of_LC a [] hlc] at has
  exact has

/-- `Forgettable.of_subtypeRecCS` for a well-formed source. -/
theorem Forgettable.of_subtype {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside : Bool} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h : Subtype D Δ Γ Α a b)
    (hb : Forgettable D Δ Γ Α inside b) :
    Forgettable D Δ Γ Α inside a :=
  Forgettable.of_subtypeRecCS hD hwa.toL hwa.closed h hb

/-- Retarget the inner (ghost) type of a bottom on the right of a subtyping. The
bottom's inner type only appears in the compatibility premise of the bot rules,
so it can be swapped for any compatible type: the source is forgettable by
`Forgettable.of_subtype`, which is all `Subtype-Bot` needs. -/
private theorem Subtype.retarget {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h : Subtype D Δ Γ Α a (.bot b)) (hcompat : Compat D a c) :
    Subtype D Δ Γ Α a (.bot c) :=
  .bot rfl rfl (Forgettable.of_subtype hD hwa h (.bot rfl)) (Compat.symm hcompat) nofun

/-- A value below its own bottom is forgettable. -/
private theorem Subtype.canonicalBot_forgettable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {a : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h : Subtype D Δ Γ Α a (.bot a)) :
    Forgettable D Δ Γ Α false a :=
  Forgettable.of_subtype hD hwa h (.bot rfl)
/-- **Forgettability is preserved backwards along subtyping.**

Directional alias of `Forgettable.of_subtype`. -/
theorem Subtype.forgettable_left {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside : Bool} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h : Subtype D Δ Γ Α a b)
    (hb : Forgettable D Δ Γ Α inside b) :
    Forgettable D Δ Γ Α inside a :=
  Forgettable.of_subtype hD hwa h hb

/-- `Subtype.forgettable_left` from the parts of well-formedness: recursively well formed
    outside the layout annotations and closed (`Forgettable.of_subtypeRecCS`). -/
theorem Subtype.forgettable_leftRecCS {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside : Bool} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormedL D Δ) (hlc : a.Closed)
    (h : Subtype D Δ Γ Α a b)
    (hb : Forgettable D Δ Γ Α inside b) :
    Forgettable D Δ Γ Α inside a :=
  Forgettable.of_subtypeRecCS hD hwa hlc h hb

/-
  suffices key : ∀ m : Nat,
      (∀ {Γ : LftCtx} {a b c : Value}, Subtype D Δ Γ a b → Subtype D Δ Γ b c →
        sizeOf b < m → Subtype D Δ Γ a c) ∧
      (∀ {Γ : LftCtx} {a b : Value}, Subtype D Δ Γ a b → Subtype D Δ Γ b (.bot b) →
        sizeOf b < m → Subtype D Δ Γ a (.bot a)) by
    exact (key (sizeOf v₁ + 1)).1 h₀ h₁ (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero =>
      exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),
             fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ihm =>
    suffices key2 : ∀ k : Nat,
        (∀ {Γ : LftCtx} {a b c : Value}, Subtype D Δ Γ a b → Subtype D Δ Γ b c →
          sizeOf b < m + 1 → sizeOf a + sizeOf c < k → Subtype D Δ Γ a c) ∧
        (∀ {Γ : LftCtx} {a b : Value}, Subtype D Δ Γ a b → Subtype D Δ Γ b (.bot b) →
          sizeOf b < m + 1 → sizeOf a + sizeOf (Value.bot b) < k → Subtype D Δ Γ a (.bot a)) by
      exact ⟨fun {Γ a b c} h0 h1 hb => (key2 (sizeOf a + sizeOf c + 1)).1 h0 h1 hb (Nat.lt_succ_self _),
             fun {Γ a b} h0 h1 hb => (key2 (sizeOf a + sizeOf (Value.bot b) + 1)).2 h0 h1 hb (Nat.lt_succ_self _)⟩
    intro k
    induction k with
    | zero =>
        exact ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _),
               fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ihk =>
      have iht : ∀ {Γ' : LftCtx} {a b c : Value}, Subtype D Δ Γ' a b → Subtype D Δ Γ' b c →
          (sizeOf b < m ∨ (sizeOf b < m + 1 ∧ sizeOf a + sizeOf c < k)) → Subtype D Δ Γ' a c := by
        intro Γ' a b c h0 h1 hor
        rcases hor with h | ⟨hb, hs⟩
        · exact ihm.1 h0 h1 h
        · exact ihk.1 h0 h1 hb hs
      have ihf : ∀ {Γ' : LftCtx} {a b : Value}, Subtype D Δ Γ' a b → Subtype D Δ Γ' b (.bot b) →
          (sizeOf b < m ∨ (sizeOf b < m + 1 ∧ sizeOf a + sizeOf (Value.bot b) < k)) →
          Subtype D Δ Γ' a (.bot a) := by
        intro Γ' a b h0 h1 hor
        rcases hor with h | ⟨hb, hs⟩
        · exact ihm.2 h0 h1 h
        · exact ihk.2 h0 h1 hb hs
      refine ⟨?_, ?_⟩
      · -- transitivity
        intro Γ a b c h₀ h₁ hbm hsz
        cases h₀ with
        | refl heq => subst heq; exact h₁
        | botBot he0 he1 hcompat =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.botBot rfl rfl hcompat
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.mutLoanRight rfl rfl
                  (iht ((Subtype.botBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.shrLoanRight rfl rfl
                  (iht (Subtype.botBot rfl rfl hcompat) hr (by simp at *; omega))
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.botBot rfl rfl (Compat.trans hcompat hc1)
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
        | mutLoanDeadLeft he0 he1 hdead hs =>
            subst he0; subst he1
            exact SubtypeM.mutLoanDeadLeft rfl rfl hdead (iht hs h₁ (by simp at *; omega))
        | shrLoanDeadLeft he0 he1 hdead hs =>
            subst he0; subst he1
            exact SubtypeM.shrLoanDeadLeft rfl rfl hdead (iht hs h₁ (by simp at *; omega))
        | @mutBorrow _ _ _ a b _ _ _ _ he0 he1 hle hp hc =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact SubtypeM.mutBorrow rfl rfl hle hp hc
            | mutBorrow he0' he1' hle1 hp1 hc1 =>
                injection he0' with eβ ep ec; subst_vars
                exact SubtypeM.mutBorrow rfl rfl (LftLe.trans hle1 hle)
                  (iht hp1 hp (by simp at *; omega)) (iht hc hc1 (by simp at *; omega))
            | mutBorrowBot he0' he1' hcompat1 hpc1 hbot1 =>
                injection he0' with eβ ep ec; subst_vars
                refine Subtype.mutBorrowBot rfl rfl
                  (Compat.trans (SubtypeM.mutBorrow rfl rfl hle hp hc).toCompat hcompat1)
                  (iht (iht (hc.mono (Ctx.Le.kill_self Γ _)) (hpc1.mono (Ctx.Le.kill_le hle))
                      (by simp at *; omega)) (hp.mono (Ctx.Le.kill_self Γ _))
                    (by simp at *; omega))
                  (ihf (hc.mono (Ctx.Le.kill_self Γ _)) (hbot1.mono (Ctx.Le.kill_le hle))
                    (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.mutLoanRight rfl rfl
                  (iht ((SubtypeM.mutBorrow rfl rfl hle hp hc).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.shrLoanRight rfl rfl
                  (iht (SubtypeM.mutBorrow rfl rfl hle hp hc) hr (by simp at *; omega))
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @shrBorrow _ _ _ a b _ _ he0 he1 hle hss =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact SubtypeM.shrBorrow rfl rfl hle hss
            | shrBorrow he0' he1' hle1 hss1 =>
                injection he0' with eβ ec; subst_vars
                exact SubtypeM.shrBorrow rfl rfl (LftLe.trans hle1 hle) (SharedSubtype.trans hss hss1)
            | shrBorrowBot he0' he1' hcompat1 =>
                injection he0' with eβ ec; subst_vars
                exact Subtype.shrBorrowBot rfl rfl
                  (Compat.trans (SubtypeM.shrBorrow rfl rfl hle hss).toCompat hcompat1)
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.mutLoanRight rfl rfl
                  (iht ((SubtypeM.shrBorrow rfl rfl hle hss).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.shrLoanRight rfl rfl
                  (iht (SubtypeM.shrBorrow rfl rfl hle hss) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @mutLoan _ _ _ a b _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact SubtypeM.mutLoan rfl rfl hle hs
            | mutLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact SubtypeM.mutLoan rfl rfl (LftLe.trans hle hle1)
                  (iht (hs.mono (Ctx.Le.kill_le hle1)) hs1 (by simp at *; omega))
            | mutLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact SubtypeM.mutLoanDeadLeft rfl rfl (LftDead.leDead hd1 hle)
                  (iht (hs.mono (Ctx.Le.kill_dead hd1)) hs1 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.mutLoanRight rfl rfl
                  (iht ((SubtypeM.mutLoan rfl rfl hle hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.shrLoanRight rfl rfl
                  (iht (SubtypeM.mutLoan rfl rfl hle hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @shrLoan _ _ _ a b _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact SubtypeM.shrLoan rfl rfl hle hs
            | shrLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact SubtypeM.shrLoan rfl rfl (LftLe.trans hle hle1)
                  (iht hs hs1 (by simp at *; omega))
            | shrLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact SubtypeM.shrLoanDeadLeft rfl rfl (LftDead.leDead hd1 hle)
                  (iht hs hs1 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.mutLoanRight rfl rfl
                  (iht ((SubtypeM.shrLoan rfl rfl hle hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.shrLoanRight rfl rfl
                  (iht (SubtypeM.shrLoan rfl rfl hle hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @box _ _ _ a b he0 he1 hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact SubtypeM.box rfl rfl hs
            | box he0' he1' hs1 =>
                injection he0' with eσ; subst_vars
                exact SubtypeM.box rfl rfl (iht hs hs1 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.mutLoanRight rfl rfl
                  (iht ((SubtypeM.box rfl rfl hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.shrLoanRight rfl rfl
                  (iht (SubtypeM.box rfl rfl hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' he1' hcompat1 hdrop1 =>
                injection he0' with eσ; subst_vars
                exact Subtype.boxBot rfl rfl
                  (Compat.trans (SubtypeM.box rfl rfl hs).toCompat hcompat1)
                  (ihf hs hdrop1 (by simp at *; omega))
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @pair _ _ _ a b _ _ he0 he1 hs1 hs2 =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.pair rfl rfl hs1 hs2
            | pair he0' he1' k1 k2 =>
                injection he0' with ea eb; subst_vars
                exact Subtype.pair rfl rfl (iht hs1 k1 (by simp at *; omega))
                  (iht hs2 k2 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.mutLoanRight rfl rfl
                  (iht ((Subtype.pair rfl rfl hs1 hs2).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.shrLoanRight rfl rfl
                  (iht (Subtype.pair rfl rfl hs1 hs2) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' he1' hcompat1 hdrop1 hdrop2 =>
                injection he0' with e₁ e₂; subst_vars
                exact Subtype.pairBot rfl rfl
                  (Compat.trans (Subtype.pair rfl rfl hs1 hs2).toCompat hcompat1)
                  (ihf hs1 hdrop1 (by simp at *; omega))
                  (ihf hs2 hdrop2 (by simp at *; omega))
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | boxBot he0 he1 hcompat hdrop =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.boxBot rfl rfl hcompat hdrop
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.mutLoanRight rfl rfl
                  (iht ((Subtype.boxBot rfl rfl hcompat hdrop).mono
                    (Ctx.Le.kill_self Γ _)) hr (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.shrLoanRight rfl rfl
                  (iht (Subtype.boxBot rfl rfl hcompat hdrop) hr (by simp at *; omega))
            | botBot he0' he1' hc1 =>
                injection he0' with e; subst e; subst he1'
                exact Subtype.boxBot rfl rfl (Compat.trans hcompat hc1) hdrop
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
        | pairBot he0 he1 hcompat hdrop1 hdrop2 =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.mutLoanRight rfl rfl
                  (iht ((Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2).mono
                    (Ctx.Le.kill_self Γ _)) hr (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.shrLoanRight rfl rfl
                  (iht (Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2) hr (by simp at *; omega))
            | botBot he0' he1' hc1 =>
                injection he0' with e; subst e; subst he1'
                exact Subtype.pairBot rfl rfl (Compat.trans hcompat hc1) hdrop1 hdrop2
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
        | litBot he0 he1 hcompat =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.litBot rfl rfl hcompat
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.mutLoanRight rfl rfl
                  (iht ((Subtype.litBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.shrLoanRight rfl rfl
                  (iht (Subtype.litBot rfl rfl hcompat) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.litBot rfl rfl (Compat.trans hcompat hc1)
        | mutBorrowBot he0 he1 hcompat hpc hbot =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.mutBorrowBot rfl rfl hcompat hpc hbot
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.mutLoanRight rfl rfl
                  (iht ((Subtype.mutBorrowBot rfl rfl hcompat hpc hbot).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.shrLoanRight rfl rfl
                  (iht (Subtype.mutBorrowBot rfl rfl hcompat hpc hbot) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.mutBorrowBot rfl rfl (Compat.trans hcompat hc1) hpc hbot
        | shrBorrowBot he0 he1 hcompat =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.shrBorrowBot rfl rfl hcompat
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.mutLoanRight rfl rfl
                  (iht ((Subtype.shrBorrowBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.shrLoanRight rfl rfl
                  (iht (Subtype.shrBorrowBot rfl rfl hcompat) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.shrBorrowBot rfl rfl (Compat.trans hcompat hc1)
        | @mutLoanRight _ _ _ a _ τ_r he0 he1 hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact SubtypeM.mutLoanRight rfl rfl hs
            | mutLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact SubtypeM.mutLoanRight rfl rfl
                  (iht (hs.mono (Ctx.Le.kill_le hle1)) hs1 (by simp at *; omega))
            | mutLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact iht (hs.mono (Ctx.Le.kill_dead hd1)) hs1 (by simp at *; omega)
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.mutLoanRight rfl rfl
                  (iht ((SubtypeM.mutLoanRight rfl rfl hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.shrLoanRight rfl rfl
                  (iht (SubtypeM.mutLoanRight rfl rfl hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @shrLoanRight _ _ _ a _ τ_r he0 he1 hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact SubtypeM.shrLoanRight rfl rfl hs
            | shrLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact SubtypeM.shrLoanRight rfl rfl (iht hs hs1 (by simp at *; omega))
            | shrLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact iht hs hs1 (by simp at *; omega)
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.mutLoanRight rfl rfl
                  (iht ((SubtypeM.shrLoanRight rfl rfl hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact SubtypeM.shrLoanRight rfl rfl
                  (iht (SubtypeM.shrLoanRight rfl rfl hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
      · -- forgettability monotonicity
        intro Γ a b hab hb hbm hsz
        cases hab with
        | refl heq => subst heq; exact hb
        | botBot he0 he1 hcompat =>
            subst he0
            exact Subtype.botBot rfl rfl (Compat_iff_shape.mpr (by simp [Value.shape]))
        | @mutLoanDeadLeft _ _ _ δ σ _ he0 he1 hd hs =>
            subst he0; subst he1
            have hself := ihf hs hb (by simp at *; omega)
            exact SubtypeM.mutLoanDeadLeft rfl rfl hd
              (Subtype.retarget hself (Compat.symm (Compat.mutLoan rfl Compat.refl)) (le_refl _))
        | @shrLoanDeadLeft _ _ _ δ σ _ he0 he1 hd hs =>
            subst he0; subst he1
            have hself := ihf hs hb (by simp at *; omega)
            exact SubtypeM.shrLoanDeadLeft rfl rfl hd
              (Subtype.retarget hself (Compat.symm (Compat.shrLoan rfl Compat.refl)) (le_refl _))
        | @mutBorrow _ _ _ α β _ _ _ _ he0 he1 hle hp hc =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow _ he1' _ _ _ => exact absurd he1' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' he1' hcompatB hpcB hbotB =>
                injection he0' with eβ ep ec; subst_vars
                exact Subtype.mutBorrowBot rfl rfl Compat.refl
                  (iht (iht (hc.mono (Ctx.Le.kill_self Γ _)) (hpcB.mono (Ctx.Le.kill_le hle))
                      (by simp at *; omega)) (hp.mono (Ctx.Le.kill_self Γ _))
                    (by simp at *; omega))
                  (ihf (hc.mono (Ctx.Le.kill_self Γ _)) (hbotB.mono (Ctx.Le.kill_le hle))
                    (by simp at *; omega))
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @shrBorrow _ _ _ α β _ _ he0 he1 hle hss =>
            subst he0; subst he1
            exact Subtype.shrBorrowBot rfl rfl Compat.refl
        | @mutLoan _ _ _ α β _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan _ he1' _ _ => exact absurd he1' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.mutLoan.sizeOf_spec])
                have h2 := ihf (hs.mono (Ctx.Le.kill_dead hdB)) h1 (by simp at *; omega)
                exact SubtypeM.mutLoanDeadLeft rfl rfl (LftDead.leDead hdB hle)
                  (Subtype.retarget h2 (Compat.symm (Compat.mutLoan rfl Compat.refl)) (le_refl _))
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @shrLoan _ _ _ α β _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan _ he1' _ _ => exact absurd he1' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.shrLoan.sizeOf_spec])
                have h2 := ihf hs h1 (by simp at *; omega)
                exact SubtypeM.shrLoanDeadLeft rfl rfl (LftDead.leDead hdB hle)
                  (Subtype.retarget h2 (Compat.symm (Compat.shrLoan rfl Compat.refl)) (le_refl _))
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | litBot he0 he1 hcompat =>
            subst he0; exact Subtype.litBot rfl rfl Compat.refl
        | mutBorrowBot he0 he1 hcompat hpc hbot =>
            subst he0; exact Subtype.mutBorrowBot rfl rfl Compat.refl hpc hbot
        | shrBorrowBot he0 he1 hcompat =>
            subst he0; exact Subtype.shrBorrowBot rfl rfl Compat.refl
        | boxBot he0 he1 _ hdrop =>
            subst he0; subst he1
            exact Subtype.boxBot rfl rfl Compat.refl hdrop
        | pairBot he0 he1 _ hdrop1 hdrop2 =>
            subst he0; subst he1
            exact Subtype.pairBot rfl rfl Compat.refl hdrop1 hdrop2
        | @box _ _ _ σ σ' he0 he1 hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box _ he1' _ => exact absurd he1' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' he1' _ hdrop =>
                injection he0' with eσ; subst_vars
                exact Subtype.boxBot rfl rfl Compat.refl
                  (ihf hs hdrop (by simp at *; omega))
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @pair _ _ _ σ₁ σ₂ σ₁' σ₂' he0 he1 hs1 hs2 =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair _ he1' _ _ => exact absurd he1' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' he1' _ hdrop1 hdrop2 =>
                injection he0' with e₁ e₂; subst_vars
                exact Subtype.pairBot rfl rfl Compat.refl
                  (ihf hs1 hdrop1 (by simp at *; omega))
                  (ihf hs2 hdrop2 (by simp at *; omega))
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @mutLoanRight _ _ _ α _ b_inner he0 he1 hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan _ he1' _ _ => exact absurd he1' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.mutLoan.sizeOf_spec])
                exact ihf (hs.mono (Ctx.Le.kill_dead hdB)) h1 (by simp at *; omega)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @shrLoanRight _ _ _ α _ b_inner he0 he1 hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan _ he1' _ _ => exact absurd he1' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.shrLoan.sizeOf_spec])
                exact ihf hs h1 (by simp at *; omega)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)

-/

end BorrowCheck.BC

end
