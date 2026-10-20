/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedCopyTransport — relaxed copyability travels backwards
  along the mixed subtyping and the mixed shared subtyping (BC's `Subtype.copyableD` and
  `SharedSubtype.copyableD` of `BC/Proofs/CopyTransport.lean`, over `SubtypeMixed` and
  `SharedSubtypeMixed`).

  The lifetime premises of the mixed judgements are read in `Γ`, which is where
  `BC.Value.CopyableD` is read too. `MutableLoan-Right` recurses at the lifted `kill(Γ, α^?)`;
  the target's clause makes `α^?` dead, and killing a dead lifetime leaves an LLBCα context
  unchanged (`LLBCA.LftCtx.kill_eq_of_dead`). Function-pointer types are relaxed-copyable, so
  the function-pointer leaf (compared in `kill(Γ, G)`) is never consulted.
-/
module

public import BorrowCheck.BC.Proofs.CopyTransport
public import BorrowCheck.Tactics.PolarityCirc
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedBorrowCurrent

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Value.CopyableD Values.CopyableD_get Values.CopyableD_of_get LftVar)

set_option maxHeartbeats 1000000 in
/-- **Relaxed copyability is preserved by going down a mixed subtyping.** -/
theorem SubtypeMixed.copyableD {D : BC.DeclCtx} {Δ : TyVarCtx} {Δ' : BC.TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {μ τ : BC.Value}
    (h : SubtypeMixed D Δ Γ G .circ Α μ τ) :
    τ.CopyableD Γ.toLftCtx Δ' → μ.CopyableD Γ.toLftCtx Δ' := by
  refine @SubtypeMixed.rec D Δ
    (motive_1 := fun Γ _ ε _ μ τ _ => ε = .circ → τ.CopyableD Γ.toLftCtx Δ' → μ.CopyableD Γ.toLftCtx Δ')
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan
    ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame
    ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype
    ?ifThenElse ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
    ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse
    _ _ _ _ _ _ h rfl
  case refl =>
    pn_circ_intros; rename_i he₀ hc
    subst he₀
    exact hc
  case transRule =>
    pn_circ_intros; rename_i _ _ ih₀ ih₁ hc
    exact ih₀ (ih₁ hc)
  case literalValue => pn_circ_intros; subst_vars; trivial
  case fnPtrPos => pn_circ_absurd
  case fnPtrLink => pn_circ_absurd
  case fnPtrNegKill => pn_circ_absurd
  case fnPtrNegLocal => pn_circ_absurd
  case symbolicElim => pn_circ_intros; subst_vars; trivial
  case symbolicSubtype => pn_circ_intros; subst_vars; trivial
  case ifThenElse =>
    pn_circ_intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hc
    subst he₀; subst he₁
    exact ⟨ih₀ hc.1, ih₁ hc.2⟩
  case resLoan =>
    pn_circ_intros; rename_i he₀ he₁ _ hβ _ _ _ _ _ ihf hc
    subst he₀; subst he₁
    obtain ⟨⟨b, hb, hd⟩, hcf⟩ := hc
    rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
    subst hb
    exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, .leDead hd hβ⟩, ihf hcf⟩
  case resBorrow =>
    pn_circ_intros
    subst_vars
    simp only [Value.CopyableD] at *
  case resBorrowActivate =>
    pn_circ_intros
    subst_vars
    simp only [Value.CopyableD] at *
  case resBorrowRight =>
    pn_circ_intros
    subst_vars
    simp only [Value.CopyableD] at *
  case resLoanActivate =>
    pn_circ_intros; rename_i he₀ he₁ _ _ _ _ hc
    subst he₀; subst he₁
    exact hc
  case resLoanDeadRight =>
    pn_circ_intros; rename_i he₀ he₁ _ _ _ hc
    subst he₀; subst he₁
    exact hc
  /- Every rule whose *target* is a mutable borrow, a box, an ADT, a folded constructor
     application or a bottom is vacuous: those heads are not relaxed-copyable. -/
  case mutBorrow =>
    pn_circ_intros
    subst_vars
    simp only [Value.CopyableD] at *
  case box =>
    pn_circ_intros
    subst_vars
    simp only [Value.CopyableD] at *
  case adt =>
    pn_circ_intros
    subst_vars
    simp only [Value.CopyableD] at *
  case cons =>
    pn_circ_intros
    subst_vars
    simp only [Value.CopyableD] at *
  case consAdt =>
    pn_circ_intros
    subst_vars
    simp only [Value.CopyableD] at *
  case adtStruct =>
    pn_circ_intros
    subst_vars
    simp only [Value.CopyableD] at *
  case bot =>
    pn_circ_intros
    subst_vars
    simp only [Value.CopyableD] at *
  case shrBorrow =>
    pn_circ_intros; rename_i he₀ he₁ hlft _ hc
    subst he₀; subst he₁
    simp only [Value.CopyableD] at hc ⊢
    obtain ⟨b, hb, hnd⟩ := hc
    rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
    subst hb
    exact ⟨_, LftVar.monadLift_eq_ofOpt _, fun hdead => hnd (.leDead hdead hlft)⟩
  case mutLoan =>
    pn_circ_intros; rename_i he₀ he₁ hlft _ ih hc
    subst he₀; subst he₁
    obtain ⟨⟨b, hb, hd⟩, hcτ⟩ := hc
    rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
    subst hb
    exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, .leDead hd hlft⟩, ih hcτ⟩
  case shrLoan =>
    pn_circ_intros; rename_i he₀ he₁ _ _ ih hc
    subst he₀; subst he₁
    exact ⟨LftVar.closedIn_bind_free [] _, ih hc.2⟩
  case shrLoanSubsumed =>
    pn_circ_intros; rename_i he₀ he₁ _ _ _ ih hc
    subst he₀; subst he₁
    exact ⟨LftVar.closedIn_bind_free [] _, ih hc⟩
  case tuple =>
    pn_circ_intros; rename_i he₀ he₁ hlen _ ih hc
    subst he₀; subst he₁
    refine Values.CopyableD_of_get (fun i hi => ?_)
    exact ih i hi (Values.CopyableD_get hc i (by omega))
  case mutLoanDeadLeft =>
    pn_circ_intros; rename_i he₀ he₁ hdead _ ih hc
    subst he₀; subst he₁
    exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, hdead⟩, ih hc⟩
  case shrLoanDeadLeft =>
    pn_circ_intros; rename_i he₀ he₁ _ _ ih hc
    subst he₀; subst he₁
    exact ⟨LftVar.closedIn_bind_free [] _, ih hc⟩
  case mutLoanRight =>
    pn_circ_intros; rename_i he₀ he₁ _ _ ih _ hc
    subst he₀; subst he₁
    obtain ⟨⟨b, hb, hd⟩, hcτ⟩ := hc
    rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
    subst hb
    rw [LftCtx.kill_eq_of_dead hd] at ih
    exact ih hcτ
  case mutLoanSame =>
    pn_circ_intros; rename_i he₀ he₁ _ ih hc
    subst he₀; subst he₁
    exact ih hc.2
  case shrLoanRight =>
    pn_circ_intros; rename_i he₀ he₁ _ ih hc
    subst he₀; subst he₁
    exact ih hc.2
  case fnPtr => pn_circ_intros; subst_vars; trivial
  case covariant => pn_circ_intros; trivial
  case contravariant => pn_circ_intros; trivial
  case invariant => pn_circ_intros; trivial
  case fVar => pn_circ_intros; trivial
  case fBox => pn_circ_intros; trivial
  case fLit => pn_circ_intros; trivial
  case fShrBorrow => pn_circ_intros; trivial
  case fBot => pn_circ_intros; trivial
  case fFnPtr => pn_circ_intros; trivial
  case fTuple => pn_circ_intros; trivial
  case fMutLoan => pn_circ_intros; trivial
  case fShrLoan => pn_circ_intros; trivial
  case fMutBorrow => pn_circ_intros; trivial
  case fResBorrow => pn_circ_intros; trivial
  case fResLoan => pn_circ_intros; trivial
  case fAdt => pn_circ_intros; trivial
  case fCons => pn_circ_intros; trivial
  case fStruct => pn_circ_intros; trivial
  case fSymbolic => pn_circ_intros; trivial
  case fIfThenElse => pn_circ_intros; trivial

set_option maxHeartbeats 1000000 in
/-- **Relaxed copyability is preserved by going down a mixed shared subtyping.** -/
theorem SharedSubtypeMixed.copyableD {D : BC.DeclCtx} {Δ : TyVarCtx} {Δ' : BC.TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {μ τ : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G .circ μ τ) :
    τ.CopyableD Γ.toLftCtx Δ' → μ.CopyableD Γ.toLftCtx Δ' := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ _ ε μ τ _ => ε = .circ → τ.CopyableD Γ.toLftCtx Δ' → μ.CopyableD Γ.toLftCtx Δ')
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h rfl
  case refl =>
    pn_circ_intros; rename_i he₀ hc
    subst he₀
    exact hc
  case transRule =>
    pn_circ_intros; rename_i ih₀ ih₁ hc
    exact ih₀ (ih₁ hc)
  case literalValue => pn_circ_intros; subst_vars; trivial
  case fnPtrPos => pn_circ_absurd
  case fnPtrLink => pn_circ_absurd
  case fnPtrNegKill => pn_circ_absurd
  case fnPtrNegLocal => pn_circ_absurd
  case symbolicElim => pn_circ_intros; subst_vars; trivial
  case symbolicSubtype => pn_circ_intros; subst_vars; trivial
  case ifThenElse =>
    pn_circ_intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hc
    subst he₀; subst he₁
    exact ⟨ih₀ hc.1, ih₁ hc.2⟩
  case resLoan =>
    pn_circ_intros; rename_i he₀ he₁ _ hβ _ _ _ _ ihf hc
    subst he₀; subst he₁
    obtain ⟨⟨b, hb, hd⟩, hcf⟩ := hc
    rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
    subst hb
    exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, .leDead hd hβ⟩, ihf hcf⟩
  case resBorrow =>
    pn_circ_intros
    subst_vars
    simp only [Value.CopyableD] at *
  case resBorrowActivate =>
    pn_circ_intros
    subst_vars
    simp only [Value.CopyableD] at *
  case resBorrowRight =>
    pn_circ_intros
    subst_vars
    simp only [Value.CopyableD] at *
  case resLoanActivate =>
    pn_circ_intros; rename_i he₀ he₁ _ _ _ hc
    subst he₀; subst he₁
    exact hc
  case resLoanDeadRight =>
    pn_circ_intros; rename_i he₀ he₁ _ _ _ hc
    subst he₀; subst he₁
    exact hc
  case mutBorrow =>
    pn_circ_intros
    subst_vars
    simp only [Value.CopyableD] at *
  case box =>
    pn_circ_intros
    subst_vars
    simp only [Value.CopyableD] at *
  case bot =>
    pn_circ_intros
    subst_vars
    simp only [Value.CopyableD] at *
  case adt =>
    pn_circ_intros
    subst_vars
    simp only [Value.CopyableD] at *
  case cons =>
    pn_circ_intros
    subst_vars
    simp only [Value.CopyableD] at *
  case consAdt =>
    pn_circ_intros
    subst_vars
    simp only [Value.CopyableD] at *
  case adtStruct =>
    pn_circ_intros
    subst_vars
    simp only [Value.CopyableD] at *
  case shrBorrow =>
    pn_circ_intros; rename_i he₀ he₁ hlft _ _ hc
    subst he₀; subst he₁
    simp only [Value.CopyableD] at hc ⊢
    obtain ⟨b, hb, hnd⟩ := hc
    rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
    subst hb
    exact ⟨_, LftVar.monadLift_eq_ofOpt _, fun hdead => hnd (.leDead hdead hlft)⟩
  case mutLoan =>
    pn_circ_intros; rename_i he₀ he₁ hlft _ ih hc
    subst he₀; subst he₁
    obtain ⟨⟨b, hb, hd⟩, hcτ⟩ := hc
    rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
    subst hb
    exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, .leDead hd hlft⟩, ih hcτ⟩
  case shrLoan =>
    pn_circ_intros; rename_i he₀ he₁ _ ih hc
    subst he₀; subst he₁
    exact ⟨LftVar.closedIn_bind_free [] _, ih hc.2⟩
  case tuple =>
    pn_circ_intros; rename_i he₀ he₁ hlen _ ih hc
    subst he₀; subst he₁
    refine Values.CopyableD_of_get (fun i hi => ?_)
    exact ih i hi (Values.CopyableD_get hc i (by omega))
  case mutLoanDeadLeft =>
    pn_circ_intros; rename_i he₀ he₁ hdead _ ih hc
    subst he₀; subst he₁
    exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, hdead⟩, ih hc⟩
  case shrLoanLeft =>
    pn_circ_intros; rename_i he₀ he₁ _ ih hc
    subst he₀; subst he₁
    exact ⟨LftVar.closedIn_bind_free [] _, ih hc⟩
  case mutLoanRight =>
    pn_circ_intros; rename_i he₀ he₁ _ ih hc
    subst he₀; subst he₁
    obtain ⟨⟨b, hb, hd⟩, hcτ⟩ := hc
    rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
    subst hb
    rw [LftCtx.kill_eq_of_dead hd] at ih
    exact ih hcτ
  case shrLoanRight =>
    pn_circ_intros; rename_i he₀ he₁ _ ih hc
    subst he₀; subst he₁
    exact ih hc.2
  case fnPtr => pn_circ_intros; subst_vars; trivial
  case covariant => pn_circ_intros; trivial
  case contravariant => pn_circ_intros; trivial
  case invariant => pn_circ_intros; trivial

/-! ### Copyability along the mixed subtyping between frozen types -/

end BorrowCheck.LLBCA

namespace BorrowCheck.BC.MixedCopyAux

/-- `BC.Value.copyable_of_CopyableD` (private in `BC/Proofs/CopyTransport.lean`). -/
private theorem copyable_of_CopyableD' {Γ : LftCtx} {Δ : TyVarCtx}
    (hnd : ∀ α : Option Lifetime, LftFrozenOpt Γ α → ¬ LftDead Γ α) :
    ∀ {τ : Value}, τ.AllFrozen Γ → τ.CopyableD Γ Δ → Copyable Δ τ := by
  intro τ
  induction τ using Value.induct with
  | lit _ => intro _ _; exact .lit rfl
  | symbolic s l => intro hfrozen h; exact .symbolic rfl
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hfrozen h
      simp only [Value.AllFrozen] at hfrozen
      exact .ifThenElse rfl (ih₀ hfrozen.1 h.1) (ih₁ hfrozen.2 h.2)
  | var _ => intro _ h; exact .var rfl h
  | tuple τs ih =>
      intro hfrozen h
      simp only [Value.AllFrozen] at hfrozen
      refine .tuple rfl (fun i hi => ?_)
      exact ih τs[i] (List.getElem_mem hi) (hfrozen _ (List.getElem_mem hi))
        (Values.CopyableD_get h i hi)
  | shrBorrow α τ _ =>
      intro _ h
      obtain ⟨a, rfl, hnd'⟩ := h
      cases a with
      | none => exact absurd LftDead.empty hnd'
      | some a => exact .shrBorrow rfl
  | shrLoan α τ ih =>
      intro hfrozen h
      simp only [Value.AllFrozen] at hfrozen
      obtain ⟨hcl, h⟩ := h
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hcl
      rw [← LftVar.monadLift_eq_ofOpt]
      exact .shrLoan rfl (ih hfrozen.2 h)
  | mutLoan α τ _ =>
      intro hfrozen h
      simp only [Value.AllFrozen] at hfrozen
      obtain ⟨⟨a, rfl, hd⟩, -⟩ := h
      simp only [LftFrozenOptOrBound_ofOpt] at hfrozen
      exact absurd hd (hnd _ hfrozen.1)
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro hfrozen h
      simp only [Value.AllFrozen] at hfrozen
      obtain ⟨⟨b, rfl, hd⟩, -⟩ := h
      simp only [LftFrozenOptOrBound_ofOpt] at hfrozen
      exact absurd hd (hnd _ hfrozen.2.1)
  | resBorrow _ _ _ _ _ _ => intro _ h; exact h.elim
  | mutBorrow _ _ _ _ _ => intro _ h; exact h.elim
  | box _ _ => intro _ h; exact h.elim
  | adt _ _ _ _ => intro _ h; exact h.elim
  | cons _ _ _ _ _ _ => intro _ h; exact h.elim
  | bot _ _ => intro _ h; exact h.elim
  | fnPtr _ _ _ _ => intro _ _; exact .fnPtr rfl

end BorrowCheck.BC.MixedCopyAux

namespace BorrowCheck.LLBCA

/-- **Copyability travels backwards along mixed subtyping between frozen types**
    (`BC.Subtype.copyable` over `SubtypeMixed`). -/
theorem SubtypeMixed.copyable {D : BC.DeclCtx} {Δ : TyVarCtx} {Δ' : BC.TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet}
    (hnd : ∀ α : Option BC.Lifetime, BC.LftFrozenOpt Γ.toLftCtx α → ¬ BC.LftDead Γ.toLftCtx α)
    {μ τ : BC.Value} (hμ : μ.AllFrozen Γ.toLftCtx) (hτ : τ.AllFrozen Γ.toLftCtx)
    (h : SubtypeMixed D Δ Γ G .circ Α μ τ) (hcopy : BC.Copyable Δ' τ) : BC.Copyable Δ' μ :=
  BC.MixedCopyAux.copyable_of_CopyableD' hnd hμ
    (h.copyableD (BC.Value.CopyableD_of_copyable hnd hτ hcopy))

end BorrowCheck.LLBCA
