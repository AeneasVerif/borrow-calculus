/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedSubstTrans — moving a mixed forgettability derivation
  across an ADT header (the mixed `BC.Forgettable.substDeclTrans`).

  `SubstHdrM` relates two instantiations `(αs, τs)`, `(αs', τs')` of a declaration: lifetime
  arguments compared in `Γ`, type arguments by `⊢_G` (both halves), and two transports of
  the mixed forgettability of the type arguments. `ForgettableMixed.substDeclTrans` is BC's
  induction on the forgettability derivation of an instantiated declared type; the give-back
  of `ForgettableMixed-MutableBorrow` is composed with the header's variance transport
  (`WfVariance.substDeclMixed`) by `SubtypeMixed-Trans`.
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedVarianceFull
public import BorrowCheck.BC.Proofs.SubtypeTransport
public import BorrowCheck.Tactics.PolarityCirc

@[expose] public section

namespace BorrowCheck.BC

open BorrowCheck.LLBCA (SubtypeMixed SubtypeMixedV SharedSubtypeMixedV ForgettableMixed)

variable {D : DeclCtx}

private theorem le_compose_of_ne_contra {p q r : Variance}
    (hq : q ≠ .contravariant) (h : r ≤ p) : r ≤ p.compose q := by
  cases q with
  | covariant => rwa [Variance.compose_covariant]
  | contravariant => exact absurd rfl hq
  | invariant =>
      have hpi : p.compose Variance.invariant = Variance.invariant := by
        cases p with
        | covariant => rfl
        | contravariant => rfl
        | invariant => rfl
      rw [hpi]
      exact Variance.le_invariant


private theorem WfDeclTy.resLoan_components {p : Variance} {T_d : TypeDecl}
    {α β : Option LftVar} {gp gc gf : Value}
    (h : WfDeclTy D false p T_d (.resLoan α gp gc β gf)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p ≤ (T_d.lifetimes[i]).variance ∧
      WfDeclTy D false p T_d (.mutBorrow α gp gc) ∧
      WfDeclTy D false p T_d (.mutLoan β gf) := by
  obtain ⟨hv, hw, hne, hsc⟩ := h
  rw [Value.WellFormed.resLoan_iff] at hw
  simp only [Value.noEmptyLifetime] at hne
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.2.2.1
  obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.2.2.2
  rw [← LftVar.monadLift_eq_ofOpt a, ← LftVar.monadLift_eq_ofOpt b] at hv
  cases hv with
  | resLoan he hα hβ hp hc hf =>
      injection he with ha hp' hc' hb hf'
      rw [LftVar.monadLift_inj] at ha hb
      subst ha hb hp' hc' hf'
      obtain ⟨i, hi, hname, hαle⟩ := hα.binder_of_ofOpt hne.1
        (fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union]; tauto))
      refine ⟨_, hi, hname, hαle,
        ⟨by rw [← LftVar.monadLift_eq_ofOpt]; exact .mutBorrow rfl hα (hp rfl) hc,
          Value.WellFormed.mutBorrow_iff.mpr
            ⟨hw.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1⟩,
          by simp only [Value.noEmptyLifetime]; exact ⟨hne.1, hne.2.2.1, hne.2.2.2.1⟩,
          fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢; tauto)⟩,
        ⟨by rw [← LftVar.monadLift_eq_ofOpt]; exact .mutLoan rfl hβ hf,
          Value.WellFormed.mutLoan_iff.mpr ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.2⟩,
          by simp only [Value.noEmptyLifetime]; exact ⟨hne.2.1, hne.2.2.2.2⟩,
          fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢; tauto)⟩⟩
  | _ => simp only [reduceCtorEq] at *

private theorem WfDeclTy.resBorrow_component {p : Variance} {T_d : TypeDecl}
    {α β : Option LftVar} {gp gf : Value}
    (h : WfDeclTy D false p T_d (.resBorrow α gp β gf)) :
    WfDeclTy D false p T_d (.mutBorrow β gf gp) := by
  obtain ⟨hv, hw, hne, hsc⟩ := h
  rw [Value.WellFormed.resBorrow_iff] at hw
  simp only [Value.noEmptyLifetime] at hne
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.1
  obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.2
  rw [← LftVar.monadLift_eq_ofOpt a, ← LftVar.monadLift_eq_ofOpt b] at hv
  cases hv with
  | resBorrow he hα hβ hp hf =>
      injection he with ha hp' hb hf'
      rw [LftVar.monadLift_inj] at ha hb
      subst ha hb hp' hf'
      exact ⟨by rw [← LftVar.monadLift_eq_ofOpt]; exact .mutBorrow rfl hβ hf hp,
        Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2.1, hw.2.1, hw.2.2.2.2⟩,
        by simp only [Value.noEmptyLifetime]; exact ⟨hne.2.1, hne.2.2.2, hne.2.2.1⟩,
        fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢; tauto)⟩
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.not_ifThenElse {shared : Bool} {p : Variance}
    {T_d : TypeDecl} {s : SymbolId} {τ₀ τ₁ : Value}
    (h : WfVariance D shared p T_d (.ifThenElse s τ₀ τ₁)) : False := by
  cases h with
  | lit he => cases he
  | var hi he hname hle => cases he
  | tuple he hfields => cases he
  | mutBorrow he hℓ hp hc => cases he
  | shrBorrow he hℓ hc => cases he
  | mutLoan he hℓ hc => cases he
  | resBorrow he hα hβ hp hf => cases he
  | resLoan he hα hβ hp hc hf => cases he
  | shrLoanRegular he hℓ hc => cases he
  | shrLoanShared he hc => cases he
  | box he hc => cases he
  | adt he hd hlenα hlft hlenτ hargs => cases he
  | cons he hfields => cases he
  | fnPtr he _ _ => cases he
  | bot he => cases he

/-- The header relating two instantiations of `T_d` for the mixed judgements at `G`. -/
structure SubstHdrM (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx)
    (G : Finset Lifetime) (T_d : TypeDecl)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value) : Prop where
  wf : SubstWfOk D T_d Δ.toBC τs τs'
  lft : ∀ l (hl : l < T_d.lifetimes.length),
    LftComp Γ.toLftCtx (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name)
      (T_d.lftArg αs' (T_d.lifetimes[l]).name)
  sub : VarSubHypMixed D Δ Γ G T_d τs τs'
  shared : VarSharedHypMixed D Δ Γ G T_d τs τs'
  forget : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {Α : LftSet} {ins : Bool},
      Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      ForgettableMixed D Δ Γ' G' .circ Α ins (tyDT T_d τs' j hj) →
      ForgettableMixed D Δ Γ' G' .circ Α ins (tyDT T_d τs j hj)
  forgetRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {Α : LftSet} {ins : Bool},
      Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      ForgettableMixed D Δ Γ' G' .circ Α ins (tyDT T_d τs j hj) →
      ForgettableMixed D Δ Γ' G' .circ Α ins (tyDT T_d τs' j hj)

/-- The header's variance transport, in any weakening. -/
theorem SubstHdrM.transport {Δ : LLBCA.TyVarCtx} {Γ Γ' : LLBCA.LftCtx}
    {G G' : Finset Lifetime} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrM D Δ Γ G T_d αs αs' τs τs') (hΓ : Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G'))
    {p : Variance} {f : Value} (hf : WfDeclTy D false p T_d f) :
    SubtypeMixedV D Δ Γ' G' .circ p (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  ((hf.variance.substDeclMixed rfl) hdr.wf.shape hdr.lft hdr.sub hdr.shared hdr.wf hf.wf
    hf.arity hf.noEmpty).mono hΓ hK

/-- The header comparison for a lifetime binder, at the polarity the position demands. -/
theorem SubstHdrM.lftAt {Δ : LLBCA.TyVarCtx} {Γ Γ' : LLBCA.LftCtx}
    {G : Finset Lifetime} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrM D Δ Γ G T_d αs αs' τs τs') (hΓ : Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    {i : Nat} (hi : i < T_d.lifetimes.length) {q : Variance}
    (hq : q ≤ (T_d.lifetimes[i]).variance) :
    LftComp Γ'.toLftCtx q (T_d.lftArg αs (T_d.lifetimes[i]).name)
      (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
  LftComp.of_le hq ((hdr.lft i hi).mono hΓ)

/-- The `f = .var a` case. -/
theorem SubstHdrM.varForget {Δ : LLBCA.TyVarCtx} {Γ Γ' : LLBCA.LftCtx}
    {G G' : Finset Lifetime} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrM D Δ Γ G T_d αs αs' τs τs') (hΓ : Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G'))
    {p : Variance} {a : String} (hf : WfDeclTy D false p T_d (.var a))
    {Α : LftSet} {ins : Bool} {g : Value} (h : ForgettableMixed D Δ Γ' G' .circ Α ins g) :
    (.covariant ≤ p → g = (Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' →
       ForgettableMixed D Δ Γ' G' .circ Α ins ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
    (.contravariant ≤ p → g = (Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs →
       ForgettableMixed D Δ Γ' G' .circ Α ins
         ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs')) := by
  cases hf.variance with
  | @var _ _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hsub : ∀ (βs : List (Option LftVar)) (ρs : List Value),
          (Value.var a).substDecl T_d βs ρs = tyDT T_d ρs i hi := by
        intro _ _
        simp only [Value.substDecl, tyDT, hname]
      simp only [hsub]
      exact ⟨fun hp he => hdr.forget i hi (Variance.le_trans hp hle) hΓ hK (he ▸ h),
        fun hp he => hdr.forgetRev i hi (Variance.le_trans hp hle) hΓ hK (he ▸ h)⟩
  | _ => simp only [reduceCtorEq] at *

set_option maxHeartbeats 1600000 in
/-- **Moving a mixed forgettability derivation across an ADT header** (the mixed
    `BC.Forgettable.substDeclTrans`). -/
theorem ForgettableMixed.substDeclTrans (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrM D Δ Γ G T_d αs αs' τs τs')
    {Γ₀ : LLBCA.LftCtx} {G₀ : Finset Lifetime} {Α₀ : LftSet} {ins₀ : Bool} {g₀ : Value}
    (d : ForgettableMixed D Δ Γ₀ G₀ .circ Α₀ ins₀ g₀) :
    Ctx.Le Γ.toLftCtx Γ₀.toLftCtx → Ctx.Le (Γ.toLftCtx.killSet G) (Γ₀.toLftCtx.killSet G₀) →
    ∀ {p : Variance} {f : Value}, WfDeclTy D false p T_d f →
      (Variance.covariant ≤ p → g₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         ForgettableMixed D Δ Γ₀ G₀ .circ Α₀ ins₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
      (Variance.contravariant ≤ p → g₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         ForgettableMixed D Δ Γ₀ G₀ .circ Α₀ ins₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) := by
  refine @ForgettableMixed.rec D Δ
    (motive_1 := fun _ _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    (motive_3 := fun Γ' G' ε Α ins g _ => ε = .circ →
      Ctx.Le Γ.toLftCtx Γ'.toLftCtx → Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      ∀ {p : Variance} {f : Value}, WfDeclTy D false p T_d f →
        (Variance.covariant ≤ p → g = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
           LLBCA.ForgettableMixed D Δ Γ' G' .circ Α ins (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
        (Variance.contravariant ≤ p → g = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
           LLBCA.ForgettableMixed D Δ Γ' G' .circ Α ins (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse
    _ _ _ _ _ _ d rfl
  case refl => pn_circ_intros; trivial
  case transRule => pn_circ_intros; trivial
  case literalValue => pn_circ_intros; trivial
  case mutBorrow => pn_circ_intros; trivial
  case shrBorrow => pn_circ_intros; trivial
  case mutLoan => pn_circ_intros; trivial
  case resBorrow => pn_circ_intros; trivial
  case resBorrowActivate => pn_circ_intros; trivial
  case resBorrowRight => pn_circ_intros; trivial
  case resLoan => pn_circ_intros; trivial
  case resLoanActivate => pn_circ_intros; trivial
  case resLoanDeadRight => pn_circ_intros; trivial
  case shrLoan => pn_circ_intros; trivial
  case shrLoanSubsumed => pn_circ_intros; trivial
  case box => pn_circ_intros; trivial
  case bot => pn_circ_intros; trivial
  case mutLoanDeadLeft => pn_circ_intros; trivial
  case shrLoanDeadLeft => pn_circ_intros; trivial
  case mutLoanRight => pn_circ_intros; trivial
  case mutLoanSame => pn_circ_intros; trivial
  case shrLoanRight => pn_circ_intros; trivial
  case tuple => pn_circ_intros; trivial
  case adt => pn_circ_intros; trivial
  case cons => pn_circ_intros; trivial
  case consAdt => pn_circ_intros; trivial
  case adtStruct => pn_circ_intros; trivial
  case fnPtr => pn_circ_intros; trivial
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
  case fFnPtr =>
      pn_circ_intros; rename_i Γ' G' Α₀ ins v n C τs τ he hΓ hK p f hf
      have d : LLBCA.ForgettableMixed D Δ Γ' G' .circ Α₀ ins v := .fnPtr he
      subst he
      cases f with
      | fnPtr m fC fs f₀ =>
          exact ⟨fun _ _ => by simp only [Value.substDecl]; exact .fnPtr rfl,
            fun _ _ => by simp only [Value.substDecl]; exact .fnPtr rfl⟩
      | var a => exact hdr.varForget hΓ hK hf d
      | lit l => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | tuple vs => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | mutBorrow α τp τc => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | shrBorrow α τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | mutLoan α τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | shrLoan α τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | resBorrow α τp β τf => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | resLoan α τp τc β τf => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | box τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | adt T αs vs => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | cons T n vs ws => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | bot τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | symbolic s l => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | ifThenElse s τ₀ τ₁ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
  case fSymbolic =>
      pn_circ_intros; rename_i Γ' G' Α₀ ins v s l he hΓ hK p f hf
      have d : LLBCA.ForgettableMixed D Δ Γ' G' .circ Α₀ ins v := .symbolic he
      subst he
      cases f with
      | symbolic s' l' =>
          exact ⟨fun _ _ => by simp only [Value.substDecl]; exact .symbolic rfl,
            fun _ _ => by simp only [Value.substDecl]; exact .symbolic rfl⟩
      | var a => exact hdr.varForget hΓ hK hf d
      | lit l => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | tuple vs => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | mutBorrow α τp τc => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | shrBorrow α τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | mutLoan α τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | shrLoan α τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | resBorrow α τp β τf => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | resLoan α τp τc β τf => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | box τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | adt T αs vs => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | cons T n vs ws => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | bot τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | fnPtr fs f₀ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | ifThenElse s τ₀ τ₁ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
  case fIfThenElse =>
      pn_circ_intros; rename_i Γ' G' Α₀ ins v τ₀ τ₁ s he h₀ h₁ ih₀ ih₁ hΓ hK p f hf
      have d : LLBCA.ForgettableMixed D Δ Γ' G' .circ Α₀ ins v := .ifThenElse he h₀ h₁
      subst he
      cases f with
      | ifThenElse s' f₀ f₁ => exact hf.variance.not_ifThenElse.elim
      | var a => exact hdr.varForget hΓ hK hf d
      | lit l => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | tuple vs => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | mutBorrow α τp τc => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | shrBorrow α τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | mutLoan α τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | shrLoan α τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | resBorrow α τp β τf => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | resLoan α τp τc β τf => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | box τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | adt T αs vs => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | cons T n vs ws => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | bot τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | fnPtr fs f₀ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | symbolic s l => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
  case fResLoan =>
      pn_circ_intros; rename_i Γ' G' Α₀ ins v α β τp τc τf he hcurrent hfuture ihc ihf hΓ hK p f hf
      have d : LLBCA.ForgettableMixed D Δ Γ' G' .circ Α₀ ins v := .resLoan he hcurrent hfuture
      subst he
      cases f with
      | resLoan γ gp gc δ gf =>
          obtain ⟨i, hi, rfl, hq, hmb, hml⟩ := hf.resLoan_components
          obtain ⟨d, rfl⟩ := LftVar.exists_monadLift_of_closed
            (Value.WellFormed.resLoan_iff.mp hf.wf).2.2.2.2.2.2
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
            injection he with hα₁ _ _ hβ₁ _
            rw [LftVar.monadLift_inj] at hα₁ hβ₁
            subst_vars
            refine .resLoan rfl ?_ ?_
            · simpa only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] using
                (ihc hΓ hK hmb).1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some])
            · simpa only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] using
                (ihf hΓ hK hml).1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar_bind])
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
            injection he with hα₁ _ _ hβ₁ _
            rw [LftVar.monadLift_inj] at hα₁ hβ₁
            subst_vars
            refine .resLoan rfl ?_ ?_
            · simpa only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] using
                (ihc hΓ hK hmb).2 hp (by simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some])
            · simpa only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] using
                (ihf hΓ hK hml).2 hp (by simp only [Value.substDecl, TypeDecl.substLftVar_bind])
      | var a => exact hdr.varForget hΓ hK hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fResBorrow =>
      pn_circ_intros; rename_i Γ' G' Α₀ ins v α β τp τf he hcurrent ih hΓ hK p f hf
      have d : LLBCA.ForgettableMixed D Δ Γ' G' .circ Α₀ ins v := .resBorrow he hcurrent
      subst he
      cases f with
      | resBorrow γ gp δ gf =>
          obtain ⟨c, rfl⟩ := LftVar.exists_monadLift_of_closed
            (Value.WellFormed.resBorrow_iff.mp hf.wf).2.2.2.1
          obtain ⟨d, rfl⟩ := LftVar.exists_monadLift_of_closed
            (Value.WellFormed.resBorrow_iff.mp hf.wf).2.2.2.2
          have hmb := hf.resBorrow_component
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind] at he ⊢
            injection he with hα₁ _ hβ₁ _
            rw [LftVar.monadLift_inj] at hα₁ hβ₁
            subst_vars
            apply LLBCA.ForgettableMixed.resBorrow rfl
            simpa only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] using
              (ih hΓ hK hmb).1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar_bind])
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind] at he ⊢
            injection he with hα₁ _ hβ₁ _
            rw [LftVar.monadLift_inj] at hα₁ hβ₁
            subst_vars
            apply LLBCA.ForgettableMixed.resBorrow rfl
            simpa only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] using
              (ih hΓ hK hmb).2 hp (by simp only [Value.substDecl, TypeDecl.substLftVar_bind])
      | var a => exact hdr.varForget hΓ hK hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fVar =>
      pn_circ_intros; rename_i Γ' G' Α₀ ins v name he htv hΓ hK p f hf
      have d : LLBCA.ForgettableMixed D Δ Γ' G' .circ Α₀ ins v := .var he htv
      subst he
      cases f with
      | var a => exact hdr.varForget hΓ hK hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fBox =>
      pn_circ_intros; rename_i Γ' G' Α₀ ins v τ he hfg ih hΓ hK p f hf
      have d : LLBCA.ForgettableMixed D Δ Γ' G' .circ Α₀ ins v := .box he hfg
      subst he
      cases f with
      | box g =>
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with heg
            exact .box rfl ((ih hΓ hK hf.box_inv).1 hp heg)
          · simp only [Value.substDecl] at he ⊢
            injection he with heg
            exact .box rfl ((ih hΓ hK hf.box_inv).2 hp heg)
      | var a => exact hdr.varForget hΓ hK hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fTuple =>
      pn_circ_intros; rename_i Γ' G' Α₀ ins v σs he hfg ih hΓ hK p f hf
      have d : LLBCA.ForgettableMixed D Δ Γ' G' .circ Α₀ ins v := .tuple he hfg
      subst he
      cases f with
      | tuple gs =>
          have hg := hf.tuple_inv
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hts
            subst hts
            refine .tuple rfl ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simp only [List.length_map]; omega) hΓ hK (hg i hi)).1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hts
            subst hts
            refine .tuple rfl ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simp only [List.length_map]; omega) hΓ hK (hg i hi)).2 hp
              (by simp only [List.getElem_map])
      | var a => exact hdr.varForget hΓ hK hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fLit =>
      pn_circ_intros; rename_i Γ' G' Α₀ ins v tl he hΓ hK p f hf
      have d : LLBCA.ForgettableMixed D Δ Γ' G' .circ Α₀ ins v := .lit he
      subst he
      cases f with
      | lit l =>
          refine ⟨fun _ _ => ?_, fun _ _ => ?_⟩
          · simp only [Value.substDecl]; exact .lit rfl
          · simp only [Value.substDecl]; exact .lit rfl
      | var a => exact hdr.varForget hΓ hK hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fMutBorrow =>
      pn_circ_intros; rename_i Γ' G' Α₀ ins v β τp τc he hsub hfc _ ihfc hΓ hK p f hf
      have d : LLBCA.ForgettableMixed D Δ Γ' G' .circ Α₀ ins v := .mutBorrow he hsub hfc
      subst he
      have hkill : Ctx.Le Γ.toLftCtx (Γ'.kill β).toLftCtx :=
        Ctx.Le.trans hΓ (Ctx.Le.kill_self Γ'.toLftCtx β)
      have hkillK : Ctx.Le (Γ.toLftCtx.killSet G) ((Γ'.kill β).toLftCtx.killSet G') :=
        hK.trans ((Ctx.Le.kill_self Γ'.toLftCtx β).killSet G')
      cases f with
      | mutBorrow γ gp gc =>
          obtain ⟨i, hi, rfl, hq, hgc⟩ := hf.mutBorrow_inv
          have hgp := hf.mutBorrow_inv_promise
          have tc := hdr.transport hkill hkillK hgc
          have tp := hdr.transport hkill hkillK hgp
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
            injection he with hβ hep hec
            rw [LftVar.monadLift_inj] at hβ
            subst hβ hep hec
            have hle := Ctx.Le.kill_le (Γ := Γ'.toLftCtx)
              (hdr.lftAt hΓ hi (Variance.le_trans hp hq))
            exact .mutBorrow rfl
              ((SubtypeMixed.transRule (tc.of_le hp).out_cov
                (SubtypeMixed.transRule hsub
                  (tp.of_le (Variance.reverse_le_reverse hp)).out_contra)).mono hle
                (hle.killSet G'))
              ((ihfc hΓ hK hgc).1 hp rfl)
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
            injection he with hβ hep hec
            rw [LftVar.monadLift_inj] at hβ
            subst hβ hep hec
            have hle := Ctx.Le.kill_le (Γ := Γ'.toLftCtx)
              (hdr.lftAt hΓ hi (Variance.le_trans hp hq))
            exact .mutBorrow rfl
              ((SubtypeMixed.transRule (tc.of_le hp).out_contra
                (SubtypeMixed.transRule hsub
                  (tp.of_le (Variance.reverse_le_reverse hp)).out_cov)).mono hle
                (hle.killSet G'))
              ((ihfc hΓ hK hgc).2 hp rfl)
      | var a => exact hdr.varForget hΓ hK hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fShrBorrow =>
      pn_circ_intros; rename_i Γ' G' Α₀ ins v β τ he hΓ hK p f hf
      have d : LLBCA.ForgettableMixed D Δ Γ' G' .circ Α₀ ins v := .shrBorrow he
      subst he
      cases f with
      | shrBorrow γ g =>
          obtain ⟨c, rfl⟩ := LftVar.exists_monadLift_of_closed
            (Value.WellFormed.shrBorrow_iff.mp hf.wf).2
          refine ⟨fun _ _ => ?_, fun _ _ => ?_⟩
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind]; exact .shrBorrow rfl
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind]; exact .shrBorrow rfl
      | var a => exact hdr.varForget hΓ hK hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fMutLoan =>
      pn_circ_intros; rename_i Γ' G' Α₀ ins v β τ he hfg hcond ih hΓ hK p f hf
      have d : LLBCA.ForgettableMixed D Δ Γ' G' .circ Α₀ ins v := .mutLoan he hfg hcond
      subst he
      cases f with
      | mutLoan γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
            injection he with hβ hτ
            rw [LftVar.monadLift_inj] at hβ
            subst hβ
            refine .mutLoan rfl ((ih hΓ hK hg).1 hp hτ) ?_
            rcases hcond with h | h
            · exact Or.inl h
            · exact Or.inr (LftDead.leDead h
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
            injection he with hβ hτ
            rw [LftVar.monadLift_inj] at hβ
            subst hβ
            refine .mutLoan rfl ((ih hΓ hK hg).2 hp hτ) ?_
            rcases hcond with h | h
            · exact Or.inl h
            · exact Or.inr (LftDead.leDead h
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
      | var a => exact hdr.varForget hΓ hK hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fShrLoan =>
      pn_circ_intros; rename_i Γ' G' Α₀ ins v β τ he hfg hcond ih hΓ hK p f hf
      have d : LLBCA.ForgettableMixed D Δ Γ' G' .circ Α₀ ins v := .shrLoan he hfg hcond
      subst he
      cases f with
      | shrLoan γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
            injection he with hβ hτ
            rw [LftVar.monadLift_inj] at hβ
            subst hβ
            refine .shrLoan rfl ((ih hΓ hK hg).1 hp hτ) ?_
            rcases hcond with h | h | ⟨γ₀, hmem, hle⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl (LftDead.leDead h
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
            · exact Or.inr (Or.inr ⟨γ₀, hmem, LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)) hle⟩)
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
            injection he with hβ hτ
            rw [LftVar.monadLift_inj] at hβ
            subst hβ
            refine .shrLoan rfl ((ih hΓ hK hg).2 hp hτ) ?_
            rcases hcond with h | h | ⟨γ₀, hmem, hle⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl (LftDead.leDead h
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
            · exact Or.inr (Or.inr ⟨γ₀, hmem, LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)) hle⟩)
      | var a => exact hdr.varForget hΓ hK hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fAdt =>
      pn_circ_intros; rename_i Γ' G' Α₀ ins v U U_d bs σs
        he hd hlenα hlenτ hent hfg hbc ih hΓ hK p f hf
      have d : LLBCA.ForgettableMixed D Δ Γ' G' .circ Α₀ ins v :=
        .adt he hd hlenα hlenτ hent hfg hbc
      subst he
      cases f with
      | adt U' cs gs =>
          obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
            (Value.WellFormed.adt_iff.mp hf.wf).2.2
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl,
              TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv hd
            refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
              (by simpa only [List.length_map] using hlenτ) ?_ ?_
              (fun _ _ h => absurd rfl h)
            · refine AdtLftForgettable.ofComp hd
                (by simp only [List.length_map]) ?_ hent
              intro i hi
              simp only [List.length_map] at hi
              simp only [List.getElem_map]
              obtain ⟨l, hl, hcli, hle⟩ := hcl i (by simpa using hi)
              have hcli' : cs[i] = some (T_d.lifetimes[l]).name :=
                LftVar.ofOpt_inj.mp (by
                  simpa only [List.getElem_map, LftVar.monadLift_eq_ofOpt] using hcli)
              rw [hcli', Option.bind_some, Option.bind_some]
              exact hdr.lftAt hΓ hl (Variance.le_trans (Variance.le_compose hp) hle)
            · intro j hj hvj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ih j (by simp only [List.length_map]; omega) hvj hΓ hK
                (hgl j hj)).1
                (le_compose_of_ne_contra
                  (hD.forget_var_ne_contravariant hd (by omega) hvj) hp)
                (by simp only [List.getElem_map])
          · simp only [Value.substDecl,
              TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv hd
            refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
              (by simpa only [List.length_map] using hlenτ) ?_ ?_
              (fun _ _ h => absurd rfl h)
            · refine AdtLftForgettable.ofComp hd
                (by simp only [List.length_map]) ?_ hent
              intro i hi
              simp only [List.length_map] at hi
              simp only [List.getElem_map]
              obtain ⟨l, hl, hcli, hle⟩ := hcl i (by simpa using hi)
              have hcli' : cs[i] = some (T_d.lifetimes[l]).name :=
                LftVar.ofOpt_inj.mp (by
                  simpa only [List.getElem_map, LftVar.monadLift_eq_ofOpt] using hcli)
              rw [hcli', Option.bind_some, Option.bind_some]
              exact LftComp.of_reverse
                (hdr.lftAt hΓ hl (Variance.le_trans (Variance.reverse_le_compose hp) hle))
            · intro j hj hvj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ih j (by simp only [List.length_map]; omega) hvj hΓ hK
                (hgl j hj)).2
                (le_compose_of_ne_contra
                  (hD.forget_var_ne_contravariant hd (by omega) hvj) hp)
                (by simp only [List.getElem_map])
      | var a => exact hdr.varForget hΓ hK hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fCons =>
      pn_circ_intros; rename_i Γ' G' Α₀ ins v U U_d m σs us
        he hd hlenτ hn hlenυ hfg ih hΓ hK p f hf
      have d : LLBCA.ForgettableMixed D Δ Γ' G' .circ Α₀ ins v := .cons he hd hlenτ hn hlenυ hfg
      subst he
      cases f with
      | cons U' m' gs ws =>
          obtain ⟨_, hfw⟩ := hf.cons_inv
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hm hg hw
            subst hU; subst hm; subst hg; subst hw
            refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
              (by simpa only [List.length_map] using hlenυ) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ih k (by simp only [List.length_map]; omega) hΓ hK (hfw k hk)).1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hm hg hw
            subst hU; subst hm; subst hg; subst hw
            refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
              (by simpa only [List.length_map] using hlenυ) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ih k (by simp only [List.length_map]; omega) hΓ hK (hfw k hk)).2 hp
              (by simp only [List.getElem_map])
      | var a => exact hdr.varForget hΓ hK hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fStruct =>
      pn_circ_intros; rename_i Γ' G' Α₀ ins v U U_d bs σs tf
        he hd hlenα hlenτ hone htf hfg ih hΓ hK p f hf
      have d : LLBCA.ForgettableMixed D Δ Γ' G' .circ Α₀ ins v := .struct he hd hlenα hlenτ hone htf hfg
      subst he
      cases f with
      | adt U' cs gs =>
          obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
            (Value.WellFormed.adt_iff.mp hf.wf).2.2
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl,
              TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl := Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD (n := 0) hd hgl).symm] at htf
            have htfl := congrArg List.length htf
            simp only [List.length_map] at htfl
            refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
              (by simpa only [List.length_map] using hlenτ) hone
              (TypeDecl.fieldTypes_substDecl hD (n := 0) hd hgl).symm ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ih k (by omega) hΓ hK (WfDeclTy.fieldType_false hD hd hf hk)).1 hp
              (by simp only [← htf, List.getElem_map])
          · simp only [Value.substDecl,
              TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl := Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD (n := 0) hd hgl).symm] at htf
            have htfl := congrArg List.length htf
            simp only [List.length_map] at htfl
            refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
              (by simpa only [List.length_map] using hlenτ) hone
              (TypeDecl.fieldTypes_substDecl hD (n := 0) hd hgl).symm ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ih k (by omega) hΓ hK (WfDeclTy.fieldType_false hD hd hf hk)).2 hp
              (by simp only [← htf, List.getElem_map])
      | var a => exact hdr.varForget hΓ hK hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fBot =>
      pn_circ_intros; rename_i Γ' G' Α₀ ins v τ he hΓ hK p f hf
      have d : LLBCA.ForgettableMixed D Δ Γ' G' .circ Α₀ ins v := .bot he
      subst he
      cases f with
      | bot g =>
          refine ⟨fun _ _ => ?_, fun _ _ => ?_⟩
          · simp only [Value.substDecl]; exact .bot rfl
          · simp only [Value.substDecl]; exact .bot rfl
      | var a => exact hdr.varForget hΓ hK hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩


/-- `⊢_G ≤` at a variance ⇒ `⊢_G ≤&` at that variance, between well-formed closed types. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedV.toSharedV (hD : D.WellFormed)
    {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {p : Variance}
    {τ τ' : Value} (h : SubtypeMixedV D Δ Γ G .circ p τ τ')
    (hw : τ.WellFormedL D Δ.toBC) (hw' : τ'.WellFormedL D Δ.toBC)
    (hc : τ.Closed) (hc' : τ'.Closed) : SharedSubtypeMixedV D Δ Γ G .circ p τ τ' := by
  cases h with
  | covariant h => exact .covariant (h.toSharedRec hD hw hc)
  | contravariant h => exact .contravariant (h.toSharedRec hD hw' hc')
  | invariant h h' => exact .invariant (h.toSharedRec hD hw hc) (h'.toSharedRec hD hw' hc')

/-- **Assembling a mixed header from `SubtypeMixed-Adt`'s own premises** (as
    `SubstHdrT.ofPositional`): the lifetime and type-argument comparisons come from the rule,
    the two forgettability transports from the induction hypotheses at its type-argument
    premises. -/
theorem SubstHdrM.ofPositional (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {T_d : TypeDecl}
    (hndl : (T_d.lifetimes.map LftBinder.name).Nodup)
    (hndt : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hwf : SubstWfOk D T_d Δ.toBC τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ.toLftCtx (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeMixedV D Δ Γ G .circ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hforget : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {Α : LftSet} {ins : Bool},
        Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
        Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
        ForgettableMixed D Δ Γ' G' .circ Α ins (τs'[j]'(by omega)) →
        ForgettableMixed D Δ Γ' G' .circ Α ins τs[j])
    (hforgetRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {Α : LftSet} {ins : Bool},
        Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
        Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
        ForgettableMixed D Δ Γ' G' .circ Α ins τs[j] →
        ForgettableMixed D Δ Γ' G' .circ Α ins (τs'[j]'(by omega))) :
    SubstHdrM D Δ Γ G T_d αs αs' τs τs' := by
  have hin : ∀ j (hj : j < T_d.typeVars.length) (hlt : j < τs.length),
      tyDT T_d τs j hj = τs[j] ∧ tyDT T_d τs' j hj = τs'[j]'(by omega) := by
    intro j hj hlt
    constructor
    · simp only [tyDT, TypeDecl.tyArg_getElem hndt hj, List.getElem?_eq_getElem hlt,
        Option.getD_some]
    · simp only [tyDT, TypeDecl.tyArg_getElem hndt hj,
        List.getElem?_eq_getElem (show j < τs'.length by omega), Option.getD_some]
  have hout : ∀ j (hj : j < T_d.typeVars.length), ¬ j < τs.length →
      tyDT T_d τs j hj = tyDT T_d τs' j hj := by
    intro j hj hlt
    have h₁ : τs[j]? = none := List.getElem?_eq_none (by omega)
    have h₂ : τs'[j]? = none := List.getElem?_eq_none (by omega)
    simp only [tyDT, TypeDecl.tyArg_getElem hndt hj, h₁, h₂]
  have hvar : ∀ j (hj : j < T_d.typeVars.length) (hlt : j < τs.length),
      (T_d.typeVars[j]).variance = T_d.tyVarVariance j :=
    fun j hj _ => (TypeDecl.tyVarVariance_getElem hj).symm
  refine ⟨hwf, TypeDecl.lftArg_bridge hndl hlenα hα, TypeDecl.tyArg_bridgeMixed hndt hlenτ hτ,
    TypeDecl.tyArg_bridgeSharedMixed hndt hlenτ (fun j hj => (hτ j hj).toSharedV hD
      (hwf.args _ (List.getElem_mem hj)) (hwf.args' _ (List.getElem_mem (by omega)))
      (hwf.closed _ (List.getElem_mem hj)) (hwf.closed' _ (List.getElem_mem (by omega)))),
    ?_, ?_⟩
  · intro j hj hp Γ' G' Α ins hΓ hK h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1]
      rw [(hin j hj hlt).2] at h
      exact hforget j hlt ((hvar j hj hlt) ▸ hp) hΓ hK h
    · rw [hout j hj hlt]; exact h
  · intro j hj hp Γ' G' Α ins hΓ hK h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).2]
      rw [(hin j hj hlt).1] at h
      exact hforgetRev j hlt ((hvar j hj hlt) ▸ hp) hΓ hK h
    · rw [← hout j hj hlt]; exact h

end BorrowCheck.BC

end
