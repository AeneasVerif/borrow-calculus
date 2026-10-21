/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedSubstDecl — instantiating a declaration-level BC
  derivation into the mixed judgements (the mixed `BC.{SharedSubtype, Subtype,
  Forgettable}.substDecl`).

  A declared type is checked in BC in the declaration's own contexts; at a use site its type
  variables are instantiated by arguments whose forgettability is *mixed* (at `G`). The
  instantiated derivation is a mixed one: BC's case analysis (`substDeclCases`) with mixed
  targets; a function-pointer leaf is instantiated by BC's lemma into `kill(Γ, G)`, where the
  arguments are BC-forgettable (`ForgettableMixed.toKill`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedForgetBase
public import BorrowCheck.BC.Proofs.Substitution

@[expose] public section

namespace BorrowCheck.BC

open BorrowCheck.LLBCA (SharedSubtypeMixed SharedSubtypeMixedV SubtypeMixed SubtypeMixedV
  ForgettableMixed)

private theorem LftComp.substDecl {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {Γ_d Γ : LftCtx} (h : LftSubstOk T_d αs Γ_d Γ) {var : Variance}
    {α β : Option Lifetime} (hc : LftComp Γ_d var α β) :
    LftComp Γ var (α.bind (T_d.lftArg αs)) (β.bind (T_d.lftArg αs)) := by
  cases var with
  | covariant => exact h.1 hc
  | contravariant => exact h.1 hc
  | invariant => exact ⟨h.1 hc.1, h.1 hc.2⟩


/-- `LftSubstOk` along a weakening of the target context. -/
theorem LftSubstOk.mono {T_d : TypeDecl} {αs : List (Option Lifetime)} {Γ_d Γ Γ' : LftCtx}
    (h : LftSubstOk T_d αs Γ_d Γ) (hle : Ctx.Le Γ Γ') : LftSubstOk T_d αs Γ_d Γ' :=
  ⟨fun hab => hle.lftLe (h.1 hab), fun hd => hle.lftDead (h.2 hd)⟩

/-- The simulation the mixed instantiation descends along: lifetimes as BC's `SubstOk`, the
    forget-selected type arguments mixed-forgettable at `G`. -/
structure SubstOkM (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Δ_d : TyVarCtx) (T_d : TypeDecl)
    (αs : List (Option Lifetime)) (ρs : List Value) (Γ_d : LftCtx) (Γ : LLBCA.LftCtx)
    (G : Finset Lifetime) : Prop where
  lft : LftSubstOk T_d αs Γ_d Γ.toLftCtx
  var : ∀ (a : String), TyVarForget Δ_d a →
    ForgettableMixed D Δ Γ G .circ ∅ false ((T_d.tyArg ρs a).getD (.var a))
  len : T_d.typeVars.length ≤ ρs.length
  args : ∀ v ∈ ρs, v.WellFormed D Δ.toBC

/-- Killing a lifetime on both sides preserves the simulation. -/
theorem SubstOkM.kill {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Value} {Γ_d : LftCtx} {Γ : LLBCA.LftCtx}
    {G : Finset Lifetime} (h : SubstOkM D Δ Δ_d T_d αs ρs Γ_d Γ G) (β : Option Lifetime) :
    SubstOkM D Δ Δ_d T_d αs ρs (Γ_d.kill β) (Γ.kill (β.bind (T_d.lftArg αs))) G :=
  ⟨h.lft.kill β, fun a hb => (h.var a hb).mono (Ctx.Le.kill_self _ _)
    ((Ctx.Le.kill_self _ _).killSet G), h.len, h.args⟩

/-- The simulation read in `kill(Γ, G)` is BC's. -/
theorem SubstOkM.toK {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Value} {Γ_d : LftCtx} {Γ : LLBCA.LftCtx}
    {G : Finset Lifetime} (h : SubstOkM D Δ Δ_d T_d αs ρs Γ_d Γ G) :
    SubstOk D Δ.toBC Δ_d T_d αs ρs Γ_d (Γ.toLftCtx.killSet G) :=
  ⟨h.lft.mono (Ctx.Le.flat Γ.toLftCtx G), fun a hb => (h.var a hb).toKill, h.len, h.args⟩

/-- Well-formedness of a component of the endpoints `hw₀`/`hw₁` of the current case. -/
local syntax "wf_sub" : tactic

set_option hygiene false in
public meta section
macro_rules
  | `(tactic| wf_sub) => `(tactic| (
      try simp only [Value.WellFormed.tuple_iff, Value.WellFormed.mutBorrow_iff,
        Value.WellFormed.shrBorrow_iff, Value.WellFormed.mutLoan_iff,
        Value.WellFormed.shrLoan_iff, Value.WellFormed.resLoan_iff,
        Value.WellFormed.resBorrow_iff, Value.WellFormed.box_iff, Value.WellFormed.bot_iff,
        Value.WellFormed.ifThenElse_iff, Value.WellFormed.adt_iff,
        Value.WellFormed.cons_iff] at *
      try casesm* _ ∧ _
      try and_intros
      all_goals (first
        | solve_by_elim [List.getElem_mem, Compat.symm]
        | fail "wf_sub: could not prove the well-formedness of a component")))
end



set_option maxHeartbeats 4000000 in
/-- **Instantiating a declaration-level BC derivation into the mixed judgements**, the three
    judgements together. -/
private theorem substDeclMixedBlock {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Δ_d : TyVarCtx}
    (hD : D.WellFormed) :
    (∀ {Γ_d : LftCtx} {w₀ w₁ : Value}, SharedSubtype D Δ_d Γ_d w₀ w₁ →
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LLBCA.LftCtx)
        (G : Finset Lifetime), SubstOkM D Δ Δ_d T_d αs ρs Γ_d Γ G →
        w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d →
        SharedSubtypeMixed D Δ Γ G .circ (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs)
          (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs)) ∧
    (∀ {Γ_d : LftCtx} {Α_d : LftSet} {w₀ w₁ : Value}, Subtype D Δ_d Γ_d Α_d w₀ w₁ →
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LLBCA.LftCtx)
        (G : Finset Lifetime), SubstOkM D Δ Δ_d T_d αs ρs Γ_d Γ G →
        w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d →
        SubtypeMixed D Δ Γ G .circ (Α_d.image (·.bind (T_d.lftArg αs)))
          (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs)
          (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs)) ∧
    (∀ {Γ_d : LftCtx} {Α_d : LftSet} {ins : Bool} {w : Value}, Forgettable D Δ_d Γ_d Α_d ins w →
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LLBCA.LftCtx)
        (G : Finset Lifetime), SubstOkM D Δ Δ_d T_d αs ρs Γ_d Γ G → w.WellFormed D Δ_d →
        ForgettableMixed D Δ Γ G .circ (Α_d.image (·.bind (T_d.lftArg αs))) ins
          (w.substDecl T_d (αs.map LftVar.ofOpt) ρs)) := by
  refine ⟨@SharedSubtype.rec D Δ_d 
    (fun Γ_d w₀ w₁ _ => ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LLBCA.LftCtx) (G : Finset Lifetime), SubstOkM D Δ Δ_d T_d αs ρs Γ_d Γ G →
      w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d → SharedSubtypeMixed D Δ Γ G .circ (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d var w₀ w₁ _ => ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LLBCA.LftCtx) (G : Finset Lifetime), SubstOkM D Δ Δ_d T_d αs ρs Γ_d Γ G →
      w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d → SharedSubtypeMixedV D Δ Γ G .circ var (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d Α_d w₀ w₁ _ => ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LLBCA.LftCtx) (G : Finset Lifetime), SubstOkM D Δ Δ_d T_d αs ρs Γ_d Γ G →
      w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d →
        SubtypeMixed D Δ Γ G .circ (Α_d.image (·.bind (T_d.lftArg αs))) (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d p w₀ w₁ _ => ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LLBCA.LftCtx) (G : Finset Lifetime), SubstOkM D Δ Δ_d T_d αs ρs Γ_d Γ G →
      w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d → SubtypeMixedV D Δ Γ G .circ p (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d Α_d ins w _ => ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LLBCA.LftCtx) (G : Finset Lifetime), SubstOkM D Δ Δ_d T_d αs ρs Γ_d Γ G → w.WellFormed D Δ_d →
      ForgettableMixed D Δ Γ G .circ (Α_d.image (·.bind (T_d.lftArg αs))) ins
        (w.substDecl T_d (αs.map LftVar.ofOpt) ρs)) 
    ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
    ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
    ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
    ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
    ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
    ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
    ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse,
    @Subtype.rec D Δ_d 
    (fun Γ_d w₀ w₁ _ => ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LLBCA.LftCtx) (G : Finset Lifetime), SubstOkM D Δ Δ_d T_d αs ρs Γ_d Γ G →
      w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d → SharedSubtypeMixed D Δ Γ G .circ (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d var w₀ w₁ _ => ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LLBCA.LftCtx) (G : Finset Lifetime), SubstOkM D Δ Δ_d T_d αs ρs Γ_d Γ G →
      w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d → SharedSubtypeMixedV D Δ Γ G .circ var (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d Α_d w₀ w₁ _ => ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LLBCA.LftCtx) (G : Finset Lifetime), SubstOkM D Δ Δ_d T_d αs ρs Γ_d Γ G →
      w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d →
        SubtypeMixed D Δ Γ G .circ (Α_d.image (·.bind (T_d.lftArg αs))) (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d p w₀ w₁ _ => ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LLBCA.LftCtx) (G : Finset Lifetime), SubstOkM D Δ Δ_d T_d αs ρs Γ_d Γ G →
      w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d → SubtypeMixedV D Δ Γ G .circ p (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d Α_d ins w _ => ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LLBCA.LftCtx) (G : Finset Lifetime), SubstOkM D Δ Δ_d T_d αs ρs Γ_d Γ G → w.WellFormed D Δ_d →
      ForgettableMixed D Δ Γ G .circ (Α_d.image (·.bind (T_d.lftArg αs))) ins
        (w.substDecl T_d (αs.map LftVar.ofOpt) ρs)) 
    ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
    ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
    ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
    ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
    ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
    ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
    ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse,
    @Forgettable.rec D Δ_d 
    (fun Γ_d w₀ w₁ _ => ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LLBCA.LftCtx) (G : Finset Lifetime), SubstOkM D Δ Δ_d T_d αs ρs Γ_d Γ G →
      w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d → SharedSubtypeMixed D Δ Γ G .circ (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d var w₀ w₁ _ => ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LLBCA.LftCtx) (G : Finset Lifetime), SubstOkM D Δ Δ_d T_d αs ρs Γ_d Γ G →
      w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d → SharedSubtypeMixedV D Δ Γ G .circ var (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d Α_d w₀ w₁ _ => ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LLBCA.LftCtx) (G : Finset Lifetime), SubstOkM D Δ Δ_d T_d αs ρs Γ_d Γ G →
      w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d →
        SubtypeMixed D Δ Γ G .circ (Α_d.image (·.bind (T_d.lftArg αs))) (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d p w₀ w₁ _ => ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LLBCA.LftCtx) (G : Finset Lifetime), SubstOkM D Δ Δ_d T_d αs ρs Γ_d Γ G →
      w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d → SubtypeMixedV D Δ Γ G .circ p (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d Α_d ins w _ => ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LLBCA.LftCtx) (G : Finset Lifetime), SubstOkM D Δ Δ_d T_d αs ρs Γ_d Γ G → w.WellFormed D Δ_d →
      ForgettableMixed D Δ Γ G .circ (Α_d.image (·.bind (T_d.lftArg αs))) ins
        (w.substDecl T_d (αs.map LftVar.ofOpt) ρs)) 
    ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
    ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
    ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
    ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
    ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
    ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
    ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse⟩
  case literalValue =>
      intros; rename_i he₀ he₁ T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Value.substDecl, Literal.Val.toType]
      exact .literalValue rfl rfl
  case symbolicElim =>
      intros; subst_vars
      simp only [Value.substDecl]
      exact .symbolicElim rfl rfl
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Value.substDecl]
      exact .symbolicSubtype rfl rfl
        (by simpa only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt] using ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Value.substDecl]
      exact .ifThenElse rfl rfl (ih₀ T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)) (ih₁ T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case fSymbolic =>
      intros; subst_vars
      simp only [Value.substDecl]
      exact .symbolic rfl
  case fIfThenElse =>
      intros; rename_i he hs₀ hs₁ ih₀ ih₁ T_d αs ρs Γ G hΓ h₀
      have hw₀ := h₀
      replace h₀ := hw₀.arityOk
      subst he
      simp only [Value.substDecl]
      exact .ifThenElse rfl (ih₀ T_d αs ρs Γ G hΓ (by wf_sub)) (ih₁ T_d αs ρs Γ G hΓ (by wf_sub))
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₀ h₁ ⊢
      have hp := ihp T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
      have hc := ihc T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
      rw [Finset.image_empty] at hp
      exact .resLoan rfl rfl (hΓ.lft.1 hα) (hΓ.lft.1 hβ) hp
        (hc.change_alpha (LftSet.filterLe_image hΓ.lft.1))
        (ihf T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₀ h₁ ⊢
      have hp := ihp T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
      have hf := ihf T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
      rw [Finset.image_empty] at hf
      exact .resBorrow rfl rfl (hΓ.lft.1 hα) (hΓ.lft.1 hβ)
        (hp.change_alpha (LftSet.filterLe_image hΓ.lft.1)) hf
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      apply LLBCA.SubtypeMixed.resLoanActivate rfl rfl (hΓ.lft.2 hd)
        (Compat.substDecl hD hΓ.len hΓ.args hcf (by wf_sub) (by wf_sub))
      simpa only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Finset.image_empty] using
        ih T_d αs ρs Γ G hΓ (by wf_sub)
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hd T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact .resBorrowActivate rfl rfl (hΓ.lft.2 hd)
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact .resLoanDeadRight rfl rfl (hΓ.lft.2 hd)
        (Compat.substDecl hD hΓ.len hΓ.args hpc (by wf_sub) (by wf_sub)) (Compat.substDecl hD hΓ.len hΓ.args hcf (by wf_sub) (by wf_sub))
  case resBorrowRight =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ _ _
      subst he₀; subst he₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact .resBorrowRight rfl rfl
  case fResLoan =>
      intros; rename_i hv _ _ ihc ihf T_d αs ρs Γ G hΓ h₀
      have hw₀ := h₀
      replace h₀ := hw₀.arityOk
      subst hv
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      apply LLBCA.ForgettableMixed.resLoan rfl
      · simpa only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt] using ihc T_d αs ρs Γ G hΓ (by wf_sub)
      · simpa only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt] using ihf T_d αs ρs Γ G hΓ (by wf_sub)
  case fResBorrow =>
      intros; rename_i hv _ ih T_d αs ρs Γ G hΓ h₀
      have hw₀ := h₀
      replace h₀ := hw₀.arityOk
      subst hv
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      apply LLBCA.ForgettableMixed.resBorrow rfl
      simpa only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt] using ih T_d αs ρs Γ G hΓ (by wf_sub)
  case refl =>
      intros; rename_i he₀ _ _ _ _ _ _ _ _
      exact .refl (by rw [he₀])
  case transRule =>
      /- The middle value's arity invariant comes from the first premise. -/
      intros; rename_i hs₀ _ ih₀ ih₁ T_d αs ρs Γ G hΓ h₀ h₂
      have hw₀ := h₀; have hw₁ := h₂
      replace h₀ := hw₀.arityOk; replace h₂ := hw₁.arityOk
      have hwm := (hs₀.wellFormed_iff hD).mp hw₀
      exact .transRule (ih₀ T_d αs ρs Γ G hΓ hw₀ hwm) (ih₁ T_d αs ρs Γ G hΓ hwm hw₁)
  case mutBorrow =>
      intros; rename_i hv₀ hv₁ hge _ _ ihp ihc T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₀ h₁ ⊢
      /- The promise sits at `∅`, which is fixed by the renaming; the
         current value's filtered index travels along it. -/
      have hsp := ihp T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
      have hsc := ihc T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
      rw [Finset.image_empty] at hsp
      exact .mutBorrow rfl rfl (hΓ.lft.1 hge) hsp
        (hsc.change_alpha (LftSet.filterLe_image hΓ.lft.1))
  case shrBorrow =>
      intros; rename_i hv₀ hv₁ hge _ ihs T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₀ h₁ ⊢
      exact .shrBorrow rfl rfl (hΓ.lft.1 hge) (ihs T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case mutLoan =>
      intros; rename_i hv₀ hv₁ hle _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₀ h₁ ⊢
      exact .mutLoan rfl rfl (hΓ.lft.1 hle) (ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case shrLoan =>
      intros; rename_i hv₀ hv₁ hle _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₀ h₁ ⊢
      /- The premise sits at `insert β Α`, and the renaming distributes over
         `insert`, which is exactly the index the rebuilt rule needs. -/
      have hin := ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
      rw [Finset.image_insert] at hin
      exact .shrLoan rfl rfl (hΓ.lft.1 hle) hin
  case shrLoanSubsumed =>
      intros; rename_i hv₀ hv₁ hmem hle _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₀ ⊢
      exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem _ hmem)
        (hΓ.lft.1 hle) (ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case box =>
      intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      exact .box rfl rfl (ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case tuple =>
      intros; rename_i hv₀ hv₁ hlen _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
  case bot =>
      intros; rename_i hv₀ hv₁ _ hcp ihf T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl]
      exact .bot rfl rfl (ihf T_d αs ρs Γ G hΓ (by wf_sub)) (Compat.substDecl hD hΓ.len hΓ.args hcp (by wf_sub) (by wf_sub))
  case mutLoanDeadLeft =>
      intros; rename_i hv₀ hv₁ hdead _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₀ ⊢
      exact .mutLoanDeadLeft rfl rfl (hΓ.lft.2 hdead) (ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case shrLoanDeadLeft =>
      intros; rename_i hv₀ hv₁ hdead _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₀ ⊢
      exact .shrLoanDeadLeft rfl rfl (hΓ.lft.2 hdead) (ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case mutLoanRight =>
      intros; rename_i hv₀ hv₁ _ _ ihsub ihf T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₁ ⊢
      exact .mutLoanRight rfl rfl (ihsub T_d αs ρs _ G (hΓ.kill _) (by wf_sub) (by wf_sub)) (ihf T_d αs ρs Γ G hΓ (by wf_sub))
  case mutLoanSame =>
      intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₁ ⊢
      exact .mutLoanSame rfl rfl (ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case shrLoanRight =>
      intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₁ ⊢
      have hin := ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
      rw [Finset.image_insert] at hin
      exact .shrLoanRight rfl rfl hin
  case adt =>
      intros; rename_i hv₀ hv₁ hd hlenα hcomp hlenτ _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
      obtain ⟨_, _, _, h₀⟩ := h₀
      obtain ⟨_, _, _, h₁⟩ := h₁
      refine .adt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun i hi => ?_)
        (fun j hj => ?_) (fun _ _ h => absurd rfl h)
      · simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact LftComp.substDecl hΓ.lft (hcomp i hi)
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact ih j hj T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
  case cons =>
      intros; rename_i hv₀ hv₁ hlenτ hcompat hlenυ _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      obtain ⟨T_d₀, hd₀, hlen₀, hτ₀, hυ₀⟩ := h₀
      obtain ⟨T_d₁, hd₁, hlen₁, hτ₁, hυ₁⟩ := h₁
      refine .cons rfl rfl (by simpa using hlenτ) ?_
        (by simpa using hlenυ) (fun k hk => ?_)
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.substDecl hD hΓ.len hΓ.args (hcompat j hj) (by wf_sub) (by wf_sub)
      · simp only [List.length_map] at hk
        simp only [List.getElem_map]
        exact ih k hk T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
  case consAdt =>
      intros; rename_i τf hv₀ hv₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
      obtain ⟨T_d₀, hd₀, hlen₀, hτ₀, hυ₀⟩ := h₀
      obtain ⟨T_d₁, hd₁, hlen₁, hτ₁⟩ := h₁
      obtain rfl := hd₁.unique hd
      have harity : Values.ArityOk D τf := by
        rw [← hτf]; exact TypeDecl.fieldTypes_arityOk hD hd hτ₁
      have hwτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ_d := by
        subst hτf; exact TypeDecl.fieldTypes_wellFormed hD hd hw₁
      have hsub := le_of_eq hlen₁
      refine .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
        ?_ hn rfl ?_ ?_
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.substDecl hD hΓ.len hΓ.args (hcompat j hj) (by wf_sub) (by wf_sub)
      · rw [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf]
        simpa using hlenυ
      · intro k hk
        simp only [List.length_map] at hk
        simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf, List.getElem_map]
        exact ih k hk T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
  case adtStruct =>
      intros; rename_i τf hv₀ hv₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
      obtain ⟨T_d₀, hd₀, hlen₀, hτ₀⟩ := h₀
      obtain ⟨T_d₁, hd₁, hlen₁, hτ₁, hυ₁⟩ := h₁
      obtain rfl := hd₀.unique hd
      have harity : Values.ArityOk D τf := by
        rw [← hτf]; exact TypeDecl.fieldTypes_arityOk hD hd hτ₀
      have hwτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ_d := by
        subst hτf; exact TypeDecl.fieldTypes_wellFormed hD hd hw₀
      have hsub := le_of_eq hlen₀
      refine .adtStruct rfl rfl hd (by simpa using hlenα) hone
        (by simpa using hlenτ) ?_ rfl ?_ ?_
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.substDecl hD hΓ.len hΓ.args (hcompat j hj) (by wf_sub) (by wf_sub)
      · rw [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf]
        simpa using hlenυ
      · intro k hk
        simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf,
          List.length_map] at hk
        simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf, List.getElem_map]
        exact ih k hk T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
  case covariant =>
      intros; rename_i _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      /- `SubtypeV`'s premises sit at `∅`, which the renaming fixes. -/
      have hs := ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
      rw [Finset.image_empty] at hs
      exact .covariant hs
  case contravariant =>
      intros; rename_i _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      have hs := ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
      rw [Finset.image_empty] at hs
      exact .contravariant hs
  case invariant =>
      intros; rename_i _ _ ih₀ ih₁ T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      have hs₀ := ih₀ T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
      have hs₁ := ih₁ T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
      rw [Finset.image_empty] at hs₀ hs₁
      exact .invariant hs₀ hs₁
  case fVar =>
      intros; rename_i _ ins _ nm hv htv T_d αs ρs Γ G hΓ h₀
      have hw₀ := h₀
      replace h₀ := hw₀.arityOk
      subst hv
      simp only [Value.substDecl]
      /- The simulation supplies the type argument at `∅`; forgettability is
         monotone in the index, so it reads at the image index too. -/
      exact (hΓ.var nm htv).change_indices.of_empty_alpha
  case fBox =>
      intros; rename_i hv _ ih T_d αs ρs Γ G hΓ h₀
      have hw₀ := h₀
      replace h₀ := hw₀.arityOk
      subst hv
      simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
      exact .box rfl (ih T_d αs ρs Γ G hΓ (by wf_sub))
  case fTuple =>
      intros; rename_i hv _ ih T_d αs ρs Γ G hΓ h₀
      have hw₀ := h₀
      replace h₀ := hw₀.arityOk
      subst hv
      simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
      refine .tuple rfl (fun i hi => ?_)
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi T_d αs ρs Γ G hΓ (by wf_sub)
  case fLit =>
      intros; rename_i hv T_d αs ρs Γ G hΓ h₀
      have hw₀ := h₀
      replace h₀ := hw₀.arityOk
      subst hv
      simp only [Value.substDecl]
      exact .lit rfl
  case fMutBorrow =>
      intros; rename_i hv _ _ ihsub ihf T_d αs ρs Γ G hΓ h₀
      have hw₀ := h₀
      replace h₀ := hw₀.arityOk
      subst hv
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₀ ⊢
      /- Both premises sit at `∅`, which the renaming fixes. -/
      have hsub := ihsub T_d αs ρs _ G (hΓ.kill _) (by wf_sub) (by wf_sub)
      have hfc := ihf T_d αs ρs Γ G hΓ (by wf_sub)
      rw [Finset.image_empty] at hsub hfc
      exact .mutBorrow rfl hsub hfc
  case fShrBorrow =>
      intros; rename_i hv T_d αs ρs Γ G hΓ h₀
      have hw₀ := h₀
      replace h₀ := hw₀.arityOk
      subst hv
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact .shrBorrow rfl
  case fMutLoan =>
      intros; rename_i hv _ hcond ih T_d αs ρs Γ G hΓ h₀
      have hw₀ := h₀
      replace h₀ := hw₀.arityOk
      subst hv
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₀ ⊢
      exact .mutLoan rfl (ih T_d αs ρs Γ G hΓ (by wf_sub)) (hcond.imp id (fun hd => hΓ.lft.2 hd))
  case fShrLoan =>
      intros; rename_i hv _ hcond ih T_d αs ρs Γ G hΓ h₀
      have hw₀ := h₀
      replace h₀ := hw₀.arityOk
      subst hv
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₀ ⊢
      /- The subsuming loan of the third disjunct is renamed along with the
         index, so `Finset.mem_image_of_mem` names its instantiation. -/
      exact .shrLoan rfl (ih T_d αs ρs Γ G hΓ (by wf_sub)) (hcond.imp id (fun hc => hc.imp
        (fun hd => hΓ.lft.2 hd)
        (fun ⟨γ, hγ, hle⟩ => ⟨_, Finset.mem_image_of_mem _ hγ, hΓ.lft.1 hle⟩)))
  case fAdt =>
      intros; rename_i hv hd hlenα hlenτ hlftE _ ih T_d αs ρs Γ G hΓ h₀
      have hw₀ := h₀
      replace h₀ := hw₀.arityOk
      subst hv
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ ⊢
      obtain ⟨_, _, _, h₀⟩ := h₀
      refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) ?_
        (fun j hj hcj => ?_) (fun _ _ h => absurd rfl h)
      · obtain ⟨T_dβ, hdβ, βs', hlenβ, hcompβ, hconsβ⟩ := hlftE
        refine ⟨T_dβ, hdβ,
          βs'.map (·.bind (T_d.lftArg αs)),
          by simpa only [List.length_map], fun i hi => ?_, fun c hc => ?_⟩
        · simp only [List.length_map] at hi
          simpa only [List.getElem_map] using
            LftComp.substDecl hΓ.lft (hcompβ i hi)
        · have hle := hΓ.lft.1 (hconsβ c hc)
          simpa only [TypeDecl.lftArg_map
            (f := (·.bind (T_d.lftArg αs))) rfl] using hle
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        /- `Forgettable-Adt`'s clause premises sit at `∅`. -/
        have hfj := ih j hj hcj T_d αs ρs Γ G hΓ (by wf_sub)
        rw [Finset.image_empty] at hfj
        exact hfj
  case fCons =>
      intros; rename_i hv hd hlenτ hn hlenυ _ ih T_d αs ρs Γ G hΓ h₀
      have hw₀ := h₀
      replace h₀ := hw₀.arityOk
      subst hv
      simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
      obtain ⟨_, _, _, _, h₀⟩ := h₀
      refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
        (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
      simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact ih k hk T_d αs ρs Γ G hΓ (by wf_sub)
  case fStruct =>
      intros; rename_i τf hv hd hlenα hlenτ hone hτf _ ih T_d αs ρs Γ G hΓ h₀
      have hw₀ := h₀
      replace h₀ := hw₀.arityOk
      subst hv; subst hτf
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ ⊢
      obtain ⟨T_d₀, hd₀, hlen₀, hτ₀⟩ := h₀
      obtain rfl := hd₀.unique hd
      refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hone
        (TypeDecl.fieldTypes_substDecl hD hd (le_of_eq hlen₀)).symm
        (fun k hk => ?_)
      simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact ih k hk T_d αs ρs Γ G hΓ
        (TypeDecl.fieldTypes_wellFormed_of_args hD hd hlen₀
          (Value.WellFormed.adt_iff.mp hw₀).2.1 k hk)
  case fBot =>
      intros; rename_i hv T_d αs ρs Γ G hΓ h₀
      have hw₀ := h₀
      replace h₀ := hw₀.arityOk
      subst hv
      simp only [Value.substDecl]
      exact .bot rfl
  case fnPtr =>
      intro Γ_d₀ Γ₁ Α₀ v₀ v₁ n C C' τs τs' τ τ' βs he₀ he₁ hlen hfr hC' hΓ' hC hsat hargs hret
        _ _ T_d αs ρs Γ G hΓ h₀ h₁
      have hbc := Subtype.substDecl hD
        (Subtype.fnPtr (Α := Α₀) he₀ he₁ hlen hfr hC' hΓ' hC hsat hargs hret)
        (Γ.toLftCtx.killSet G) hΓ.toK h₀ h₁
      subst he₀ he₁
      simp only [Value.substDecl] at hbc ⊢
      exact .fnPtr rfl rfl rfl hbc
  case fFnPtr =>
      intros; rename_i hv T_d αs ρs Γ G hΓ h₀
      have hw₀ := h₀
      replace h₀ := hw₀.arityOk
      subst hv
      simp only [Value.substDecl]
      exact .fnPtr rfl
  case sLiteralValue =>
      intros; rename_i he₀ he₁ T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Value.substDecl, Literal.Val.toType]
      exact .literalValue rfl rfl
  case sSymbolicElim =>
      intros; subst_vars
      simp only [Value.substDecl]
      exact .symbolicElim rfl rfl
  case sSymbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Value.substDecl]
      exact .symbolicSubtype rfl rfl
        (by simpa only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt] using ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case sIfThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Value.substDecl]
      exact .ifThenElse rfl rfl
        (ih₀ T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)) (ih₁ T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case sResLoan =>
      intros; rename_i he₀ he₁ hα hβ hp _ _ ihc ihf T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₀ h₁ ⊢
      exact .resLoan rfl rfl (hΓ.lft.1 hα) (hΓ.lft.1 hβ) (Compat.substDecl hD hΓ.len hΓ.args hp (by wf_sub) (by wf_sub))
        (ihc T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)) (ihf T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case sResBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₀ h₁ ⊢
      exact .resBorrow rfl rfl (hΓ.lft.1 hα) (hΓ.lft.1 hβ)
        (ihp T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)) (ihf T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case sResLoanActivate =>
      intros; rename_i he₀ he₁ hd hpc hcf T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact .resLoanActivate rfl rfl (hΓ.lft.2 hd)
        (Compat.substDecl hD hΓ.len hΓ.args hpc (by wf_sub) (by wf_sub)) (Compat.substDecl hD hΓ.len hΓ.args hcf (by wf_sub) (by wf_sub))
  case sResBorrowActivate =>
      intros; rename_i he₀ he₁ hd T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact .resBorrowActivate rfl rfl (hΓ.lft.2 hd)
  case sResLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact .resLoanDeadRight rfl rfl (hΓ.lft.2 hd)
        (Compat.substDecl hD hΓ.len hΓ.args hpc (by wf_sub) (by wf_sub)) (Compat.substDecl hD hΓ.len hΓ.args hcf (by wf_sub) (by wf_sub))
  case sResBorrowRight =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ _ _
      subst he₀; subst he₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact .resBorrowRight rfl rfl
  case sRefl =>
      intros; rename_i heq _ _ _ _ _ _ _ _
      exact .refl (by rw [heq])
  case sTransRule =>
      intro Γ_d w₀ wₘ w₁ hs₀ hs₁ ih₀ ih₁ T_d αs ρs Γ G hΓ hw₀ hw₂
      have hwm := (hs₀.wellFormed_iff hD).mp hw₀
      exact .transRule (ih₀ T_d αs ρs Γ G hΓ hw₀ hwm) (ih₁ T_d αs ρs Γ G hΓ hwm hw₂)
  case sMutBorrow =>
      intros; rename_i hv₀ hv₁ hge _ _ ihp ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₀ h₁ ⊢
      exact .mutBorrow rfl rfl (hΓ.lft.1 hge) (ihp T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
        (ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case sShrBorrow =>
      intros; rename_i hv₀ hv₁ hge _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₀ h₁ ⊢
      exact .shrBorrow rfl rfl (hΓ.lft.1 hge) (ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case sMutLoan =>
      intros; rename_i hv₀ hv₁ hle _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₀ h₁ ⊢
      exact .mutLoan rfl rfl (hΓ.lft.1 hle) (ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case sShrLoan =>
      intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₀ h₁ ⊢
      exact .shrLoan rfl rfl (ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case sBox =>
      intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      exact .box rfl rfl (ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case sTuple =>
      intros; rename_i hv₀ hv₁ hlen _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
  case sBot =>
      intros; rename_i hv₀ hv₁ hcp T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl]
      exact .bot rfl rfl (Compat.substDecl hD hΓ.len hΓ.args hcp (by wf_sub) (by wf_sub))
  case sMutLoanDeadLeft =>
      intros; rename_i hv₀ hv₁ hdead _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₀ ⊢
      exact .mutLoanDeadLeft rfl rfl (hΓ.lft.2 hdead) (ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case sShrLoanLeft =>
      intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₀ ⊢
      exact .shrLoanLeft rfl rfl (ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case sMutLoanRight =>
      intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₁ ⊢
      exact .mutLoanRight rfl rfl (ih T_d αs ρs _ G (hΓ.kill _) (by wf_sub) (by wf_sub))
  case sShrLoanRight =>
      intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, Value.ArityOk] at h₁ ⊢
      exact .shrLoanRight rfl rfl (ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case sAdt =>
      intros; rename_i hv₀ hv₁ hd hlenα hcomp hlenτ _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
      obtain ⟨_, _, _, h₀⟩ := h₀
      obtain ⟨_, _, _, h₁⟩ := h₁
      refine .adt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun i hi => ?_)
        (fun j hj => ?_) (fun _ _ hne => absurd rfl hne)
      · simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact LftComp.substDecl hΓ.lft (hcomp i hi)
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact ih j hj T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
  case sCons =>
      intros; rename_i hv₀ hv₁ hlenτ hcompat hlenυ _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      obtain ⟨T_d₀, hd₀, hlen₀, hτ₀, hυ₀⟩ := h₀
      obtain ⟨T_d₁, hd₁, hlen₁, hτ₁, hυ₁⟩ := h₁
      refine .cons rfl rfl (by simpa using hlenτ) ?_
        (by simpa using hlenυ) (fun k hk => ?_)
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.substDecl hD hΓ.len hΓ.args (hcompat j hj) (by wf_sub) (by wf_sub)
      · simp only [List.length_map] at hk
        simp only [List.getElem_map]
        exact ih k hk T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
  case sConsAdt =>
      intros; rename_i τf hv₀ hv₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
      obtain ⟨T_d₀, hd₀, hlen₀, hτ₀, hυ₀⟩ := h₀
      obtain ⟨T_d₁, hd₁, hlen₁, hτ₁⟩ := h₁
      obtain rfl := hd₁.unique hd
      have harity : Values.ArityOk D τf := by
        rw [← hτf]; exact TypeDecl.fieldTypes_arityOk hD hd hτ₁
      have hwτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ_d := by
        subst hτf; exact TypeDecl.fieldTypes_wellFormed hD hd hw₁
      have hsub := le_of_eq hlen₁
      refine .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
        ?_ hn rfl ?_ ?_
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.substDecl hD hΓ.len hΓ.args (hcompat j hj) (by wf_sub) (by wf_sub)
      · rw [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf]
        simpa using hlenυ
      · intro k hk
        simp only [List.length_map] at hk
        simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf, List.getElem_map]
        exact ih k hk T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
  case sAdtStruct =>
      intros; rename_i τf hv₀ hv₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
      obtain ⟨T_d₀, hd₀, hlen₀, hτ₀⟩ := h₀
      obtain ⟨T_d₁, hd₁, hlen₁, hτ₁, hυ₁⟩ := h₁
      obtain rfl := hd₀.unique hd
      have harity : Values.ArityOk D τf := by
        rw [← hτf]; exact TypeDecl.fieldTypes_arityOk hD hd hτ₀
      have hwτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ_d := by
        subst hτf; exact TypeDecl.fieldTypes_wellFormed hD hd hw₀
      have hsub := le_of_eq hlen₀
      refine .adtStruct rfl rfl hd (by simpa using hlenα) hone
        (by simpa using hlenτ) ?_ rfl ?_ ?_
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.substDecl hD hΓ.len hΓ.args (hcompat j hj) (by wf_sub) (by wf_sub)
      · rw [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf]
        simpa using hlenυ
      · intro k hk
        simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf,
          List.length_map] at hk
        simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf, List.getElem_map]
        exact ih k hk T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)
  case sCovariant =>
      intros; rename_i _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      exact .covariant (ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case sContravariant =>
      intros; rename_i _ ih T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      exact .contravariant (ih T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case sInvariant =>
      intros; rename_i _ _ ih₀ ih₁ T_d αs ρs Γ G hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      exact .invariant (ih₀ T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub)) (ih₁ T_d αs ρs Γ G hΓ (by wf_sub) (by wf_sub))
  case sFnPtr =>
      intro Γ_d₀ Γ₁ v₀ v₁ n C C' τs τs' τ τ' βs he₀ he₁ hlen hfr hC' hΓ' hC hsat hargs hret
        _ _ T_d αs ρs Γ G hΓ h₀ h₁
      have hbc := SharedSubtype.substDecl hD
        (SharedSubtype.fnPtr (Γ := Γ_d₀) he₀ he₁ hlen hfr hC' hΓ' hC hsat hargs hret)
        (Γ.toLftCtx.killSet G) hΓ.toK h₀ h₁
      subst he₀ he₁
      simp only [Value.substDecl] at hbc ⊢
      exact .fnPtr rfl rfl rfl hbc

/-- **Mixed instantiation of a declaration-level forgettability**, at the empty index. -/
theorem ForgettableMixed.substDecl_empty {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Δ_d : TyVarCtx}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {ρs : List Value} (hD : D.WellFormed)
    {Γ_d : LftCtx} {inside : Bool} {v : Value} (h : Forgettable D Δ_d Γ_d ∅ inside v)
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} (hΓ : SubstOkM D Δ Δ_d T_d αs ρs Γ_d Γ G)
    (hw : v.WellFormed D Δ_d) :
    ForgettableMixed D Δ Γ G .circ ∅ inside (v.substDecl T_d (αs.map LftVar.ofOpt) ρs) := by
  have hf := (substDeclMixedBlock (Δ := Δ) hD).2.2 h T_d αs ρs Γ G hΓ hw
  rwa [Finset.image_empty] at hf

end BorrowCheck.BC

end
