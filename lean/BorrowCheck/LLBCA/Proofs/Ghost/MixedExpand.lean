/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedExpand — the mixed judgements `⊢_G` under conditional
  simplification (`Value.expandFn`, `Eval-Switch-Symbolic`).

  The mixed analogue of BC's `subtypeBlock_expand` (`BC/Proofs/ExpandSubtyping.lean`), by a
  direct induction on the mixed derivation between well-formed closed types (the `Trans`
  intermediate is well formed and closed through `toKill`). Function-pointer leaves are BC's
  judgements in `kill(Γ, G)`, simplified by BC's `expandRec`; forgettability premises are
  BC's, simplified by `Forgettable.expandRec`. The cases are BC's.
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedForget
public import BorrowCheck.LLBCA.Proofs.Ghost.ProtectedExpand
public import BorrowCheck.LLBCA.Proofs.ReinstDead
public import BorrowCheck.Tactics.PolarityCirc
public import BorrowCheck.BC.Proofs.ExpandSubtyping
public import BorrowCheck.LLBCA.Pin
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedPolarity
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedMonoPos
public import BorrowCheck.BC.Proofs.SigWellFormed
public import BorrowCheck.BC.Proofs.LayoutSubstDecl
public import BorrowCheck.BC.Proofs.LayoutEquivalentCapabilities

@[expose] public section

namespace BorrowCheck.BC

open BorrowCheck.LLBCA (SharedSubtypeMixed SharedSubtypeMixedV SubtypeMixed SubtypeMixedV)

/-- Unfold the recursive well-formedness of a value at its head constructor. -/
local macro "unfold_wfr" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [Value.WellFormedL.tuple_iff, Value.WellFormedL.mutBorrow_iff,
    Value.WellFormedL.shrBorrow_iff, Value.WellFormedL.mutLoan_iff,
    Value.WellFormedL.shrLoan_iff, Value.WellFormedL.box_iff,
    Value.WellFormedL.resLoan_iff, Value.WellFormedL.resBorrow_iff,
    Value.WellFormedL.bot_iff, Value.WellFormedL.ifThenElse_iff,
    Value.WellFormedL.adt_iff, Value.WellFormedL.cons_iff] at $hs*)


open LLBCA in
/-- Layout-equivalent types have the same mixed forgettability, at every polarity: induction on
    the forgettability derivation; the give-back of a mutable borrow is bridged by the BC
    subtyping of layout-equivalent types (`SubtypeMixed.of_bc_le_any`), the fields of a
    structure by `TypeDecl.fieldTypes_layout_args`. -/
private theorem forgettableMixed_layout {D : DeclCtx} (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Α : LftSet} {inside : Bool}
    {v : Value} (hf : LLBCA.ForgettableMixed D Δ Γ G ε Α inside v) :
    ∀ {w : Value}, Value.LayoutEquivalent D v w → v.WellFormedV D Δ.toBC →
      w.WellFormedV D Δ.toBC → LLBCA.ForgettableMixed D Δ Γ G ε Α inside w := by
  refine @ForgettableMixed.rec D Δ (motive_1 := fun _ _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    (motive_3 := fun Γ G ε Α inside v _ => ∀ {w : Value}, Value.LayoutEquivalent D v w →
      v.WellFormedV D Δ.toBC → w.WellFormedV D Δ.toBC →
      LLBCA.ForgettableMixed D Δ Γ G ε Α inside w)
    ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sResBorrow
    ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate ?sResLoanDeadRight
    ?sShrLoan ?sShrLoanSubsumed ?sBox ?sBot ?sMutLoanDeadLeft ?sShrLoanDeadLeft ?sMutLoanRight
    ?sMutLoanSame ?sShrLoanRight ?sTuple ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr ?sFnPtrPos
    ?sFnPtrLink ?sFnPtrNegKill ?sFnPtrNegLocal ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse
    ?sCovariant ?sContravariant ?sInvariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple
    ?fMutLoan ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic
    ?fIfThenElse _ _ _ _ _ _ hf
  case sRefl => intros; trivial
  case sTransRule => intros; trivial
  case sLiteralValue => intros; trivial
  case sMutBorrow => intros; trivial
  case sShrBorrow => intros; trivial
  case sMutLoan => intros; trivial
  case sResBorrow => intros; trivial
  case sResBorrowActivate => intros; trivial
  case sResBorrowRight => intros; trivial
  case sResLoan => intros; trivial
  case sResLoanActivate => intros; trivial
  case sResLoanDeadRight => intros; trivial
  case sShrLoan => intros; trivial
  case sShrLoanSubsumed => intros; trivial
  case sBox => intros; trivial
  case sBot => intros; trivial
  case sMutLoanDeadLeft => intros; trivial
  case sShrLoanDeadLeft => intros; trivial
  case sMutLoanRight => intros; trivial
  case sMutLoanSame => intros; trivial
  case sShrLoanRight => intros; trivial
  case sTuple => intros; trivial
  case sAdt => intros; trivial
  case sCons => intros; trivial
  case sConsAdt => intros; trivial
  case sAdtStruct => intros; trivial
  case sFnPtr => intros; trivial
  case sFnPtrPos => intros; trivial
  case sFnPtrLink => intros; trivial
  case sFnPtrNegKill => intros; trivial
  case sFnPtrNegLocal => intros; trivial
  case sSymbolicElim => intros; trivial
  case sSymbolicSubtype => intros; trivial
  case sIfThenElse => intros; trivial
  case sCovariant => intros; trivial
  case sContravariant => intros; trivial
  case sInvariant => intros; trivial
  case fVar =>
    intro _ _ _ _ _ v name he hΔ w hl _ _
    subst he
    cases hl with
    | refl e => subst e; exact .var rfl hΔ
    | _ => simp only [reduceCtorEq] at *
  case fBox =>
    intro _ _ _ _ _ v τ he hτ ih w hl hv hw
    subst he
    cases hl with
    | refl e => subst e; exact .box rfl hτ
    | box e₁ e₂ hab =>
      cases e₁
      subst e₂
      simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn,
        Value.WellFormedL.box_iff] at hv hw
      exact .box rfl (ih hab hv hw)
    | _ => simp only [reduceCtorEq] at *
  case fLit =>
    intro _ _ _ _ _ v τ_lit he w hl _ _
    subst he
    cases hl with
    | refl e => subst e; exact .lit rfl
    | _ => simp only [reduceCtorEq] at *
  case fShrBorrow =>
    intro _ _ _ _ _ v β τ he w hl _ _
    subst he
    cases hl with
    | refl e => subst e; exact .shrBorrow rfl
    | shrBorrow e₁ e₂ _ => cases e₁; subst e₂; exact .shrBorrow rfl
    | _ => simp only [reduceCtorEq] at *
  case fBot =>
    intro _ _ _ _ _ v τ he w hl _ _
    subst he
    cases hl with
    | refl e => subst e; exact .bot rfl
    | bot e₁ e₂ _ => cases e₁; subst e₂; exact .bot rfl
    | _ => simp only [reduceCtorEq] at *
  case fFnPtr =>
    intro _ _ _ _ _ v n C τs τ he w hl _ _
    subst he
    cases hl with
    | refl e => subst e; exact .fnPtr rfl
    | fnPtr e₁ e₂ _ _ _ => cases e₁; subst e₂; exact .fnPtr rfl
    | _ => simp only [reduceCtorEq] at *
  case fTuple =>
    intro _ _ _ _ _ v τs he hall ih w hl hv hw
    subst he
    cases hl with
    | refl e => subst e; exact .tuple rfl hall
    | tuple e₁ e₂ hlen hab =>
      cases e₁
      subst e₂
      simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn, Values.LC_iff,
        Value.WellFormedL.tuple_iff] at hv hw
      exact .tuple rfl fun i hi =>
        ih i (hlen ▸ hi) (hab i (hlen ▸ hi))
          ⟨hv.1 _ (List.getElem_mem _), hv.2 _ (List.getElem_mem _)⟩
          ⟨hw.1 _ (List.getElem_mem hi), hw.2 _ (List.getElem_mem hi)⟩
    | _ => simp only [reduceCtorEq] at *
  case fMutLoan =>
    intro _ _ _ _ _ v β τ he hτ hβ ih w hl hv hw
    subst he
    cases hl with
    | refl e => subst e; exact .mutLoan rfl hτ hβ
    | mutLoan e₁ e₂ hab =>
      cases e₁
      subst e₂
      simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn,
        Value.WellFormedL.mutLoan_iff] at hv hw
      exact .mutLoan rfl (ih hab ⟨hv.1.2, hv.2⟩ ⟨hw.1.2, hw.2⟩) hβ
    | _ => simp only [reduceCtorEq] at *
  case fShrLoan =>
    intro _ _ _ _ _ v β τ he hτ hβ ih w hl hv hw
    subst he
    cases hl with
    | refl e => subst e; exact .shrLoan rfl hτ hβ
    | shrLoan e₁ e₂ hab =>
      cases e₁
      subst e₂
      simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn,
        Value.WellFormedL.shrLoan_iff] at hv hw
      exact .shrLoan rfl (ih hab ⟨hv.1.2, hv.2⟩ ⟨hw.1.2, hw.2⟩) hβ
    | _ => simp only [reduceCtorEq] at *
  case fMutBorrow =>
    intro Γ G ε _ _ v β τ_p τ_c he hsub hτc _ ih w hl hv hw
    subst he
    cases hl with
    | refl e => subst e; exact .mutBorrow rfl hsub hτc
    | mutBorrow e₁ e₂ hp hc =>
      cases e₁
      subst e₂
      simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn,
        Value.WellFormedL.mutBorrow_iff] at hv hw
      have hcc := hc.subtypeRecV hD Δ.toBC (Γ.kill β).toLftCtx ∅ hv.1.2.2 hw.1.2.2 hv.2.2.2
        hw.2.2.2
      have hpp := hp.subtypeRecV hD Δ.toBC (Γ.kill β).toLftCtx ∅ hv.1.2.1 hw.1.2.1 hv.2.2.1
        hw.2.2.1
      have hc' : SubtypeMixed D Δ (Γ.kill β) G ε ∅ _ _ :=
        SubtypeMixed.of_bc_le_any hcc.2 (BC.Ctx.Le.refl _)
      have hp' : SubtypeMixed D Δ (Γ.kill β) G ε ∅ _ _ :=
        SubtypeMixed.of_bc_le_any hpp.1 (BC.Ctx.Le.refl _)
      exact .mutBorrow rfl (.transRule (.transRule hc' hsub) hp')
        (ih hc ⟨hv.1.2.2, hv.2.2.2⟩ ⟨hw.1.2.2, hw.2.2.2⟩)
    | _ => simp only [reduceCtorEq] at *
  case fResBorrow =>
    intro _ _ _ _ _ v α β τ_p τ_f he hmb ih w hl hv hw
    subst he
    cases hl with
    | refl e => subst e; exact .resBorrow rfl hmb
    | resBorrow e₁ e₂ hp hf =>
      cases e₁
      subst e₂
      simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn,
        Value.WellFormedL.resBorrow_iff] at hv hw
      exact .resBorrow rfl (ih (.mutBorrow rfl rfl hf hp)
        ⟨⟨hv.1.2.2.1, hv.1.2.2.2, hv.1.2.1⟩,
          Value.WellFormedL.mutBorrow_iff.mpr ⟨hv.2.1.symm, hv.2.2.2, hv.2.2.1⟩⟩
        ⟨⟨hw.1.2.2.1, hw.1.2.2.2, hw.1.2.1⟩,
          Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.2.1.symm, hw.2.2.2, hw.2.2.1⟩⟩)
    | _ => simp only [reduceCtorEq] at *
  case fResLoan =>
    intro _ _ _ _ _ v α β τ_p τ_c τ_f he hmb hml ihb ihl w hl hv hw
    subst he
    cases hl with
    | refl e => subst e; exact .resLoan rfl hmb hml
    | resLoan e₁ e₂ hp hc hf =>
      cases e₁
      subst e₂
      simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn,
        Value.WellFormedL.resLoan_iff] at hv hw
      exact .resLoan rfl
        (ihb (.mutBorrow rfl rfl hp hc)
          ⟨⟨hv.1.1, hv.1.2.1, hv.1.2.2.1⟩,
            Value.WellFormedL.mutBorrow_iff.mpr ⟨hv.2.1, hv.2.2.2.1, hv.2.2.2.2.1⟩⟩
          ⟨⟨hw.1.1, hw.1.2.1, hw.1.2.2.1⟩,
            Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.2.1, hw.2.2.2.1, hw.2.2.2.2.1⟩⟩)
        (ihl (.mutLoan rfl rfl hf)
          ⟨⟨hv.1.2.2.2.1, hv.1.2.2.2.2⟩, Value.WellFormedL.mutLoan_iff.mpr hv.2.2.2.2.2⟩
          ⟨⟨hw.1.2.2.2.1, hw.1.2.2.2.2⟩, Value.WellFormedL.mutLoan_iff.mpr hw.2.2.2.2.2⟩)
    | _ => simp only [reduceCtorEq] at *
  case fAdt =>
    intro _ _ _ _ _ v T T_d αs τs he hd hlenα hlenτ hlft hall hbc ih w hl hv hw
    subst he
    cases hl with
    | refl e => subst e; exact .adt rfl hd hlenα hlenτ hlft hall hbc
    | adt e₁ e₂ _ hlen hab =>
      cases e₁
      subst e₂
      simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn, Values.LC_iff,
        Value.WellFormedL.adt_iff] at hv hw
      exact .adt rfl hd hlenα (hlenτ.trans hlen) hlft (fun j hj hfg =>
        ih j (hlen ▸ hj) hfg (hab j (hlen ▸ hj))
          ⟨hv.1.2 _ (List.getElem_mem _), hv.2.2 _ (List.getElem_mem _)⟩
          ⟨hw.1.2 _ (List.getElem_mem hj), hw.2.2 _ (List.getElem_mem hj)⟩)
        (fun j hj hne hfg hg => (hab j (hlen ▸ hj)).forgettableV hD
          ⟨hv.1.2 _ (List.getElem_mem _), hv.2.2 _ (List.getElem_mem _)⟩
          (hw.2.2 _ (List.getElem_mem hj)) (hbc j (hlen ▸ hj) hne hfg hg))
    | _ => simp only [reduceCtorEq] at *
  case fCons =>
    intro _ _ _ _ _ v T T_d n τs υs he hd hlenτ hn hlenυ hall ih w hl hv hw
    subst he
    cases hl with
    | refl e => subst e; exact .cons rfl hd hlenτ hn hlenυ hall
    | cons e₁ e₂ hlenτ' _ hlen hab =>
      cases e₁
      subst e₂
      simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn, Values.LC_iff,
        Value.WellFormedL.cons_iff] at hv hw
      exact .cons rfl hd (hlenτ.trans hlenτ') hn (hlen.symm.trans hlenυ) fun k hk =>
        ih k (hlen ▸ hk) (hab k (hlen ▸ hk))
          ⟨hv.1.2 _ (List.getElem_mem _), hv.2.2.2 _ (List.getElem_mem _)⟩
          ⟨hw.1.2 _ (List.getElem_mem hk), hw.2.2.2 _ (List.getElem_mem hk)⟩
    | _ => simp only [reduceCtorEq] at *
  case fStruct =>
    intro _ _ _ _ _ v T T_d αs τs τf he hd hlenα hlenτ h1 hfield hall ih w hl hv hw
    subst he hfield
    cases hl with
    | refl e => subst e; exact .struct rfl hd hlenα hlenτ h1 rfl hall
    | adt e₁ e₂ _ hlen hab =>
      cases e₁
      subst e₂
      simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn] at hv hw
      have hcv := hv.1.2
      have hcw := hw.1.2
      have hwv := (Value.WellFormedL.adt_iff.mp hv.2).2
      have hww := (Value.WellFormedL.adt_iff.mp hw.2).2
      have h0 : 0 < T_d.constructors.length := by omega
      refine .struct rfl hd hlenα (hlenτ.trans hlen) h1 rfl fun k hk => ?_
      have hk' : k < (T_d.fieldTypes 0 αs τs).length := by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hk
      exact ih k hk'
        (TypeDecl.fieldTypes_layout_args hD hd h0 hlenτ hlen
          (fun u hu => ⟨Values.LC_iff.mp hcv u hu, hwv u hu⟩) hww hab k hk')
        ⟨TypeDecl.fieldTypes_getElem_closed hD hd hcv k hk',
          TypeDecl.fieldTypes_wellFormedL hD hd hv.2 k hk' hcv⟩
        ⟨TypeDecl.fieldTypes_getElem_closed hD hd hcw k hk,
          TypeDecl.fieldTypes_wellFormedL hD hd hw.2 k hk hcw⟩
    | _ => simp only [reduceCtorEq] at *
  case fSymbolic =>
    intro _ _ _ _ _ v s τ_lit he w hl _ _
    subst he
    cases hl with
    | refl e => subst e; exact .symbolic rfl
    | _ => simp only [reduceCtorEq] at *
  case fIfThenElse =>
    intro _ _ _ _ _ v τ₀ τ₁ s he h₀ h₁ ih₀ ih₁ w hl hv hw
    subst he
    cases hl with
    | refl e => subst e; exact .ifThenElse rfl h₀ h₁
    | ifThenElse e₁ e₂ ha hb =>
      cases e₁
      subst e₂
      simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn,
        Value.WellFormedL.ifThenElse_iff] at hv hw
      exact .ifThenElse rfl (ih₀ ha ⟨hv.1.1, hv.2.2.1⟩ ⟨hw.1.1, hw.2.2.1⟩)
        (ih₁ hb ⟨hv.1.2, hv.2.2.2⟩ ⟨hw.1.2, hw.2.2.2⟩)
    | _ => simp only [reduceCtorEq] at *

/-- Layout-equivalent types have the same mixed forgettability (`forgettableMixed_layout`). -/
theorem _root_.BorrowCheck.BC.Value.LayoutEquivalent.forgettableMixed {D : DeclCtx}
    {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {Α : LftSet} {inside : Bool} {v w : Value} (hD : D.WellFormed)
    (h : Value.LayoutEquivalent D v w)
    (hv : v.WellFormed D Δ.toBC) (hw : w.WellFormedL D Δ.toBC) (hcw : w.Closed)
    (hf : LLBCA.ForgettableMixed D Δ Γ G ε Α inside v) :
    LLBCA.ForgettableMixed D Δ Γ G ε Α inside w :=
  forgettableMixed_layout hD hf h hv.toV ⟨hcw, hw⟩

/-- The mixed `TypeDecl.fieldTypes_expand_forgettable`. -/
theorem _root_.BorrowCheck.BC.TypeDecl.fieldTypes_expand_forgettableMixed
    {D : DeclCtx} {T : String} {T_d : TypeDecl} {Δ : LLBCA.TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Α : LftSet} {inside : Bool}
    {αs : List (Option Lifetime)} {τs : List Value} {n : Nat}
    (gs : SymbolId) (gb : Bool)
    (hok : SubstWfOk D T_d Δ.toBC τs (τs.map (Value.expandFn gs gb)))
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (hw : ((T_d.fieldTypes n αs τs)[k].expandFn gs gb).WellFormed D Δ.toBC)
    (hf : LLBCA.ForgettableMixed D Δ Γ G ε Α inside
      ((T_d.fieldTypes n αs τs)[k].expandFn gs gb)) :
    LLBCA.ForgettableMixed D Δ Γ G ε Α inside
      ((T_d.fieldTypes n αs (τs.map (Value.expandFn gs gb)))[k]'(by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  have hk' : k < (T_d.ctor n).fields.length := by
    simpa only [TypeDecl.fieldTypes, List.length_map] using hk
  have hfield := (hok.decls.1 T T_d hd).2.1 _ hctor k hk'
  have hw' := Value.WellFormedL.substDecl hok.decls _ αs _ hok.len' hok.args'
    hfield.toL hok.closed' hfield.closed
  exact (TypeDecl.fieldTypes_expand_layoutEquivalent gs gb hok hd hn k hk).forgettableMixed
    hok.decls hw (by simpa only [TypeDecl.fieldTypes, List.getElem_map] using hw')
    (TypeDecl.fieldTypes_getElem_closed hok.decls hd hok.closedArgs' k _) hf

/-- `protected` (RC-5) is preserved by `expand`: the output occurrences of `expand(τ)` are
    output occurrences of `τ` (`PosOccurrence-IfThenElse` reads both branches), up to the
    re-choice of the opened binders (`Protected.expandFn`, `ProtectedExpand.lean`). -/
theorem _root_.BorrowCheck.LLBCA.Protected.of_expandFn {D : DeclCtx} {Γ_b Γ : LLBCA.LftCtx}
    {G : Finset Lifetime} (s : SymbolId) (b : Bool) (τ : Value)
    (h : LLBCA.Protected Γ_b G D Γ τ) : LLBCA.Protected Γ_b G D Γ (τ.expandFn s b) :=
  LLBCA.Protected.expandFn s b τ h

/-- **Simplification adds no output lifetime**: `lifetimes⁺(expand(s, b, τ)) ⊆ lifetimes⁺(τ)`,
    at every variance (`PosLifetime-IfThenElse` for a resolved condition). -/
theorem _root_.BorrowCheck.LLBCA.PosLifetime.of_expandFn {D : DeclCtx} (s : SymbolId) (b : Bool)
    {α : Lifetime} (τ : Value) :
    ∀ {variance : Variance}, LLBCA.PosLifetime D variance (τ.expandFn s b) α →
      LLBCA.PosLifetime D variance τ α := by
  induction τ using Value.induct with
  | lit l =>
      intro variance h
      simp only [Value.expandFn] at h
      obtain (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) := h
  | var a =>
      intro variance h
      simp only [Value.expandFn] at h
      obtain (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) := h
  | symbolic s' l =>
      intro variance h
      simp only [Value.expandFn] at h
      obtain (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) := h
  | bot τ₀ _ =>
      intro variance h
      simp only [Value.expandFn] at h
      obtain (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) := h
  | mutLoan κ τ₀ _ =>
      intro variance h
      simp only [Value.expandFn] at h
      obtain (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) := h
  | shrLoan κ τ₀ _ =>
      intro variance h
      simp only [Value.expandFn] at h
      obtain (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) := h
  | resLoan κ τ_p τ_c β τ_f _ _ _ =>
      intro variance h
      simp only [Value.expandFn] at h
      obtain (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) := h
  | resBorrow κ τ_p β τ_f _ _ =>
      intro variance h
      simp only [Value.expandFn] at h
      obtain (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) := h
  | cons T n τs υs _ ihυ =>
      intro variance h
      simp only [Value.expandFn] at h
      obtain (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, k, hk, hp⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) := h
      have hk' : k < υs.length := by simpa only [List.length_map] using hk
      exact .cons rfl k hk'
        (ihυ _ (List.getElem_mem hk') (by simpa only [List.getElem_map] using hp))
  | shrBorrow κ τ₀ ih =>
      intro variance h
      simp only [Value.expandFn] at h
      obtain (⟨⟨⟩, hv⟩ | ⟨⟨⟩, hp⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) := h
      · exact .shrBorrowLft rfl hv
      · exact .shrBorrow rfl (ih hp)
  | mutBorrow κ τ_p τ_c ihp ihc =>
      intro variance h
      simp only [Value.expandFn] at h
      obtain (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, hv⟩ | ⟨⟨⟩, hp⟩ | ⟨⟨⟩, hp⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) := h
      · exact .mutBorrowLft rfl hv
      · exact .mutBorrowPromise rfl (ihp hp)
      · exact .mutBorrowCurrent rfl (ihc hp)
  | box τ₀ ih =>
      intro variance h
      simp only [Value.expandFn] at h
      obtain (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, hp⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) := h
      exact .box rfl (ih hp)
  | tuple τs ih =>
      intro variance h
      simp only [Value.expandFn] at h
      obtain (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, i, hi, hp⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) := h
      have hi' : i < τs.length := by simpa only [List.length_map] using hi
      exact .tuple rfl i hi' (ih _ (List.getElem_mem hi') (by simpa only [List.getElem_map] using hp))
  | adt T κs τs ih =>
      intro variance h
      simp only [Value.expandFn] at h
      obtain (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, i, hi, hd, hκ, hv⟩ | ⟨⟨⟩, j, hj, hd, hp⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) := h
      · exact .adtLft rfl i hi hd hκ hv
      · have hj' : j < τs.length := by simpa only [List.length_map] using hj
        exact .adtArg rfl j hj' hd
          (ih _ (List.getElem_mem hj') (by simpa only [List.getElem_map] using hp))
  | fnPtr n C τs τ_o ihs ih =>
      intro variance h
      simp only [Value.expandFn] at h
      obtain (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, k, hk, hp⟩ | ⟨⟨⟩, hp⟩ | ⟨⟨⟩⟩) := h
      · have hk' : k < τs.length := by simpa only [List.length_map] using hk
        exact .fnPtrParam rfl k hk'
          (ihs _ (List.getElem_mem hk') (by simpa only [List.getElem_map] using hp))
      · exact .fnPtrOut rfl (ih hp)
  | ifThenElse s' τ₀ τ₁ ih₀ ih₁ =>
      intro variance h
      by_cases hs : s = s'
      · subst hs
        cases b with
        | true =>
            simp only [Value.expandFn, ↓reduceIte] at h
            exact .ifThenElse rfl (Or.inl rfl) (ih₀ h)
        | false =>
            simp only [Value.expandFn, ↓reduceIte, Bool.false_eq_true] at h
            exact .ifThenElse rfl (Or.inr rfl) (ih₁ h)
      · simp only [Value.expandFn, hs, ↓reduceIte] at h
        obtain (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, hor, hp⟩) := h
        rcases hor with rfl | rfl
        · exact .ifThenElse rfl (Or.inl rfl) (ih₀ hp)
        · exact .ifThenElse rfl (Or.inr rfl) (ih₁ hp)

section ExpandTransport

variable {D : DeclCtx} {gs : SymbolId} {gb : Bool}
  (hD : D.WellFormed)
  (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
    τ.WellFormedL D Δ → τ.LCv [] → Compat D τ (τ.expandFn gs gb))

include hD hρ

private theorem namespace_wellFormedL {Δ : TyVarCtx} {τ : Value}
    (hw : τ.WellFormedL D Δ) (hc : τ.Closed) : (τ.expandFn gs gb).WellFormedL D Δ :=
  (Compat.wellFormedL_iff hD (hρ hw (Value.ClosedIn.toLCv hc)) hc).mp hw

private theorem namespace_wellFormed {Δ : TyVarCtx} {τ : Value}
    (hw : τ.WellFormed D Δ) : (τ.expandFn gs gb).WellFormed D Δ :=
  (namespace_wellFormedL hD hρ hw.toL hw.closed).toWF
    (Value.ClosedIn.expandFn gs gb hw.closed)

omit hD in
private theorem namespace_compat {Δ : TyVarCtx} {v w : Value}
    (hv : v.WellFormedL D Δ) (hw : w.WellFormedL D Δ) (hlv : v.LCv []) (hlw : w.LCv [])
    (hc : Compat D v w) : Compat D (v.expandFn gs gb) (w.expandFn gs gb) :=
  (hρ hv hlv).symm.trans (hc.trans (hρ hw hlw))

private theorem namespace_substWfOk {Δ : TyVarCtx} {T_d : TypeDecl}
    {τs : List Value} (hlen : T_d.typeVars.length = τs.length)
    (hw : ∀ τ ∈ τs, τ.WellFormedL D Δ) (hc : ∀ τ ∈ τs, τ.Closed) :
    SubstWfOk D T_d Δ τs (τs.map (Value.expandFn gs gb)) := by
  refine ⟨hD, hlen, by simpa using hlen, hw, ?_, ?_, hc, ?_⟩
  · intro τ hτ
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
    exact namespace_wellFormedL hD hρ (hw v hv) (hc v hv)
  · rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    exact (hρ (hw v hv) (Value.ClosedIn.toLCv (hc v hv))).toShape
  · intro τ hτ
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
    exact Value.ClosedIn.expandFn gs gb (hc v hv)

private theorem namespace_field_subtypes {Δ : TyVarCtx} {T : String}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d) (hlc : (Value.adt T (αs.map LftVar.ofOpt) τs).ClosedIn [])
    (hwr : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    {n : Nat} (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (Γ : LftCtx) (Α : LftSet) :
    let v := (T_d.fieldTypes n αs τs)[k].expandFn gs gb
    let w := (T_d.fieldTypes n αs (τs.map (Value.expandFn gs gb)))[k]'(by
      simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
    Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v := by
  have hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ := hwr.toWF hlc
  obtain ⟨⟨U_d, hu, hlenα, hlenτ⟩, hargs, -⟩ := Value.WellFormed.adt_iff.mp hw
  have heq := hd.unique hu
  subst U_d
  have hok := namespace_substWfOk hD hρ hlenτ (fun v hv => (hargs v hv).toL)
    (fun v hv => (hargs v hv).closed)
  have hfield := TypeDecl.fieldTypes_wellFormed hD hd hw k hk
  have hw' : (Value.adt T (αs.map LftVar.ofOpt) (τs.map (Value.expandFn gs gb))).WellFormedL D Δ :=
    Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, hlenα, hok.len'⟩, hok.args'⟩
  have hfield' := TypeDecl.fieldTypes_wellFormedL hD hd hw' k
    (by simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
  have hv := namespace_wellFormed hD hρ hfield
  exact (TypeDecl.fieldTypes_expand_layoutEquivalent gs gb hok hd hn k hk).subtypeRec
    hD Δ Γ Α hv.closed (TypeDecl.fieldTypes_getElem_closed hD hd hok.closedArgs' k _) hv.toL
    hfield'




private theorem sharedMixed_expand {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx}
    {G : Finset Lifetime} {ε : LLBCA.Polarity} {v w : Value} (h : SharedSubtypeMixed D Δ Γ G ε v w) :
    v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC → v.ClosedIn [] → w.ClosedIn [] →
    SharedSubtypeMixed D Δ Γ G ε (v.expandFn gs gb) (w.expandFn gs gb) := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε v w _ => v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC →
      v.ClosedIn [] → w.ClosedIn [] → SharedSubtypeMixed D Δ Γ G ε (v.expandFn gs gb) (w.expandFn gs gb))
    (motive_2 := fun Γ G ε p v w _ => v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC →
      v.ClosedIn [] → w.ClosedIn [] →
      SharedSubtypeMixedV D Δ Γ G ε p (v.expandFn gs gb) (w.expandFn gs gb))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h
  case transRule =>
    pn_circ_intros; rename_i Γ G ε u v w h₀ h₁ ih₀ ih₁ hu hw hcu hcw
    have hcv := (h₀.pkill.closed_iff hD).mp hcu
    have hv := (h₀.pkill.wellFormedL_iff hD hcu).mp hu
    exact .transRule (ih₀ hu hv hcu hcv) (ih₁ hv hw hcv hcw)
  case fnPtr =>
    pn_circ_intros; rename_i Γ G v w n C C' τs τs' τ τ' he₀ he₁ hfn hw hw' hc hc'
    subst he₀ he₁
    have hK := hfn.expandRec hD gs gb hw hc
    simp only [Value.expandFn] at hK ⊢
    exact .fnPtr rfl rfl rfl hK
  case refl =>
    pn_circ_intros; rename_i Γ G ε v w he hw hw' hc hc'
    subst he
    exact .refl rfl
  case literalValue =>
    pn_circ_intros; rename_i Γ G ε v w lit he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      simp only [Literal.Val.toType, Value.expandFn]
      exact .literalValue rfl rfl
    | u32 n =>
      simp only [Literal.Val.toType, Value.expandFn]
      exact .literalValue rfl rfl
    | i32 n =>
      simp only [Literal.Val.toType, Value.expandFn]
      exact .literalValue rfl rfl
  case mutBorrow =>
    pn_circ_intros; rename_i Γ G ε v w α β p p' c c' he₀ he₁ hl _ _ ihp ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .mutBorrow rfl rfl hl (ihp hw'.2.1 hw.2.1 hc'.2.1 hc.2.1)
      (ih hw.2.2 hw'.2.2 hc.2.2 hc'.2.2)
  case shrBorrow =>
    pn_circ_intros; rename_i Γ G ε v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .shrBorrow rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case mutLoan =>
    pn_circ_intros; rename_i Γ G ε v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .mutLoan rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case shrLoan =>
    pn_circ_intros; rename_i Γ G ε v w α β τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .shrLoan rfl rfl (ih hw hw' hc.2 hc'.2)
  case resBorrow =>
    pn_circ_intros; rename_i Γ G ε v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ _ _ ih ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .resBorrow rfl rfl hl₀ hl₁ (ih hw.2.1 hw'.2.1 hc.2.1 hc'.2.1)
      (ihf hw'.2.2 hw.2.2 hc'.2.2.2 hc.2.2.2)
  case resBorrowActivate =>
    pn_circ_intros; rename_i Γ G ε v w α β p f he₀ he₁ hd hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .resBorrowActivate rfl rfl hd
  case resBorrowRight =>
    pn_circ_intros; rename_i Γ G ε v w α β p f he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .resBorrowRight rfl rfl
  case resLoan =>
    pn_circ_intros; rename_i Γ G ε v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc₀ hf ihc ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .resLoan rfl rfl hl₀ hl₁
      (namespace_compat hρ hw.2.2.1 hw'.2.2.1 (Value.ClosedIn.toLCv hc.2.1)
        (Value.ClosedIn.toLCv hc'.2.1) hp)
      (ihc hw.2.2.2.1 hw'.2.2.2.1 hc.2.2.1 hc'.2.2.1)
      (ihf hw.2.2.2.2 hw'.2.2.2.2 hc.2.2.2.2 hc'.2.2.2.2)
  case resLoanActivate =>
    pn_circ_intros; rename_i Γ G ε v w α β p c f he₀ he₁ hd hpc hcf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .resLoanActivate rfl rfl hd
      (namespace_compat hρ hw.2.2.1 hw.2.2.2.1 (Value.ClosedIn.toLCv hc.2.1)
        (Value.ClosedIn.toLCv hc.2.2.1) hpc)
      (namespace_compat hρ hw.2.2.2.1 hw.2.2.2.2 (Value.ClosedIn.toLCv hc.2.2.1)
        (Value.ClosedIn.toLCv hc.2.2.2.2) hcf)
  case resLoanDeadRight =>
    pn_circ_intros; rename_i Γ G ε v w α β p c f he₀ he₁ hd hpc hcf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .resLoanDeadRight rfl rfl hd
      (namespace_compat hρ hw'.2.2.1 hw'.2.2.2.1 (Value.ClosedIn.toLCv hc'.2.1)
        (Value.ClosedIn.toLCv hc'.2.2.1) hpc)
      (namespace_compat hρ hw'.2.2.2.1 hw'.2.2.2.2 (Value.ClosedIn.toLCv hc'.2.2.1)
        (Value.ClosedIn.toLCv hc'.2.2.2.2) hcf)
  case box =>
    pn_circ_intros; rename_i Γ G ε v w τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .box rfl rfl (ih hw hw' hc hc')
  case tuple =>
    pn_circ_intros; rename_i Γ G ε v w vs ws he₀ he₁ hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.expandFn]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
        (hc _ (List.getElem_mem hi)) (hc' _ (List.getElem_mem (by omega)))
  case bot =>
    pn_circ_intros; rename_i Γ G ε v w τ τ_p he₀ he₁ hcp hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .bot rfl rfl ((hρ hw (Value.ClosedIn.toLCv hc)).symm.trans hcp)
  case mutLoanDeadLeft =>
    pn_circ_intros; rename_i Γ G ε v w α τ τ' he₀ he₁ hd ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .mutLoanDeadLeft rfl rfl hd (ih hw hw' hc.2 hc')
  case shrLoanLeft =>
    pn_circ_intros; rename_i Γ G ε v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .shrLoanLeft rfl rfl (ih hw hw' hc.2 hc')
  case mutLoanRight =>
    pn_circ_intros; rename_i Γ G ε v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .mutLoanRight rfl rfl (ih hw hw' hc hc'.2)
  case shrLoanRight =>
    pn_circ_intros; rename_i Γ G ε v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .shrLoanRight rfl rfl (ih hw hw' hc hc'.2)
  case adt =>
    pn_circ_intros; rename_i Γ G ε v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hlen hl ht hbc ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.expandFn]
    refine .adt rfl rfl hd hlenα (by simpa using hlen) hl ?_ ?_
    rotate_left
    · intro j hj hne hg
      simp only [List.length_map] at hj
      simp only [List.getElem_map]
      have hwj := hw.2 _ (List.getElem_mem hj)
      have hwj' := hw'.2 _ (List.getElem_mem (show j < ws.length by omega))
      have hcj := hc.2 _ (List.getElem_mem hj)
      have hcj' := hc'.2 _ (List.getElem_mem (show j < ws.length by omega))
      exact (hbc j hj hne hg).mapSrc (P := fun x => x.WellFormedL D Δ.toBC ∧ x.Closed)
        ⟨hwj, hcj⟩ ⟨hwj', hcj'⟩ (fun hx h => h.expandRec hD gs gb hx.1 hx.2)
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega)))
  case cons =>
    pn_circ_intros; rename_i Γ G ε v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.expandFn]
    refine .cons rfl rfl hlent ht (by simpa using hlenv) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2.2 _ (List.getElem_mem hi)) (hw'.2.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega)))
  case consAdt =>
    pn_circ_intros; rename_i Γ G ε v w T T_d n αs ts us vs fs he₀ he₁ hd hlenα hlent ht hn hf hlenv hv ih
      hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormedL.adt_iff.mp hw').2
    have hargsc : ∀ x ∈ us, x.LCv [] := by
      have h := hc'
      simp only [Value.ClosedIn, Values.LC_iff] at h
      exact fun x hx => Value.ClosedIn.toLCv (h.2 x hx)
    have hvals := (Value.WellFormedL.cons_iff.mp hw).2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Value.ClosedIn, Values.LC_iff] at hc
      exact hc.2
    simp only [Value.expandFn]
    refine .consAdt rfl rfl hd hlenα (by simpa using hlent) ?_ hn rfl ?_ ?_
    · intro i hi
      simp only [List.getElem_map]
      exact (ht i hi).trans (hρ (hargs _ (List.getElem_mem (by omega)))
        (hargsc _ (List.getElem_mem (by omega))))
    · simpa only [List.length_map, TypeDecl.fieldTypes] using hlenv
    · intro i hi
      simp only [List.length_map] at hi
      have hk : i < (T_d.fieldTypes n αs us).length := by omega
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd (hw'.toWF hc') i hk
      have hren := ih i hi (hvals _ (List.getElem_mem hi)) hfield.toL
        (hlcv _ (List.getElem_mem hi)) hfield.closed
      have hbridge := (namespace_field_subtypes hD hρ hd hc' hw' hn i hk Γ ∅).1
      have hshared := hbridge.toSharedRec hD (namespace_wellFormedL hD hρ hfield.toL hfield.closed)
      simpa only [List.getElem_map] using SharedSubtypeMixed.transRule hren (LLBCA.SharedSubtypeMixed.of_bc_le_any hshared (BC.Ctx.Le.refl _))
  case adtStruct =>
    pn_circ_intros; rename_i Γ G ε v w T T_d αs ts us vs fs he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih
      hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormedL.adt_iff.mp hw).2
    have hargsc : ∀ x ∈ ts, x.LCv [] := by
      have h := hc
      simp only [Value.ClosedIn, Values.LC_iff] at h
      exact fun x hx => Value.ClosedIn.toLCv (h.2 x hx)
    have hvals := (Value.WellFormedL.cons_iff.mp hw').2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Value.ClosedIn, Values.LC_iff] at hc'
      exact hc'.2
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Value.expandFn]
    refine .adtStruct rfl rfl hd hlenα hone (by simpa using hlent) ?_ rfl ?_ ?_
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hρ (hargs _ (List.getElem_mem hi)) (hargsc _ (List.getElem_mem hi))).symm.trans
        (ht i hi)
    · simpa only [List.length_map, TypeDecl.fieldTypes] using hlenv
    · intro i hi
      have hk : i < (T_d.fieldTypes 0 αs ts).length := by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hi
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd (hw.toWF hc) i hk
      have hren := ih i hk hfield.toL (hvals _ (List.getElem_mem (by omega))) hfield.closed
        (hlcv _ (List.getElem_mem (by omega)))
      have hbridge := (namespace_field_subtypes hD hρ hd hc hw hn i hk Γ ∅).2
      have hfield' := (hbridge.wellFormedL_iff hD).mpr
        (namespace_wellFormedL hD hρ hfield.toL hfield.closed)
      have hshared := hbridge.toSharedRec hD hfield'
      simpa only [List.getElem_map] using SharedSubtypeMixed.transRule (LLBCA.SharedSubtypeMixed.of_bc_le_any hshared (BC.Ctx.Le.refl _)) hren
  case fnPtrPos =>
    pn_circ_intros
    rename_i Γ Γ' Γ_b G ε v w n C C' τs τs' τ τ' βs hε he₀ he₁ hlen hfresh hcC' hΓ' hcC hsat _ _ ihs iho
      hw hw' hc hc'
    subst he₀ he₁
    have hβn : (βs.map some).length = n := by simp only [List.length_map]; exact hfresh.1
    have hwo := Value.WellFormedL.fnPtr_open hD hw hc (βs.map some) hβn
    have hwo' := Value.WellFormedL.fnPtr_open hD hw' hc' (βs.map some) hβn
    have hcl := hc
    have hcl' := hc'
    simp only [Value.ClosedIn, Values.LC_iff] at hcl hcl'
    have hopen : ∀ x : Value, (x.openBody (βs.map some)).expandFn gs gb =
        (x.expandFn gs gb).openBody (βs.map some) := fun x => by
      rw [Value.openBody, Value.openLft_expand, ← Value.openBody]
    have hfresh' : Fresh n βs (Γ.lifetimes ∪ Γ_b.lifetimes ∪ G ∪
        ((Value.fnPtr n C τs τ).expandFn gs gb).allLifetimes ∪
        ((Value.fnPtr n C' τs' τ').expandFn gs gb).allLifetimes) := by
      refine hfresh.mono (fun x hx => ?_)
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
      · exact Or.inl (Or.inl (Or.inr hx))
      · exact Or.inl (Or.inr (Value.allLifetimes_expand gs gb _ x hx))
      · exact Or.inr (Value.allLifetimes_expand gs gb _ x hx)
    simp only [Value.expandFn] at hfresh' ⊢
    refine .fnPtrPos hε rfl rfl (by simp only [List.length_map, hlen]) hfresh' hcC' hΓ' hcC hsat
      (fun k hk => ?_) ?_
    · have hk' : k < τs.length := by simpa only [List.length_map] using hk
      have hk'' : k < τs'.length := hlen ▸ hk'
      have h := ihs k hk' (hwo'.2.1 _ (List.getElem_mem hk'')) (hwo.2.1 _ (List.getElem_mem hk'))
        (Value.LC_openBody hβn (hcl'.2.1 _ (List.getElem_mem hk'')))
        (Value.LC_openBody hβn (hcl.2.1 _ (List.getElem_mem hk')))
      rw [hopen, hopen] at h
      simpa only [List.getElem_map] using h
    · have h := iho hwo.2.2 hwo'.2.2 (Value.LC_openBody hβn hcl.2.2) (Value.LC_openBody hβn hcl'.2.2)
      rw [hopen, hopen] at h
      exact h
  case fnPtrLink =>
    pn_circ_intros
    rename_i Γ G v w n C C' τs τs' τ τ' he₀ he₁ _ ih hw hw' hc hc'
    subst he₀ he₁
    have h := ih hw hw' hc hc'
    simp only [Value.expandFn] at h ⊢
    exact .fnPtrLink rfl rfl h
  case fnPtrNegKill =>
    pn_circ_intros
    rename_i Γ Γ_b G G₀ v w n C C' τs τs' τ τ' he₀ he₁ hG₀ hsub hpure hprot hw hw' hc hc'
    subst he₀ he₁
    have hK := hsub.expandRec hD gs gb hw hc
    have hprot' := LLBCA.Protected.of_expandFn gs gb _ hprot
    have hpure' := hpure.expandFn gs gb
    simp only [Value.expandFn] at hK hpure' hprot' ⊢
    exact .fnPtrNegKill rfl rfl hG₀ hK hpure' hprot'
  case fnPtrNegLocal =>
    pn_circ_intros
    rename_i Γ Γ_b G v w n C C' τs τs' τ τ' he₀ he₁ hsub hw hw' hc hc'
    subst he₀ he₁
    have hK := hsub.expandRec hD gs gb hw hc
    simp only [Value.expandFn] at hK ⊢
    exact .fnPtrNegLocal rfl rfl hK
  case symbolicElim =>
    pn_circ_intros; rename_i Γ G ε v w s l he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .symbolicElim rfl rfl
  case symbolicSubtype =>
    pn_circ_intros; rename_i Γ G ε v w s l l' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .symbolicSubtype rfl rfl ht
  case ifThenElse =>
    pn_circ_intros; rename_i Γ G ε v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false =>
          simpa only [Value.expandFn, ↓reduceIte, Bool.false_eq_true] using
            ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2
      | true => simpa only [Value.expandFn, ↓reduceIte] using ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1
    · simp only [Value.expandFn, hs, ↓reduceIte]
      exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1) (ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2)
  case covariant =>
    pn_circ_intros; rename_i Γ G ε v w ht ih hw hw' hc hc'
    exact .covariant (ih hw hw' hc hc')
  case contravariant =>
    pn_circ_intros; rename_i Γ G ε v w ht ih hw hw' hc hc'
    exact .contravariant (ih hw' hw hc' hc)
  case invariant =>
    pn_circ_intros; rename_i Γ G ε v w h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    exact .invariant (ih₀ hw hw' hc hc') (ih₁ hw' hw hc' hc)

private theorem expandBlock {Δ : LLBCA.TyVarCtx} :
    (∀ {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Α : LftSet} {v w : Value},
      SubtypeMixed D Δ Γ G ε Α v w →
      v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC → v.ClosedIn [] → w.ClosedIn [] → SubtypeMixed D Δ Γ G ε Α (v.expandFn gs gb) (w.expandFn gs gb)) ∧
    (∀ {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Α : LftSet} {inside : Bool} {v : Value},
      LLBCA.ForgettableMixed D Δ Γ G ε Α inside v →
      v.WellFormedL D Δ.toBC → v.ClosedIn [] → LLBCA.ForgettableMixed D Δ Γ G ε Α inside (v.expandFn gs gb)) := by
  refine ⟨@SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε Α v w _ =>
      v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC → v.ClosedIn [] → w.ClosedIn [] → SubtypeMixed D Δ Γ G ε Α (v.expandFn gs gb) (w.expandFn gs gb))
    (motive_2 := fun Γ G ε p v w _ =>
      v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC → v.ClosedIn [] → w.ClosedIn [] → SubtypeMixedV D Δ Γ G ε p (v.expandFn gs gb) (w.expandFn gs gb))
    (motive_3 := fun Γ G ε Α inside v _ =>
      v.WellFormedL D Δ.toBC → v.ClosedIn [] → LLBCA.ForgettableMixed D Δ Γ G ε Α inside (v.expandFn gs gb))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse,
    @LLBCA.ForgettableMixed.rec D Δ
    (motive_1 := fun Γ G ε Α v w _ =>
      v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC → v.ClosedIn [] → w.ClosedIn [] → SubtypeMixed D Δ Γ G ε Α (v.expandFn gs gb) (w.expandFn gs gb))
    (motive_2 := fun Γ G ε p v w _ =>
      v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC → v.ClosedIn [] → w.ClosedIn [] → SubtypeMixedV D Δ Γ G ε p (v.expandFn gs gb) (w.expandFn gs gb))
    (motive_3 := fun Γ G ε Α inside v _ =>
      v.WellFormedL D Δ.toBC → v.ClosedIn [] → LLBCA.ForgettableMixed D Δ Γ G ε Α inside (v.expandFn gs gb))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse⟩
  case transRule =>
    pn_circ_intros; rename_i Γ G ε Α u v w h₀ h₁ ih₀ ih₁ hu hw hcu hcw
    have hcv := (h₀.pkill.closed_iff hD).mp hcu
    have hv := (h₀.pkill.wellFormedL_iff hD hcu).mp hu
    exact .transRule (ih₀ hu hv hcu hcv) (ih₁ hv hw hcv hcw)
  case fnPtr =>
    pn_circ_intros; rename_i Γ G Α v w n C C' τs τs' τ τ' he₀ he₁ hfn hw hw' hc hc'
    subst he₀ he₁
    have hK := hfn.expandRec hD gs gb hw hc
    simp only [Value.expandFn] at hK ⊢
    exact .fnPtr rfl rfl rfl hK
  case refl =>
    pn_circ_intros; rename_i Γ G ε Α v w he hw hw' hc hc'
    subst he
    exact .refl rfl
  case literalValue =>
    pn_circ_intros; rename_i Γ G ε Α v w lit he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      simp only [Literal.Val.toType, Value.expandFn]
      exact .literalValue rfl rfl
    | u32 n =>
      simp only [Literal.Val.toType, Value.expandFn]
      exact .literalValue rfl rfl
    | i32 n =>
      simp only [Literal.Val.toType, Value.expandFn]
      exact .literalValue rfl rfl
  case mutBorrow =>
    pn_circ_intros; rename_i Γ G ε Α v w α β p p' c c' he₀ he₁ hl hp hc₀ ihp ihc hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .mutBorrow rfl rfl hl
      (ihp hw'.2.1 hw.2.1 hc'.2.1 hc.2.1) (ihc hw.2.2 hw'.2.2 hc.2.2 hc'.2.2)
  case shrBorrow =>
    pn_circ_intros; rename_i Γ G ε Α v w α β τ τ' he₀ he₁ hl ht hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .shrBorrow rfl rfl hl (sharedMixed_expand hD hρ ht hw hw' hc.2 hc'.2)
  case mutLoan =>
    pn_circ_intros; rename_i Γ G ε Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .mutLoan rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case shrLoan =>
    pn_circ_intros; rename_i Γ G ε Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .shrLoan rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case resBorrow =>
    pn_circ_intros; rename_i Γ G ε Α v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ hp hf ihp ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .resBorrow rfl rfl hl₀ hl₁
      (ihp hw.2.1 hw'.2.1 hc.2.1 hc'.2.1) (ihf hw'.2.2 hw.2.2 hc'.2.2.2 hc.2.2.2)
  case resBorrowActivate =>
    pn_circ_intros; rename_i Γ G ε Α v w α β p f he₀ he₁ hd hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .resBorrowActivate rfl rfl hd
  case resBorrowRight =>
    pn_circ_intros; rename_i Γ G ε Α v w α β p f he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .resBorrowRight rfl rfl
  case resLoan =>
    pn_circ_intros; rename_i Γ G ε Α v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc₀ hf
      ihp ihc ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .resLoan rfl rfl hl₀ hl₁
      (ihp hw'.2.2.1 hw.2.2.1 hc'.2.1 hc.2.1) (ihc hw.2.2.2.1 hw'.2.2.2.1 hc.2.2.1 hc'.2.2.1)
      (ihf hw.2.2.2.2 hw'.2.2.2.2 hc.2.2.2.2 hc'.2.2.2.2)
  case resLoanActivate =>
    pn_circ_intros; rename_i Γ G ε Α v w α β p c f he₀ he₁ hd hcf _ ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    have hf' := ihf
      (Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩)
      ⟨hc.1, hc.2.1, hc.2.2.1⟩
    simp only [Value.expandFn] at hf' ⊢
    exact .resLoanActivate rfl rfl hd
      (namespace_compat hρ hw.2.2.2.1 hw.2.2.2.2 (Value.ClosedIn.toLCv hc.2.2.1)
        (Value.ClosedIn.toLCv hc.2.2.2.2) hcf) hf'
  case resLoanDeadRight =>
    pn_circ_intros; rename_i Γ G ε Α v w α β p c f he₀ he₁ hd hpc hcf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .resLoanDeadRight rfl rfl hd
      (namespace_compat hρ hw'.2.2.1 hw'.2.2.2.1 (Value.ClosedIn.toLCv hc'.2.1)
        (Value.ClosedIn.toLCv hc'.2.2.1) hpc)
      (namespace_compat hρ hw'.2.2.2.1 hw'.2.2.2.2 (Value.ClosedIn.toLCv hc'.2.2.1)
        (Value.ClosedIn.toLCv hc'.2.2.2.2) hcf)
  case shrLoanSubsumed =>
    pn_circ_intros; rename_i Γ G ε Α v w α β τ τ' he₀ he₁ hmem hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .shrLoanSubsumed rfl rfl hmem hl (ih hw hw' hc.2 hc')
  case box =>
    pn_circ_intros; rename_i Γ G ε Α v w τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .box rfl rfl (ih hw hw' hc hc')
  case tuple =>
    pn_circ_intros; rename_i Γ G ε Α v w vs ws he₀ he₁ hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.expandFn]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
        (hc _ (List.getElem_mem hi)) (hc' _ (List.getElem_mem (by omega)))
  case bot =>
    pn_circ_intros; rename_i Γ G ε Α v w τ τ_b he₀ he₁ _ hcb ihf hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .bot rfl rfl (ihf hw hc)
      (hcb.trans (hρ hw (Value.ClosedIn.toLCv hc)))
  case mutLoanDeadLeft =>
    pn_circ_intros; rename_i Γ G ε Α v w α τ τ' he₀ he₁ hd ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .mutLoanDeadLeft rfl rfl hd (ih hw hw' hc.2 hc')
  case shrLoanDeadLeft =>
    pn_circ_intros; rename_i Γ G ε Α v w α τ τ' he₀ he₁ hd ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .shrLoanDeadLeft rfl rfl hd (ih hw hw' hc.2 hc')
  case mutLoanRight =>
    pn_circ_intros; rename_i Γ G ε Α v w α τ τ' he₀ he₁ ht _ iht ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .mutLoanRight rfl rfl (iht hw hw' hc hc'.2) (ihf hw hc)
  case mutLoanSame =>
    pn_circ_intros; rename_i Γ G ε Α v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .mutLoanSame rfl rfl (ih hw hw' hc hc'.2)
  case shrLoanRight =>
    pn_circ_intros; rename_i Γ G ε Α v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .shrLoanRight rfl rfl (ih hw hw' hc hc'.2)
  case adt =>
    pn_circ_intros; rename_i Γ G ε Α v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hlen hl ht hbc ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.expandFn]
    refine .adt rfl rfl hd hlenα (by simpa using hlen) hl ?_ ?_
    rotate_left
    · intro j hj hne hg
      simp only [List.length_map] at hj
      simp only [List.getElem_map]
      have hwj := hw.2 _ (List.getElem_mem hj)
      have hwj' := hw'.2 _ (List.getElem_mem (show j < ws.length by omega))
      have hcj := hc.2 _ (List.getElem_mem hj)
      have hcj' := hc'.2 _ (List.getElem_mem (show j < ws.length by omega))
      exact (hbc j hj hne hg).mapSrc (P := fun x => x.WellFormedL D Δ.toBC ∧ x.Closed)
        ⟨hwj, hcj⟩ ⟨hwj', hcj'⟩ (fun hx h => h.expandRec hD gs gb hx.1 hx.2)
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega)))
  case cons =>
    pn_circ_intros; rename_i Γ G ε Α v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.expandFn]
    refine .cons rfl rfl hlent ht (by simpa using hlenv) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2.2 _ (List.getElem_mem hi))
        (hw'.2.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega)))
  case consAdt =>
    pn_circ_intros; rename_i Γ G ε Α v w T T_d n αs ts us vs fs
      he₀ he₁ hd hlenα hlent ht hn hf hlenv hv ih hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormedL.adt_iff.mp hw').2
    have hargsc : ∀ x ∈ us, x.LCv [] := by
      have h := hc'
      simp only [Value.ClosedIn, Values.LC_iff] at h
      exact fun x hx => Value.ClosedIn.toLCv (h.2 x hx)
    have hvals := (Value.WellFormedL.cons_iff.mp hw).2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Value.ClosedIn, Values.LC_iff] at hc
      exact hc.2
    simp only [Value.expandFn]
    refine .consAdt rfl rfl hd hlenα (by simpa using hlent) ?_ hn rfl ?_ ?_
    · intro i hi
      simp only [List.getElem_map]
      exact (ht i hi).trans (hρ (hargs _ (List.getElem_mem (by omega)))
        (hargsc _ (List.getElem_mem (by omega))))
    · simpa only [List.length_map, TypeDecl.fieldTypes] using hlenv
    · intro i hi
      simp only [List.length_map] at hi
      have hk : i < (T_d.fieldTypes n αs us).length := by omega
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd (hw'.toWF hc') i hk
      have hren := ih i hi (hvals _ (List.getElem_mem hi)) hfield.toL
        (hlcv _ (List.getElem_mem hi)) hfield.closed
      have hbridge := (namespace_field_subtypes hD hρ hd hc' hw' hn i hk Γ Α).1
      simpa only [List.getElem_map] using SubtypeMixed.transRule hren (LLBCA.SubtypeMixed.of_bc_le_any hbridge (BC.Ctx.Le.refl _))
  case adtStruct =>
    pn_circ_intros; rename_i Γ G ε Α v w T T_d αs ts us vs fs
      he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormedL.adt_iff.mp hw).2
    have hargsc : ∀ x ∈ ts, x.LCv [] := by
      have h := hc
      simp only [Value.ClosedIn, Values.LC_iff] at h
      exact fun x hx => Value.ClosedIn.toLCv (h.2 x hx)
    have hvals := (Value.WellFormedL.cons_iff.mp hw').2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Value.ClosedIn, Values.LC_iff] at hc'
      exact hc'.2
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Value.expandFn]
    refine .adtStruct rfl rfl hd hlenα hone (by simpa using hlent) ?_ rfl ?_ ?_
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hρ (hargs _ (List.getElem_mem hi)) (hargsc _ (List.getElem_mem hi))).symm.trans
        (ht i hi)
    · simpa only [List.length_map, TypeDecl.fieldTypes] using hlenv
    · intro i hi
      have hk : i < (T_d.fieldTypes 0 αs ts).length := by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hi
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd (hw.toWF hc) i hk
      have hren := ih i hk hfield.toL (hvals _ (List.getElem_mem (by omega))) hfield.closed
        (hlcv _ (List.getElem_mem (by omega)))
      have hbridge := (namespace_field_subtypes hD hρ hd hc hw hn i hk Γ Α).2
      simpa only [List.getElem_map] using SubtypeMixed.transRule (LLBCA.SubtypeMixed.of_bc_le_any hbridge (BC.Ctx.Le.refl _)) hren
  case fnPtrPos =>
    pn_circ_intros
    rename_i Γ Γ' Γ_b G ε Α v w n C C' τs τs' τ τ' βs hε he₀ he₁ hlen hfresh hcC' hΓ' hcC hsat _ _ ihs iho
      hw hw' hc hc'
    subst he₀ he₁
    have hβn : (βs.map some).length = n := by simp only [List.length_map]; exact hfresh.1
    have hwo := Value.WellFormedL.fnPtr_open hD hw hc (βs.map some) hβn
    have hwo' := Value.WellFormedL.fnPtr_open hD hw' hc' (βs.map some) hβn
    have hcl := hc
    have hcl' := hc'
    simp only [Value.ClosedIn, Values.LC_iff] at hcl hcl'
    have hopen : ∀ x : Value, (x.openBody (βs.map some)).expandFn gs gb =
        (x.expandFn gs gb).openBody (βs.map some) := fun x => by
      rw [Value.openBody, Value.openLft_expand, ← Value.openBody]
    have hfresh' : Fresh n βs (Γ.lifetimes ∪ Γ_b.lifetimes ∪ G ∪
        ((Value.fnPtr n C τs τ).expandFn gs gb).allLifetimes ∪
        ((Value.fnPtr n C' τs' τ').expandFn gs gb).allLifetimes) := by
      refine hfresh.mono (fun x hx => ?_)
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
      · exact Or.inl (Or.inl (Or.inr hx))
      · exact Or.inl (Or.inr (Value.allLifetimes_expand gs gb _ x hx))
      · exact Or.inr (Value.allLifetimes_expand gs gb _ x hx)
    simp only [Value.expandFn] at hfresh' ⊢
    refine .fnPtrPos hε rfl rfl (by simp only [List.length_map, hlen]) hfresh' hcC' hΓ' hcC hsat
      (fun k hk => ?_) ?_
    · have hk' : k < τs.length := by simpa only [List.length_map] using hk
      have hk'' : k < τs'.length := hlen ▸ hk'
      have h := ihs k hk' (hwo'.2.1 _ (List.getElem_mem hk'')) (hwo.2.1 _ (List.getElem_mem hk'))
        (Value.LC_openBody hβn (hcl'.2.1 _ (List.getElem_mem hk'')))
        (Value.LC_openBody hβn (hcl.2.1 _ (List.getElem_mem hk')))
      rw [hopen, hopen] at h
      simpa only [List.getElem_map] using h
    · have h := iho hwo.2.2 hwo'.2.2 (Value.LC_openBody hβn hcl.2.2) (Value.LC_openBody hβn hcl'.2.2)
      rw [hopen, hopen] at h
      exact h
  case fnPtrLink =>
    pn_circ_intros
    rename_i Γ G Α v w n C C' τs τs' τ τ' he₀ he₁ _ ih hw hw' hc hc'
    subst he₀ he₁
    have h := ih hw hw' hc hc'
    simp only [Value.expandFn] at h ⊢
    exact .fnPtrLink rfl rfl h
  case fnPtrNegKill =>
    pn_circ_intros
    rename_i Γ Γ_b G G₀ Α v w n C C' τs τs' τ τ' he₀ he₁ hG₀ hsub hpure hprot hw hw' hc hc'
    subst he₀ he₁
    have hK := hsub.expandRec hD gs gb hw hc
    have hprot' := LLBCA.Protected.of_expandFn gs gb _ hprot
    have hpure' := hpure.expandFn gs gb
    simp only [Value.expandFn] at hK hpure' hprot' ⊢
    exact .fnPtrNegKill rfl rfl hG₀ hK hpure' hprot'
  case fnPtrNegLocal =>
    pn_circ_intros
    rename_i Γ Γ_b G Α v w n C C' τs τs' τ τ' he₀ he₁ hsub hw hw' hc hc'
    subst he₀ he₁
    have hK := hsub.expandRec hD gs gb hw hc
    simp only [Value.expandFn] at hK ⊢
    exact .fnPtrNegLocal rfl rfl hK
  case symbolicElim =>
    pn_circ_intros; rename_i Γ G ε Α v w s l he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .symbolicElim rfl rfl
  case symbolicSubtype =>
    pn_circ_intros; rename_i Γ G ε Α v w s l l' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .symbolicSubtype rfl rfl ht
  case ifThenElse =>
    pn_circ_intros; rename_i Γ G ε Α v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false =>
          simpa only [Value.expandFn, ↓reduceIte, Bool.false_eq_true] using
            ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2
      | true => simpa only [Value.expandFn, ↓reduceIte] using ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1
    · simp only [Value.expandFn, hs, ↓reduceIte]
      exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1) (ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2)
  case covariant =>
    pn_circ_intros; rename_i Γ G ε v w ht ih hw hw' hc hc'
    exact .covariant (ih hw hw' hc hc')
  case contravariant =>
    pn_circ_intros; rename_i Γ G ε v w ht ih hw hw' hc hc'
    exact .contravariant (ih hw' hw hc' hc)
  case invariant =>
    pn_circ_intros; rename_i Γ G ε v w h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    exact .invariant (ih₀ hw hw' hc hc') (ih₁ hw' hw hc' hc)
  case fVar =>
    pn_circ_intros; rename_i Γ G ε Α inside v name he hf hw hc
    subst he
    simp only [Value.expandFn]
    exact .var rfl hf
  case fBox =>
    pn_circ_intros; rename_i Γ G ε Α inside v τ he hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .box rfl (ih hw hc)
  case fTuple =>
    pn_circ_intros; rename_i Γ G ε Α inside v vs he hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.expandFn]
    refine .tuple rfl ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hc _ (List.getElem_mem hi))
  case fLit =>
    pn_circ_intros; rename_i Γ G ε Α inside v l he hw hc
    subst he
    simp only [Value.expandFn]
    exact .lit rfl
  case fMutBorrow =>
    pn_circ_intros; rename_i Γ G ε Α inside v β p c he ht hf iht ihf hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .mutBorrow rfl (iht hw.2.2 hw.2.1 hc.2.2 hc.2.1) (ihf hw.2.2 hc.2.2)
  case fShrBorrow =>
    pn_circ_intros; rename_i Γ G ε Α inside v β τ he hw hc
    subst he
    simp only [Value.expandFn]
    exact .shrBorrow rfl
  case fMutLoan =>
    pn_circ_intros; rename_i Γ G ε Α inside v β τ he hf hi ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .mutLoan rfl (ih hw hc.2) hi
  case fShrLoan =>
    pn_circ_intros; rename_i Γ G ε Α inside v β τ he hf hi ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .shrLoan rfl (ih hw hc.2) hi
  case fResBorrow =>
    pn_circ_intros; rename_i Γ G ε Α inside v α β p f he hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    have hf' := ih
      (Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2, hw.2.1⟩)
      ⟨hc.2.2.1, hc.2.2.2, hc.2.1⟩
    simp only [Value.expandFn] at hf' ⊢
    exact .resBorrow rfl hf'
  case fResLoan =>
    pn_circ_intros; rename_i Γ G ε Α inside v α β p c f he hp hf ihp ihf hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    have hp' := ihp
      (Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩)
      ⟨hc.1, hc.2.1, hc.2.2.1⟩
    have hf' := ihf
      (Value.WellFormedL.mutLoan_iff.mpr hw.2.2.2.2) ⟨hc.2.2.2.1, hc.2.2.2.2⟩
    simp only [Value.expandFn] at hp' hf' ⊢
    exact .resLoan rfl hp' hf'
  case fAdt =>
    pn_circ_intros; rename_i Γ G ε Α inside v T T_d αs ts he hd hlenα hlenτ hl hf hbc ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.expandFn]
    refine .adt rfl hd hlenα (by simpa using hlenτ) hl ?_ (fun i hi hne hcf hg => ?_)
    rotate_left
    · simp only [List.length_map] at hi
      simpa only [List.getElem_map] using (hbc i hi hne hcf hg).expandRec hD gs gb
        (hw.2 _ (List.getElem_mem hi)) (hc.2 _ (List.getElem_mem hi))
    intro i hi hcf
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi hcf (hw.2 _ (List.getElem_mem hi)) (hc.2 _ (List.getElem_mem hi))
  case fCons =>
    pn_circ_intros; rename_i Γ G ε Α inside v T T_d n ts vs he hd hlenτ hn hlenυ hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.expandFn]
    refine .cons rfl hd hlenτ hn (by simpa using hlenυ) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2.2 _ (List.getElem_mem hi)) (hc.2 _ (List.getElem_mem hi))
  case fStruct =>
    pn_circ_intros; rename_i Γ G ε Α inside v T T_d αs ts fs he hd hlenα hlenτ hone hefields hf ih hw hc
    subst he; subst hefields
    have hargs := (Value.WellFormedL.adt_iff.mp hw).2
    have hargsc : ∀ x ∈ ts, x.Closed := by
      have h := hc
      simp only [Value.ClosedIn, Values.LC_iff] at h
      exact h.2
    have hok := namespace_substWfOk hD hρ hlenτ hargs hargsc
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Value.expandFn]
    refine .struct rfl hd hlenα (by simpa using hlenτ) hone rfl ?_
    intro i hi
    have hk : i < (T_d.fieldTypes 0 αs ts).length := by
      simpa only [TypeDecl.fieldTypes, List.length_map] using hi
    have hfieldWf := TypeDecl.fieldTypes_wellFormed hD hd (hw.toWF hc) i hk
    have hren := ih i hk hfieldWf.toL hfieldWf.closed
    exact TypeDecl.fieldTypes_expand_forgettableMixed gs gb hok hd hn i hk
      (namespace_wellFormed hD hρ hfieldWf) hren
  case fBot =>
    pn_circ_intros; rename_i Γ G ε Α inside v τ he hw hc
    subst he
    simp only [Value.expandFn]
    exact .bot rfl
  case fFnPtr =>
    pn_circ_intros; rename_i Γ G ε Α inside v n C τs τ he hw hc
    subst he
    simp only [Value.expandFn]
    exact .fnPtr rfl
  case fSymbolic =>
    pn_circ_intros; rename_i Γ G ε Α inside v s l he hw hc
    subst he
    simp only [Value.expandFn]
    exact .symbolic rfl
  case fIfThenElse =>
    pn_circ_intros; rename_i Γ G ε Α inside v v₀ v₁ s he h₀ h₁ ih₀ ih₁ hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false =>
          simpa only [Value.expandFn, ↓reduceIte, Bool.false_eq_true] using ih₁ hw.2.2 hc.2
      | true => simpa only [Value.expandFn, ↓reduceIte] using ih₀ hw.2.1 hc.1
    · simp only [Value.expandFn, hs, ↓reduceIte]
      exact .ifThenElse rfl (ih₀ hw.2.1 hc.1) (ih₁ hw.2.2 hc.2)

private theorem subMixed_expand {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx}
    {G : Finset Lifetime} {ε : LLBCA.Polarity} {Α : LftSet} {v w : Value} (h : SubtypeMixed D Δ Γ G ε Α v w) :
    v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC → v.ClosedIn [] → w.ClosedIn [] →
    SubtypeMixed D Δ Γ G ε Α (v.expandFn gs gb) (w.expandFn gs gb) :=
  (expandBlock hD hρ).1 h

private theorem forgetMixed_expand {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx}
    {G : Finset Lifetime} {ε : LLBCA.Polarity} {Α : LftSet} {inside : Bool} {v : Value}
    (h : LLBCA.ForgettableMixed D Δ Γ G ε Α inside v) :
    v.WellFormedL D Δ.toBC → v.ClosedIn [] →
    LLBCA.ForgettableMixed D Δ Γ G ε Α inside (v.expandFn gs gb) :=
  (expandBlock hD hρ).2 h

end ExpandTransport

/-- **Simplification preserves `⊢_G ≤&`** between structurally well-formed closed types. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.expandRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {v w : Value}
    (s : SymbolId) (b : Bool)
    (h : SharedSubtypeMixed D Δ Γ G .circ v w) (hw : v.WellFormedL D Δ.toBC) (hcv : v.Closed) :
    SharedSubtypeMixed D Δ Γ G .circ (v.expandFn s b) (w.expandFn s b) :=
  sharedMixed_expand hD (fun hw hlc => (Value.compat_expandRec s b _ hw hlc).symm) h hw
    ((h.wellFormedL_iff hD hcv).mp hw) hcv ((h.closed_iff hD).mp hcv)

/-- **Simplification preserves `⊢_G ≤`** between structurally well-formed closed types. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixed.expandRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {Α : LftSet}
    {v w : Value} (s : SymbolId) (b : Bool)
    (h : SubtypeMixed D Δ Γ G .circ Α v w) (hw : v.WellFormedL D Δ.toBC) (hcv : v.Closed) :
    SubtypeMixed D Δ Γ G .circ Α (v.expandFn s b) (w.expandFn s b) :=
  subMixed_expand hD (fun hw hlc => (Value.compat_expandRec s b _ hw hlc).symm) h hw
    ((h.wellFormedL_iff hD hcv).mp hw) hcv ((h.closed_iff hD).mp hcv)


/-- **Simplification preserves `⊢_G^inside ≤ ⊥`** of a structurally well-formed closed type. -/
theorem _root_.BorrowCheck.LLBCA.ForgettableMixed.expandRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {Α : LftSet}
    {inside : Bool} {v : Value} (s : SymbolId) (b : Bool)
    (h : LLBCA.ForgettableMixed D Δ Γ G .circ Α inside v) (hw : v.WellFormedL D Δ.toBC)
    (hcv : v.Closed) :
    LLBCA.ForgettableMixed D Δ Γ G .circ Α inside (v.expandFn s b) :=
  forgetMixed_expand hD (fun hw hlc => (Value.compat_expandRec s b _ hw hlc).symm) h hw hcv

/-- **Simplification preserves the mixed forgettability at any polarity** (the `∘` instance is
    `ForgettableMixed.expandRec`). -/
theorem _root_.BorrowCheck.LLBCA.ForgettableMixed.expandRec_pol {D : DeclCtx}
    (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {ε : LLBCA.Polarity} {Α : LftSet} {inside : Bool} {v : Value} (s : SymbolId) (b : Bool)
    (h : LLBCA.ForgettableMixed D Δ Γ G ε Α inside v) (hw : v.WellFormedL D Δ.toBC)
    (hcv : v.Closed) :
    LLBCA.ForgettableMixed D Δ Γ G ε Α inside (v.expandFn s b) :=
  forgetMixed_expand hD (fun hw hlc => (Value.compat_expandRec s b _ hw hlc).symm) h hw hcv

/-- **Simplification preserves the mixed subtyping at any polarity** (the `∘` instance is
    `SubtypeMixed.expandRec`). -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixed.expandRec_pol {D : DeclCtx} (hD : D.WellFormed)
    {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {Α : LftSet} {v w : Value} (s : SymbolId) (b : Bool)
    (h : SubtypeMixed D Δ Γ G ε Α v w) (hw : v.WellFormedL D Δ.toBC) (hcv : v.Closed) :
    SubtypeMixed D Δ Γ G ε Α (v.expandFn s b) (w.expandFn s b) := by
  have hk := h.pkill
  exact subMixed_expand hD (fun hw hlc => (Value.compat_expandRec s b _ hw hlc).symm) h hw
    ((hk.wellFormedL_iff hD hcv).mp hw) hcv ((hk.closed_iff hD).mp hcv)

/-- **Simplification preserves `⊢_G ≤&` at every polarity** between structurally well-formed
    closed types (the side facts are read on the `∘` erasure, `pkill`). -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.expandRec_pol {D : DeclCtx}
    (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {ε : LLBCA.Polarity} {v w : Value} (s : SymbolId) (b : Bool)
    (h : SharedSubtypeMixed D Δ Γ G ε v w) (hw : v.WellFormedL D Δ.toBC) (hcv : v.Closed) :
    SharedSubtypeMixed D Δ Γ G ε (v.expandFn s b) (w.expandFn s b) := by
  have hk := h.pkill
  exact sharedMixed_expand hD (fun hw hlc => (Value.compat_expandRec s b _ hw hlc).symm) h hw
    ((hk.wellFormedL_iff hD hcv).mp hw) hcv ((hk.closed_iff hD).mp hcv)

/-- **Simplification preserves a pin**: a pointer pinned at a structurally well-formed closed
    `τ` is pinned at the expansion of `τ` (the signature has no symbol). -/
theorem _root_.BorrowCheck.LLBCA.Pin.expandFn {D : DeclCtx} (hD : D.WellFormed)
    {Δ : LLBCA.TyVarCtx} {Γ Γ_b : LLBCA.LftCtx} {f : String} {τs : List Value} {τ : Value}
    {allowDead : Bool} (s : SymbolId) (b : Bool)
    (hsym : ∀ τ_j ∈ τs, τ_j.symbols = ∅) (hwτ : τ.WellFormedL D Δ.toBC) (hcτ : τ.Closed)
    (h : LLBCA.PinProt D Δ Γ Γ_b f τs τ allowDead) :
    LLBCA.PinProt D Δ Γ Γ_b f τs (τ.expandFn s b) allowDead := by
  obtain ⟨f_d, n, C, τs_k, τ_o, βs, κs, τs', hf, hτ, hfresh, hlen, hlen', hre, hsub, hcall⟩ := h
  have hsymθ : ∀ τ_j ∈ τs', τ_j.symbols = ∅ := LLBCA.ReinstDead.symbols_list hlen' hre hsym
  have hsig : (f_d.sig βs κs τs').expandFn s b = f_d.sig βs κs τs' := by
    apply Value.expand_eq_self
    rw [FunDecl.sig_symbols_empty (hD.2 _ _ hf) hsymθ]
    exact Finset.notMem_empty s
  have hk := hsub.pkill
  have hcsig := (hk.closed_iff hD).mpr hcτ
  have hwsig := (hk.wellFormedL_iff hD hcsig).mpr hwτ
  have hsub' := SharedSubtypeMixed.expandRec_pol hD s b hsub hwsig hcsig
  rw [hsig] at hsub'
  subst hτ
  refine ⟨f_d, n, C, τs_k.map (Value.expandFn s b), τ_o.expandFn s b, βs, κs, τs', hf,
    by simp only [Value.expandFn], hfresh, hlen, hlen', hre, ?_, hcall⟩
  simpa only [Value.expandFn] using hsub'

end BorrowCheck.BC

end
