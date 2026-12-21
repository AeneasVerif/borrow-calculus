module

public import BorrowCheck.BL.Typing.RuleReorgI
public import BorrowCheck.BL.Typing.RuleCtlI
public import BorrowCheck.BL.Typing.RuleLoopI
public import BorrowCheck.BL.Typing.RulePlaceI
public import BorrowCheck.BL.Typing.RuleBorrowI
public import BorrowCheck.BL.Typing.RuleAddrI
public import BorrowCheck.BL.Typing.RulePlaceShrI
public import BorrowCheck.BL.Typing.RuleShrI
public import BorrowCheck.BL.Typing.RuleOpI
public import BorrowCheck.BL.Typing.RuleRvI
public import BorrowCheck.BL.Typing.RuleFreeI
public import BorrowCheck.BL.Typing.RuleSymI
public import BorrowCheck.BL.Typing.RuleConsI
public import BorrowCheck.BL.Typing.RuleCopyI
public import BorrowCheck.BL.Typing.RuleRefWalkI
public import BorrowCheck.BL.Typing.RuleRefBoxI
public import BorrowCheck.BL.Typing.RuleMatchShrI
public import BorrowCheck.BL.Typing.RuleMatchLoanI
public import BorrowCheck.BL.Typing.RuleMatchI
public import BorrowCheck.BL.Typing.RuleMatchVariantsI
public import BorrowCheck.BL.Typing.RuleIteI
public import BorrowCheck.BL.Typing.RuleCallI
public import BorrowCheck.BL.Typing.RuleResI
public import BorrowCheck.BL.Typing.RuleResBorrowI
public import BorrowCheck.BL.Typing.RuleCallPtrI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L6, the assembly: the fields of `LawsI` (and `PlaceLawsI`) with no theorem yet, as two open records
    (statements verbatim, a place field at the capabilities where it is open, a field proved on part of its
    instances open on the complement); the full records from both. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS)
open Iris Iris.BI
open LftCtx (kill)

section Side

variable (GF : BundledGFunctors) (D : DeclCtx) [AdtsDecls D]

/-- The type-level judgements the proved fields use, read through `ι` (from the type-level records at L7). -/
structure SideT : Prop where
  typeSound : TypeSound D
  moveSound : MoveSound D

end Side

section Open

variable (GF : BundledGFunctors) [PLHeapGS GF] [WpGS GF] (D : DeclCtx) [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI] [IslandsFin GF CI interpI] (hD : D.WellFormed)

/-- The open parts of `PlaceLawsI`: the fields at the capabilities where they have no theorem. -/
structure PlaceLawsIOpen : Prop where
  enterShrLoanNds : ∀ {Γ : LftCtx} {v τ τ' : Ty} {α : Option Lifetime} {P : List Proj} {ps' Pi : PathElems},
    v = .shrLoan α τ → ps' = PathElem.loan :: Pi → Capa.noDerefShr ≠ .mut →
    Ty.PlaceProj Γ τ P .noDerefShr τ' Pi → SemPlaceI GF D Γ τ P .noDerefShr τ' Pi →
    SemPlaceI GF D Γ v P .noDerefShr τ' ps'

set_option maxHeartbeats 1600000 in
/-- The open fields of `StmtLawsI`. `matchAdtShr`: `Eval-Match` at a declared type on a path that crosses a
    shared reference or a shared loan, outside a `mut` prefix to a shared reference followed by fields, boxes, shared and mutable references, ended mutable loans, shared loans and reserved loans at a live reservation (`MatchShrOk`). `callSymbolic`: `Eval-Call` with a type argument that mentions a symbol (excluded by `D.WellFormed`
    for program text, not threaded). -/
structure StmtLawsIOpen : Prop where
  callSymbolic : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place}
    {f : String} {αs : List Lifetime} {τs : List Ty} {ops : List Operand} {f_d : FunDecl} {m : Nat}
    {τ_out τ_dest : Ty} {π_dest : Path} {Ω' : Env} {σ : Subst} {Ωs : List Env} {υs : List Ty},
    s = .call p f αs τs ops → D.HasFunDecl f f_d → αs.length = f_d.lifetimes.length →
    τs.length = f_d.typeVars.length → (hm : m = ops.length) → (hinputs : ops.length = f_d.inputs.length) →
    σ = f_d.substParams (αs.map some) τs → (∀ i (hi : i < αs.length), LftLive Γ αs[i]) →
    (∀ j (hj : j < τs.length), Ty.LiveLifetimes Γ τs[j]) → (∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j]) →
    (∀ c ∈ f_d.lifetimeConstraints, LftLe Γ (σ.lftVars c.shorter) (σ.lftVars c.longer)) →
    (∀ j (hj : j < τs.length), f_d.varIsMove j = true → τs[j].Moveable D Δ) →
    (∀ j (hj : j < τs.length), f_d.varIsCopy j = true → Copyable D Δ τs[j]) →
    (∀ j (hj : j < τs.length), f_d.varIsForget j = true → Forgettable D Δ Γ ∅ false τs[j]) →
    (hΩs : Ωs.length = m + 1) → Ωs[0] = Ω → (hυs : υs.length = m) →
    (∀ k (hk : k < ops.length), EvalOp D Δ Γ Ωs[k] ops[k] υs[k] Ωs[k + 1]) →
    (∀ k (hk : k < ops.length), Subtype D Δ Γ ∅ υs[k] (Ty.subst σ f_d.inputs[k].2)) →
    τ_out = Ty.subst σ f_d.output → Env.PlaceProj Γ Ωs[m] p .mut τ_dest π_dest →
    Forgettable D Δ Γ ∅ false τ_dest → Compat D τ_out τ_dest → Env.Write Ωs[m] π_dest τ_out Ω' →
    Out = {.state .unit Γ Ω'} →
    (∀ k (hk : k < ops.length), SemOpI GF D Δ Γ Ωs[k] ops[k] υs[k] Ωs[k + 1]) →
    ¬ (∀ j (hj : j < τs.length), τs[j].symbolicIds = ∅) → Env.WellFormed D Δ Ω → SemSI GF D hD Δ Γ Ω s Out
  matchAdtShr : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place}
    {π : Path} {T : String} {τs : List Ty} {T_d : TypeDecl} {branches : PartialMap Nat Block}
    {αs : List (Option Lifetime)} {γs : Nat → List Lifetime} {Γs : Nat → LftCtx} {σs : Nat → Subst}
    {Ωs : (k : Nat) → k ∈ branches → Env}
    {Outs : (k : Nat) → k ∈ branches → Set Outcome},
    s = .match p branches → Env.PlaceProj Γ Ω p .immut (.adt T (αs.map LftVar.ofOpt) τs) π →
    D.HasTypeDecl T T_d → (∀ k ∈ branches, k < T_d.constructors.length) →
    (∀ n < T_d.constructors.length, n ∈ branches) →
    (∀ k ∈ branches, Fresh (T_d.ctorExists k).length (γs k) Γ.lifetimes) →
    (∀ k ∈ branches, Γs k = Γ.extend (γs k) []) →
    (∀ k ∈ branches, T_d.ctorExists k ≠ [] → EnvNoShared Ω π) →
    (∀ k ∈ branches, σs k = T_d.substParamsExists k αs τs ((γs k).map some)) →
    (∀ k (hk : k ∈ branches), Env.Write Ω π (.cons T k τs ((T_d.ctor k).types.map (Ty.subst (σs k)))) (Ωs k hk)) →
    (∀ k (hk : k ∈ branches), EvalBlock D Δ (Γs k) (Ωs k hk) branches[k] (Outs k hk)) →
    (∀ k (hk : k ∈ branches), Outs k hk ⊆ Out) →
    (∀ k (hk : k ∈ branches), SemBI GF D hD Δ (Γs k) (Ωs k hk) branches[k] (Outs k hk)) →
    ¬ Env.NoShrAt Ω π → ¬ MatchShrOk Env.PlaceProj D Γ Ω p π (.adt T (αs.map LftVar.ofOpt) τs) →
    Env.WellFormed D Δ Ω → SemSI GF D hD Δ Γ Ω s Out

/-- The two open records. -/
structure LawsIOpen : Prop where
  place : PlaceLawsIOpen GF D
  stmt : StmtLawsIOpen GF D hD

end Open

section Assembly

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [RdIEmpty GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI] [IslandsFin GF CI interpI] [IslandsSeatLive GF CI interpI] [IslandsIdxDead GF CI interpI] {hD : D.WellFormed}

theorem capa_deref_or (k : Capa) : (∃ β, k = .deref β) ∨ ∀ β, k ≠ .deref β := by
  cases k <;> simp

/-- `PlaceLawsI` from its open parts. -/
theorem PlaceLawsI.of_open (hE : ClExists GF CI interpI) (O : PlaceLawsIOpen GF D) : PlaceLawsI GF D where
  base := by
    intro Γ τ ps ps' k h₁ h₂
    rcases capa_deref_or k with ⟨β, rfl⟩ | hd
    · subst h₁ h₂; exact placeRef_base
    · exact placeI_base h₁ h₂ hd
  derefBox := by
    intro Γ v τ τ' ps P ps' Pi k h₁ h₂ h₃ hp ih
    rcases capa_deref_or k with ⟨β, rfl⟩ | hd
    · subst h₁ h₂ h₃; exact placeRef_derefBoxAny (Pi := Pi) hE ih
    by_cases hk : k = .immut
    · subst hk; exact placeI_derefBox_immut hE h₁ h₂ h₃ hp ih
    · exact placeI_derefBox hE hk h₁ h₂ h₃ hp ih hd
  derefMutBorrow := by
    intro Γ v τ' α τ_p τ_c ps P ps' Pi k h₁ h₂ h₃ hp hk ih
    rcases capa_deref_or k with ⟨β, rfl⟩ | hd
    · subst h₁ h₂ h₃
      have hle : LftLe Γ (some β) (some α) := by
        rcases hk with hk | ⟨γ, e, hle⟩
        · simp at hk
        · cases e; exact hle
      exact placeRef_derefMutBorrow (Pi := Pi) hE hle ih
    · exact placeI_derefMutBorrow hE h₁ h₂ h₃ hp hk ih hd
  derefShrBorrow := by
    intro Γ v τ τ' α ps P ps' Pi k h₁ h₂ h₃ hp hk ih
    by_cases hk' : k = .immut
    · subst hk'
      exact placeI_derefShrBorrow_immut hE h₁ h₂ h₃ hp ih
    rcases hk with hk | ⟨β, rfl, hle⟩
    · exact (hk' hk).elim
    · subst h₁ h₂ h₃; exact placeRef_derefShrBorrow (Pi := Pi) hE hle ih
  enterMutLoan := by
    intro Γ v τ τ' α P ps' Pi k h₁ h₂ hdd hp ih
    rcases capa_deref_or k with ⟨β, rfl⟩ | hd
    · subst h₁ h₂; exact placeRef_enterMutLoan (Pi := Pi) hdd ih
    · exact placeI_enterMutLoan h₁ h₂ hdd hp ih hd
  enterShrLoan := by
    intro Γ v τ τ' α P ps' Pi k h₁ h₂ hk hp ih
    by_cases hk' : k = .immut
    · subst hk'
      exact placeI_enterShrLoan_immut h₁ h₂ hp ih
    by_cases hn : k = .noDerefShr
    · subst hn; exact O.enterShrLoanNds h₁ h₂ hk hp ih
    cases k with
    | deref β => subst h₁ h₂; exact placeRef_enterShrLoan (Pi := Pi) ih
    | _ => simp_all
  enterResLoan := by
    intro Γ v τ τ_p τ_c τ_f α β P ps' Pi k h₁ h₂ hα hs hk hp ih
    by_cases hm : k = .mut
    · subst hm
      exact placeI_enterResLoan_mut hE (.inl rfl) hs h₁ h₂ hα hp ih
    by_cases hi : k = .immut
    · subst hi
      exact placeI_enterResLoan_immut hs h₁ h₂ hα ih
    by_cases hn : k = .noDerefShr
    · subst hn
      exact placeI_enterResLoan_mut hE (.inr rfl) hs h₁ h₂ hα hp ih
    cases k with
    | deref γ =>
      have hle : LftLe Γ (some γ) α := by
        rcases hk with hk | ⟨δ, e, hle⟩
        · simp at hk
        · cases e; exact hle
      subst h₁ h₂; exact placeRef_enterResLoan (Pi := Pi) hs hle ih
    | _ => simp_all
  fieldTuple := by
    intro Γ v τ' τs i ps P ps' Pi k h₁ h₂ h₃ hi hp ih
    rcases capa_deref_or k with ⟨β, rfl⟩ | hd
    · subst h₁ h₂ h₃; exact placeRef_fieldTupleX (Pi := Pi) hi ih
    · exact placeI_fieldTuple h₁ h₂ h₃ hi hp ih hd
  fieldCons := by
    intro Γ v τ' T n τs υs f ps P ps' Pi k h₁ h₂ h₃ hf hp ih
    rcases capa_deref_or k with ⟨β, rfl⟩ | hd
    · subst h₁ h₂ h₃; exact placeRef_fieldCons (Pi := Pi) hf ih
    by_cases hk : k = .immut
    · subst hk; exact placeI_fieldCons_immut h₁ h₂ h₃ hf hp ih
    · exact placeI_fieldCons h₁ h₂ h₃ hf hp ih hk hd

variable [LeafValI GF D] [LeafFnI GF D]

/-- `OpLawsI` from its open fields. -/
theorem OpLawsI.of_open (T : SideT D) (L : PlaceLawsI GF D) : OpLawsI GF D where
  move := by
    intro Δ Γ Ω op τ Ω' p π h₁ hp hm hw hwΩ
    exact opI_move (.ofLaws L) T.moveSound clExists h₁ hp hm hw
  copy := fun h₁ hp hc => opI_copy (.ofLaws L) clExists h₁ hp hc
  literal := opI_literal
  literalValue := opI_literalValue
  tuple := opI_tuple
  cons := opI_cons

/-- `RvLawsI` from its open fields. -/
theorem RvLawsI.of_open (T : SideT D) (L : PlaceLawsI GF D) : RvLawsI GF D hD where
  op := fun a b c _ => rv_op hD clExists T.typeSound a b c
  mutBorrow := by
    intro Δ Γ Ω rv τ Ω' p τ_c τ_p π α β h₁ hp hc hv hβ hl hw e hwΩ
    exact rv_mutBorrow hD (.ofLaws L) T.typeSound clExists h₁ hp hc hv hβ hl hw e
  shrBorrowFresh := by
    intro Δ Γ Ω rv τ_rv Ω' p τ π α β h₁ hp hβ hl hv hw e hwΩ
    exact rv_shrBorrowFresh hD (.ofLaws L) T.typeSound clExists h₁ hp hβ hl hv hw e
  shrBorrowBorrow := by
    intro Δ Γ Ω rv τ_rv p τ_l τ π π' P α β h₁ hp hβ hl hτ hv e hwΩ
    exact rv_shrBorrowBorrow hD (.ofLaws L) T.typeSound clExists h₁ hp hβ hl hτ hv e
  shrBorrowLoan := by
    intro Δ Γ Ω rv τ_rv p τ_l τ π π' P α β h₁ hp hβ hl hτ hv e hwΩ
    exact rv_shrBorrowLoanWalk hD (.ofLaws L) T.typeSound clExists h₁ hp hβ hl hτ hv e
  resBorrow := by
    intro Δ Γ Ω rv τ Ω' p τ_p τ_c τ_f π α β h₁ hp hα hl hc hcf hvp hvf hw e hwΩ
    exact rv_resBorrow hD (.ofLaws L) T.typeSound clExists h₁ hp hα hl hc hcf hvp hvf hw e
  fnPtr := fun a b c d e f g h i j k l m n o p _ => rvI_fnPtr_node hD clExists T.typeSound a b c d e f g h i j k l m n o p
  boolNot := fun a b c d _ => rv_boolNot hD clExists T.typeSound a b c d
  binOpArith := fun a b c d e f _ => rv_binOpArith hD clExists T.typeSound a b c d e f
  binOpCmp := fun a b c d e f _ => rv_binOpCmp hD clExists T.typeSound a b c d e f
  binOpBoolCmp := fun a b c d e f _ => rv_binOpBoolCmp hD clExists T.typeSound a b c d e f
  intNot := fun a b c d _ => rv_intNot hD clExists T.typeSound a b c d
  intNeg := fun a b c d e _ => rv_intNeg hD clExists T.typeSound a b c d e
  binOpBit := fun a b c d e f _ => rv_binOpBit hD clExists T.typeSound a b c d e f
  binOpBoolBit := fun a b c d e f _ => rv_binOpBoolBit hD clExists T.typeSound a b c d e f
  binOpShift := fun a b c d e f _ => rv_binOpShift hD clExists T.typeSound a b c d e f
  intCast := fun a b c d _ => rv_intCast hD clExists T.typeSound a b c d
  boolCast := fun a b c d _ => rv_boolCast hD clExists T.typeSound a b c d
  new := fun a b c d _ => rv_new hD clExists T.typeSound a b c d

/-- `ReorgLawsI` from its open fields. -/
theorem ReorgLawsI.of_open (T : SideT D) (L : PlaceLawsI GF D) : ReorgLawsI GF D hD where
  refl := reorgI_refl
  trans := reorgI_trans hD
  endLifetimes := fun a b c d _ => reorgI_endLifetimes T.typeSound a b c d
  equiv := reorgI_equiv
  freshLifetime := reorgI_freshLifetime
  addConstraint := reorgI_addConstraint
  collapseLifetimes := reorgI_collapseLifetimes
  eliminateLifetime := reorgI_eliminateLifetime
  substLifetimes := reorgI_substLifetimes
  subtype := fun a b _ => reorgI_subtype T.typeSound a b
  fold := fun hp hf hsub hfr hnc hend hw hΓ hval _ =>
    reorgI_fold hD T.typeSound hp hf hsub hfr hnc hend hw hΓ hval
  unfold := fun hp hT hlen1 hfr hΓ hw _ =>
    reorgI_unfold hD hp hT hlen1 hfr hΓ hw
  forgetMutBorrow := fun hp hlenPi hlenγ hlenτ hlenυ hlenυ' hτ0 hH hsteps hnd hsub hfr hβH hnc hHdisj hend hsubn hfg hw hΓ hval _ =>
    reorgI_forgetMutBorrow hD T.typeSound hp hlenPi hlenγ hlenτ hlenυ hlenυ' hτ0 hH hsteps hnd hsub hfr hβH hnc hHdisj hend hsubn hfg hw hΓ hval
  freshSymbolic := by
    intro Δ Γ Ω Ω' s p π τ_lit hs hp hw hwΩ
    exact reorgI_freshSymbolic (.ofLaws L) clExists hs hp hw
  addIfThenElseTrue := fun hp hp' hc _ _ hw =>
    reorgI_addIfThenElse (.ofLaws L) hp hp' hc ⟨fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩ hw
  addIfThenElseFalse := fun hp hp' hc _ _ hw =>
    reorgI_addIfThenElse (.ofLaws L) hp hp' hc ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩⟩ hw

/-- `StmtLawsI` from its open fields. -/
theorem StmtLawsI.of_open (T : SideT D) (L : PlaceLawsI GF D) (O : StmtLawsIOpen GF D hD) :
    StmtLawsI GF D hD where
  abort := stmtI_abort
  nop := stmtI_nop
  «return» := stmtI_return
  «break» := stmtI_break
  «continue» := stmtI_continue
  assign := by
    intro Δ Γ Ω s Out p rv τ_rv Ω₁ τ_dest π_dest Ω₂ e hev hp hfg hc hw eo hrv
    exact stmt_assign hD (.ofLaws L) e hev hp hfg hc hw eo hrv
  free := by
    intro Δ Γ Ω s Out p τ π τ_b Ω' e hp hfg hc hw eo hwΩ
    exact stmt_free hD (.ofLaws L) clExists T.typeSound e hp hfg hc hw eo
      (Ty.WellFormed.box_iff.mp (Inv.placeProj_wf hwΩ hp))
  switch := fun h₁ hp hlt hcov _ hsub _ hsubo hb hbo => stmtI_switch (.ofLaws L) clExists h₁ hp hlt hcov hsub hsubo hb hbo
  matchCons := fun h₁ hp hn hbl _ hsub hb => stmtI_matchCons (.ofLaws L) clExists h₁ hp hn hbl hsub hb
  matchAdt := by
    intro Δ Γ Ω s Out p π Tn τs T_d branches αs γs Γs σs Ωs Outs h₁ hp hT hk hcov hfr hΓ hns hσ hw hev hsub hb hwΩ
    have hwk : ∀ k (hk' : k ∈ branches), Env.WellFormed D Δ (Ωs k hk') := fun k hk' =>
      (Inv.preserves_wf hD).matchAdt hp hT (hk k hk') (hfr k hk') (hns k hk') (hσ k hk' ▸ hw k hk') hwΩ
    by_cases hc : Env.NoShrAt Ω π
    · exact stmtI_matchAdt (.ofLaws L) clExists h₁ hp hT hcov hfr hΓ hσ hw hsub hb hc hwk
    have hnotSh : ¬ EnvNoShared Ω π := fun h => hc (envNoShared_to_noShrAt h)
    have hz : ∀ C ∈ T_d.constructors, C.exists = [] := by
      intro C hC
      obtain ⟨k, hklt, rfl⟩ := List.getElem_of_mem hC
      have hkm : k ∈ branches := hcov k hklt
      by_contra hne
      exact hnotSh (hns k hkm (by simpa [TypeDecl.ctorExists, TypeDecl.ctor, hklt] using hne))
    have hce : ∀ k (hk' : k ∈ branches), T_d.ctorExists k = [] := fun k hk' => by
      have hklt := hk k hk'
      simpa [TypeDecl.ctorExists, TypeDecl.ctor, hklt] using hz _ (List.getElem_mem hklt)
    have hγnil : ∀ k (hk' : k ∈ branches), γs k = [] := fun k hk' => by
      have hl := (hfr k hk').1
      rw [hce k hk'] at hl
      exact List.eq_nil_of_length_eq_zero hl
    have hΓeq : ∀ k (hk' : k ∈ branches), Γs k = Γ := fun k hk' => by
      rw [hΓ k hk', hγnil k hk']
      cases Γ; simp [LftCtx.extend, kill]
    have hσeq : ∀ k (hk' : k ∈ branches), σs k = T_d.substParams αs τs := fun k hk' => by
      rw [hσ k hk', TypeDecl.substParamsExists_of_ctorExists_nil (hce k hk')]
    by_cases hm : MatchShrOk Env.PlaceProj D Γ Ω p π (.adt Tn (αs.map LftVar.ofOpt) τs)
    · exact stmtI_matchAdtShr (.ofLaws L) clExists h₁ hp hT hz hcov rfl
        (fun k hk' => hσeq k hk' ▸ hw k hk') hsub (fun k hk' => hΓeq k hk' ▸ hb k hk') hm hwk
    exact O.matchAdtShr h₁ hp hT hk hcov hfr hΓ hns hσ hw hev hsub hb hc hm hwΩ
  matchVariants := by
    intro Δ Γ Ω s Out p π Tn τs T_d branches V Ωs Outs h₁ hp hT hk hcov hw _ hsub hb hwΩ
    have hwk : ∀ k (hk' : k ∈ branches) υs, Variants.lookup V k = some υs → Env.WellFormed D Δ (Ωs k hk') :=
      fun k hk' υs hlu => Inv.matchVariants_wf hD hwΩ hp hT (hk k hk') hlu (hw k hk' υs hlu)
    exact stmtI_matchVariants (.ofLaws L) clExists (fun h => h) (fun h => h) h₁ hp hcov hw hsub hb hwk
  loop := fun a b c d e f g h _ i => stmtI_loop' T.typeSound a b c d e f g h i
  call := by
    intro Δ Γ Ω s Out p f αs τs ops f_d m τ_out τ_dest π_dest Ω' σ Ωs υs h₁ hf hα hτl hm hin hσ hαl hlive hwf hlc
      hmv hcp hfg hΩs h0 hυs hev hsub hout hp hfd hcd hw hOut hsem hwΩ
    have hch := Inv.chain (I := Env.WellFormed D Δ) hΩs (by rw [h0]; exact hwΩ)
      (fun i hi hvi => Inv.evalOp_wf hD (hev i (by omega)) hvi)
    have hwυ : ∀ k (hk : k < ops.length), υs[k].WellFormed D Δ := fun k hk =>
      Inv.evalOp_ty_wf hD (hev k hk) (hch k (by omega))
    have hwm := hch m le_rfl
    by_cases hsy : ∀ j (hj : j < τs.length), τs[j].symbolicIds = ∅
    · exact stmtI_call hD (.ofLaws L) clExists T.typeSound T.moveSound h₁ hf hα hτl hm hin hσ hαl hlive
        hwf hlc hmv hcp hfg hΩs h0 hυs hev hsub hout hp hfd hcd hw hOut hwυ (Inv.placeProj_wf hwm hp) hsem hsy
    · exact O.callSymbolic h₁ hf hα hτl hm hin hσ hαl hlive hwf hlc hmv hcp hfg hΩs h0 hυs hev hsub hout hp hfd
        hcd hw hOut hsem hsy hwΩ
  callPtr := by
    intro Δ Γ Ω s Out p op_f ops m τ_out τ'_out τ_dest π_dest Ω' n₀ C C_o αs τs τs' Ωs υs
      a hΩs b c d e f g h' i j hm hτs hτs' hυs k l n o q r t hs0 hs hwΩ
    have hch := Inv.chain (I := Env.WellFormed D Δ) hΩs (Inv.evalOp_wf hD b hwΩ)
      (fun i' hi' hvi => Inv.evalOp_wf hD (k i' (by omega)) hvi)
    have hwm := hch _ le_rfl
    exact stmtI_callPtr_node hD (.ofLaws L) clExists T.typeSound T.moveSound a hΩs b c d e f g h' i j hm hτs
      hτs' hυs k l n o q r t hs0 hs (Inv.evalOp_ty_wf hD b hwΩ)
      (fun k' hk => Inv.evalOp_ty_wf hD (k k' hk) (hch k' (by omega))) (Inv.placeProj_wf hwm n)
  switchSymbolic := fun h₁ _ ht hf hp het _ hef _ hsub hbt hbf =>
    stmtI_switchSymbolic (.ofLaws L) clExists h₁ ht hf hp het hef hsub hbt hbf
  empty := blockI_empty
  seq := blockI_seq

/-- All the rules, from the side hypotheses and the open fields. -/
theorem LawsI.of_open (T : SideT D) (P : PlaceLawsIOpen GF D) (U : StmtLawsIOpen GF D hD) : LawsI GF D hD :=
  have L := PlaceLawsI.of_open clExists P
  ⟨OpLawsI.of_open T L, RvLawsI.of_open T L, ReorgLawsI.of_open T L, StmtLawsI.of_open T L U⟩

theorem LawsI.of_openB (T : SideT D) (O : LawsIOpen GF D hD) : LawsI GF D hD :=
  LawsI.of_open T O.place O.stmt

end Assembly

section Converse

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI] [IslandsFin GF CI interpI] {hD : D.WellFormed}

/-- Each open field is an instance of the full record's field: the open records ask nothing beyond it. -/
theorem LawsIOpen.of_laws (LP : PlaceLawsI GF D) (L : LawsI GF D hD) : LawsIOpen GF D hD where
  place :=
    { enterShrLoanNds := LP.enterShrLoan }
  stmt :=
    { callSymbolic := fun h₁ hf hα hτl hm hin hσ hαl hlive hwf hlc hmv hcp hfg hΩs h0 hυs hev hsub hout hp hfd hcd hw
        hOut hsem _ => L.stmt.call h₁ hf hα hτl hm hin hσ hαl hlive hwf hlc hmv hcp hfg hΩs h0 hυs hev hsub hout hp hfd
          hcd hw hOut hsem
      matchAdtShr := fun h₁ hp hT hk hcov hfr hΓ hns hσ hw hev hsub hb _ _ =>
        L.stmt.matchAdt h₁ hp hT hk hcov hfr hΓ hns hσ hw hev hsub hb }

end Converse

section Registry

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]

/-- The open records, at the instances of `R`. -/
def LawsOpenR (R : Registry GF D) (hD : D.WellFormed) : Prop :=
  letI := R.tok; letI := R.tok0; letI := R.exTok; letI := R.tokBind; letI := R.leaf; letI := R.isl; letI := R.idx
  letI := R.own; letI := R.openTriv; letI := R.ex; LawsIOpen GF D hD

theorem lawsR_of_open {hD : D.WellFormed} (T : SideT D) (R : Registry GF D) (O : LawsOpenR R hD) :
    LawsR R hD :=
  letI := R.tok; letI := R.tok0; letI := R.exTok; letI := R.tokBind; letI := R.rdIEmpty; letI := R.leaf
  letI := R.isl; letI := R.idx; letI := R.own; letI := R.openTriv; letI := R.ex
  haveI := R.leafVal; haveI := R.leafFn; haveI := R.live
  haveI := R.fin
  haveI := R.ix; haveI := R.ixW; haveI := R.ixHead; haveI := R.ixDead
  LawsI.of_openB T O

end Registry

end BorrowCheck.BL.RulesI
