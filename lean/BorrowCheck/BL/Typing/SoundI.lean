module

public import BorrowCheck.BL.Typing.SoundPlaceI
public import BorrowCheck.BL.Typing.RuleCopyI
public import BorrowCheck.BL.Typing.RuleShrI
public import BorrowCheck.BL.Typing.ClockI
public import BorrowCheck.BL.Spec.FirmTy
public import BorrowCheck.BL.Sem.PlainCodeLoc
public import BorrowCheck.BL.Sem.ReadOrderLoc
public import BorrowCheck.BL.Typing.RuleShrFreshLI
public import BorrowCheck.BL.Typing.RuleShrLoanEnterLI
public import BorrowCheck.BL.Typing.RuleMatchOwnRefRI
public import BorrowCheck.BL.Typing.RuleMatchRefVI
public import BorrowCheck.BL.Typing.RuleMatchVariantsI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L6: BC's soundness, by induction on its derivations, each case by the rule's proved lemma with the place oracle
    of BC's derivations (`PlaceOracle.ofBC`): no record of open fields. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS)
open Iris Iris.BI
open LftCtx (kill)

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [RdIEmpty GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI] [IslandsFin GF CI interpI] [IslandsSeatLive GF CI interpI] [LeafValI GF D] [LeafFnI GF D]
  [IslandsIdxDead GF CI interpI] [IslandsIdxA GF CI interpI] [IslandsIdxUA GF CI interpI] [IslandsIdxLA GF CI interpI]

theorem evalOp_sound (hD : D.WellFormed) (T : SideT D) {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {op : Operand}
    {τ : Ty} {Ω' : Env} (h : EvalOp D Δ Γ Ω op τ Ω') (hwΩ : Env.WellFormed D Δ Ω) : SemOpI GF D Δ Γ Ω op τ Ω' := by
  induction h using EvalOp.rec with
  | move h₁ hp hm hw =>
    exact opI_move (.ofBC hD clExists) T.moveSound clExists h₁ hp hm hw
  | copy h₁ hp hc => exact opI_copy (.ofBC hD clExists) clExists h₁ hp hc
  | literal h₁ h₂ => exact opI_literal h₁ h₂
  | literalValue h₁ h₂ => exact opI_literalValue h₁ h₂
  | tuple h₁ h₂ hops hτs hΩs h0 hn hev ih =>
    exact opI_tuple h₁ h₂ hops hτs hΩs h0 hn (fun i hi => (hev i hi)) fun i hi => ih i hi
      (Inv.chain (I := Env.WellFormed D Δ) hΩs (by rw [h0]; exact hwΩ)
        (fun j hj hvj => Inv.evalOp_wf hD (hev j hj) hvj) i (by omega))
  | cons h₁ h₂ hT hn hl hwf hm hops hυs hΩs h0 hm' hev hσ hc ih =>
    exact opI_cons h₁ h₂ hT hn hl hwf hm hops hυs hΩs h0 hm' (fun k hk => (hev k hk)) hσ hc fun i hi => ih i hi
      (Inv.chain (I := Env.WellFormed D Δ) hΩs (by rw [h0]; exact hwΩ)
        (fun j hj hvj => Inv.evalOp_wf hD (hev j hj) hvj) i (by omega))

theorem evalRv_sound (hD : D.WellFormed) (T : SideT D) {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue}
    {τ : Ty} {Ω' : Env} (h : EvalRv D Δ Γ Ω rv τ Ω') (hwΩ : Env.WellFormed D Δ Ω) : SemRvI GF D hD Δ Γ Ω rv τ Ω' := by
  have O : PlaceOracle GF D := .ofBC hD clExists
  have h2 : ∀ {op₁ τ₁ Ω₁}, EvalOp D Δ Γ Ω op₁ τ₁ Ω₁ → Env.WellFormed D Δ Ω₁ := fun h => Inv.evalOp_wf hD h hwΩ
  cases h using EvalRv.casesOn with
  | op a b => exact rv_op hD clExists T.typeSound a b (evalOp_sound hD T b hwΩ)
  | mutBorrow h₁ hp hc hv hβ hl hw e =>
    exact rv_mutBorrow hD (.ofBC hD clExists) T.typeSound clExists h₁ hp hc hv hβ hl hw e
  | resBorrow h₁ hp hα hl hc hcf hvp hvf hw e =>
    exact rv_resBorrow hD (.ofBC hD clExists) T.typeSound clExists h₁ hp hα hl hc hcf hvp hvf hw e
  | @shrBorrowFresh _ _ _ _ π _ _ h₁ hp hβ hl hv hw e =>
    by_cases hs : Env.NoShrAt Ω π
    · exact rv_shrBorrowFresh hD (.ofBC hD clExists) T.typeSound clExists h₁ ⟨hp, hs⟩ hβ hl hv hw e
    · subst h₁ e
      exact assign_tailF hD clExists T.typeSound (.shrBorrowFresh rfl hp hβ hl hv hw rfl)
        (semRvV_shrBorrowFreshS hp hβ hl hw)
  | shrBorrowBorrow h₁ hp hβ hl hτ hv e =>
    exact rv_shrBorrowBorrow hD (.ofBC hD clExists) T.typeSound clExists h₁ hp hβ hl hτ hv e
  | @shrBorrowLoan _ _ _ _ π π' _ _ _ h₁ hp hβ hl hτ hv e =>
    by_cases hs : Env.NoShrAt Ω π
    · exact rv_shrBorrowLoanWalk hD (.ofBC hD clExists) T.typeSound clExists h₁ ⟨hp, hs⟩ hβ hl hτ hv e
    · subst h₁ e
      exact assign_tailF hD clExists T.typeSound (.shrBorrowLoan rfl hp hβ hl hτ hv rfl)
        fun E σ ι F J hA hJ hok hn S => semRvV_shrBorrowLoanEnter (π' := π') hD hp hs hβ hl
          (placeProj_sound clExists hτ ((Ty.Formed.shrLoan_iff ..).1 (Inv.placeProj_formed hok.2.1 hp))
            nofun) hv E σ ι F J hA hJ hok hn S
  | boolNot a b c => exact rv_boolNot hD clExists T.typeSound a b c (evalOp_sound hD T b hwΩ)
  | binOpArith a b c d =>
    exact rv_binOpArith hD clExists T.typeSound a b c d (evalOp_sound hD T b hwΩ)
      (evalOp_sound hD T c (h2 b))
  | binOpCmp a b c d =>
    exact rv_binOpCmp hD clExists T.typeSound a b c d (evalOp_sound hD T b hwΩ)
      (evalOp_sound hD T c (h2 b))
  | binOpBoolCmp a b c d =>
    exact rv_binOpBoolCmp hD clExists T.typeSound a b c d (evalOp_sound hD T b hwΩ)
      (evalOp_sound hD T c (h2 b))
  | intNot a b c => exact rv_intNot hD clExists T.typeSound a b c (evalOp_sound hD T b hwΩ)
  | intNeg a b c d => exact rv_intNeg hD clExists T.typeSound a b c d (evalOp_sound hD T b hwΩ)
  | binOpBit a b c d =>
    exact rv_binOpBit hD clExists T.typeSound a b c d (evalOp_sound hD T b hwΩ)
      (evalOp_sound hD T c (h2 b))
  | binOpBoolBit a b c d =>
    exact rv_binOpBoolBit hD clExists T.typeSound a b c d (evalOp_sound hD T b hwΩ)
      (evalOp_sound hD T c (h2 b))
  | binOpShift a b c d =>
    exact rv_binOpShift hD clExists T.typeSound a b c d (evalOp_sound hD T b hwΩ)
      (evalOp_sound hD T c (h2 b))
  | intCast a b c => exact rv_intCast hD clExists T.typeSound a b c (evalOp_sound hD T b hwΩ)
  | boolCast a b c => exact rv_boolCast hD clExists T.typeSound a b c (evalOp_sound hD T b hwΩ)
  | new a b c => exact rv_new hD clExists T.typeSound a b c (evalOp_sound hD T b hwΩ)
  | fnPtr a b c d e f g h i j k l m n o p => exact rvI_fnPtr_node hD clExists T.typeSound a b c d e f g h i j k l m n o p

theorem reorg_sound (hD : D.WellFormed) (T : SideT D) {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : Reorg D Δ Γ Ω Γ' Ω') (hwΩ : Env.WellFormed D Δ Ω) : SemReorgI GF D Δ Γ Ω Γ' Ω' := by
  induction h using Reorg.rec with
  | refl => exact reorgI_refl
  | trans a b iha ihb => exact reorgI_trans hD a b (iha hwΩ) (ihb (Inv.reorg_wf hD a hwΩ))
  | endLifetimes a b c d => exact reorgI_endLifetimes T.typeSound a b c d
  | equiv a b => exact reorgI_equiv a b
  | freshLifetime a => exact reorgI_freshLifetime a
  | addConstraint a b => exact reorgI_addConstraint a b
  | collapseLifetimes a b c d => exact reorgI_collapseLifetimes a b c d
  | eliminateLifetime a b c d => exact reorgI_eliminateLifetime a b c d
  | substLifetimes a b c d => exact reorgI_substLifetimes a b c d
  | subtype a b => exact reorgI_subtype T.typeSound a b
  | fold hp hf hsub hfr hnc hend hw hΓ hval =>
    exact reorgI_fold hD T.typeSound hp hf hsub hfr hnc hend hw hΓ hval
  | unfold hp hT hlen1 hfr hΓ hw =>
    exact reorgI_unfold hD hp hT hlen1 hfr hΓ hw
  | forgetMutBorrow hp hlenPi hlenγ hlenτ hlenυ hlenυ' hτ0 hH hsteps hnd hsub hfr hβH hnc hHdisj hend hsubn hfg hw hΓ hval =>
    exact reorgI_forgetMutBorrow hD T.typeSound hp hlenPi hlenγ hlenτ hlenυ hlenυ' hτ0 hH hsteps hnd hsub hfr hβH hnc hHdisj hend hsubn hfg hw hΓ hval
  | freshSymbolic a b c =>
    exact reorgI_freshSymbolic (.ofBC hD clExists) clExists a b c
  | addIfThenElseTrue hp hp' hc _ _ hw =>
    exact reorgI_addIfThenElse (.ofBC hD clExists) hp hp' hc ⟨fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩ hw
  | addIfThenElseFalse hp hp' hc _ _ hw =>
    exact reorgI_addIfThenElse (.ofBC hD clExists) hp hp' hc ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩⟩ hw

section Symbols

theorem symIds_branch {K : Type} [DecidableEq K] {branches : PartialMap K Block}
    (h : (branches.dom.attach.sup fun k => Block.symbolicIds (branches.get k.1 k.2)) = ∅) {k : K}
    (hk : k ∈ branches) : Block.symbolicIds branches[k] = ∅ := by
  rw [← Finset.bot_eq_empty, Finset.sup_eq_bot_iff] at h
  exact h ⟨k, hk⟩ (Finset.mem_attach _ _)

theorem symIds_lit {branches : PartialMap Literal.Val Block} (h : Statement.symbolicIdsLitBranches branches = ∅)
    {k : Literal.Val} (hk : k ∈ branches) : Block.symbolicIds branches[k] = ∅ := by
  cases branches; rw [Statement.symbolicIdsLitBranches] at h; exact symIds_branch h hk

theorem symIds_ctor {branches : PartialMap Nat Block} (h : Statement.symbolicIdsCtorBranches branches = ∅)
    {k : Nat} (hk : k ∈ branches) : Block.symbolicIds branches[k] = ∅ := by
  cases branches; rw [Statement.symbolicIdsCtorBranches] at h; exact symIds_branch h hk

theorem symIds_litLookup {branches : PartialMap Literal.Val Block} (h : Statement.symbolicIdsLitBranches branches = ∅)
    {k : Literal.Val} {b : Block} (hb : branches[k]? = some b) : Block.symbolicIds b = ∅ := by
  change branches.lookup k = some b at hb
  unfold PartialMap.lookup at hb
  split at hb
  · next hk => cases hb; exact symIds_lit h hk
  · cases hb

end Symbols

open Classical in
mutual
theorem evalStmt_sound (hD : D.WellFormed) (T : SideT D) {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}, EvalStmt D Δ Γ Ω s Out →
      Env.WellFormed D Δ Ω → s.symbolicIds = ∅ → TrimSemS (GF := GF) hD Δ Γ Ω s Out
  | _, _, _, _, h@(.abort a b), _, _ => ⟨_, subset_rfl, h, by subst b; intro _ _ _ h; exact h.elim, stmtI_abort a b⟩
  | _, _, _, _, h@(.nop a b), hw, _ => trimSemS_single h b hw (stmtI_nop a b)
  | _, _, _, _, h@(.return a b), hw, _ => trimSemS_single h b hw (stmtI_return a b)
  | _, _, _, _, h@(.break a b), hw, _ => trimSemS_single h b hw (stmtI_break a b)
  | _, _, _, _, h@(.continue a b), hw, _ => trimSemS_single h b hw (stmtI_continue a b)
  | _, _, _, _, h@(.assign a b c d e f g), hw, _ =>
    trimSemS_single h g ((Inv.preserves_wf hD).assign b c e f hw)
      (stmt_assign hD (.ofBC hD clExists) a b c d e f g
        (evalRv_sound hD T b hw))
  | _, _, _, _, h@(.free a b c d e f), hw, _ =>
    trimSemS_single h f ((Inv.preserves_wf hD).write (by simp [Ty.ValidLifetimes, Ty.allLifetimes]) b (.bot rfl d) e hw)
      (stmt_free hD (.ofBC hD clExists) clExists T.typeSound a b c d e f
        (Ty.WellFormed.box_iff.mp (Inv.placeProj_wf hw b)))
  | Γ, Ω, _, Out, .switch (b_other := b_other) (Out_other := Out_other) e hp hlit hcov hb hsub ho hosub, hw, hs => by
    rw [e] at hs
    simp only [Statement.symbolicIds, Finset.union_eq_empty] at hs
    have hfb : ∀ b, b_other = some b → Block.symbolicIds b = ∅ := fun b hb' => by
      have h2 := hs.2; rw [hb', Statement.symbolicIdsFallback] at h2; exact h2
    have ih := fun lit hlit => evalBlock_sound hD T (hb lit hlit) hw (symIds_lit hs.1 hlit)
    choose O hO hev hinv hsem using ih
    have iho : ∃ Oo, Oo ⊆ Out ∧ (∀ b, b_other = some b → EvalBlock D Δ Γ Ω b Oo) ∧
        Inv.OutInv (fun _ Ω => Env.WellFormed D Δ Ω) Oo ∧ (∀ b, b_other = some b → SemBI GF D hD Δ Γ Ω b Oo) := by
      cases hbo : b_other with
      | none =>
        refine ⟨∅, Set.empty_subset _, fun b h => ?_, fun _ _ _ h => ?_, fun b h => ?_⟩
        · cases h
        · simp at h
        · cases h
      | some b =>
        obtain ⟨Oo, hOo, hevo, hinvo, hsemo⟩ := evalBlock_sound hD T (ho b hbo) hw (hfb b hbo)
        exact ⟨Oo, hOo.trans (hosub b hbo), fun b' h => by cases h; exact hevo, hinvo,
          fun b' h => by cases h; exact hsemo⟩
    obtain ⟨Oo, hOo, hevo, hinvo, hsemo⟩ := iho
    have hsubl : ∀ lit hlit, O lit hlit ⊆ (⋃ lit, ⋃ hlit, O lit hlit) ∪ Oo := fun lit hlit =>
      Set.subset_union_of_subset_left (Set.subset_iUnion₂ (s := fun lit hlit => O lit hlit) lit hlit) _
    refine ⟨(⋃ lit, ⋃ hlit, O lit hlit) ∪ Oo, ?_, ?_, ?_, ?_⟩
    · exact Set.union_subset (Set.iUnion₂_subset fun lit hlit => (hO lit hlit).trans (hsub lit hlit)) hOo
    · exact .switch e hp hlit hcov hev hsubl hevo (fun _ _ => Set.subset_union_right)
    · intro r Γ' Ω' hm
      rcases hm with hm | hm
      · rw [Set.mem_iUnion₂] at hm
        obtain ⟨lit, hlit, hm⟩ := hm
        exact hinv lit hlit r Γ' Ω' hm
      · exact hinvo r Γ' Ω' hm
    · exact stmtI_switch (.ofBC hD clExists) clExists e hp hlit hcov hsubl (fun _ _ => Set.subset_union_right) hsem hsemo
  | _, _, _, _, .matchCons e hp hn hbl hb hsub, hw, hs => by
    rw [e, Statement.symbolicIds] at hs
    obtain ⟨O, hO, hev, hinv, hsem⟩ := evalBlock_sound hD T hb hw (hbl ▸ symIds_ctor hs hn)
    exact ⟨O, hO.trans hsub, .matchCons e hp hn hbl hev subset_rfl, hinv,
      stmtI_matchCons (.ofBC hD clExists) clExists e hp hn hbl subset_rfl hsem⟩
  | Γ0, Ω0, _, _, @EvalStmt.matchAdt _ _ _ _ _ _ p π Tn τs T_d branches αs γs Γs σs _ _
      e hp hT hk hn hfr hΓ hns hσ hwr hb hsub, hw, hs => by
    rw [e, Statement.symbolicIds] at hs
    have hwk := fun k hk' =>
      (Inv.preserves_wf hD).matchAdt hp hT (hk k hk') (hfr k hk') (hns k hk') (hσ k hk' ▸ hwr k hk') hw
    have ih := fun k hk' => evalBlock_sound hD T (hb k hk') (hwk k hk') (symIds_ctor hs hk')
    choose O hO hev hinv hsem using ih
    have hsubk : ∀ k hk, O k hk ⊆ ⋃ k, ⋃ hk, O k hk := fun k hk => Set.subset_iUnion₂ (s := fun k hk => O k hk) k hk
    refine ⟨⋃ k, ⋃ hk, O k hk, Set.iUnion₂_subset fun k hk => (hO k hk).trans (hsub k hk), ?_, ?_, ?_⟩
    · exact .matchAdt e hp hT hk hn hfr hΓ hns hσ hwr hev hsubk
    · intro r Γ' Ω' hm
      rw [Set.mem_iUnion₂] at hm
      obtain ⟨k, hk, hm⟩ := hm
      exact hinv k hk r Γ' Ω' hm
    · by_cases j1 : Env.NoShrAt Ω0 π
      · exact stmtI_matchAdt (.ofBC hD clExists) clExists e hp hT hn hfr hΓ hσ hwr hsubk hsem j1 hwk
      have hnotSh : ¬ EnvNoShared Ω0 π := fun h => j1 (envNoShared_to_noShrAt h)
      have hz : ∀ C ∈ T_d.constructors, C.exists = [] := by
        intro C hC
        obtain ⟨k, hklt, rfl⟩ := List.getElem_of_mem hC
        have hkm : k ∈ branches := hn k hklt
        by_contra hne
        exact hnotSh (hns k hkm (by simpa [TypeDecl.ctorExists, TypeDecl.ctor, hklt] using hne))
      have hce : ∀ k (hk' : k ∈ branches), T_d.ctorExists k = [] := fun k hk' => by
        have hklt := hk k hk'
        simpa [TypeDecl.ctorExists, TypeDecl.ctor, hklt] using hz _ (List.getElem_mem hklt)
      have hγnil : ∀ k (hk' : k ∈ branches), γs k = [] := fun k hk' => by
        have hl := (hfr k hk').1
        rw [hce k hk'] at hl
        exact List.eq_nil_of_length_eq_zero hl
      have hΓeq : ∀ k (hk' : k ∈ branches), Γs k = Γ0 := fun k hk' => by
        rw [hΓ k hk', hγnil k hk']
        cases Γ0; simp [LftCtx.extend, kill]
      have hσeq : ∀ k (hk' : k ∈ branches), σs k = T_d.substParams αs τs := fun k hk' => by
        rw [hσ k hk', TypeDecl.substParamsExists_of_ctorExists_nil (hce k hk')]
      have hwr' : ∀ k (hk' : k ∈ branches),
          Env.Write Ω0 π (.cons Tn k τs ((T_d.ctor k).types.map (Ty.subst (T_d.substParams αs τs)))) _ :=
        fun k hk' => hσeq k hk' ▸ hwr k hk'
      have hsem' : ∀ k (hk' : k ∈ branches), SemBI GF D hD Δ Γ0 _ branches[k] (O k hk') :=
        fun k hk' => hΓeq k hk' ▸ hsem k hk'
      by_cases j2 : MatchShrOk (Env.PlaceProj) D Γ0 Ω0 p π (.adt Tn (αs.map LftVar.ofOpt) τs)
      · exact stmtI_matchAdtShr (.ofBC hD clExists) clExists e hp hT hz hn rfl hwr' hsubk hsem' j2 hwk
      rcases placeProj_immut_cases D hp with c | c | c | c
      · exact (j1 c).elim
      · obtain ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, h1, h2, h3, h4⟩ := c
        exact (j2 ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, h1, h2, h3, h4⟩).elim
      · obtain ⟨π₁, a, τ_l, ss, h1, h2, h3⟩ := c
        exact stmtI_matchOwnRef (.ofBC hD clExists) T.typeSound clExists e hp hT hz hn rfl hwr' hsubk hsem'
          ⟨π₁, a, τ_l, ss, h1, h2, h3⟩ hwk
      · obtain ⟨π₁, a, τ_l, α, τ_r, P₁, P₂, Pi₁, Pi₂, ss, ns, h1, h2, h3, h4, h5, h6⟩ := matchRefOkP_of_loanRef c
        exact stmtI_matchRefV (.ofBC hD clExists) clExists e hp hT hz hn rfl hwr' hsubk hsem'
          ⟨π₁, a, τ_l, α, τ_r, P₁, P₂, Pi₁, Pi₂, ss, ns, h1, h2, h3, h4, h5, h6⟩ hwk
  | Γ0, Ω0, _, _, @EvalStmt.matchVariants _ _ _ _ _ _ p π Tn τs T_d branches V Ωs Outs
      e hp hT hk hcov hwr hb hsub, hw, hs => by
    rw [e, Statement.symbolicIds] at hs
    have ih : ∀ k (hk' : k ∈ branches), ∃ O : Set Outcome,
        (∀ υs, Variants.lookup V k = some υs →
          O ⊆ Outs k hk' ∧ EvalBlock D Δ Γ0 (Ωs k hk') branches[k] O ∧
          Inv.OutInv (fun _ Ω => Env.WellFormed D Δ Ω) O ∧ SemBI GF D hD Δ Γ0 (Ωs k hk') branches[k] O) ∧
        (Variants.lookup V k = none → O = ∅) := by
      intro k hk'
      cases hlu : Variants.lookup V k with
      | none => exact ⟨∅, fun _ h => by simp at h, fun _ => rfl⟩
      | some υs =>
        have hwk := (Inv.preserves_wf hD).matchVariants hp hT (hk k hk') hlu (hwr k hk' υs hlu) hw
        obtain ⟨O, hO, hev, hinv, hsem⟩ := evalBlock_sound hD T (hb k hk' υs hlu) hwk (symIds_ctor hs hk')
        exact ⟨O, fun _ _ => ⟨hO, hev, hinv, hsem⟩, fun h => by simp at h⟩
    choose O hO using ih
    have hsubk : ∀ k hk' υs, Variants.lookup V k = some υs → O k hk' ⊆ ⋃ k, ⋃ hk', O k hk' :=
      fun k hk' _ _ => Set.subset_iUnion₂ (s := fun k hk' => O k hk') k hk'
    refine ⟨⋃ k, ⋃ hk', O k hk', ?_, ?_, ?_, ?_⟩
    · refine Set.iUnion₂_subset fun k hk' => ?_
      cases hlu : Variants.lookup V k with
      | none => rw [(hO k hk').2 hlu]; exact Set.empty_subset _
      | some υs => exact ((hO k hk').1 υs hlu).1.trans (hsub k hk' υs hlu)
    · exact .matchVariants e hp hT hk hcov hwr (fun k hk' υs hlu => ((hO k hk').1 υs hlu).2.1) hsubk
    · intro r Γ' Ω' hm
      rw [Set.mem_iUnion₂] at hm
      obtain ⟨k, hk', hm⟩ := hm
      cases hlu : Variants.lookup V k with
      | none => rw [(hO k hk').2 hlu] at hm; exact hm.elim
      | some υs => exact ((hO k hk').1 υs hlu).2.2.1 r Γ' Ω' hm
    · exact stmtI_matchVariants (.ofBC hD clExists) clExists (fun h => h) (fun h => h) e hp hcov hwr hsubk
        (fun k hk' υs hlu => ((hO k hk').1 υs hlu).2.2.2)
        (fun k hk' υs hlu => (Inv.preserves_wf hD).matchVariants hp hT (hk k hk') hlu (hwr k hk' υs hlu) hw)
  | _, _, _, _, .loop e hle hsub hv hb hout e', hw, hs => by
    subst e'
    rw [e, Statement.symbolicIds] at hs
    obtain ⟨O, hO, hev, hinv, hsem⟩ := evalBlock_sound hD T hb ((Inv.preserves_wf hD).loop hle hsub hv hw) hs
    have hout' : ∀ r' Γ' Ω', Outcome.state r' Γ' Ω' ∈ O → _ := fun r' Γ' Ω' ho => hout r' Γ' Ω' (hO ho)
    refine ⟨{o' | ∃ o ∈ O, o.lift = some o'}, fun o' ⟨o, ho, hl⟩ => ⟨o, hO ho, hl⟩, ?_, ?_, ?_⟩
    · exact .loop e hle hsub hv hev hout' rfl
    · intro r Γ' Ω' ⟨o, ho, hl⟩
      obtain ⟨r', rfl⟩ := Inv.lift_state hl
      exact hinv r' Γ' Ω' ho
    · exact stmtI_loop' T.typeSound e hle hsub hv hev hout' rfl hsem hinv
  | _, _, _, _, h@(.call a b c d hm hi e f g h' i j k l hΩs m hυs n o q r t u v w), hw, hs => by
    rw [a, Statement.symbolicIds] at hs
    have hsy := ((Tys.foldl_symbolicIds_eq_empty _ ∅).1 hs).2
    have hch := Inv.chain (I := Env.WellFormed D Δ) hΩs (by rw [m]; exact hw)
      (fun i' hi' hvi => Inv.evalOp_wf hD (n i' (by omega)) hvi)
    have hwm : Env.WellFormed D Δ _ := hch _ (le_of_eq hm.symm)
    refine trimSemS_single h w ?_ (stmtI_call hD (.ofBC hD clExists) clExists T.typeSound T.moveSound a b c d
      hm hi e f g h' i j k l hΩs m hυs (fun k' hk => (n k' hk)) o q r t u v w
      (fun k' hk => Inv.evalOp_ty_wf hD (n k' hk) (hch k' (by omega)))
      (Inv.placeProj_wf (by subst hm; exact hwm) r)
      (fun k' hk => evalOp_sound hD T (n k' hk) (hch k' (by omega))) fun j' hj' => hsy _ (List.getElem_mem hj'))
    exact Inv.write_wf hD (by subst hm; exact hwm) r u v
  | _, _, _, _, h@(.callPtr a hΩs b c d e f g h' i j hm hτs hτs' hυs k l n o q r t), hw, _ => by
    have hch := Inv.chain (I := Env.WellFormed D Δ) hΩs (Inv.evalOp_wf hD b hw)
      (fun i' hi' hvi => Inv.evalOp_wf hD (k i' (by omega)) hvi)
    have hwm := hch _ le_rfl
    refine trimSemS_single h t (Inv.write_wf hD hwm n q r) (stmtI_callPtr_node hD (.ofBC hD clExists) clExists
      T.typeSound T.moveSound a hΩs b c d e f g h' i j hm hτs hτs' hυs (fun k' hk => (k k' hk)) l n o q r t (evalOp_sound hD T b hw)
      (fun k' hk => evalOp_sound hD T (k k' hk) (hch k' (by omega))) (Inv.evalOp_ty_wf hD b hw)
      (fun k' hk => Inv.evalOp_ty_wf hD (k k' hk) (hch k' (by omega))) (Inv.placeProj_wf hwm n))
  | Γ, _, _, _, .switchSymbolic e hdom ht hf hp het hbt hef hbf hsub, hw, hs => by
    rw [e] at hs
    simp only [Statement.symbolicIds, Statement.symbolicIdsFallback, Finset.union_empty] at hs
    obtain ⟨Ot, hOt, hevt, hinvt, hsemt⟩ := evalBlock_sound hD T hbt ((Inv.preserves_wf hD).expand (Γ := Γ) het hw)
      (symIds_litLookup hs ht)
    obtain ⟨Of, hOf, hevf, hinvf, hsemf⟩ := evalBlock_sound hD T hbf ((Inv.preserves_wf hD).expand (Γ := Γ) hef hw)
      (symIds_litLookup hs hf)
    refine ⟨Ot ∪ Of, (Set.union_subset_union hOt hOf).trans hsub, ?_, ?_, ?_⟩
    · exact .switchSymbolic e hdom ht hf hp het hevt hef hevf subset_rfl
    · intro r Γ' Ω' hm
      rcases hm with hm | hm
      · exact hinvt r Γ' Ω' hm
      · exact hinvf r Γ' Ω' hm
    · exact stmtI_switchSymbolic (.ofBC hD clExists) clExists e ht hf hp het hef subset_rfl hsemt hsemf

theorem evalBlock_sound (hD : D.WellFormed) (T : SideT D) {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {Ω : Env} {b : Block} {Out : Set Outcome}, EvalBlock D Δ Γ Ω b Out →
      Env.WellFormed D Δ Ω → Block.symbolicIds b = ∅ → TrimSemB (GF := GF) hD Δ Γ Ω b Out
  | _, _, _, _, h@(.empty a b c), hw, _ =>
    ⟨_, subset_rfl, h, by subst c; exact Inv.outInv_single (Inv.reorg_wf hD b hw),
      blockI_empty a b c (reorg_sound hD T b hw)⟩
  | _, _, _, _, .seq (b_tail := b_tail) (Out := Os) (cont := cont) e hr hs hk hcont e', hw, hsb => by
    subst e'
    rw [e, Block.symbolicIds, Finset.union_eq_empty] at hsb
    have hw' := Inv.reorg_wf hD hr hw
    obtain ⟨Os', hOs, hevs, hinvs, hsems⟩ := evalStmt_sound hD T hs hw' hsb.1
    have ih : ∀ o (ho : o ∈ Os'), ∃ O : Set Outcome,
        (∀ Γo Ωo, o = .state .unit Γo Ωo → O ⊆ cont o (hOs ho) ∧ EvalBlock D Δ Γo Ωo b_tail O ∧
          Inv.OutInv (fun _ Ω => Env.WellFormed D Δ Ω) O ∧ SemBI GF D hD Δ Γo Ωo b_tail O) ∧
        ((∀ Γo Ωo, o ≠ .state .unit Γo Ωo) → O = {o}) := by
      intro o ho
      by_cases hu : ∃ Γo Ωo, o = .state .unit Γo Ωo
      · obtain ⟨Γo, Ωo, rfl⟩ := hu
        obtain ⟨O, hO, hev, hinv, hsem⟩ := evalBlock_sound hD T (hk _ (hOs ho) Γo Ωo rfl) (hinvs _ _ _ ho) hsb.2
        refine ⟨O, fun Γ' Ω' e => ?_, fun hne => absurd rfl (hne Γo Ωo)⟩
        simp only [Outcome.state.injEq, true_and] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨hO, hev, hinv, hsem⟩
      · simp only [not_exists] at hu
        exact ⟨{o}, fun Γo Ωo e => absurd e (hu Γo Ωo), fun _ => rfl⟩
    choose cont' hcont' using ih
    refine ⟨⋃ o, ⋃ ho, cont' o ho, ?_, ?_, ?_, ?_⟩
    · refine Set.iUnion₂_subset fun o ho => ?_
      refine subset_trans ?_ (Set.subset_iUnion₂ (s := fun o ho => cont o ho) o (hOs ho))
      by_cases hu : ∃ Γo Ωo, o = .state .unit Γo Ωo
      · obtain ⟨Γo, Ωo, e⟩ := hu
        exact ((hcont' o ho).1 Γo Ωo e).1
      · simp only [not_exists] at hu
        rw [(hcont' o ho).2 hu, hcont o (hOs ho) hu]
    · exact .seq e hr hevs (fun o ho Γo Ωo eo => ((hcont' o ho).1 Γo Ωo eo).2.1)
        (fun o ho hne => (hcont' o ho).2 hne) rfl
    · intro r Γ' Ω' hm
      rw [Set.mem_iUnion₂] at hm
      obtain ⟨o, ho, hm⟩ := hm
      by_cases hu : ∃ Γo Ωo, o = .state .unit Γo Ωo
      · obtain ⟨Γo, Ωo, eo⟩ := hu
        exact ((hcont' o ho).1 Γo Ωo eo).2.2.1 r Γ' Ω' hm
      · simp only [not_exists] at hu
        rw [(hcont' o ho).2 hu, Set.mem_singleton_iff] at hm
        subst hm
        exact hinvs _ _ _ ho
    · exact blockI_seq e hr hevs (fun o ho Γo Ωo eo => (((hcont' o ho).1 Γo Ωo eo).2.1))
        (fun o ho hne => (hcont' o ho).2 hne) rfl (reorg_sound hD T hr hw) hsems hinvs
        (fun o ho Γo Ωo eo => ((hcont' o ho).1 Γo Ωo eo).2.2.2)
end

end BorrowCheck.BL.RulesI
