module

public import BorrowCheck.BL.Typing.FragI
public import BorrowCheck.BL.Typing.FragNamesI
public import BorrowCheck.BL.Typing.RuleShrFreshLI
public import BorrowCheck.BL.Typing.RuleShrLoanEnterLI
public import BorrowCheck.BL.Typing.RuleMatchOwnRefRI
public import BorrowCheck.BL.Typing.RuleMatchRefVI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L6: the fragment's soundness, by induction on its derivations, each case by the rule's proved lemma with the
    fragment's place oracle: no record of open fields. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [LeafI GF BCK] [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI] [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI] [IslandsFin GF CI interpI] [IslandsSeatLive GF CI interpI] [LeafValI GF D] [LeafFnI GF D]
  [IslandsIdxDead GF CI interpI] [IslandsIdxA GF CI interpI] [IslandsIdxUA GF CI interpI] [IslandsIdxLA GF CI interpI]

theorem evalOpF_sound (hD : D.WellFormed) (T : SideT D) {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {op : Operand}
    {τ : Ty} {Ω' : Env} (h : EvalOpF D Δ Γ Ω op τ Ω') (hwΩ : Env.WellFormed D Δ Ω) : SemOpI GF D Δ Γ Ω op τ Ω' := by
  induction h with
  | move h₁ hp hm hw =>
    exact opI_move (.ofFrag hD clExists) T.moveSound clExists h₁ hp hm hw
  | copy h₁ hp hc => exact opI_copy (.ofFrag hD clExists) clExists h₁ hp hc
  | literal h₁ h₂ => exact opI_literal h₁ h₂
  | literalValue h₁ h₂ => exact opI_literalValue h₁ h₂
  | tuple h₁ h₂ hops hτs hΩs h0 hn hev ih =>
    exact opI_tuple h₁ h₂ hops hτs hΩs h0 hn (fun i hi => (hev i hi).toBC) fun i hi => ih i hi
      (Inv.chain (I := Env.WellFormed D Δ) hΩs (by rw [h0]; exact hwΩ)
        (fun j hj hvj => Inv.evalOp_wf hD (hev j hj).toBC hvj) i (by omega))
  | cons h₁ h₂ hT hn hl hwf hm hops hυs hΩs h0 hm' hev hσ hc ih =>
    exact opI_cons h₁ h₂ hT hn hl hwf hm hops hυs hΩs h0 hm' (fun k hk => (hev k hk).toBC) hσ hc fun i hi => ih i hi
      (Inv.chain (I := Env.WellFormed D Δ) hΩs (by rw [h0]; exact hwΩ)
        (fun j hj hvj => Inv.evalOp_wf hD (hev j hj).toBC hvj) i (by omega))

theorem evalRvF_sound (hD : D.WellFormed) (T : SideT D) {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue}
    {τ : Ty} {Ω' : Env} (h : EvalRvF D Δ Γ Ω rv τ Ω') (hwΩ : Env.WellFormed D Δ Ω) : SemRvI GF D hD Δ Γ Ω rv τ Ω' := by
  have O : PlaceOracle GF D := .ofFrag hD clExists
  have h2 : ∀ {op₁ τ₁ Ω₁}, EvalOpF D Δ Γ Ω op₁ τ₁ Ω₁ → Env.WellFormed D Δ Ω₁ := fun h => Inv.evalOp_wf hD h.toBC hwΩ
  cases h with
  | op a b => exact rv_op hD clExists T.typeSound a b.toBC (evalOpF_sound hD T b hwΩ)
  | mutBorrow h₁ hp hc hv hβ hl hw e =>
    exact rv_mutBorrow hD (.ofFrag hD clExists) T.typeSound clExists h₁ hp hc hv hβ hl hw e
  | resBorrow h₁ hp hα hl hc hcf hvp hvf hw e =>
    exact rv_resBorrow hD (.ofFrag hD clExists) T.typeSound clExists h₁ hp hα hl hc hcf hvp hvf hw e
  | @shrBorrowFresh _ _ _ _ π _ _ h₁ hp hβ hl hv hw e =>
    by_cases hs : Env.NoShrAt Ω π
    · exact rv_shrBorrowFresh hD (.ofFrag hD clExists) T.typeSound clExists h₁ ⟨hp, hs⟩ hβ hl hv hw e
    · subst h₁ e
      exact assign_tailF hD clExists T.typeSound (.shrBorrowFresh rfl hp.toBC hβ hl hv hw rfl)
        (semRvV_shrBorrowFreshS hp.toBC hβ hl hw)
  | shrBorrowBorrow h₁ hp hβ hl hτ hv e =>
    exact rv_shrBorrowBorrow hD (.ofFrag hD clExists) T.typeSound clExists h₁ hp hβ hl hτ hv e
  | @shrBorrowLoan _ _ _ _ π π' _ _ _ h₁ hp hβ hl hτ hv e =>
    by_cases hs : Env.NoShrAt Ω π
    · exact rv_shrBorrowLoanWalk hD (.ofFrag hD clExists) T.typeSound clExists h₁ ⟨hp, hs⟩ hβ hl hτ hv e
    · subst h₁ e
      exact assign_tailF hD clExists T.typeSound (.shrBorrowLoan rfl hp.toBC hβ hl hτ.toBC hv rfl)
        fun E σ ι F J hA hJ hok hn S => semRvV_shrBorrowLoanEnter (π' := π') hD hp.toBC hs hβ hl
          (placeProjF_sound clExists hτ ((Ty.Formed.shrLoan_iff ..).1 (Inv.placeProj_formed hok.2.1 hp.toBC))
            nofun) hv E σ ι F J hA hJ hok hn S
  | boolNot a b c => exact rv_boolNot hD clExists T.typeSound a b.toBC c (evalOpF_sound hD T b hwΩ)
  | binOpArith a b c d =>
    exact rv_binOpArith hD clExists T.typeSound a b.toBC c.toBC d (evalOpF_sound hD T b hwΩ)
      (evalOpF_sound hD T c (h2 b))
  | binOpCmp a b c d =>
    exact rv_binOpCmp hD clExists T.typeSound a b.toBC c.toBC d (evalOpF_sound hD T b hwΩ)
      (evalOpF_sound hD T c (h2 b))
  | binOpBoolCmp a b c d =>
    exact rv_binOpBoolCmp hD clExists T.typeSound a b.toBC c.toBC d (evalOpF_sound hD T b hwΩ)
      (evalOpF_sound hD T c (h2 b))
  | intNot a b c => exact rv_intNot hD clExists T.typeSound a b.toBC c (evalOpF_sound hD T b hwΩ)
  | intNeg a b c d => exact rv_intNeg hD clExists T.typeSound a b.toBC c d (evalOpF_sound hD T b hwΩ)
  | binOpBit a b c d =>
    exact rv_binOpBit hD clExists T.typeSound a b.toBC c.toBC d (evalOpF_sound hD T b hwΩ)
      (evalOpF_sound hD T c (h2 b))
  | binOpBoolBit a b c d =>
    exact rv_binOpBoolBit hD clExists T.typeSound a b.toBC c.toBC d (evalOpF_sound hD T b hwΩ)
      (evalOpF_sound hD T c (h2 b))
  | binOpShift a b c d =>
    exact rv_binOpShift hD clExists T.typeSound a b.toBC c.toBC d (evalOpF_sound hD T b hwΩ)
      (evalOpF_sound hD T c (h2 b))
  | intCast a b c => exact rv_intCast hD clExists T.typeSound a b.toBC c (evalOpF_sound hD T b hwΩ)
  | boolCast a b c => exact rv_boolCast hD clExists T.typeSound a b.toBC c (evalOpF_sound hD T b hwΩ)
  | new a b c => exact rv_new hD clExists T.typeSound a b.toBC c (evalOpF_sound hD T b hwΩ)
  | fnPtr a b c d e f g h i j k l m n o p => exact rvI_fnPtr_node hD clExists T.typeSound a b c d e f g h i j k l m n o p

theorem reorgF_sound (hD : D.WellFormed) (T : SideT D) {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : ReorgF D Δ Γ Ω Γ' Ω') (hwΩ : Env.WellFormed D Δ Ω) : SemReorgI GF D Δ Γ Ω Γ' Ω' := by
  induction h with
  | refl => exact reorgI_refl
  | trans a b iha ihb => exact reorgI_trans hD a.toBC b.toBC (iha hwΩ) (ihb (Inv.reorg_wf hD a.toBC hwΩ))
  | endLifetimes a b c d => exact reorgI_endLifetimes T.typeSound a b c d
  | equiv a b => exact reorgI_equiv a b
  | freshLifetime a => exact reorgI_freshLifetime a
  | addConstraint a b => exact reorgI_addConstraint a b
  | collapseLifetimes a b c d => exact reorgI_collapseLifetimes a b c d
  | substLifetimes a b c d => exact reorgI_substLifetimes a b c d
  | subtype a b => exact reorgI_subtype T.typeSound a b
  | freshSymbolic a b c =>
    exact reorgI_freshSymbolic (.ofFrag hD clExists) clExists a b c
  | addIfThenElseTrue hp hp' hc _ _ hw =>
    exact reorgI_addIfThenElse (.ofFrag hD clExists) hp hp' hc ⟨fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩ hw
  | addIfThenElseFalse hp hp' hc _ _ hw =>
    exact reorgI_addIfThenElse (.ofFrag hD clExists) hp hp' hc ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩⟩ hw

/-- A fragment statement judged on the outcomes its derivation can justify from a well-formed environment. -/
def TrimSemSF (hD : D.WellFormed) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (s : Statement) (Out : Set Outcome) : Prop :=
  ∃ Out' ⊆ Out, EvalStmtF D Δ Γ Ω s Out' ∧ Inv.OutInv (fun _ Ω => Env.WellFormed D Δ Ω) Out' ∧
    SemSI GF D hD Δ Γ Ω s Out'

def TrimSemBF (hD : D.WellFormed) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (b : Block) (Out : Set Outcome) : Prop :=
  ∃ Out' ⊆ Out, EvalBlockF D Δ Γ Ω b Out' ∧ Inv.OutInv (fun _ Ω => Env.WellFormed D Δ Ω) Out' ∧
    SemBI GF D hD Δ Γ Ω b Out'

theorem trimSemSF_single {hD : D.WellFormed} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement}
    {Out : Set Outcome} {r : Result} {Γ' : LftCtx} {Ω' : Env} (h : EvalStmtF D Δ Γ Ω s Out)
    (e : Out = {.state r Γ' Ω'}) (hi : Env.WellFormed D Δ Ω') (hs : SemSI GF D hD Δ Γ Ω s Out) :
    TrimSemSF (GF := GF) hD Δ Γ Ω s Out :=
  ⟨Out, subset_rfl, h, e ▸ Inv.outInv_single hi, hs⟩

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
theorem evalStmtF_sound (hD : D.WellFormed) (T : SideT D) {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}, EvalStmtF D Δ Γ Ω s Out →
      Env.WellFormed D Δ Ω → s.symbolicIds = ∅ → TrimSemSF (GF := GF) hD Δ Γ Ω s Out
  | _, _, _, _, h@(.abort a b), _, _ => ⟨_, subset_rfl, h, by subst b; intro _ _ _ h; exact h.elim, stmtI_abort a b⟩
  | _, _, _, _, h@(.nop a b), hw, _ => trimSemSF_single h b hw (stmtI_nop a b)
  | _, _, _, _, h@(.return a b), hw, _ => trimSemSF_single h b hw (stmtI_return a b)
  | _, _, _, _, h@(.break a b), hw, _ => trimSemSF_single h b hw (stmtI_break a b)
  | _, _, _, _, h@(.continue a b), hw, _ => trimSemSF_single h b hw (stmtI_continue a b)
  | _, _, _, _, h@(.assign a b c d e f g), hw, _ =>
    trimSemSF_single h g ((Inv.preserves_wf hD).assign b.toBC c.toBC e f hw)
      (stmt_assign hD (.ofFrag hD clExists) a b.toBC c d e f g
        (evalRvF_sound hD T b hw))
  | _, _, _, _, h@(.free a b c d e f), hw, _ =>
    trimSemSF_single h f ((Inv.preserves_wf hD).write (by simp [Ty.ValidLifetimes, Ty.allLifetimes]) b.toBC (.bot rfl d) e hw)
      (stmt_free hD (.ofFrag hD clExists) clExists T.typeSound a b c d e f
        (Ty.WellFormed.box_iff.mp (Inv.placeProj_wf hw b.toBC)))
  | Γ, Ω, _, Out, .switch (b_other := b_other) (Out_other := Out_other) e hp hlit hcov hb hsub ho hosub, hw, hs => by
    rw [e] at hs
    simp only [Statement.symbolicIds, Finset.union_eq_empty] at hs
    have hfb : ∀ b, b_other = some b → Block.symbolicIds b = ∅ := fun b hb' => by
      have h2 := hs.2; rw [hb', Statement.symbolicIdsFallback] at h2; exact h2
    have ih := fun lit hlit => evalBlockF_sound hD T (hb lit hlit) hw (symIds_lit hs.1 hlit)
    choose O hO hev hinv hsem using ih
    have iho : ∃ Oo, Oo ⊆ Out ∧ (∀ b, b_other = some b → EvalBlockF D Δ Γ Ω b Oo) ∧
        Inv.OutInv (fun _ Ω => Env.WellFormed D Δ Ω) Oo ∧ (∀ b, b_other = some b → SemBI GF D hD Δ Γ Ω b Oo) := by
      cases hbo : b_other with
      | none =>
        refine ⟨∅, Set.empty_subset _, fun b h => ?_, fun _ _ _ h => ?_, fun b h => ?_⟩
        · cases h
        · simp at h
        · cases h
      | some b =>
        obtain ⟨Oo, hOo, hevo, hinvo, hsemo⟩ := evalBlockF_sound hD T (ho b hbo) hw (hfb b hbo)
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
    · exact stmtI_switch (.ofFrag hD clExists) clExists e hp hlit hcov hsubl (fun _ _ => Set.subset_union_right) hsem hsemo
  | _, _, _, _, .matchCons e hp hn hbl hb hsub, hw, hs => by
    rw [e, Statement.symbolicIds] at hs
    obtain ⟨O, hO, hev, hinv, hsem⟩ := evalBlockF_sound hD T hb hw (hbl ▸ symIds_ctor hs hn)
    exact ⟨O, hO.trans hsub, .matchCons e hp hn hbl hev subset_rfl, hinv,
      stmtI_matchCons (.ofFrag hD clExists) clExists e hp hn hbl subset_rfl hsem⟩
  | Γ0, Ω0, _, _, @EvalStmtF.matchAdt _ _ _ _ _ _ p π Tn τs T_d branches αs _ _ _ e hp hT hk hn hσ hwr hb hsub, hw, hs => by
    subst hσ
    rw [e, Statement.symbolicIds] at hs
    have hwk := fun k hk' => (Inv.preserves_wf hD).matchAdt hp.toBC hT (hk k hk') (hwr k hk') hw
    have ih := fun k hk' => evalBlockF_sound hD T (hb k hk') (hwk k hk') (symIds_ctor hs hk')
    choose O hO hev hinv hsem using ih
    have hsubk : ∀ k hk, O k hk ⊆ ⋃ k, ⋃ hk, O k hk := fun k hk => Set.subset_iUnion₂ (s := fun k hk => O k hk) k hk
    refine ⟨⋃ k, ⋃ hk, O k hk, Set.iUnion₂_subset fun k hk => (hO k hk).trans (hsub k hk), ?_, ?_, ?_⟩
    · exact .matchAdt e hp hT hk hn rfl hwr hev hsubk
    · intro r Γ' Ω' hm
      rw [Set.mem_iUnion₂] at hm
      obtain ⟨k, hk, hm⟩ := hm
      exact hinv k hk r Γ' Ω' hm
    · by_cases j1 : Env.NoShrAt Ω0 π
      · exact stmtI_matchAdt (.ofFrag hD clExists) clExists e hp hT hn rfl hwr hsubk hsem j1 hwk
      by_cases j2 : MatchShrOk (Env.PlaceProjF D) D Γ0 Ω0 p π (.adt Tn (αs.map LftVar.ofOpt) τs)
      · exact stmtI_matchAdtShr (.ofFrag hD clExists) clExists e hp hT hn rfl hwr hsubk hsem j2 hwk
      rcases placeProj_immut_cases D hp.toBC with c | c | c | c
      · exact (j1 c).elim
      · obtain ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, h1, h2, h3, h4⟩ := c
        exact (j2 ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, h1, h2, h3.toF D, h4⟩).elim
      · obtain ⟨π₁, a, τ_l, ss, h1, h2, h3⟩ := c
        exact stmtI_matchOwnRef (.ofFrag hD clExists) T.typeSound clExists e hp hT hn rfl hwr hsubk hsem
          ⟨π₁, a, τ_l, ss, h1, h2.toF D, h3⟩ hwk
      · obtain ⟨π₁, a, τ_l, α, τ_r, P₁, P₂, Pi₁, Pi₂, ss, ns, h1, h2, h3, h4, h5, h6⟩ := matchRefOkP_of_loanRef c
        exact stmtI_matchRefV (.ofFrag hD clExists) clExists e hp hT hn rfl hwr hsubk hsem
          ⟨π₁, a, τ_l, α, τ_r, P₁, P₂, Pi₁, Pi₂, ss, ns, h1, h2, h3.toF D, h4, h5, h6⟩ hwk
  | _, _, _, _, .loop e hle hsub hv hb hout e', hw, hs => by
    subst e'
    rw [e, Statement.symbolicIds] at hs
    obtain ⟨O, hO, hev, hinv, hsem⟩ := evalBlockF_sound hD T hb ((Inv.preserves_wf hD).loop hle hsub hv hw) hs
    have hout' : ∀ r' Γ' Ω', Outcome.state r' Γ' Ω' ∈ O → _ := fun r' Γ' Ω' ho => hout r' Γ' Ω' (hO ho)
    refine ⟨{o' | ∃ o ∈ O, o.lift = some o'}, fun o' ⟨o, ho, hl⟩ => ⟨o, hO ho, hl⟩, ?_, ?_, ?_⟩
    · exact .loop e hle hsub hv hev hout' rfl
    · intro r Γ' Ω' ⟨o, ho, hl⟩
      obtain ⟨r', rfl⟩ := Inv.lift_state hl
      exact hinv r' Γ' Ω' ho
    · exact stmtI_loop' T.typeSound e hle hsub hv hev.toBC hout' rfl hsem hinv
  | _, _, _, _, h@(.call a b c d hm hi e f g h' i j k l hΩs m hυs n o q r t u v w), hw, hs => by
    rw [a, Statement.symbolicIds] at hs
    have hsy := ((Tys.foldl_symbolicIds_eq_empty _ ∅).1 hs).2
    have hch := Inv.chain (I := Env.WellFormed D Δ) hΩs (by rw [m]; exact hw)
      (fun i' hi' hvi => Inv.evalOp_wf hD (n i' (by omega)).toBC hvi)
    have hwm : Env.WellFormed D Δ _ := hch _ (le_of_eq hm.symm)
    refine trimSemSF_single h w ?_ (stmtI_call hD (.ofFrag hD clExists) clExists clBound T.typeSound T.moveSound a b c d
      hm hi e f g h' i j k l hΩs m hυs (fun k' hk => (n k' hk).toBC) o q r t u v w
      (fun k' hk => Inv.evalOp_ty_wf hD (n k' hk).toBC (hch k' (by omega)))
      (Inv.placeProj_wf (by subst hm; exact hwm) r.toBC) (Inv.write_wf hD (by subst hm; exact hwm) r.toBC u v)
      (fun k' hk => evalOpF_sound hD T (n k' hk) (hch k' (by omega))) fun j' hj' => hsy _ (List.getElem_mem hj'))
    exact Inv.write_wf hD (by subst hm; exact hwm) r.toBC u v
  | _, _, _, _, h@(.callPtr a hΩs b c d e f g h' i j hm hτs hτs' hυs k l n o q r t), hw, _ => by
    have hch := Inv.chain (I := Env.WellFormed D Δ) hΩs (Inv.evalOp_wf hD b.toBC hw)
      (fun i' hi' hvi => Inv.evalOp_wf hD (k i' (by omega)).toBC hvi)
    have hwm := hch _ le_rfl
    refine trimSemSF_single h t (Inv.write_wf hD hwm n.toBC q r) (stmtI_callPtr_node hD (.ofFrag hD clExists) clExists
      clBound T.typeSound T.moveSound a hΩs b.toBC c d e f g h' i j hm hτs hτs' hυs (fun k' hk => (k k' hk).toBC) l n o q r t (evalOpF_sound hD T b hw)
      (fun k' hk => evalOpF_sound hD T (k k' hk) (hch k' (by omega))) (Inv.evalOp_ty_wf hD b.toBC hw)
      (fun k' hk => Inv.evalOp_ty_wf hD (k k' hk).toBC (hch k' (by omega))) (Inv.placeProj_wf hwm n.toBC)
      (Inv.write_wf hD hwm n.toBC q r))
  | Γ, _, _, _, .switchSymbolic e hdom ht hf hp het hbt hef hbf hsub, hw, hs => by
    rw [e] at hs
    simp only [Statement.symbolicIds, Statement.symbolicIdsFallback, Finset.union_empty] at hs
    obtain ⟨Ot, hOt, hevt, hinvt, hsemt⟩ := evalBlockF_sound hD T hbt ((Inv.preserves_wf hD).expand (Γ := Γ) het hw)
      (symIds_litLookup hs ht)
    obtain ⟨Of, hOf, hevf, hinvf, hsemf⟩ := evalBlockF_sound hD T hbf ((Inv.preserves_wf hD).expand (Γ := Γ) hef hw)
      (symIds_litLookup hs hf)
    refine ⟨Ot ∪ Of, (Set.union_subset_union hOt hOf).trans hsub, ?_, ?_, ?_⟩
    · exact .switchSymbolic e hdom ht hf hp het hevt hef hevf subset_rfl
    · intro r Γ' Ω' hm
      rcases hm with hm | hm
      · exact hinvt r Γ' Ω' hm
      · exact hinvf r Γ' Ω' hm
    · exact stmtI_switchSymbolic (.ofFrag hD clExists) clExists e ht hf hp het hef subset_rfl hsemt hsemf

theorem evalBlockF_sound (hD : D.WellFormed) (T : SideT D) {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {Ω : Env} {b : Block} {Out : Set Outcome}, EvalBlockF D Δ Γ Ω b Out →
      Env.WellFormed D Δ Ω → Block.symbolicIds b = ∅ → TrimSemBF (GF := GF) hD Δ Γ Ω b Out
  | _, _, _, _, h@(.empty a b c), hw, _ =>
    ⟨_, subset_rfl, h, by subst c; exact Inv.outInv_single (Inv.reorg_wf hD b.toBC hw),
      blockI_empty a b.toBC c (reorgF_sound hD T b hw)⟩
  | _, _, _, _, .seq (b_tail := b_tail) (Out := Os) (cont := cont) e hr hs hk hcont e', hw, hsb => by
    subst e'
    rw [e, Block.symbolicIds, Finset.union_eq_empty] at hsb
    have hw' := Inv.reorg_wf hD hr.toBC hw
    obtain ⟨Os', hOs, hevs, hinvs, hsems⟩ := evalStmtF_sound hD T hs hw' hsb.1
    have ih : ∀ o (ho : o ∈ Os'), ∃ O : Set Outcome,
        (∀ Γo Ωo, o = .state .unit Γo Ωo → O ⊆ cont o (hOs ho) ∧ EvalBlockF D Δ Γo Ωo b_tail O ∧
          Inv.OutInv (fun _ Ω => Env.WellFormed D Δ Ω) O ∧ SemBI GF D hD Δ Γo Ωo b_tail O) ∧
        ((∀ Γo Ωo, o ≠ .state .unit Γo Ωo) → O = {o}) := by
      intro o ho
      by_cases hu : ∃ Γo Ωo, o = .state .unit Γo Ωo
      · obtain ⟨Γo, Ωo, rfl⟩ := hu
        obtain ⟨O, hO, hev, hinv, hsem⟩ := evalBlockF_sound hD T (hk _ (hOs ho) Γo Ωo rfl) (hinvs _ _ _ ho) hsb.2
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
    · exact blockI_seq e hr.toBC hevs.toBC (fun o ho Γo Ωo eo => (((hcont' o ho).1 Γo Ωo eo).2.1).toBC)
        (fun o ho hne => (hcont' o ho).2 hne) rfl (reorgF_sound hD T hr hw) hsems hinvs
        (fun o ho Γo Ωo eo => ((hcont' o ho).1 Γo Ωo eo).2.2.2)
end

end BorrowCheck.BL.RulesI
