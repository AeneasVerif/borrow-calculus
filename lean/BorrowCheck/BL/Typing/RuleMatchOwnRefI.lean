module

public import BorrowCheck.BL.Typing.RuleMatchOwnRootI
public import BorrowCheck.BL.Typing.RuleMatchLoanI
public import BorrowCheck.BL.Sem.MatchOwnDSLoc

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L6: case 3 of the owner's `match` on a `LoanPathP` (`MatchOwnOk⁺`): the reads along the bound's path give PL's
    evaluation of the projections. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS stateInterp)
open Iris Iris.BI

theorem setAtG_func {A K B : Type} [Leaf K B] {old new U U₁ U₂ : Share A K B} {P : List SStepG}
    (h₁ : SetAtG old new U P U₁) (h₂ : SetAtG old new U P U₂) : U₁ = U₂ := by
  induction h₁ generalizing U₂ with
  | nil => cases h₂; rfl
  | tup hu _ ih => cases h₂ with
    | tup hu' h' => rw [hu] at hu'; cases hu'; rw [ih h']
  | con hu _ ih => cases h₂ with
    | con hu' h' => rw [hu] at hu'; cases hu'; rw [ih h']
  | box _ _ _ ih => cases h₂ with
    | box _ _ h' => rw [ih h']
  | ref _ _ _ ih => cases h₂ with
    | ref _ _ h' => rw [ih h']
  | loan _ ih => cases h₂ with
    | loan h' => rw [ih h']
  | shr _ ih => cases h₂ with
    | shr h' => rw [ih h']
  | key _ ih => cases h₂ with
    | key h' => rw [ih h']
  | own _ ih => cases h₂ with
    | own h' => rw [ih h']

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]

theorem readsPLG_head {S : PL.State} {ℓ : PLoc} {U : Share CAtom BCK BC.Shape} {ss : List SStepG} {v : PL.Value}
    (h : RawI.ReadsPLG (GF := GF) S ℓ U ss v) : ∃ u, PL.Logic.StateReadC S ℓ.path ℓ.kind.tags u := by
  induction h with
  | nil hr => exact ⟨_, hr⟩
  | tup hr _ _ _ _ => exact ⟨_, hr⟩
  | con hr _ _ _ _ _ => exact ⟨_, hr⟩
  | box hr _ _ _ _ => exact ⟨_, hr⟩
  | ref hr _ _ _ _ => exact ⟨_, hr⟩
  | loan _ ih => exact ih
  | shr _ ih => exact ih
  | key _ ih => exact ih
  | own _ ih => exact ih

/-- The reads along a `LoanPathP` (boxes, mutable references, ended loans, shared and reserved loans) give PL's
    evaluation of the projections. -/
theorem readsPLG_placeEval {ι : Interp CAtom} {S : PL.State} {Γ : LftCtx} {τ τa : Ty} {P : List Proj}
    {Pi : PathElems} {ss : List SStepG} (h : LoanPathP Γ τ P Pi τa ss) (hF : τ.Formed D) :
    ∀ {ℓ : PLoc} {v u : PL.Value}, RawI.ReadsPLG (GF := GF) S ℓ (shareIn ι τ) ss v →
      PL.Logic.StateReadC S ℓ.path ℓ.kind.tags u → ∃ π', PL.PlaceEval D S ℓ.path u P v π' := by
  induction h with
  | base =>
    intro ℓ v u hR hu
    generalize shareIn ι _ = U at hR
    cases hR with
    | nil hr =>
      obtain rfl := (PL.Logic.StateReadC.deterministic hu hr).2
      exact ⟨_, .base rfl rfl rfl⟩
  | @field τs i P' Pi' τ' ss' hi _ ih =>
    intro ℓ v u hR hu
    rw [shareIn_tuple] at hR
    cases hR with
    | tup hrt hiu hU hR' =>
      obtain rfl := (PL.Logic.StateReadC.deterministic hu hrt).2
      have hc := stateReadC_field hrt hiu
      have hU' : (τs.map (shareIn ι))[i]? = some (shareIn ι τs[i]) := by simp [hi]
      rw [hU'] at hU
      cases hU
      obtain ⟨π', h'⟩ := ih ((Ty.Formed.tuple_iff ..).1 hF _ (List.getElem_mem hi)) hR' hc
      exact ⟨π', .fieldTuple rfl hiu rfl h'⟩
  | @cons Tn n τs υs f P' Pi' τ' ss' hf _ ih =>
    intro ℓ v u hR hu
    rw [shareIn_cons] at hR
    cases hR with
    | con hrw hcon hj hU hR' =>
      obtain rfl := (PL.Logic.StateReadC.deterministic hu hrw).2
      obtain ⟨T', τs', rfl, hcf⟩ := hcon
      obtain rfl := isConOf_name hcf
      have hc := stateReadC_cfield hrw hj
      have hU' : (υs.map (shareIn ι))[f]? = some (shareIn ι υs[f]) := by simp [hf]
      rw [hU'] at hU
      cases hU
      obtain ⟨π', h'⟩ := ih (((Ty.Formed.cons_iff ..).1 hF).2 _ (List.getElem_mem hf)) hR' hc
      exact ⟨π', .fieldAdt rfl hj rfl h'⟩
  | box _ ih =>
    intro ℓ v u hR hu
    rw [shareIn_box] at hR
    cases hR with
    | box hrw hptr hfit hR' =>
      obtain rfl := (PL.Logic.StateReadC.deterministic hu hrw).2
      obtain ⟨τp, τ', rfl, -, hpo, hwf, hL, -⟩ := hptr
      obtain ⟨u', hu'⟩ := readsPLG_head hR'
      obtain ⟨π', h'⟩ := ih ((Ty.Formed.box_iff ..).1 hF) hR' hu'
      exact ⟨π', .deref rfl rfl hu'.read hpo ((hfit u' hu').compatible hwf hL) h'⟩
  | mutLoan _ _ ih =>
    intro ℓ v u hR hu
    rw [shareIn_mutLoan] at hR
    cases hR with
    | loan hR' => exact ih ((Ty.Formed.mutLoan_iff ..).1 hF) hR' hu
  | shrLoan _ ih =>
    intro ℓ v u hR hu
    rw [shareIn_shrLoan] at hR
    cases hR with
    | shr hR' => exact ih ((Ty.Formed.shrLoan_iff ..).1 hF) hR' hu
  | resLoan _ _ ih =>
    intro ℓ v u hR hu
    rw [shareIn_resLoan (Inv.enterResLoan_shape_of_formed hF)] at hR
    cases hR with
    | own hR' => exact ih ((Ty.Formed.resLoan_iff ..).1 hF).2.1 hR' hu
  | mutBorrow _ ih =>
    intro ℓ v u hR hu
    rw [shareIn_mutBorrow] at hR
    cases hR with
    | ref hrw hptr hfit hR' =>
      cases hR' with
      | key hR'' =>
        obtain rfl := (PL.Logic.StateReadC.deterministic hu hrw).2
        obtain ⟨τp, τ', rfl, -, hpo, hwf, hL, -⟩ := hptr
        obtain ⟨u', hu'⟩ := readsPLG_head hR''
        obtain ⟨π', h'⟩ := ih ((Ty.Formed.mutBorrow_iff ..).1 hF).2 hR'' hu'
        exact ⟨π', .deref rfl rfl hu'.read hpo ((hfit u' hu').compatible hwf hL) h'⟩

variable [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI] [IslandsFin GF CI interpI]
  {hD : D.WellFormed}

variable (GF D) in
/-- The middle of case 3 (C23 + narrowing) at the rule's interface: the owner's place under its own shared loan,
    the lifetimes of `Γ` and the reader's token give the tag read along the `LoanPathP` and the narrowed owner. -/
def OwnRefMiddle : Prop :=
  ∀ {Γ : LftCtx} {ι : Interp CAtom} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty}
    {τ_l : Ty} {P : List Proj} {Pi : PathElems} {ss : List SStepG} {a : Option LftVar} {S : PL.State} {ℓ : PLoc}
    {g : Option ℚ},
    D.WellFormed → D.HasTypeDecl T T_d → τs.length = T_d.typeVars.length → T_d.constructors ≠ [] →
    (∀ C ∈ T_d.constructors, C.exists = []) →
    LoanPathP Γ τ_l P Pi (.adt T (αs.map LftVar.ofOpt) τs) ss → τ_l.Formed D → τ_l.ValidLifetimes Γ →
    iprop(Lives (GF := GF) (C := CI) ι Γ ∗ RdI ∗ Timed.liftI (stateInterp D S) ∗
      RawI.ownO g (shareIn ι (.shrLoan a τ_l)) ℓ) ⊢@{tProp GF CI}
    upd (interp := interpI) iprop(∃ k : Nat, ⌜k < T_d.constructors.length ∧ ∃ v vs,
        RawI.ReadsPLG (GF := GF) S ℓ (shareIn ι τ_l) ss v ∧
        Mem.IsCon (GF := GF) (Loc := PLoc) v (.adt T (τs.map ι.shapeOf)) k vs⌝ ∧
      (Timed.liftI (stateInterp D S) ∗ RdI ∗ ∃ U', ⌜SetAtG (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs))
        (shareIn ι (ctorTy T_d T αs τs k)) (shareIn ι τ_l) ss U'⌝ ∧
        RawI.ownO g (.life .show (ι.lft (LftVar.toFree? a)) U') ℓ))

/-- THE OWNER'S `match` THROUGH ITS OWN SHARED LOAN (case 3, `MatchOwnOk⁺`), given the middle. -/
theorem stmtI_matchOwnRefMid (O : PlaceOracle GF D) (ts : TypeSound D) (hE : ClExists GF CI interpI)
    (hMid : OwnRefMiddle GF D)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place}
    {π : Path} {T : String} {τs : List Ty} {T_d : TypeDecl} {branches : PartialMap Nat Block}
    {αs : List (Option Lifetime)} {σ : Subst} {Ωs : (k : Nat) → k ∈ branches → Env}
    {Outs : (k : Nat) → k ∈ branches → Set Outcome}
    (h₁ : s = .match p branches) (hp : O.ok Γ Ω p .immut (.adt T (αs.map LftVar.ofOpt) τs) π)
    (hT : D.HasTypeDecl T T_d) (hz : ∀ C ∈ T_d.constructors, C.exists = [])
    (hcov : ∀ n < T_d.constructors.length, n ∈ branches) (hσ : σ = T_d.substParams αs τs)
    (hw : ∀ k (hk : k ∈ branches), Env.Write Ω π (.cons T k τs ((T_d.ctor k).types.map (Ty.subst σ))) (Ωs k hk))
    (hsub : ∀ k (hk : k ∈ branches), Outs k hk ⊆ Out)
    (hb : ∀ k (hk : k ∈ branches), SemBI GF D hD Δ Γ (Ωs k hk) branches[k] (Outs k hk))
    (hml : MatchOwnOkP O.ok Γ Ω p π (.adt T (αs.map LftVar.ofOpt) τs))
    (hwf : ∀ k (hk : k ∈ branches), Env.WellFormed D Δ (Ωs k hk)) :
    SemSI GF D hD Δ Γ Ω s Out := by
  by_cases hemp : T_d.constructors = []
  · exact stmtI_matchAdtVoid (hD := hD) O hE h₁ hp hT hemp
  subst h₁ hσ
  obtain ⟨π₁, a, τ_l, ss, hπ, hp₁, hLP⟩ := hml
  set P₁ := p.projs.take (p.projs.length - projCount (Env.shrTail Ω π))
  set P₂ := p.projs.drop (p.projs.length - projCount (Env.shrTail Ω π))
  have hpq : p.projs = P₁ ++ P₂ := (List.take_append_drop _ _).symm
  intro E σ' ι F J hA hAdm hok
  have hlen : τs.length = T_d.typeVars.length :=
    (((Ty.Formed.adt_iff ..).1 (Inv.placeProj_formed hok.2.1 (O.toBC hp))).1 T_d hT).2.symm
  have hFl : τ_l.Formed D := (Ty.Formed.shrLoan_iff ..).1 (Inv.placeProj_formed hok.2.1 (O.toBC hp₁))
  have hVl : τ_l.ValidLifetimes Γ := (Ty.ValidLifetimes_shrLoan.1 (Inv.envAll_placeProj hok.1 (O.toBC hp₁))).2
  have hwfA : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ := Inv.placeProj_wf hok.wf (O.toBC hp)
  simp only [Statement.subst]
  refine PL.Logic.wp_match_dep (R := fun c => iprop(∃ hc : c ∈ branches, ▷ ContractsI GF D hD ∗
      plFrame D σ' E (Ωs c hc) ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι (Ωs c hc) ∗ J))) (fun S => ?_) (fun c b hbc => ?_)
  rotate_left
  · iintro ⟨%hc, H⟩
    rw [substCtorBranches_get?' hc, Option.some.injEq] at hbc
    subst hbc
    exact (hb c hc E σ' ι F J hA hAdm ⟨Inv.envAll_write hok.1 (Inv.matchCons_valid (Inv.envAll_placeProj hok.1 (O.toBC hp))) (hw c hc),
      Inv.matchCons_formed hD hok.2.1 (O.toBC hp) hT (hw c hc), hwf c hc⟩).trans
      (wpB_monoI (postI_mono (hsub c hc)))
  unfold plFrame
  iintro HS ⟨HC, ⟨Hc, %hn, #HLf⟩, HCl⟩
  imod (env_focusI_with O hp₁ hok.ok hn (envSolid_of_agree hA Ω) (envShapes_of_agree hA hok.wf)) $$ HCl with HCl
  ihave HCl := clG_lives $$ HCl
  have eL : ∀ τ₀ : Ty, shareIn ι (.shrLoan a τ₀) = .life .show (ι.lft (LftVar.toFree? a)) (shareIn ι τ₀) :=
    fun τ₀ => by rw [shareIn_shrLoan]
  ihave HCl := clG_open.mp $$ HCl
  ihave HCl := (clGo_embed (R := stateInterp D S)).mpr $$ [HS HCl]
  · iframe
  have hA1 : iprop(Timed.liftI (stateInterp D S) ∗ (RdI ∗ (Lives ι Γ ∗
      ((∃ (ℓc : PLoc) (X : IProp GF) (g : Option ℚ),
      ⌜LeadsTo D E ⟨p.var, P₁⟩ ℓc X⌝ ∧ (Timed.liftI X ∗
        RawI.ownO g (shareIn ι (.shrLoan a τ_l)) ℓc ∗
        ∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π₁ τn Ω' ∧
          ι.layoutOf τn = ι.layoutOf (.shrLoan a τ_l) ∧
          τn.shape = (Ty.shrLoan a τ_l).shape⌝ →
          Timed.liftI X -∗ RawI.ownO g (shareIn ι τn) ℓc -∗ upd (envOwnI GF D (envLoc E) ι Ω'))) ∗ J)))) ⊢
      ∃ z : {z : PLoc × IProp GF × Option ℚ // LeadsTo D E ⟨p.var, P₁⟩ z.1 z.2.1}, upd (interp := interpI) iprop(
        ∃ k : {k : Nat // k < T_d.constructors.length ∧ ∃ v vs,
            RawI.ReadsPLG (GF := GF) S z.1.1 (shareIn ι τ_l) ss v ∧
            Mem.IsCon (GF := GF) (Loc := PLoc) v (.adt T (τs.map ι.shapeOf)) k vs},
          Timed.liftI (stateInterp D S) ∗ RdI ∗ Timed.liftI z.1.2.1 ∗
          (∃ U', ⌜SetAtG (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)) (shareIn ι (ctorTy T_d T αs τs k.1))
            (shareIn ι τ_l) ss U'⌝ ∧ RawI.ownO z.1.2.2 (.life .show (ι.lft (LftVar.toFree? a)) U') z.1.1) ∗
          ((∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π₁ τn Ω' ∧
            ι.layoutOf τn = ι.layoutOf (.shrLoan a τ_l) ∧
            τn.shape = (Ty.shrLoan a τ_l).shape⌝ →
            Timed.liftI z.1.2.1 -∗ RawI.ownO z.1.2.2 (shareIn ι τn) z.1.1 -∗ upd (envOwnI GF D (envLoc E) ι Ω')) ∗ J)) := by
    iintro ⟨HSI, HRd, #HM, ⟨%ℓc, %X, %g, %hX, HX, HO, HW⟩, HJ⟩
    iexists ⟨(ℓc, X, g), hX⟩
    imod (hMid hD hT hlen hemp hz hLP hFl hVl (ι := ι) (a := a) (S := S) (ℓ := ℓc) (g := g)) $$ [HSI HRd HO] with
      ⟨%k, %⟨hk, hr⟩, HSI, HRd, HO⟩
    · iframe HM HSI HRd HO
    imodintro
    obtain ⟨v, vs, h1, h2⟩ := hr
    iexists ⟨k, hk, v, vs, h1, h2⟩
    iframe
  ihave HCl := clGo_mono hA1 $$ HCl
  icases clGo_existsU hE $$ HCl with ⟨%z, HCl⟩
  imod clGo_run $$ HCl with HCl
  icases clGo_exists hE $$ HCl with ⟨%k, HCl⟩
  obtain ⟨⟨ℓc, X, g⟩, hX⟩ := z
  obtain ⟨k, hk, v, vs, hRP, hcon⟩ := k
  icases clGo_embed.1 $$ HCl with ⟨HS, HCl⟩
  ihave HCl := clG_open.mpr $$ HCl
  icases clG_embed.1 $$ HCl with ⟨HX, HCl⟩
  obtain ⟨u, hu⟩ := readsPLG_head hRP
  have hY : ⊢@{IProp GF} stateInterp D S -∗ iprop(emp) -∗
      ⌜∃ u, PL.Logic.StateReadC S ℓc.path ℓc.kind.tags u ∧ ∃ π', PL.PlaceEval D S ℓc.path u P₂ v π'⌝ := by
    iintro - -; ipureintro; exact ⟨u, hu, readsPLG_placeEval hLP hFl hRP hu⟩
  icases +keep (hX S iprop(emp) _ hY) $$ HS Hc HX [] with %hplace
  · iempintro
  have hc : k ∈ branches := hcov k hk
  obtain ⟨u', hpu, π', hev⟩ := hplace
  obtain ⟨T', τs'', rfl, -⟩ := hcon
  have hpv : PL.Place D S p (.adt T' k τs'' vs) π' := by
    cases hpu with
    | base e hl hr he =>
      simp only [Place.mk.injEq] at e
      obtain ⟨ex, eP⟩ := e
      subst ex eP
      have ep : p = ⟨p.var, P₁ ++ P₂⟩ := by rw [← hpq]
      exact .base ep hl hr (placeEval_append he hev)
  have hwn := hw k hc
  rw [hπ] at hwn
  obtain ⟨υ', hυ, hW₁⟩ := envPlaceProj_write_split (O.toBC hp₁) hwn
  obtain ⟨τ₁, rfl, hW₂⟩ := write_shrLoan_inv hυ
  have hS₁ := loanPathP_write (ι := ι) hLP hFl hW₂ (by simp [Ty.shape])
  have hsh₁ : τ₁.shape = τ_l.shape := LoanPathP.write_shape hLP hW₂ (by simp [Ty.shape])
  have hsh : (Ty.shrLoan a τ₁).shape = (Ty.shrLoan a τ_l).shape := by
    simp only [Ty.shape, hsh₁]
  have hlay : ι.layoutOf (.shrLoan a τ₁) = ι.layoutOf (.shrLoan a τ_l) := by
    simp only [Interp.layoutOf, Interp.shapeOf, hsh]
  ihave HCl := clG_embed.2 $$ [HX HCl]
  · isplitl [HX]
    · iexact HX
    · iexact HCl
  ihave HCl := clG_mono (Q := upd (interp := interpI) iprop(envOwnI GF D (envLoc E) ι (Ωs k hc) ∗ J)) (by
    iintro ⟨HX, ⟨%U', %hS', HO⟩, HW, HJ⟩
    rw [setAtG_func hS' hS₁, ← eL]
    ihave HE := HW $$ %_ %(Ωs k hc) %⟨hW₁, hlay, hsh⟩ HX HO
    imod HE
    imodintro
    iframe) $$ HCl
  imod clG_run $$ HCl with HCl
  imodintro
  iexists k
  isplitr
  · ipureintro
    exact ⟨⟨T', τs'', vs, _, hpv⟩, _, substCtorBranches_get?' hc⟩
  iframe HS
  iexists hc
  iframe
  isplitr
  · ipureintro
    intro x τ hm
    have hx : x ∈ (Ωs k hc).bindings.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hm
    rw [Inv.write_names (hw _ hc)] at hx
    obtain ⟨⟨_, τ'⟩, hm', rfl⟩ := List.mem_map.1 hx
    exact hn _ τ' hm'
  · iapply (frameLaid_mono (Inv.write_shapes (O.toBC hp) (by simp [Ty.shape]) (hw _ hc))) $$ HLf

end BorrowCheck.BL.RulesI
